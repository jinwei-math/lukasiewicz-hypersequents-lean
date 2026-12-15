import Wei.Frontier
import Wei.SkolemReplace
import Wei.ApproxImp

/-! Local reconstruction. Every step other than a left existential works
under an arbitrary side context. A left existential uses its focused
parent family as a key and requires its parameter to be fresh in the side. -/
namespace Wei.Reconstruction
open Henkin

variable {L : Language}

def Back (n : Nat) (P F : Family L) (side : Hyper L (U L)) : Prop :=
  ∀ p ∈ P, (∀ c ∈ F, Derives (approximate c n ++ side)) → Derives (approximate p n ++ side)

def FreshAt (x : U L) (h : Hyper L (U L)) : Prop :=
  ∀ s ∈ h, s.subst (abstractAt x) = s.liftVars

inductive Marked {L : Language} : Family L → Family L → Prop
  | exL : Marked ((⟨.ex a :: l,r⟩ :: h) :: F)
      ((⟨a.inst (.var (tag ((⟨.ex a :: l,r⟩ :: h) :: F))) :: l,r⟩ :: h) ::
        sync (.exL a (tag ((⟨.ex a :: l,r⟩ :: h) :: F))) F)

theorem marked_unique {P F G : Family L} (d : Marked P F) (e : Marked P G) : F = G := by
  cases d
  cases e
  rfl

theorem fresh_approx {x : U L} {h : Hyper L (U L)} (n : Nat) (fresh : FreshAt x h) :
    FreshAt x (approximate h n) := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  rw [Sequent.subst_approx, fresh t ht]
  exact (Sequent.subst_approx t (fun v => .var (some v)) n).symm

private theorem instance_fresh (s : Sequent L (U L)) (a : Formula L (Option (U L)))
    (y x : U L) (ne : y ≠ x)
    (fresh : (Sequent.mk (.ex a :: s.lhs) s.rhs).subst (abstractAt x) =
      (Sequent.mk (.ex a :: s.lhs) s.rhs).liftVars) :
    (Sequent.mk (a.inst (.var y) :: s.lhs) s.rhs).subst (abstractAt x) =
      (Sequent.mk (a.inst (.var y) :: s.lhs) s.rhs).liftVars := by
  simp only [Sequent.subst, Sequent.liftVars, List.map_cons, Formula.subst_ex,
    Sequent.mk.injEq, List.cons.injEq, Formula.ex.injEq] at fresh
  simp only [Sequent.subst, Sequent.liftVars, List.map_cons, Formula.subst_inst, Term.subst,
    fresh.1.1, fresh.1.2, fresh.2]
  simp [abstractAt,ne]

private theorem keep_fresh {a : Formula L (Option (U L))} {x y : U L}
    {p : Hyper L (U L)} {C : Family L} (d : Acts (.exL a y) p C)
    (ne : y ≠ x) (fresh : FreshAt x p) : ∀ c ∈ C, FreshAt x c := by
  cases d with
  | skip => simpa using fresh
  | exL =>
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    intro s hs
    rcases List.mem_cons.mp hs with rfl | rest
    · exact instance_fresh ⟨_,_⟩ a y x ne (fresh _ (.head _))
    · exact fresh s (.tail _ rest)

/-- At a marked child, only the newly introduced name can occur at or
above the parent's stage. -/
theorem marked_fresh {P F : Family L} (d : Marked P F) {x : U L}
    (le : (tag P).1 ≤ x.1) (ne : tag P ≠ x) (n : Nat) :
    ∀ h ∈ F, FreshAt x (approximate h n) := by
  have original (h) (hh : h ∈ P) (s) (hs : s ∈ h) := tag_bound P h hh s hs x le
  cases d with
  | @exL a l r h F =>
    intro g hg
    apply fresh_approx
    rcases List.mem_cons.mp hg with rfl | old
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | rest
      · exact instance_fresh ⟨l,r⟩ a _ x ne (original _ (.head _) _ (.head _))
      · exact original _ (.head _) s (.tail _ rest)
    · obtain ⟨p,hp,hg⟩ := List.mem_flatMap.mp old
      exact keep_fresh (acts _ p) ne (original p (.tail _ hp)) g hg

/-- All affected paths use the same parameter. Its freshness in the parent
family follows from its stage, leaving only the external side to check. -/
private def Ready (op : Action L) (P : Family L) (side : Hyper L (U L)) : Prop :=
  ∀ {a x}, op = .exL a x → x = tag P ∧ FreshAt x side

private theorem reverse_action {op : Action L} {P C : Family L}
    {p side : Hyper L (U L)} (d : Acts op p C) (hp : p ∈ P) (ready : Ready op P side)
    (n : Nat) (all : ∀ c ∈ C, Derives (approximate c n ++ side)) :
    Derives (approximate p n ++ side) := by
  cases d with
  | skip => exact all _ (.head _)
  | impL => exact ApproxImp.impL n (all _ (.head _))
  | impR => exact ApproxImp.impR n (all _ (.head _)) (all _ (.tail _ (.head _)))
  | exR => exact approx_exR ⟨_,_⟩ _ _ _ n (all _ (.head _))
  | exL =>
    obtain ⟨rfl,fresh⟩ := ready rfl
    rename_i a l r h
    have principal := tag_bound P _ hp _ (.head _) (tag P) le_rfl
    have original : FreshAt (tag P) h := fun s hs => tag_bound P _ hp s (.tail _ hs) _ le_rfl
    apply close_skolem ⟨l,r⟩ a (approximate h n ++ side) (tag P) n principal _ (all _ (.head _))
    intro s hs
    exact (List.mem_append.mp hs).elim (fresh_approx n original s) (fresh s)

private theorem reverse_level {op : Action L} {p : Hyper L (U L)} {C : Family L}
    (d : Acts op p C) (tail : Family L) (n : Nat) (side : Hyper L (U L))
    (ready : Ready op (p :: tail) side) : Back n (p :: tail) (C ++ sync op tail) side := by
  intro g hg all
  rcases List.mem_cons.mp hg with rfl | mem
  · exact reverse_action d (.head _) ready n (fun c hc => all c (List.mem_append_left _ hc))
  · apply reverse_action (acts op g) (.tail _ mem) ready n
    exact fun c hc => all c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,mem,hc⟩))

/-- Reconstruct the parent in any fixed surrounding context, with a
freshness requirement only when the principal rule binds a parameter. -/
theorem reverse_step {P F : Family L} (d : Step tag P F) (n : Nat) :
    (∀ side, Back n P F side) ∨
    (Marked P F ∧ ∀ side, FreshAt (tag P) side → Back n P F side) := by
  cases d with
  | reorder p => exact .inl (fun _ g mem all => all g (p.mem_iff.mp mem))
  | exchange p =>
    left
    intro side g hg all
    rcases List.mem_cons.mp hg with rfl | mem
    · exact .exchange ((p.symm.map _).append_right side) (all _ (.head _))
    · exact all g (.tail _ mem)
  | permute pl pr =>
    left
    intro side g hg all
    rcases List.mem_cons.mp hg with rfl | mem
    · exact ApproxImp.permute n pl.symm pr.symm (all _ (.head _))
    · exact all g (.tail _ mem)
  | @impL a b l r h F =>
    exact .inl (fun side => reverse_level (op := .impL a b) .impL F n side (by
      intro _ _ eq; cases eq))
  | @impR l a b r h F =>
    exact .inl (fun side => reverse_level (op := .impR a b) .impR F n side (by
      intro _ _ eq; cases eq))
  | @exR l a r h F t =>
    exact .inl (fun side => reverse_level (op := .exR a t) .exR F n side (by
      intro _ _ eq; cases eq))
  | @exL a l r h F =>
    let P : Family L := (⟨.ex a :: l,r⟩ :: h) :: F
    refine .inr ⟨.exL,fun side fresh => ?_⟩
    apply reverse_level (op := .exL a (tag P)) .exL F n side
    intro _ _ eq
    cases eq
    exact ⟨rfl,fresh⟩

end Wei.Reconstruction
