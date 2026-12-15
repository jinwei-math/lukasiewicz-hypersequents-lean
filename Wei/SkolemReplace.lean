import Wei.Witness

/-! Fresh parameters for signature-preserving reconstruction.
The name of a family records its full syntax and lies beyond its support. -/
namespace Wei.Reconstruction

open Henkin

variable {L : Language}

private def encodeList (encode : α → Name L) : List α → Name L
  | [] => .base
  | a :: xs => .pair (encode a) (encodeList encode xs)

private theorem encodeList_injective {encode : α → Name L} (inj : Function.Injective encode) :
    Function.Injective (encodeList encode) := by
  intro xs
  induction xs with
  | nil => intro ys eq; cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    intro ys eq
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨eq₁,eq₂⟩ := Name.pair.inj eq
      rw [inj eq₁, ih eq₂]

private theorem common_bound (xs : Hyper L (U L)) : ∃ k, ∀ s ∈ xs, Bounded k s := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons s xs ih =>
    obtain ⟨a,ha⟩ := eventually_bounded s
    obtain ⟨b,hb⟩ := ih
    refine ⟨max a b,fun t ht x hx => ?_⟩
    rcases List.mem_cons.mp ht with rfl | mem
    · exact ha x (by omega)
    · exact hb t mem x (by omega)

/-- A family-dependent parameter. The stage ensures freshness, and the
second coordinate distinguishes families even when their stages coincide. -/
noncomputable def tag (F : List (Hyper L (U L))) : U L :=
  ((common_bound F.flatten).choose, encodeList (encodeList code) F)

theorem tag_injective : Function.Injective (tag (L := L)) := by
  intro F G eq
  exact encodeList_injective (encodeList_injective code_injective) (congrArg Prod.snd eq)

theorem tag_bound (F : List (Hyper L (U L))) :
    ∀ h ∈ F, ∀ s ∈ h, Bounded (tag F).1 s := by
  intro h hh s hs
  exact (common_bound F.flatten).choose_spec s (List.mem_flatten.mpr ⟨h,hh,hs⟩)

/-- The fresh parameter becomes the new bound variable. The parent's
freshness ensures that abstraction preserves both the context and body. -/
private theorem abstract_instance (s : Sequent L (U L)) (a : Formula L (Option (U L)))
    (x : U L)
    (fresh : (Sequent.mk (.ex a :: s.lhs) s.rhs).subst (abstractAt x) =
      (Sequent.mk (.ex a :: s.lhs) s.rhs).liftVars) :
    (Sequent.mk (a.inst (.var x) :: s.lhs) s.rhs).subst (abstractAt x) =
      ⟨a :: s.liftVars.lhs,s.liftVars.rhs⟩ := by
  simp only [Sequent.subst, Sequent.liftVars, List.map_cons, Formula.subst_ex,
    Sequent.mk.injEq, List.cons.injEq, Formula.ex.injEq] at fresh
  have self : abstractAt x x = .var none := by simp [abstractAt]
  simp only [Sequent.subst, Sequent.liftVars, List.map_cons, Formula.subst_inst, Term.subst,
    fresh.1.1, fresh.1.2, fresh.2, self, Sequent.mk.injEq, List.cons.injEq, and_true]
  unfold Formula.inst
  rw [Formula.subst_comp]
  convert Formula.subst_var a using 2
  funext v
  cases v <;> rfl

/-- Abstract a selected name throughout an actual derivation, then close
the left existential. The side context can already contain approximations. -/
theorem close_skolem (s : Sequent L (U L)) (a : Formula L (Option (U L)))
    (h : Hyper L (U L)) (x : U L) (n : Nat)
    (mainFresh : (Sequent.mk (.ex a :: s.lhs) s.rhs).subst (abstractAt x) =
      (Sequent.mk (.ex a :: s.lhs) s.rhs).liftVars)
    (sideFresh : ∀ t ∈ h, t.subst (abstractAt x) = t.liftVars)
    (d : Derives ((Sequent.mk (a.inst (.var x) :: s.lhs) s.rhs).approx n :: h)) :
    Derives ((Sequent.mk (.ex a :: s.lhs) s.rhs).approx n :: h) := by
  have opened := d.substitute (abstractAt x)
  have side : h.map (Sequent.subst (abstractAt x)) = h.map Sequent.liftVars :=
    List.map_congr_left sideFresh
  rw [List.map_cons, Sequent.subst_approx, abstract_instance s a x mainFresh, side] at opened
  exact approx_exL s a h n opened

end Wei.Reconstruction
