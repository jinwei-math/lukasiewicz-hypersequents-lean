import Wei.Support
import Wei.Maximal

/-! A fresh witness for each left-existential sequent in a bounded family.
A finite derivation uses only finitely many of the new names. Abstracting
one name and applying the approximate left rule eliminates that request. -/
namespace Wei

theorem Sequent.subst_approx (s : Sequent L V) (σ : V → Term L W) (n : Nat) :
    (s.approx n).subst σ = (s.subst σ).approx n := by
  have copies : (s.copies n).subst σ = (s.subst σ).copies n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Sequent.copies, Sequent.subst_join, ih, Sequent.copies]
  unfold Sequent.approx
  rw [← copies]
  rfl

theorem approximate_subst (h : Hyper L V) (σ : V → Term L W) (n : Nat) :
    (approximate h n).map (Sequent.subst σ) = approximate (h.map (Sequent.subst σ)) n := by
  simp only [approximate,List.map_map,Function.comp_def,Sequent.subst_approx]

namespace Henkin
variable {L : Language} {k n : Nat} {S : Set (Sequent L (U L))}

structure Request (L : Language) where
  body : Formula L (Option (U L))
  ctx : Sequent L (U L)

namespace Request

def parent (r : Request L) : Sequent L (U L) :=
  ⟨.ex r.body :: r.ctx.lhs, r.ctx.rhs⟩

def name (r : Request L) (k : Nat) : U L := (k,code r.parent)

def child (r : Request L) (k : Nat) : Sequent L (U L) :=
  ⟨r.body.inst (.var (r.name k)) :: r.ctx.lhs, r.ctx.rhs⟩

theorem name_inj {r t : Request L} (eq : r.name k = t.name k) : r = t := by
  have e := code_injective (congrArg Prod.snd eq)
  cases r with
  | mk a s =>
    cases t with
    | mk b u =>
      cases s
      cases u
      simp only [parent,Sequent.mk.injEq,List.cons.injEq,Formula.ex.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
      rfl

private theorem pieces (r : Request L) (bd : Bounded k r.parent) (x : U L) (hx : k ≤ x.1) :
    r.ctx.subst (abstractAt x) = r.ctx.liftVars ∧
    r.body.subst (Term.liftSubst (abstractAt x)) =
      r.body.subst (Term.liftSubst (fun v => .var (some v))) := by
  have eq := bd x hx
  simp only [parent,Sequent.subst,Sequent.liftVars, List.map_cons, Formula.subst_ex,
    Sequent.mk.injEq, List.cons.injEq, Formula.ex.injEq] at eq ⊢
  exact ⟨⟨eq.1.2,eq.2⟩,eq.1.1⟩

theorem other (r : Request L) (bd : Bounded k r.parent) (x : U L) (hx : k ≤ x.1)
    (ne : r.name k ≠ x) : (r.child k).subst (abstractAt x) = (r.child k).liftVars := by
  obtain ⟨ctx,body⟩ := pieces r bd x hx
  simp only [Sequent.subst,Sequent.liftVars, Sequent.mk.injEq] at ctx
  simp only [child,Sequent.subst,Sequent.liftVars,List.map_cons,Formula.subst_inst,
    Term.subst,ctx.1,ctx.2,body]
  simp [abstractAt,ne]

theorem own (r : Request L) (bd : Bounded k r.parent) :
    (r.child k).subst (abstractAt (r.name k)) =
      ⟨r.body :: r.ctx.liftVars.lhs,r.ctx.liftVars.rhs⟩ := by
  obtain ⟨ctx,body⟩ := pieces r bd (r.name k) le_rfl
  simp only [Sequent.subst,Sequent.liftVars, Sequent.mk.injEq] at ctx
  simp only [child,Sequent.subst,Sequent.liftVars,List.map_cons,Formula.subst_inst,
    Term.subst,ctx.1,ctx.2,body]
  have atName : abstractAt (r.name k) (r.name k) = .var none := by simp [abstractAt]
  rw [atName]
  have cancel : (r.body.subst (Term.liftSubst (fun v => .var (some v)))).inst (.var none) =
      r.body := by
    unfold Formula.inst
    rw [Formula.subst_comp]
    convert Formula.subst_var r.body using 2
    funext v
    cases v <;> rfl
  rw [cancel]

/-- Add one witness when the new name is absent from the side context. -/
theorem insert_child (r : Request L) (bad : Bad n S) (mem : r.parent ∈ S)
    (bd : Bounded k r.parent)
    (fresh : ∀ s ∈ S, s.subst (abstractAt (r.name k)) = s.liftVars) :
    Bad n (insert (r.child k) S) := by
  by_contra fail
  obtain ⟨h,inside,d⟩ := context_of_insert fail
  have opened := d.substitute (abstractAt (r.name k))
  have side : h.map (Sequent.subst (abstractAt (r.name k))) = h.map Sequent.liftVars :=
    List.map_congr_left (fun s hs => fresh s (inside s hs))
  rw [List.map_cons, Sequent.subst_approx, r.own bd, approximate_subst, side] at opened
  have shift : approximate (h.map Sequent.liftVars) n = (approximate h n).map Sequent.liftVars :=
    (approximate_subst h (fun u => .var (some u)) n).symm
  rw [shift] at opened
  exact bad (r.parent :: h) (by simpa using And.intro mem inside)
    (approx_exL r.ctx r.body _ n opened)

end Request

/-- All the requests at one stage can be met simultaneously. -/
theorem extend_witnesses (bad : Bad n S) (bd : ∀ s ∈ S, Bounded k s) :
    ∃ T, S ⊆ T ∧ Bad n T ∧ (∀ s ∈ T, Bounded (k+1) s) ∧
      ∀ r : Request L, r.parent ∈ S → r.child k ∈ T := by
  let R := {r : Request L // r.parent ∈ S}
  let batch := fun xs : List R => {s | s ∈ S ∨ ∃ r ∈ xs, r.val.child k = s}
  have inc (xs ys : List R) (sub : xs ⊆ ys) : batch xs ⊆ batch ys := by
    rintro s (old | ⟨r,hr,rfl⟩)
    · exact .inl old
    · exact .inr ⟨r,sub hr,rfl⟩
  have safe (xs : List R) : Bad n (batch xs) := by
    induction xs with
    | nil => exact bad.mono (by simp [batch])
    | cons r xs ih =>
      by_cases existsAlready : r ∈ xs
      · exact ih.mono (inc _ _ (by simpa using existsAlready))
      have old : r.val.parent ∈ batch xs := .inl r.property
      have fresh : ∀ s ∈ batch xs, s.subst (abstractAt (r.val.name k)) = s.liftVars := by
        rintro s (hs | ⟨t,ht,rfl⟩)
        · exact bd s hs _ le_rfl
        · apply t.val.other (bd _ t.property) _ le_rfl
          intro eq
          exact existsAlready (Subtype.ext (Request.name_inj eq) ▸ ht)
      apply (r.val.insert_child ih old (bd _ r.property) fresh).mono
      rintro s (hs | ⟨t,ht,rfl⟩)
      · exact .inr (.inl hs)
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .inl rfl
      · exact .inr (.inr ⟨t,ht,rfl⟩)
  have unionBad := bad_union batch ⟨[]⟩ (fun xs ys =>
    ⟨xs ++ ys,inc _ _ (List.subset_append_left ..),inc _ _ (List.subset_append_right ..)⟩) safe
  refine ⟨⋃ xs, batch xs,fun s hs => Set.mem_iUnion.mpr ⟨[],.inl hs⟩,unionBad,?_,?_⟩
  · intro s hs x hx
    obtain ⟨xs,old | ⟨r,_,rfl⟩⟩ := Set.mem_iUnion.mp hs
    · exact bd _ old x (by omega)
    · apply r.val.other (bd _ r.property) x (by omega)
      intro eq
      have : k = x.1 := congrArg Prod.fst eq
      omega
  · intro r hr
    let t : R := ⟨r,hr⟩
    exact Set.mem_iUnion.mpr ⟨[t],.inr ⟨t,by simp,rfl⟩⟩

end Henkin
end Wei
