import Wei.Semantics

/-! Wei, Lemma 3.1. An atom is either bottom or a propositional letter.
Only Boolean endpoint assignments are needed to construct the derivation. -/
namespace Wei.Atomic

abbrev Atom (α : Type) := Option α

def formula (interpret : α → Formula L V) : Atom α → Formula L V
  | none => .bot
  | some a => interpret a

def sequent (interpret : α → Formula L V) (l r : List (Atom α)) : Sequent L V :=
  ⟨l.map (formula interpret), r.map (formula interpret)⟩

def weight (v : α → Nat) (xs : List (Atom α)) : Nat := (xs.map (fun x => x.elim 1 v)).sum

/-- Each antecedent bottom can pay for any one succedent atom. -/
private theorem derive_with_bottom (i : α → Formula L V) (l r : List (Atom α))
    (enough : r.length ≤ l.countP Option.isNone) : Derives [sequent i l r] := by
  induction l generalizing r with
  | nil =>
    have : r = [] := by simpa using enough
    subst r
    exact .empty
  | cons x xs ih =>
    cases x with
    | some a =>
      exact .weakenL (ih r (by simpa [List.countP_cons] using enough))
    | none =>
      cases r with
      | nil => exact .weakenL (ih [] (Nat.zero_le _))
      | cons a rest =>
        have d := ih rest (by simpa [List.countP_cons] using enough)
        exact Derives.mix (Derives.bottom (formula i a)) d

/-- In a disjoint sequent, set exactly the letters on the right to one. -/
private theorem disjoint_bound (l r : List (Atom α))
    (disj : ∀ x ∈ l, x ∈ r → False)
    (valid : ∀ v : α → Nat, (∀ a, v a ≤ 1) → weight v r ≤ weight v l) :
    r.length ≤ l.countP Option.isNone := by
  classical
  let v := fun a => if some a ∈ r then 1 else 0
  have hr : weight v r = r.length := by
    have aux (xs : List (Atom α)) (sub : ∀ x ∈ xs, x ∈ r) : weight v xs = xs.length := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        have tail := ih (fun y hy => sub y (by simp [hy]))
        have head := sub a (by simp)
        cases a <;> simp_all [weight, v, Nat.add_comm]
    exact aux r (fun _ hx => hx)
  have hl : weight v l = l.countP Option.isNone := by
    clear valid
    induction l with
    | nil => rfl
    | cons a xs ih =>
      have tail := ih (fun x hx => disj x (by simp [hx]))
      have head := disj a (by simp)
      cases a <;> simp_all [weight, v, Nat.add_comm]
  exact hr ▸ hl ▸ valid v (by intro a; simp [v]; split <;> decide)

/-- Endpoint completeness for a single atomic sequent. The interpretation of
letters in the final derivation may be any formulas (uniform substitution). -/
theorem derive (i : α → Formula L V) (l r : List (Atom α))
    (valid : ∀ v : α → Nat, (∀ a, v a ≤ 1) → weight v r ≤ weight v l) :
    Derives [sequent i l r] := by
  classical
  by_cases common : ∃ x ∈ l, x ∈ r
  · obtain ⟨x, xl, xr⟩ := common
    let l' := l.erase x
    let r' := r.erase x
    have pl : l.Perm (x :: l') := List.perm_cons_erase xl
    have pr : r.Perm (x :: r') := List.perm_cons_erase xr
    have smaller : ∀ v : α → Nat, (∀ a, v a ≤ 1) → weight v r' ≤ weight v l' := by
      intro v hv
      have hh := valid v hv
      unfold weight at *
      rw [(pr.map _).sum_eq, (pl.map _).sum_eq] at hh
      simpa using hh
    have d := derive i l' r' smaller
    exact .permute ((pl.map _).symm) ((pr.map _).symm) (.mix (.id (formula i x)) d)
  · exact derive_with_bottom i l r (disjoint_bound l r (fun x xl xr => common ⟨x,xl,xr⟩) valid)
termination_by l.length
decreasing_by
  have eqLen := pl.length_eq
  simp only [List.length_cons] at eqLen
  exact eqLen ▸ Nat.lt_succ_self _

/-- A propositional signature has only nullary predicate symbols. -/
def language (α : Type) : Language where
  func := fun _ => Empty
  pred := fun n => match n with | 0 => α | _ + 1 => Empty

def letter (a : α) : Formula (language α) Empty :=
  .atom (n := 0) a Fin.elim0

private def endpointModel (v : α → Nat) (hv : ∀ a, v a ≤ 1) : Model (language α) where
  Carrier := Unit
  inhabited := inferInstance
  func := fun f => f.elim
  pred := fun {n} => match n with
    | 0 => fun a _ => ⟨v a, Nat.cast_nonneg _, by exact_mod_cast hv a⟩
    | _+1 => fun p => p.elim

private theorem eval_endpoint (v : α → Nat) (hv : ∀ a, v a ≤ 1) (xs : List (Atom α)) :
    ((xs.map (formula letter)).map (Formula.eval (endpointModel v hv) Empty.elim)).sum =
      (weight v xs : ℝ) := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => cases x <;> simp [formula, letter, Formula.eval, endpointModel, weight] at * <;> exact ih

/-- Lemma 3.1 in the paper’s real-valued semantics. -/
theorem complete (l r : List (Atom α)) (valid : Valid [sequent letter l r]) :
    Derives [sequent letter l r] := by
  apply derive
  intro v hv
  have good := valid (endpointModel v hv)
  obtain ⟨s, hs, small⟩ := good
  obtain rfl := List.mem_singleton.mp hs
  unfold Sequent.score sequent at small
  simp only [eval_endpoint, sub_nonpos, Nat.cast_le] at small
  exact small

end Wei.Atomic





