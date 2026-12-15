import Wei.Calculus

/-! Wei, Lemma 4.7. Introduce implication under approximation in a
fixed arbitrary side hypersequent. All multiplicities, including zero,
are allowed. -/
namespace Wei.ApproxImp

variable {L : Language} {V : Type} {h : Hyper L V}
variable {s : Sequent L V} {a b : Formula L V}

private theorem count_left [DecidableEq (Formula L V)] (s : Sequent L V) (n : Nat)
    (x : Formula L V) : (s.copies n).lhs.count x = n * s.lhs.count x := by
  induction n with
  | zero => simp [Sequent.copies]
  | succ n ih => simp [Sequent.copies, Sequent.join, ih, Nat.succ_mul, Nat.add_comm]

private theorem count_right [DecidableEq (Formula L V)] (s : Sequent L V) (n : Nat)
    (x : Formula L V) : (s.copies n).rhs.count x = n * s.rhs.count x := by
  induction n with
  | zero => simp [Sequent.copies]
  | succ n ih => simp [Sequent.copies, Sequent.join, ih, Nat.succ_mul, Nat.add_comm]

/-- Exchange in either context, keeping the copies within one component. -/
theorem permute {l r l' r' : List (Formula L V)} (n : Nat)
    (pl : l.Perm l') (pr : r.Perm r')
    (d : Derives ((Sequent.mk l r).approx n :: h)) :
    Derives ((Sequent.mk l' r').approx n :: h) := by
  classical
  apply Derives.permute _ _ d
  · apply List.Perm.cons
    apply List.perm_iff_count.mpr
    intro x
    simp only [count_left, (List.perm_iff_count.mp pl) x]
  · apply List.perm_iff_count.mpr
    intro x
    simp only [count_right, (List.perm_iff_count.mp pr) x]

/-- Pull all copies of the principal formulas in front of the approximation
of the context. The latter already contains the unique extra bottom. -/
theorem arrange (p s : Sequent L V) (n : Nat) :
    Derives ((p.join s).approx n :: h) ↔
      Derives ((p.copies n).join (s.approx n) :: h) := by
  classical
  have pl : ((p.join s).approx n).lhs.Perm ((p.copies n).join (s.approx n)).lhs := by
    apply List.perm_iff_count.mpr
    intro x
    simp [Sequent.approx, Sequent.join, List.count_cons, count_left, Nat.mul_add, Nat.add_assoc]
  have pr : ((p.join s).approx n).rhs.Perm ((p.copies n).join (s.approx n)).rhs := by
    apply List.perm_iff_count.mpr
    intro x
    simp [Sequent.approx, Sequent.join, count_right, Nat.mul_add]
  exact ⟨.permute pl pr, .permute pl.symm pr.symm⟩

private def both (a b : Formula L V) (n : Nat) (s : Sequent L V) : Sequent L V :=
  ⟨List.replicate n a ++ s.lhs, List.replicate n b ++ s.rhs⟩

private def left (a : Formula L V) (n : Nat) (s : Sequent L V) : Sequent L V :=
  ⟨List.replicate n a ++ s.lhs, s.rhs⟩

private def right (a : Formula L V) (n : Nat) (s : Sequent L V) : Sequent L V :=
  ⟨s.lhs, List.replicate n a ++ s.rhs⟩

private theorem copies_both (a b : Formula L V) (n : Nat) :
    (Sequent.mk [a] [b]).copies n = ⟨List.replicate n a, List.replicate n b⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Sequent.copies, Sequent.join, ih, List.replicate_succ]

private theorem copies_left (a : Formula L V) (n : Nat) :
    (Sequent.mk [a] []).copies n = ⟨List.replicate n a, []⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Sequent.copies, Sequent.join, ih, List.replicate_succ]

private theorem copies_right (a : Formula L V) (n : Nat) :
    (Sequent.mk [] [a]).copies n = ⟨[], List.replicate n a⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Sequent.copies, Sequent.join, ih, List.replicate_succ]

private theorem extract (n : Nat)
    (d : Derives ((Sequent.mk (a :: s.lhs) (b :: s.rhs)).approx n :: h)) :
    Derives (both a b n (s.approx n) :: h) := by
  have moved := (arrange ⟨[a],[b]⟩ s n).mp d
  rw [copies_both] at moved
  exact moved

private theorem introduce_left (n : Nat) (d : Derives (both b a n s :: h)) :
    Derives (left (.imp a b) n s :: h) := by
  induction n generalizing s with
  | zero => exact d
  | succ n ih =>
    let t := both b a n s
    have old : Derives (⟨b :: t.lhs,a :: t.rhs⟩ :: h) := d
    have new : Derives (⟨.imp a b :: t.lhs,t.rhs⟩ :: h) :=
      .impL (.exchange (.swap _ _ _) (.weaken old))
    have moved : Derives (both b a n ⟨.imp a b :: s.lhs,s.rhs⟩ :: h) :=
      .permute List.perm_middle.symm (.refl _) new
    exact .permute List.perm_middle (.refl _) (ih moved)

private theorem weaken_left (a : Formula L V) (n : Nat) (d : Derives (s :: h)) :
    Derives (left a n s :: h) := by
  induction n with
  | zero => exact d
  | succ n ih => exact .weakenL ih

/-- Interpolate the multiplicity of the pair from zero and n using
i copies of the full premise and n-i copies of the empty premise. -/
private theorem interpolate (n : Nat) (d : Derives (both a b n s :: h))
    (base : Derives (s :: h)) (i : Nat) (le : i ≤ n) : Derives (both a b i s :: h) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  cases i with
  | zero => exact base
  | succ i =>
    cases j with
    | zero => exact d
    | succ j =>
      have mix := Derives.mix (multiply d i) (multiply base j)
      apply divide (i+1+j)
      apply Derives.permute _ _ mix
      · apply List.perm_iff_count.mpr
        intro x
        simp only [List.count_append, count_left, both, List.count_replicate]
        split <;> simp only [Nat.mul_add, Nat.add_mul, Nat.zero_add] <;> ac_rfl
      · apply List.perm_iff_count.mpr
        intro x
        simp only [List.count_append, count_right, both, List.count_replicate]
        split <;> simp only [Nat.mul_add, Nat.add_mul, Nat.zero_add] <;> ac_rfl

private theorem introduce_right (n : Nat) (all : ∀ i ≤ n, Derives (both a b i s :: h)) :
    Derives (right (.imp a b) n s :: h) := by
  induction n generalizing s with
  | zero => exact all 0 (Nat.zero_le _)
  | succ n ih =>
    have step (i : Nat) (hi : i ≤ n) :
        Derives (both a b i ⟨s.lhs,.imp a b :: s.rhs⟩ :: h) := by
      have new := Derives.impR (a := a) (b := b) (all (i+1) (Nat.succ_le_succ hi))
        (all i (Nat.le_succ_of_le hi))
      exact .permute (.refl _) List.perm_middle.symm new
    exact .permute (.refl _) List.perm_middle (ih step)

/-- Lemma 4.7, left introduction. Apply implication left to one component,
weaken the other to the same component, and contract. -/
theorem impL {l r : List (Formula L V)} (n : Nat)
    (premise : Derives ((Sequent.mk (b :: l) (a :: r)).approx n ::
      (Sequent.mk l r).approx n :: h)) :
    Derives ((Sequent.mk (.imp a b :: l) r).approx n :: h) := by
  let base : Sequent L V := ⟨l,r⟩
  apply (arrange ⟨[.imp a b],[]⟩ base n).mpr
  rw [copies_left]
  have first := introduce_left n (extract (s := base) n premise)
  have swapped := Derives.exchange (.swap _ _ _) first
  exact .contract (weaken_left (.imp a b) n swapped)

/-- Lemma 4.7, right introduction. Fill the intervening multiplicities
and combine adjacent premises until all copies have been introduced. -/
theorem impR {l r : List (Formula L V)} (n : Nat)
    (full : Derives ((Sequent.mk (a :: l) (b :: r)).approx n :: h))
    (base : Derives ((Sequent.mk l r).approx n :: h)) :
    Derives ((Sequent.mk l (.imp a b :: r)).approx n :: h) := by
  apply (arrange ⟨[],[.imp a b]⟩ ⟨l,r⟩ n).mpr
  rw [copies_right]
  exact introduce_right n (interpolate n (extract (s := ⟨l,r⟩) n full) base)

end Wei.ApproxImp
