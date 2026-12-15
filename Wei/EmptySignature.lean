import Wei.Semantics

/-! The present syntax of closed derivations requires a closed witness for
the right existential rule. The sequent ⇒ ∃x (⊥ → ⊥) isolates this distinction
between a closed derivation and a derivation with a spare parameter. -/

namespace Wei.Henkin

private def blocked (s : Sequent L V) : Prop :=
  s.lhs.length < s.rhs.length ∧ (∀ a ∈ s.lhs, a = .bot) ∧
    (∀ a ∈ s.rhs, ∃ b, a = .ex b)

private theorem cannot_derive {L : Language} {V : Type} {h : Hyper L V} (d : Derives h)
    (noTerm : ¬ Nonempty (Term L V)) (bad : ∀ s ∈ h, blocked s) : False := by
  induction d with
  | id | empty | bottom => simp [blocked] at bad
  | exchange p _ ih => exact ih noTerm (fun s hs => bad s (p.mem_iff.mp hs))
  | permute pl pr _ ih =>
    apply ih noTerm
    simp only [List.forall_mem_cons] at bad ⊢
    obtain ⟨⟨lt, left, right⟩,tail⟩ := bad
    exact ⟨⟨by simpa only [pl.length_eq,pr.length_eq] using lt,
      fun a ha => left a (pl.mem_iff.mp ha),fun a ha => right a (pr.mem_iff.mp ha)⟩,tail⟩
  | contract _ ih => exact ih noTerm (by simpa using bad)
  | weaken _ ih => exact ih noTerm (fun s hs => bad s (List.mem_cons_of_mem _ hs))
  | split _ ih =>
    apply ih noTerm
    simp [blocked, Sequent.join] at bad ⊢
    grind
  | mix _ _ ih₁ ih₂ =>
    specialize ih₁ noTerm
    specialize ih₂ noTerm
    simp [blocked, Sequent.join] at bad ih₁ ih₂
    grind
  | weakenL _ ih =>
    apply ih noTerm
    simp [blocked] at bad ⊢
    grind
  | impL | impR | exL => simp [blocked] at bad
  | exR _ _ =>
    rename_i t _ _
    exact noTerm ⟨t⟩

/-- Under the closed-term convention, the assertion for all valid closed
hypersequents implies that the language has a closed term. -/
theorem ground_required (L : Language) (complete : ApproximateCompleteness L) :
    Nonempty (Term L Empty) := by
  let a : Formula L Empty := .ex (.imp .bot .bot)
  let h : Hyper L Empty := [⟨[],[a]⟩]
  have valid : Valid h := by
    intro M
    simp [Holds, h, a, Sequent.score, Formula.eval]
  by_contra noTerm
  apply cannot_derive (complete h valid 2 (by decide)) noTerm
  simp [blocked, h, a, approximate, Sequent.approx, Sequent.copies, Sequent.join]

/-- In particular, the signature with no function or predicate symbols
requires a parameter in order to state completeness. -/
theorem empty_signature : ¬ ApproximateCompleteness ⟨fun _ => Empty, fun _ => Empty⟩ := by
  intro complete
  obtain ⟨t⟩ := ground_required _ complete
  cases t with
  | var x => exact x.elim
  | app f _ => exact f.elim

end Wei.Henkin
