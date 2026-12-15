import Wei.Soundness
import Wei.Closure

/-! A lower bound on atomic scores propagates through a saturated family.
The induction counts connectives, so an arbitrary term substituted for an
existential variable cannot raise the measure. -/

namespace Wei.Henkin

private def complexity : Formula L U → Nat
  | .atom .. | .bot => 0
  | .imp a b => complexity a + complexity b + 1
  | .ex a => complexity a + 1

private theorem complexity_subst (a : Formula L U) (σ : U → Term L V) :
    complexity (a.subst σ) = complexity a := by
  induction a generalizing V with
  | atom | bot => rfl
  | imp a b ha hb => simp only [Formula.subst, complexity, ha, hb]
  | ex a ha => simp only [Formula.subst, complexity, ha]

private def rank (s : Sequent L U) : Nat :=
  (s.lhs.map complexity).sum + (s.rhs.map complexity).sum

private theorem eval_inst (M : Model L) (ρ : U → M.Carrier)
    (a : Formula L (Option U)) (t : Term L U) :
    (a.inst t).eval M ρ = a.eval M (fun v => v.elim (t.eval M ρ) ρ) := by
  unfold Formula.inst
  rw [Formula.eval_subst]
  congr 1
  funext v
  cases v <;> rfl

private theorem ex_le_inst (M : Model L) (ρ : U → M.Carrier)
    (a : Formula L (Option U)) (t : Term L U) :
    (Formula.ex a).eval M ρ ≤ (a.inst t).eval M ρ := by
  rw [eval_inst, Formula.eval]
  apply ciInf_le
  refine ⟨0, ?_⟩
  rintro _ ⟨m,rfl⟩
  exact (a.eval_mem ..).1

private theorem lower_ex_right (M : Model L) (ρ : U → M.Carrier)
    (onto : Function.Surjective (fun t : Term L U => t.eval M ρ))
    (a : Formula L (Option U)) (l r : List (Formula L U)) (δ : ℝ)
    (all : ∀ t, δ ≤ (Sequent.mk l (a.inst t :: r)).score M ρ) :
    δ ≤ (Sequent.mk l (.ex a :: r)).score M ρ := by
  have lower : δ - (r.map (Formula.eval M ρ)).sum + (l.map (Formula.eval M ρ)).sum ≤
      (Formula.ex a).eval M ρ := by
    rw [Formula.eval]
    apply le_ciInf
    intro m
    obtain ⟨t,rfl⟩ := onto m
    have small := all t
    simp only [Sequent.score, List.map_cons, List.sum_cons, eval_inst] at small
    linarith
  simp only [Sequent.score, List.map_cons, List.sum_cons]
  linarith

/-- Uniform failure on the atomic sequents suffices. Surjectivity ensures
that the right-existential premises range over the entire model. -/
theorem propagate {L : Language} {U : Type} {S : Set (Sequent L U)}
    (sat : Saturated S) (M : Model L) (ρ : U → M.Carrier)
    (onto : Function.Surjective (fun t : Term L U => t.eval M ρ)) (δ : ℝ)
    (base : ∀ s ∈ S, (∀ a ∈ s.lhs ++ s.rhs, AtomicFormula a) → δ ≤ s.score M ρ) :
    ∀ s ∈ S, δ ≤ s.score M ρ := by
  classical
  intro s
  generalize eq : rank s = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro hs
    have smaller (t : Sequent L U) (ht : t ∈ S) (lt : rank t < n) : δ ≤ t.score M ρ :=
      ih (rank t) lt t rfl ht
    by_cases atomic : ∀ a ∈ s.lhs ++ s.rhs, AtomicFormula a
    · exact base s hs atomic
    push Not at atomic
    obtain ⟨a,mem,complex⟩ := atomic
    obtain ⟨l,r⟩ := s
    rcases List.mem_append.mp mem with left | right
    · change a ∈ l at left
      have perm := List.perm_cons_erase left
      have h := sat.permute hs perm (.refl _)
      have bound : rank ⟨a :: l.erase a, r⟩ = n := by
        simpa only [rank, (perm.map complexity).sum_eq] using eq
      suffices result : δ ≤ (Sequent.mk (a :: l.erase a) r).score M ρ by
        simpa only [Sequent.score, (perm.map _).sum_eq] using result
      cases a with
      | bot => exact (complex .bot).elim
      | atom p args => exact (complex (.atom p args)).elim
      | imp a b =>
        obtain ⟨expanded,plain⟩ := sat.impL h
        have h₁ := smaller _ expanded (by
          simp only [rank, List.map_cons, List.sum_cons, complexity] at bound ⊢
          omega)
        have h₂ := smaller _ plain (by
          simp only [rank, List.map_cons, List.sum_cons, complexity] at bound ⊢
          omega)
        simp only [Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at h₁ h₂ ⊢
        grind
      | ex a =>
        obtain ⟨t,expanded⟩ := sat.exL h
        have h₁ := smaller _ expanded (by
          simp only [rank, List.map_cons, List.sum_cons, complexity, Formula.inst,
            complexity_subst] at bound ⊢
          omega)
        have h₂ := ex_le_inst M ρ a t
        simp only [Sequent.score, List.map_cons, List.sum_cons] at h₁ ⊢
        linarith
    · change a ∈ r at right
      have perm := List.perm_cons_erase right
      have h := sat.permute hs (.refl _) perm
      have bound : rank ⟨l, a :: r.erase a⟩ = n := by
        simpa only [rank, (perm.map complexity).sum_eq] using eq
      suffices result : δ ≤ (Sequent.mk l (a :: r.erase a)).score M ρ by
        simpa only [Sequent.score, (perm.map _).sum_eq] using result
      cases a with
      | bot => exact (complex .bot).elim
      | atom p args => exact (complex (.atom p args)).elim
      | imp a b =>
        rcases sat.impR h with expanded | plain
        · have h₁ := smaller _ expanded (by
            simp only [rank, List.map_cons, List.sum_cons, complexity] at bound ⊢
            omega)
          simp only [Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at h₁ ⊢
          grind
        · have h₁ := smaller _ plain (by
            simp only [rank, List.map_cons, List.sum_cons, complexity] at bound ⊢
            omega)
          simp only [Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at h₁ ⊢
          grind
      | ex a =>
        apply lower_ex_right M ρ onto
        intro t
        apply smaller _ (sat.exR h t)
        simp only [rank, List.map_cons, List.sum_cons, complexity, Formula.inst,
          complexity_subst] at bound ⊢
        omega

end Wei.Henkin
