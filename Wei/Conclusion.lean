import Wei.Countermodel
import Wei.EmptySignature
import Wei.Closed

/-! Theorem 4.15. A derivation over the Henkin variables can be specialized
to any variable context providing at least one term. -/
namespace Wei

open Henkin

variable {L : Language} {V : Type}

/-- All closed valid hypersequents have approximate derivations in any
context with a witness term. The assignment on the root has empty domain. -/
theorem complete_in_context [Nonempty (Term L V)] (h : Hyper L Empty) (valid : Valid h)
    (n : Nat) (hn : 0 < n) :
    Derives (approximate (h.map (Sequent.subst (Empty.elim : Empty → Term L V))) n) := by
  let σ : Empty → Term L (U L) := Empty.elim
  have validOpen (M : Model L) (ρ : U L → M.Carrier) :
      Holds M ρ (h.map (Sequent.subst σ)) := by
    obtain ⟨s,hs,small⟩ := valid M
    exact ⟨s.subst σ,List.mem_map.mpr ⟨s,hs,rfl⟩,by rwa [Closed.closed_score]⟩
  let τ : U L → Term L V := fun _ => Classical.choice inferInstance
  exact Closed.specialize h σ τ Empty.elim n (open_complete _ validOpen n hn)

/-- Theorem 4.15 with closed derivations for languages with a ground term. -/
theorem approximate_completeness (L : Language) [Nonempty (Term L Empty)] :
    ApproximateCompleteness L := by
  intro h valid n hn
  have d := complete_in_context (V := Empty) h valid n hn
  have eq : (Empty.elim : Empty → Term L Empty) = Term.var := by funext x; exact x.elim
  have identity : Sequent.subst (Term.var : Empty → Term L Empty) = id := by
    funext s
    simp [Sequent.subst, show Formula.subst (Term.var : Empty → Term L Empty) =
      id from funext Formula.subst_var]
  simpa only [eq, identity, List.map_id] using d

/-- Theorem 4.15 over arbitrary signatures, allowing one fresh parameter in
the proof. The end hypersequent has no free occurrences of that parameter. -/
theorem complete_with_parameter (h : Hyper L Empty) (valid : Valid h) (n : Nat) (hn : 0 < n) :
    Derives (approximate (h.map Sequent.liftVars) n) := by
  let _ : Nonempty (Term L (Option Empty)) := ⟨.var none⟩
  have d := complete_in_context (V := Option Empty) h valid n hn
  have eq : (Empty.elim : Empty → Term L (Option Empty)) = fun x => .var (some x) := by
    funext x
    exact x.elim
  rw [eq] at d
  exact d

/-- The approximate derivability equivalence in the closed-term convention. -/
theorem valid_iff_approx_derivable [Nonempty (Term L Empty)] (h : Hyper L Empty) :
    Valid h ↔ ∀ n : Nat, 0 < n → Derives (approximate h n) :=
  ⟨approximate_completeness L h, valid_of_approx_derivable h⟩

/-- The same equivalence for any signature, with one parameter available. -/
theorem valid_iff_approx_with_parameter (h : Hyper L Empty) :
    Valid h ↔ ∀ n : Nat, 0 < n → Derives (approximate (h.map Sequent.liftVars) n) :=
  ⟨complete_with_parameter h, Closed.valid_of_parameter h⟩

/-- A signature admits completeness with closed proofs exactly when its
term language supplies a closed witness. -/
theorem approximate_completeness_iff_ground (L : Language) :
    ApproximateCompleteness L ↔ Nonempty (Term L Empty) := by
  refine ⟨ground_required L, fun inhabited => ?_⟩
  exact approximate_completeness L

end Wei
