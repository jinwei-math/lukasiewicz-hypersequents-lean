import Wei.Countermodel
import Wei.EmptySignature
import Wei.Soundness

/-! Theorem 4.15. A derivation over the Henkin variables can be specialized
to any variable context providing at least one term. -/
namespace Wei

open Henkin

variable {L : Language} {V W : Type}

private theorem closed_score (M : Model L) (ρ : V → M.Carrier) (s : Sequent L Empty)
    (σ : Empty → Term L V) : (s.subst σ).score M ρ = s.score M Empty.elim := by
  have eq : (fun x => (σ x).eval M ρ) = Empty.elim := by funext x; exact x.elim
  simp only [Sequent.score, Sequent.subst, List.map_map, Function.comp_def,
    Formula.eval_subst, eq]

private theorem closed_subst_twice (h : Hyper L Empty) (σ : Empty → Term L V)
    (τ : V → Term L W) (υ : Empty → Term L W) :
    (h.map (Sequent.subst σ)).map (Sequent.subst τ) = h.map (Sequent.subst υ) := by
  have eq : (fun x => (σ x).subst τ) = υ := by funext x; exact x.elim
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  simp only [Sequent.subst, List.map_map, Function.comp_def, Formula.subst_comp, eq]


/-- All closed valid hypersequents have approximate derivations in any
context with a witness term. The assignment on the root has empty domain. -/
theorem complete_in_context [Nonempty (Term L V)] (h : Hyper L Empty) (valid : Valid h)
    (n : Nat) (hn : 0 < n) :
    Derives (approximate (h.map (Sequent.subst (Empty.elim : Empty → Term L V))) n) := by
  let σ : Empty → Term L (U L) := Empty.elim
  have validOpen (M : Model L) (ρ : U L → M.Carrier) :
      Holds M ρ (h.map (Sequent.subst σ)) := by
    obtain ⟨s,hs,small⟩ := valid M
    exact ⟨s.subst σ,List.mem_map.mpr ⟨s,hs,rfl⟩,by rwa [closed_score]⟩
  let τ : U L → Term L V := fun _ => Classical.choice inferInstance
  have d := (open_complete _ validOpen n hn).substitute τ
  rw [approximate_subst, closed_subst_twice h σ τ Empty.elim] at d
  exact d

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
    Valid h ↔ ∀ n : Nat, 0 < n → Derives (approximate (h.map Sequent.liftVars) n) := by
  refine ⟨complete_with_parameter h, fun d => ?_⟩
  apply (valid_iff_approx h).mpr
  intro n hn M
  let σ : Empty → Term L (Option Empty) := fun x => .var (some x)
  have dn : Derives ((approximate h n).map (Sequent.subst σ)) := by
    rw [approximate_subst]
    exact d n hn
  obtain ⟨s,hs,small⟩ := dn.sound M (fun _ => Classical.choice M.inhabited)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  exact ⟨t,ht,by rwa [closed_score] at small⟩

/-- A signature admits completeness with closed proofs exactly when its
term language supplies a closed witness. -/
theorem approximate_completeness_iff_ground (L : Language) :
    ApproximateCompleteness L ↔ Nonempty (Term L Empty) := by
  refine ⟨ground_required L, fun inhabited => ?_⟩
  exact approximate_completeness L

end Wei
