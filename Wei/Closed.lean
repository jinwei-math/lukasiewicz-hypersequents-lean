import Wei.Witness
import Wei.Soundness

/-! Common facts for transporting closed roots between parameter contexts.
These lemmas use only substitution, semantics and soundness. -/
namespace Wei.Closed
variable {L : Language} {V W : Type}

theorem closed_score (M : Model L) (ρ : V → M.Carrier) (s : Sequent L Empty)
    (σ : Empty → Term L V) : (s.subst σ).score M ρ = s.score M Empty.elim := by
  have eq : (fun x => (σ x).eval M ρ) = Empty.elim := by funext x; exact x.elim
  simp only [Sequent.score, Sequent.subst, List.map_map, Function.comp_def,
    Formula.eval_subst, eq]

theorem closed_subst_twice (h : Hyper L Empty) (σ : Empty → Term L V)
    (τ : V → Term L W) (υ : Empty → Term L W) :
    (h.map (Sequent.subst σ)).map (Sequent.subst τ) = h.map (Sequent.subst υ) := by
  have eq : (fun x => (σ x).subst τ) = υ := by funext x; exact x.elim
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  simp only [Sequent.subst, List.map_map, Function.comp_def, Formula.subst_comp, eq]


/-- Specialize an auxiliary-variable derivation to the permitted terms. -/
theorem specialize (h : Hyper L Empty) (σ : Empty → Term L V) (τ : V → Term L W)
    (υ : Empty → Term L W) (n : Nat)
    (d : Derives (approximate (h.map (Sequent.subst σ)) n)) :
    Derives (approximate (h.map (Sequent.subst υ)) n) := by
  have proof := d.substitute τ
  rw [approximate_subst, closed_subst_twice h σ τ υ] at proof
  exact proof

theorem valid_of_parameter (h : Hyper L Empty)
    (d : ∀ n : Nat, 0 < n → Derives (approximate (h.map Sequent.liftVars) n)) :
    Valid h := by
  apply (valid_iff_approx h).mpr
  intro n hn M
  let σ : Empty → Term L (Option Empty) := fun x => .var (some x)
  have dn : Derives ((approximate h n).map (Sequent.subst σ)) := by
    rw [approximate_subst]
    exact d n hn
  obtain ⟨s,hs,small⟩ := dn.sound M (fun _ => Classical.choice M.inhabited)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  exact ⟨t,ht,by rwa [closed_score] at small⟩

end Wei.Closed
