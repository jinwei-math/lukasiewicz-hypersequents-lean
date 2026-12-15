import Wei.Saturation
import Wei.AtomicModel
import Wei.Truth

/-! Contrapositive proof of approximate completeness. The term model
simultaneously refutes all original components by the same positive margin.
No assumption on the cardinality of the first-order signature is needed. -/
namespace Wei.Henkin
variable {L : Language}

/-- A single failed derivation at index n gives a model in which each
component has score at least 1/n. -/
theorem countermodel (h : Hyper L (U L)) (n : Nat) (hn : 0 < n)
    (fail : ¬ Derives (approximate h n)) :
    ∃ (M : Model L) (ρ : U L → M.Carrier), ∀ s ∈ h, 1 / (n:ℝ) ≤ s.score M ρ := by
  obtain ⟨S,sub,bad,sat⟩ := saturated_extension h fail
  obtain ⟨M,ρ,onto,base⟩ := atomic_model n hn S bad
  exact ⟨M,ρ,fun s hs => propagate sat M ρ onto _ base s (sub s hs)⟩

theorem open_complete (h : Hyper L (U L))
    (valid : ∀ (M : Model L) (ρ : U L → M.Carrier), Holds M ρ h)
    (n : Nat) (hn : 0 < n) : Derives (approximate h n) := by
  by_contra fail
  obtain ⟨M,ρ,all⟩ := countermodel h n hn fail
  obtain ⟨s,hs,small⟩ := valid M ρ
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (not_lt_of_ge small) ((one_div_pos.mpr pos).trans_le (all s hs))

end Wei.Henkin
