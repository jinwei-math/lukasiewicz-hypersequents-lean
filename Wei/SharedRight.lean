import Wei.Frontier

/-! A right existential can use one term across all matching paths.
Finiteness gives a common margin even when the infimum is not attained. -/

namespace Wei.Reconstruction
open Henkin

variable {L : Language} {M : Model L} {ρ : U L → M.Carrier}

private theorem shared_margin {ε : ℝ} (F : Family L)
    (good : ∀ h ∈ F, Search.Below M ρ h ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ F, ∃ s ∈ h, s.score M ρ + δ ≤ ε := by
  induction F with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons h F ih =>
    obtain ⟨s,hs,small⟩ := good h (.head _)
    obtain ⟨δ,pos,rest⟩ := ih (fun g hg => good g (.tail _ hg))
    refine ⟨min (ε - s.score M ρ) δ,lt_min (sub_pos.mpr small) pos,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with eq | hg
    · subst g
      exact ⟨s,hs,by linarith only [min_le_left (ε - s.score M ρ) δ]⟩
    · obtain ⟨t,ht,le⟩ := rest g hg
      exact ⟨t,ht,(add_le_add_right (min_le_right _ _) _).trans le⟩

private theorem near_term
    (onto : Function.Surjective (fun t : Term L (U L) => t.eval M ρ))
    (a : Formula L (Option (U L))) {δ : ℝ} (pos : 0 < δ) :
    ∃ t : Term L (U L), (a.inst t).eval M ρ < (Formula.ex a).eval M ρ + δ := by
  let f := fun m => a.eval M (fun v => v.elim m ρ)
  have near : ∃ m, f m < (Formula.ex a).eval M ρ + δ := by
    by_contra! lower
    have bound := le_ciInf lower
    change (Formula.ex a).eval M ρ + δ ≤ (Formula.ex a).eval M ρ at bound
    linarith
  obtain ⟨m,hm⟩ := near
  obtain ⟨t,rfl⟩ := onto m
  have eq : (a.inst t).eval M ρ = f (t.eval M ρ) := by
    unfold Formula.inst f
    rw [Formula.eval_subst]
    congr 1
    funext v
    cases v <;> rfl
  exact ⟨t,eq.trans_lt hm⟩

/-- Take one term close enough to the infimum for every matching branch.
The sequent witnessing the strict bound may depend on the branch. -/
theorem shared_right {L : Language} {M : Model L} {ρ : U L → M.Carrier}
    (onto : Function.Surjective (fun t : Term L (U L) => t.eval M ρ))
    {ε : ℝ} (a : Formula L (Option (U L))) (F : Family L)
    (good : ∀ h ∈ F, Search.Below M ρ h ε) :
    ∃ t : Term L (U L), ∀ h ∈ F, ∀ g ∈ children (.exR a t) h, Search.Below M ρ g ε := by
  obtain ⟨δ,pos,margin⟩ := shared_margin F good
  obtain ⟨t,near⟩ := near_term onto a pos
  refine ⟨t,fun h hh => ?_⟩
  have gap := margin h hh
  have step := acts (.exR a t) h
  generalize children (.exR a t) h = G at step ⊢
  cases step with
  | skip =>
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact good _ hh
  | exR =>
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    obtain ⟨s,hs,small⟩ := gap
    rcases List.mem_cons.mp hs with eq | tail
    · subst s
      refine ⟨_,.head _,?_⟩
      simp only [Sequent.score, List.map_cons, List.sum_cons] at small ⊢
      linarith only [small,near]
    · exact ⟨s,.tail _ tail,by linarith only [small,pos]⟩

end Wei.Reconstruction
