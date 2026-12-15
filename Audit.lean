import Wei.Drinker
import Wei.Choice
import Wei.Formula
import Wei.Infinitary

/-! Run with `lake env lean Audit.lean` after building the project.
The import boundary is intentional. The Herbrand proof and corollaries
must check without the saturation and countermodel theorems in scope. -/
open Lean in
run_cmd do
  let env ← getEnv
  for forbidden in [`Wei.Henkin.saturated_extension, `Wei.Henkin.countermodel,
      `Wei.Henkin.open_complete, `Wei.complete_in_context] do
    if env.contains forbidden then
      throwError "Unexpected countermodel dependency: {forbidden}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``Wei.Propositional.valid_iff_derivable, ``Wei.Herbrand.uniform_witnesses,
      ``Wei.Herbrand.approximate_leaves, ``Wei.Reconstruction.shared_right,
      ``Wei.Reconstruction.mixed_freshness_obstruction, ``Wei.Reconstruction.reduce_choices,
      ``Wei.Reconstruction.expand, ``Wei.Reconstruction.herbrand_cover,
      ``Wei.Reconstruction.reverse_step, ``Wei.Reconstruction.schedule,
      ``Wei.Reconstruction.depth_decreases, ``Wei.Reconstruction.reconstruct,
      ``Wei.Reconstruction.valid_iff_approx_with_parameter,
      ``Wei.Reconstruction.valid_iff_approx_derivable,
      ``Wei.Drinker.approximate_drinker, ``Wei.Drinker.derive_chain, ``Wei.Drinker.direct_drinker,
      ``Wei.Formula.corollary_4_16, ``Wei.Infinitary.complete_with_spare,
      ``Wei.Infinitary.cut_admissible_with_spare] do
    let axs ← collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
    logInfo m!"{decl} checked with {axs}"
