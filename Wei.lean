import Wei.Choice
import Wei.Original
import Wei.Drinker
import Wei.Conclusion
import Wei.Formula
import Wei.Infinitary

/-!
# Approximate completeness for first-order Łukasiewicz logic

Jin Wei, arXiv:2412.04843. Import this module to access the results below.

* Theorem 3.3 — `Wei.Propositional.valid_iff_derivable`.
* Section 4, Example 1 — `Wei.Drinker.derive_chain` for the chain of n
  witnesses and `Wei.Drinker.direct_drinker` for direct reconstruction.
* Theorem 4.5 — `Wei.Herbrand.uniform_witnesses` and
  `Wei.Herbrand.approximate_leaves` for quantifier-free families.
* Theorem 4.15 — `Wei.Reconstruction.valid_iff_approx_with_parameter`
  for arbitrary signatures and `Wei.Reconstruction.valid_iff_approx_derivable`
  for derivations with closed witnesses when a ground term is available.
* Corollary 4.16 — `Wei.Formula.corollary_4_16`.
* Corollaries 4.17 and 4.18 — `Wei.Infinitary.complete_with_spare` and
  `Wei.Infinitary.cut_admissible_with_spare`.

The Herbrand proof in Wei.Original derives a finite cover by terminal
families, then reconstructs the root from all combinations of their paths.
It uses a strengthened version of the label invariant in §4.13. Equal
families use diagonal choices, and distinct pending Skolem applications
are separated by the tags of their focused parents.

The independent Henkin proof is `Wei.valid_iff_approx_with_parameter`.
At a fixed positive index n,
a failed approximation extends to a saturated set of sequents. Each
left-existential request receives a fresh name at the next stage.
Compactness gives one assignment refuting all atomic members by at least
1/n. Induction on connectives carries the same bound to every member,
contradicting validity. See `Wei.Henkin.countermodel`.

A proof with one spare parameter may use it as a witness inside the
derivation of a closed conclusion. Requiring the variable context itself
to be empty makes ground terms necessary, as shown by
`Wei.approximate_completeness_iff_ground`.
-/
