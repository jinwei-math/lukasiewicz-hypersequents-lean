import Wei.Reconstruction
import Wei.Formula
import Wei.Infinitary

/-!
# Approximate completeness for first-order Łukasiewicz logic

Jin Wei, arXiv:2412.04843. Import this module to access the results below.

* Theorem 3.3 — `Wei.Propositional.valid_iff_derivable`.
* Theorem 4.5 — `Wei.Herbrand.uniform_witnesses` and
  `Wei.Herbrand.approximate_leaves` for quantifier-free families.
* Theorem 4.15 — `Wei.valid_iff_approx_with_parameter` for arbitrary
  signatures and `Wei.valid_iff_approx_derivable` for closed derivations
  when a ground term is available.
* Corollary 4.16 — `Wei.Formula.corollary_4_16`.
* Corollaries 4.17 and 4.18 — `Wei.Infinitary.complete_with_spare` and
  `Wei.Infinitary.cut_admissible_with_spare`.

The main proof uses a Henkin countermodel. At a fixed positive index n,
a failed approximation extends to a saturated set of sequents. Each
left-existential request receives a fresh name at the next stage.
Compactness gives one assignment refuting all atomic members by at least
1/n. Induction on connectives carries the same bound to every member,
contradicting validity. See `Wei.Henkin.countermodel`.

The Skolemization and mixed-branch results in Search and Reconstruction
are independent of this proof. The full label reduction of Definition
4.13 is not formalized here.

A proof with one spare parameter may use it as a witness inside the
derivation of a closed conclusion. Requiring the variable context itself
to be empty makes ground terms necessary, as shown by
`Wei.approximate_completeness_iff_ground`.
-/
