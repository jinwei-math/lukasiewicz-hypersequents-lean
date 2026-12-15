import Wei.Choice
import Wei.Original
import Wei.Drinker
import Wei.Conclusion
import Wei.Formula
import Wei.Infinitary

/-!
# Two proofs of Theorem 4.15

Jin Wei, *Approximate Completeness of Hypersequent Calculus for First-Order
Łukasiewicz Logic*, arXiv:2412.04843.

## Proof 1. Herbrand expansion and labelled reconstruction

`Wei.Original` follows §4 of the paper. A finite cover by terminal families
gives derivations for all choices of paths. A revised reduction for
Definition 4.13(4) identifies equal families by choosing the same path
before contraction. See `Wei.Reconstruction.reconstruct`.

## Proof 2. Henkin saturation and a countermodel

`Wei.Conclusion` uses `Wei.Henkin.countermodel`. Failure to derive one
approximation yields a model in which every original component has value
at least 1/n. This proof uses no Herbrand extraction or label reduction.

Both theorems below allow a spare parameter inside the proof of a closed
conclusion. For empty parameter contexts with a ground term, see
`Wei.Reconstruction.valid_iff_approx_derivable` and
`Wei.valid_iff_approx_derivable`, respectively. The exact condition is
`Wei.approximate_completeness_iff_ground`.

## Other results

* Theorem 3.3 — `Wei.Propositional.valid_iff_derivable`.
* Section 4, Example 1 — `Wei.Drinker.derive_chain` and `Wei.Drinker.direct_drinker`.
* Lemma 4.5 — `Wei.Herbrand.uniform_witnesses` and
  `Wei.Herbrand.approximate_leaves` for quantifier-free families.
* Corollary 4.16 — `Wei.Formula.corollary_4_16`.
* Corollaries 4.17 and 4.18 — `Wei.Infinitary.complete_with_spare` and
  `Wei.Infinitary.cut_admissible_with_spare`.
-/

namespace Wei.Theorem415

variable {L : Language}

/-- Proof 1 of Theorem 4.15, by finite Herbrand expansion and reconstruction. -/
theorem byHerbrand (h : Hyper L Empty) :
    Valid h ↔ ∀ n : Nat, 0 < n → Derives (approximate (h.map Sequent.liftVars) n) :=
  Reconstruction.valid_iff_approx_with_parameter h

/-- Proof 2 of Theorem 4.15, by Henkin saturation and a countermodel. -/
theorem byHenkin (h : Hyper L Empty) :
    Valid h ↔ ∀ n : Nat, 0 < n → Derives (approximate (h.map Sequent.liftVars) n) :=
  Wei.valid_iff_approx_with_parameter h

end Wei.Theorem415
