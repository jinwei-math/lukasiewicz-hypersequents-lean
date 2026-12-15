# Approximate completeness for first-order Łukasiewicz logic

Lean 4 formalization of [J. Wei, *Approximate Completeness of Hypersequent Calculus for First-Order Łukasiewicz Logic*](https://arxiv.org/abs/2412.04843v1).

The main result is Theorem 4.15. A closed hypersequent is valid in the standard unit interval exactly when its componentwise approximations are derivable for every positive integer $n$. Truth has value zero. The approximation of $\Gamma\Rightarrow\Delta$ is $\bot,n\Gamma\Rightarrow n\Delta$.

## Two proofs of Theorem 4.15

Both proofs establish the same statement. Import [`Wei`](Wei.lean) to compare them directly.

| Proof | Lean theorem | Main argument |
| --- | --- | --- |
| **1. Herbrand expansion and labelled reconstruction** | `Wei.Theorem415.byHerbrand` | [Wei/Original.lean](Wei/Original.lean) follows §4 of the paper, with a revised reduction for Definition 4.13(4). |
| **2. Henkin saturation and a countermodel** | `Wei.Theorem415.byHenkin` | [Wei/Conclusion.lean](Wei/Conclusion.lean) constructs a countermodel from a failed approximation, without Herbrand extraction. |

```lean
import Wei

#check Wei.Theorem415.byHerbrand
#check Wei.Theorem415.byHenkin
```

Both statements allow one spare parameter in a proof of a closed conclusion. The closed-term versions require a ground term in the language.

## Checking the proofs

Open this directory in VS Code with the Lean 4 extension. The toolchain and mathlib revision are pinned in the repository. On a new checkout, fetch the mathlib cache before building.

```sh
lake exe cache get
lake build
```

The default build includes [Audit.lean](Audit.lean). To repeat the audit separately, run `lake env lean Audit.lean`. It checks that the Herbrand argument, the drinker example and Corollaries 4.16–4.18 load without the saturation and countermodel theorems. It checks the transitive axiom dependencies of the selected results against `propext`, `Classical.choice` and `Quot.sound`.

## Proof 1. Herbrand expansion and labelled reconstruction

The entry point is [Wei/Original.lean](Wei/Original.lean). The proof follows the strategy of §4 with a change to the representation of witnesses and labels.

| Paper | Formalization |
| --- | --- |
| Theorem 3.3 | [Propositional completeness](Wei/Propositional.lean) |
| §4, Example 1 | [Drinker sentence and the explicit chain of n instances](Wei/Drinker.lean) |
| Definition 4.1 and Lemma 4.4 | [Synchronized rules](Wei/Frontier.lean), [shared existential witness](Wei/SharedRight.lean) and [termination of expansion](Wei/Expansion.lean) |
| Lemma 4.5 | [Uniform ground witnesses](Wei/Herbrand.lean) and [a finite cover for concrete terminal families](Wei/HerbrandCover.lean) |
| Lemmas 4.6–4.8 | [Multiplication and division](Wei/Calculus.lean), [implication](Wei/ApproxImp.lean) and [existential rules](Wei/ApproxEx.lean) |
| Definitions 4.11–4.13 and Lemma 4.14 | [Local reconstruction](Wei/Reverse.lean), [selection of a fresh parameter](Wei/Schedule.lean), [decreasing measure](Wei/Distance.lean) and [reduction of labels](Wei/LabelReduction.lean) |
| Theorem 4.15 | [Validity and approximate derivability](Wei/Original.lean) |
| Corollaries 4.16–4.18 | [Formula approximations](Wei/Formula.lean) and [infinitary completeness and cut admissibility](Wei/Infinitary.lean) |

The drinker example has two proofs. `Wei.Drinker.approximate_drinker` applies Theorem 4.15. In `Wei.Drinker.direct_drinker` we derive the chain by mixing and splitting, then reintroduce the quantifiers from the last link back to the first. At each step the last endpoint is fresh in the shorter chain. This direct proof uses neither completeness nor the semantic validity of the sentence.

### The change in Section 4

The paper first builds a symbolic tree and then instantiates its leaves. Here a valuation on a free term model selects a concrete expansion. At each logical step, paths with the same formula in the focused position use the same rule and the same quantifier witness. Other paths are left unchanged. Both paths of a right implication are retained. The strict bound $1/n$ lets us choose a common term for finitely many right-existential occurrences even if the infimum is not attained.

Each terminal family determines an open set of valuations on which **every** path has a component of value less than $1/n$. Compactness selects finitely many families covering the valuation space. Choosing one path independently from each family gives an atomic hypersequent whose approximation is derivable. This is the invariant `ProductProof`. The finite cover in this proof is a concrete version of the Herbrand argument. The separate theorem `Wei.Herbrand.uniform_witnesses` treats a fixed quantifier-free family.

A detail of Definition 4.13(4) matters for mixed paths. Two components can contain the same Skolem application while having different side formulas. [Reconstruction.lean](Wei/Reconstruction.lean) checks such a configuration. External contraction alone cannot remove the two unequal components. The formal proof indexes a fresh parameter by the **entire focused parent family**. When families coincide we restrict the full product to equal path choices, so the resulting blocks can be contracted. If all pending steps introduce left existentials, a parameter of maximal stage is fresh in every other selected block. The sum of shortest path lengths to distinct families strictly decreases. This proves a revised reduction and leaves the literal reduction function printed in Definition 4.13 separate.

### Parameter convention

* `Wei.Reconstruction.valid_iff_approx_with_parameter` works in every signature. One spare parameter may occur inside a deduction of a closed conclusion.
* `Wei.Reconstruction.valid_iff_approx_derivable` works in the empty parameter context when a ground term exists. [EmptySignature.lean](Wei/EmptySignature.lean) explains why that qualification is necessary.

## Proof 2. Henkin saturation and a countermodel

Suppose the approximation at precision $1/n$ is underivable. [Saturation.lean](Wei/Saturation.lean) extends its original components to a saturated set of sequents. [AtomicModel.lean](Wei/AtomicModel.lean) uses compactness to find a single term model for the atomic constraints. [Truth.lean](Wei/Truth.lean) carries the same positive lower bound through implications and quantifiers. Thus [`Wei.Henkin.countermodel`](Wei/Countermodel.lean) gives an interpretation in which every original component has value at least $1/n$, contradicting validity.

[Wei/Conclusion.lean](Wei/Conclusion.lean) proves `Wei.valid_iff_approx_with_parameter` for arbitrary signatures and `Wei.valid_iff_approx_derivable` for signatures with a ground term.

The separate manuscript *A Henkin Proof of Approximate Completeness for First-Order Łukasiewicz Logic* is available as [PDF](papers/henkin/Wei-A-Henkin-Proof-of-Approximate-Completeness.pdf) and [LaTeX source](papers/henkin/Wei-A-Henkin-Proof-of-Approximate-Completeness.tex).
