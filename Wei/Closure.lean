import Wei.Calculus
import Mathlib.Order.Zorn

namespace Wei.Henkin

inductive AtomicFormula {L : Language} {U : Type} : Formula L U → Prop
  | atom (p : L.pred n) (args : Fin n → Term L U) : AtomicFormula (.atom p args)
  | bot : AtomicFormula .bot

/-- All premises needed to refute the members in a single term model. -/
structure Saturated {L : Language} {U : Type} (S : Set (Sequent L U)) : Prop where
  permute : ∀ {l r l' r'}, Sequent.mk l r ∈ S → l.Perm l' → r.Perm r' → Sequent.mk l' r' ∈ S
  impL : ∀ {l r a b}, Sequent.mk (.imp a b :: l) r ∈ S →
    Sequent.mk (b :: l) (a :: r) ∈ S ∧ Sequent.mk l r ∈ S
  impR : ∀ {l r a b}, Sequent.mk l (.imp a b :: r) ∈ S →
    Sequent.mk (a :: l) (b :: r) ∈ S ∨ Sequent.mk l r ∈ S
  exL : ∀ {l r a}, Sequent.mk (.ex a :: l) r ∈ S →
    ∃ t : Term L U, Sequent.mk (a.inst t :: l) r ∈ S
  exR : ∀ {l r a}, Sequent.mk l (.ex a :: r) ∈ S →
    ∀ t : Term L U, Sequent.mk l (a.inst t :: r) ∈ S

end Wei.Henkin
