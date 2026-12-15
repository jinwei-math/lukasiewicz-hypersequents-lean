import Wei.Renaming
import Wei.Names

/-! Every sequent uses only a bounded set of stages, including under nested
quantifiers and inside function arguments. -/
namespace Wei.Henkin

abbrev U (L : Language) := Nat × Name L

variable {L : Language} {V W : Type}

open Classical in
noncomputable def abstractAt (x y : U L) : Term L (Option (U L)) :=
  if y = x then .var none else .var (some y)

def Bounded (k : Nat) (s : Sequent L (U L)) : Prop :=
  ∀ x : U L, k ≤ x.1 → s.subst (abstractAt x) = s.liftVars

private def Eventually (P : U L → Prop) := ∃ k, ∀ x : U L, k ≤ x.1 → P x

private theorem finite_bound {n : Nat} (P : Fin n → U L → Prop)
    (each : ∀ i, Eventually (P i)) : Eventually (fun x => ∀ i, P i x) := by
  induction n with
  | zero => exact ⟨0,fun _ _ i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := each 0
    obtain ⟨b,hb⟩ := ih (fun i => P i.succ) (fun i => each i.succ)
    refine ⟨max a b,fun x hx i => ?_⟩
    exact Fin.cases (ha x (by omega))
      (fun j => hb x (by omega) j) i

private theorem args_agree {n : Nat} (args : Fin n → Term L V)
    (σ : U L → V → Term L W) (τ : V → Term L W)
    (each : ∀ i, Eventually (fun x => (args i).subst (σ x) = (args i).subst τ)) :
    Eventually (fun x => (fun i => (args i).subst (σ x)) = (fun i => (args i).subst τ)) := by
  obtain ⟨k,hk⟩ := finite_bound _ each
  exact ⟨k,fun x hx => funext (hk x hx)⟩

private theorem term_agree (t : Term L V) (σ : U L → V → Term L W) (τ : V → Term L W)
    (each : ∀ v, Eventually (fun x => σ x v = τ v)) :
    Eventually (fun x => t.subst (σ x) = t.subst τ) := by
  induction t with
  | var v => exact each v
  | app f args ih =>
    obtain ⟨k,hk⟩ := args_agree args σ τ ih
    exact ⟨k,fun x hx => congrArg (Term.app f) (hk x hx)⟩

private theorem formula_agree (a : Formula L V) (σ : U L → V → Term L W) (τ : V → Term L W)
    (each : ∀ v, Eventually (fun x => σ x v = τ v)) :
    Eventually (fun x => a.subst (σ x) = a.subst τ) := by
  induction a generalizing W with
  | atom p args =>
    obtain ⟨k,hk⟩ := args_agree args σ τ (fun i => term_agree (args i) σ τ each)
    exact ⟨k,fun x hx => congrArg (Formula.atom p) (hk x hx)⟩
  | bot => exact ⟨0,fun _ _ => rfl⟩
  | imp a b ha hb =>
    obtain ⟨ka,ea⟩ := ha σ τ each
    obtain ⟨kb,eb⟩ := hb σ τ each
    refine ⟨max ka kb,fun x hx => ?_⟩
    simp only [Formula.subst,ea x (by omega),eb x (by omega)]
  | ex a ih =>
    have lifted : ∀ v, Eventually (fun x => Term.liftSubst (σ x) v = Term.liftSubst τ v) := by
      intro v
      cases v with
      | none => exact ⟨0,fun _ _ => rfl⟩
      | some v =>
        obtain ⟨k,hk⟩ := each v
        exact ⟨k,fun x hx => by simp only [Term.liftSubst,hk x hx]⟩
    obtain ⟨k,hk⟩ := ih _ _ lifted
    exact ⟨k,fun x hx => congrArg Formula.ex (hk x hx)⟩

private theorem context_agree (xs : List (Formula L (U L))) :
    Eventually (fun x : U L => xs.map (Formula.subst (abstractAt x)) =
      xs.map (Formula.subst (fun v => .var (some v)))) := by
  induction xs with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons a xs ih =>
    have each (v : U L) : Eventually (fun x => abstractAt x v = .var (some v)) := by
      refine ⟨v.1+1,fun x hx => ?_⟩
      have ne : v ≠ x := fun eq => by subst x; omega
      simp [abstractAt,ne]
    obtain ⟨ka,ha⟩ := formula_agree a _ _ each
    obtain ⟨kb,hb⟩ := ih
    refine ⟨max ka kb,fun x hx => ?_⟩
    simp only [List.map_cons,ha x (by omega),hb x (by omega)]

theorem eventually_bounded (s : Sequent L (U L)) : ∃ k, Bounded k s := by
  obtain ⟨kl,hl⟩ := context_agree s.lhs
  obtain ⟨kr,hr⟩ := context_agree s.rhs
  refine ⟨max kl kr,fun x hx => ?_⟩
  simp only [Sequent.subst, Sequent.liftVars, hl x (by omega),
    hr x (by omega)]

end Wei.Henkin
