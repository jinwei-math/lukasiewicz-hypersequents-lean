import Wei.Calculus

/-! A supply of names in the universe of the language, closed under encoding
sequents. Function and predicate labels need neither an enumeration nor a
decidable equality. The outer natural number in a variable records its stage. -/

namespace Wei.Henkin

inductive Name (L : Language) where
  | base
  | tag (index : Nat) (child : Name L)
  | pair (left right : Name L)
  | app {n : Nat} (f : L.func n) (args : Fin n → Name L)
  | rel {n : Nat} (p : L.pred n) (args : Fin n → Name L)

instance : Inhabited (Name L) := ⟨.base⟩

private def underBinder (e : V → Name L) : Option V → Name L
  | none => .base
  | some v => .tag 0 (e v)

private theorem underBinder_injective {e : V → Name L} (he : Function.Injective e) :
    Function.Injective (underBinder e) := by
  intro u v eq
  cases u <;> cases v <;> simp [underBinder] at eq ⊢
  exact he eq

private def termCode (e : V → Name L) : Term L V → Name L
  | .var v => .tag 0 (e v)
  | .app f args => .app f (fun j => termCode e (args j))

private theorem termCode_injective {e : V → Name L} (he : Function.Injective e) :
    Function.Injective (termCode e) := by
  intro s
  induction s with
  | var x =>
    intro t eq
    cases t with
    | var y => exact congrArg Term.var (he (Name.tag.inj eq).2)
    | app => contradiction
  | app f args ih =>
    intro t eq
    cases t with
    | var => contradiction
    | app g ts =>
      obtain ⟨rfl, hf, ha⟩ := Name.app.inj eq
      have fg := eq_of_heq hf
      have same := eq_of_heq ha
      subst g
      exact congrArg (Term.app f) (funext fun j => ih j (congrFun same j))

private def formulaCode (e : V → Name L) : Formula L V → Name L
  | .bot => .base
  | .atom p args => .rel p (fun j => termCode e (args j))
  | .imp a b => .pair (formulaCode e a) (formulaCode e b)
  | .ex a => .tag 0 (formulaCode (underBinder e) a)

private theorem formulaCode_injective {e : V → Name L} (he : Function.Injective e) :
    Function.Injective (formulaCode e) := by
  intro a
  induction a with
  | bot => intro b eq; cases b <;> first | rfl | contradiction
  | atom p args =>
    intro b eq
    cases b with
    | atom q ts =>
      obtain ⟨rfl, hp, ha⟩ := Name.rel.inj eq
      have pq := eq_of_heq hp
      have same := eq_of_heq ha
      subst q
      exact congrArg (Formula.atom p) (funext fun j => termCode_injective he (congrFun same j))
    | bot | imp | ex => contradiction
  | imp a b iha ihb =>
    intro c eq
    cases c with
    | imp c d =>
      obtain ⟨ac,bd⟩ := Name.pair.inj eq
      rw [iha he ac, ihb he bd]
    | bot | atom | ex => contradiction
  | ex a ih =>
    intro b eq
    cases b with
    | ex b => exact congrArg Formula.ex (ih (underBinder_injective he) (Name.tag.inj eq).2)
    | bot | atom | imp => contradiction

private def contextCode (e : V → Name L) : List (Formula L V) → Name L
  | [] => .base
  | a :: xs => .pair (formulaCode e a) (contextCode e xs)

private theorem contextCode_injective {e : V → Name L} (he : Function.Injective e) :
    Function.Injective (contextCode e) := by
  intro xs
  induction xs with
  | nil => intro ys eq; cases ys <;> first | rfl | contradiction
  | cons a xs ih =>
    intro ys eq
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨eq₁,eq₂⟩ := Name.pair.inj eq
      rw [formulaCode_injective he eq₁, ih eq₂]

/-- Code for the whole sequent, including variable stages and multiplicities. -/
def code (s : Sequent L (Nat × Name L)) : Name L :=
  let variableCode := fun x : Nat × Name L => Name.tag x.1 x.2
  .pair (contextCode variableCode s.lhs) (contextCode variableCode s.rhs)

theorem code_injective : Function.Injective (code (L := L)) := by
  have inj : Function.Injective (fun x : Nat × Name L => Name.tag x.1 x.2) := by
    intro x y eq
    exact Prod.ext (Name.tag.inj eq).1 (Name.tag.inj eq).2
  rintro ⟨l,r⟩ ⟨l',r'⟩ eq
  obtain ⟨left,right⟩ := Name.pair.inj eq
  have hl : l = l' := contextCode_injective inj left
  have hr : r = r' := contextCode_injective inj right
  rw [hl, hr]

end Wei.Henkin
