import Std

/-! Syntactic part of J. Wei, arXiv:2412.04843, §§2 and 4.
Contexts are lists modulo explicit exchange rules. A formula over Empty is closed. -/
namespace Wei

structure Language where
  func : Nat → Type
  pred : Nat → Type

inductive Term (L : Language) (V : Type) where
  | var (v : V)
  | app {n : Nat} (f : L.func n) (args : Fin n → Term L V)

def Term.subst (σ : V → Term L W) : Term L V → Term L W
  | .var v => σ v
  | .app f args => .app f (fun i => (args i).subst σ)

inductive Formula (L : Language) : Type → Type 1 where
  | atom {V n} (p : L.pred n) (args : Fin n → Term L V) : Formula L V
  | bot {V} : Formula L V
  | imp {V} (a b : Formula L V) : Formula L V
  | ex {V} (body : Formula L (Option V)) : Formula L V

def Formula.subst (σ : V → Term L W) : Formula L V → Formula L W
  | .atom p args => .atom p (fun i => (args i).subst σ)
  | .bot => .bot
  | .imp a b => .imp (a.subst σ) (b.subst σ)
  | .ex a => .ex (a.subst (fun
      | none => .var none
      | some v => (σ v).subst (fun w => .var (some w))))

def Formula.inst (a : Formula L (Option V)) (t : Term L V) : Formula L V :=
  a.subst (fun | none => t | some v => .var v)

structure Sequent (L : Language) (V : Type) where
  lhs : List (Formula L V)
  rhs : List (Formula L V)

abbrev Hyper (L : Language) (V : Type) := List (Sequent L V)

def Sequent.join (s t : Sequent L V) : Sequent L V :=
  ⟨s.lhs ++ t.lhs, s.rhs ++ t.rhs⟩

def Sequent.liftVars (s : Sequent L V) : Sequent L (Option V) :=
  let lift := fun (a : Formula L V) => a.subst (fun v => .var (some v))
  ⟨s.lhs.map lift, s.rhs.map lift⟩

/-- Cut-free rules. In exL the additional variable is fresh by construction. -/
inductive Derives {L : Language} : {V : Type} → Hyper L V → Prop where
  | id (a) : Derives [⟨[a], [a]⟩]
  | empty : Derives [⟨[], []⟩]
  | bottom (a) : Derives [⟨[.bot], [a]⟩]
  | exchange : h.Perm k → Derives h → Derives k
  | permute : l.Perm l' → r.Perm r' → Derives (⟨l,r⟩ :: h) → Derives (⟨l',r'⟩ :: h)
  | contract : Derives (s :: s :: h) → Derives (s :: h)
  | weaken : Derives h → Derives (s :: h)
  | split : Derives (s.join t :: h) → Derives (s :: t :: h)
  | mix : Derives (s :: h) → Derives (t :: h) → Derives (s.join t :: h)
  | weakenL : Derives (⟨l,r⟩ :: h) → Derives (⟨a :: l,r⟩ :: h)
  | impL : Derives (⟨b :: l,a :: r⟩ :: ⟨l,r⟩ :: h) → Derives (⟨.imp a b :: l,r⟩ :: h)
  | impR : Derives (⟨a :: l,b :: r⟩ :: h) → Derives (⟨l,r⟩ :: h) →
      Derives (⟨l,.imp a b :: r⟩ :: h)
  | exR : Derives (⟨l,a.inst t :: r⟩ :: h) → Derives (⟨l,.ex a :: r⟩ :: h)
  | exL (s : Sequent L V) (a : Formula L (Option V)) (h : Hyper L V) :
      Derives (⟨a :: s.liftVars.lhs,s.liftVars.rhs⟩ :: h.map Sequent.liftVars) →
      Derives (⟨.ex a :: s.lhs,s.rhs⟩ :: h)

def Sequent.copies (s : Sequent L V) : Nat → Sequent L V
  | 0 => ⟨[], []⟩
  | n+1 => s.join (s.copies n)

def Sequent.approx (s : Sequent L V) (n : Nat) : Sequent L V :=
  ⟨.bot :: (s.copies n).lhs, (s.copies n).rhs⟩

def approximate (h : Hyper L V) (n : Nat) := h.map (fun s => s.approx n)

/-- Lemma 4.6, multiplication, for every positive multiplicity. -/
theorem multiply (d : Derives (s :: h)) (n : Nat) : Derives (s.copies (n+1) :: h) := by
  induction n with
  | zero => simpa [Sequent.copies, Sequent.join] using d
  | succ n ih => exact .mix d ih

/-- Lemma 4.6, division. Splitting introduces a second copy, then EC removes it. -/
theorem divide (n : Nat) (d : Derives (s.copies (n+1) :: h)) : Derives (s :: h) := by
  induction n generalizing h with
  | zero => simpa [Sequent.copies, Sequent.join] using d
  | succ n ih =>
    have branches := Derives.split d
    exact .contract (ih (.exchange (.swap _ _ _) branches))

/-- External contraction for a whole block of sequents, as used at the root
of the reconstruction in Theorem 4.15. -/
theorem contractBlock (g h : Hyper L V) (d : Derives (g ++ g ++ h)) :
    Derives (g ++ h) := by
  induction g generalizing h with
  | nil => simpa using d
  | cons s g ih =>

    have paired : Derives (s :: s :: (g ++ g ++ h)) := by
      apply Derives.exchange _ d
      simp [List.append_assoc]
    have once := Derives.contract paired
    have rotate := List.perm_middle (a := s) (l₁ := g ++ g) (l₂ := h)
    have tail := ih (s :: h) (.exchange rotate.symm once)
    exact .exchange List.perm_middle tail

end Wei


