import Wei.AtomicHyper
import Wei.Soundness

namespace Wei.Propositional
open Atomic

abbrev F (α : Type) := Formula (language α) Empty
abbrev S (α : Type) := Sequent (language α) Empty

inductive Pure : F α → Prop
  | letter (a : α) : Pure (Atomic.letter a)
  | bot : Pure .bot
  | imp : Pure a → Pure b → Pure (.imp a b)

inductive Built (i : α → Formula L Empty) : Formula L Empty → Prop
  | letter (a : α) : Built i (i a)
  | bot : Built i .bot
  | imp : Built i a → Built i b → Built i (.imp a b)
private theorem built_parts (i : α → Formula L Empty) (noImpLetter : ∀ x a b, i x ≠ .imp a b)
    (p : Built i (.imp a b)) : Built i a ∧ Built i b := by
  generalize eq : Formula.imp a b = f at p
  cases p with
  | letter x => exact (noImpLetter x a b eq.symm).elim
  | bot => cases eq
  | imp ha hb => cases eq; exact ⟨ha,hb⟩

private def depthCount : Formula L V → Nat
  | .atom .. | .bot => 0
  | .imp a b => depthCount a + depthCount b + 1
  | .ex a => depthCount a + 1

private def count (xs : List (Formula L Empty)) := (xs.map depthCount).sum

/-- A left implication can duplicate its context. Two children with fewer
implications together have smaller cost than their parent. -/
private def cost (s : Sequent L Empty) := 3 ^ (count s.lhs + count s.rhs)
private def size (h : Hyper L Empty) := (h.map cost).sum

def BuiltSequent (i : α → Formula L Empty) (s : Sequent L Empty) := (∀ f ∈ s.lhs, Built i f) ∧ (∀ f ∈ s.rhs, Built i f)
private abbrev Good (h : Hyper L Empty) := Valid h → Derives h

private theorem rearrange {h g : Hyper L Empty} (p : h.Perm g) (hg : Good g) : Good h := by
  intro valid
  apply Derives.exchange p.symm
  apply hg
  intro M
  obtain ⟨s,hs,small⟩ := valid M
  exact ⟨s,p.mem_iff.mp hs,small⟩

private theorem reorder {l r l' r' : List (Formula L Empty)} {h : Hyper L Empty}
    (pl : l.Perm l') (pr : r.Perm r') (good : Good (⟨l',r'⟩ :: h)) : Good (⟨l,r⟩ :: h) := by
  intro valid
  apply Derives.permute pl.symm pr.symm
  apply good
  intro M
  have hh := valid M
  simpa [Holds, Sequent.score, (pl.map _).sum_eq, (pr.map _).sum_eq] using hh

private theorem left_rule {h : Hyper L Empty} {l r : List (Formula L Empty)} {a b : Formula L Empty}
    (prem : Good (⟨b :: l,a :: r⟩ :: ⟨l,r⟩ :: h)) : Good (⟨.imp a b :: l,r⟩ :: h) := by
  intro valid
  apply Derives.impL
  apply prem
  intro M
  have hh := valid M
  simp [Holds, Sequent.score, Formula.eval] at hh ⊢
  grind

private theorem right_rule {h : Hyper L Empty} {l r : List (Formula L Empty)} {a b : Formula L Empty}
    (one : Good (⟨a :: l,b :: r⟩ :: h)) (two : Good (⟨l,r⟩ :: h)) :
    Good (⟨l,.imp a b :: r⟩ :: h) := by
  intro valid
  apply Derives.impR
  · apply one
    intro M
    have hh := valid M
    simp [Holds, Sequent.score, Formula.eval] at hh ⊢
    grind
  · apply two
    intro M
    have hh := valid M
    simp [Holds, Sequent.score, Formula.eval] at hh ⊢
    grind

private theorem smaller {a b c : Nat} (ha : a < c) (hb : b < c) : 3^a + 3^b < 3^c := by
  cases c with
  | zero => omega
  | succ c =>
    have h₁ : 3^a ≤ (3:Nat)^c := Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : 3^b ≤ (3:Nat)^c := Nat.pow_le_pow_right (by decide) (by omega)
    have : 0 < (3:Nat)^c := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

private theorem map_recover {f : β → γ} (xs : List γ) (all : ∀ x ∈ xs, ∃ y, f y = x) :
    ∃ ys : List β, ys.map f = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,rfl⟩ := all x (by simp)
    obtain ⟨ys,rfl⟩ := ih (fun x hx => all x (by simp [hx]))
    exact ⟨y :: ys,rfl⟩

private theorem atomic_case (i : α → Formula L Empty) (atomic : ∀ rows : List (Row α), Good (rows.map (Row.toSequent i))) (h : Hyper L Empty) (clean : ∀ s ∈ h, BuiltSequent i s)
    (noImp : ∀ s ∈ h, ∀ a b, .imp a b ∉ s.lhs ∧ .imp a b ∉ s.rhs) : Good h := by
  have side (xs : List (Formula L Empty)) (pure : ∀ f ∈ xs, Built i f) (none : ∀ a b, .imp a b ∉ xs) :
      ∃ ys : List (Atom α), ys.map (formula i) = xs := by
    apply map_recover
    intro f hf
    cases pure f hf with
    | letter a => exact ⟨some a,rfl⟩
    | bot => exact ⟨Option.none,rfl⟩
    | imp _ _ => exact (none _ _ hf).elim
  obtain ⟨rows,rfl⟩ := map_recover (f := Row.toSequent i) h (by
    intro s hs
    obtain ⟨l,hl⟩ := side s.lhs (clean s hs).1 (fun a b => (noImp s hs a b).1)
    obtain ⟨r,hr⟩ := side s.rhs (clean s hs).2 (fun a b => (noImp s hs a b).2)
    exact ⟨⟨l,r⟩,by cases s; simp_all [Row.toSequent,sequent]⟩)
  exact atomic rows

/-- Reduce implications over a chosen collection of atomic formulas. -/
theorem complete_from_atoms (i : α → Formula L Empty)
    (noImpLetter : ∀ x a b, i x ≠ .imp a b)
    (atomic : ∀ rows : List (Row α), Valid (rows.map (Row.toSequent i)) → Derives (rows.map (Row.toSequent i))) (h : Hyper L Empty) (clean : ∀ s ∈ h, BuiltSequent i s) : Valid h → Derives h := by
  classical
  by_cases found : ∃ s ∈ h, ∃ a b, Formula.imp a b ∈ s.lhs ∨ Formula.imp a b ∈ s.rhs
  · obtain ⟨s,hs,a,b,occ⟩ := found
    let tail := h.erase s
    have ph : h.Perm (s :: tail) := List.perm_cons_erase hs
    have tailBuilt : ∀ t ∈ tail, BuiltSequent i t := fun t ht => clean t (List.mem_of_mem_erase ht)
    have sizeEq := (ph.map cost).sum_eq
    simp only [List.map_cons, List.sum_cons] at sizeEq
    change size h = cost s + size tail at sizeEq
    apply rearrange ph
    obtain ⟨l,r⟩ := s
    obtain ⟨cl,cr⟩ := clean _ hs
    rcases occ with hl | hr
    · let rest := l.erase (.imp a b)
      have pl : l.Perm (.imp a b :: rest) := List.perm_cons_erase hl
      have cEq := (pl.map depthCount).sum_eq
      change count l = depthCount a + depthCount b + 1 + count rest at cEq
      have cRest : ∀ f ∈ rest, Built i f := fun f hf => cl f (List.mem_of_mem_erase hf)
      have parts : Built i a ∧ Built i b := built_parts i noImpLetter (cl _ hl)
      apply reorder pl (.refl _)
      apply left_rule
      apply complete_from_atoms i noImpLetter atomic
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simpa [BuiltSequent] using And.intro (And.intro parts.2 cRest) (And.intro parts.1 cr)
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨cRest,cr⟩
      · exact tailBuilt t ht
    · let rest := r.erase (.imp a b)
      have pr : r.Perm (.imp a b :: rest) := List.perm_cons_erase hr
      have cEq := (pr.map depthCount).sum_eq
      change count r = depthCount a + depthCount b + 1 + count rest at cEq
      have cRest : ∀ f ∈ rest, Built i f := fun f hf => cr f (List.mem_of_mem_erase hf)
      have parts : Built i a ∧ Built i b := built_parts i noImpLetter (cr _ hr)
      apply reorder (.refl _) pr
      apply right_rule
      · apply complete_from_atoms i noImpLetter atomic
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · simpa [BuiltSequent] using And.intro (And.intro parts.1 cl) (And.intro parts.2 cRest)
        · exact tailBuilt t ht
      · apply complete_from_atoms i noImpLetter atomic
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨cl,cRest⟩
        · exact tailBuilt t ht
  · apply atomic_case i atomic h clean
    grind
termination_by size h
decreasing_by
  all_goals rw [sizeEq]
  all_goals simp only [size, List.map_cons, List.sum_cons, cost, ← Nat.add_assoc,
    Nat.add_lt_add_iff_right, cEq]

  all_goals simp only [count, List.map_cons, List.sum_cons] at *
  all_goals simp only [rest, depthCount] at *
  · apply smaller <;> omega
  · apply Nat.pow_lt_pow_right (by decide)
    omega
  · apply Nat.pow_lt_pow_right (by decide)
    omega

def IsPropositional (s : S α) := (∀ f ∈ s.lhs, Pure f) ∧ (∀ f ∈ s.rhs, Pure f)

/-- Wei, Theorem 3.3. -/
theorem complete (h : List (S α)) (clean : ∀ s ∈ h, IsPropositional s) : Valid h → Derives h := by
  apply complete_from_atoms Atomic.letter (fun _ _ _ => by intro h; cases h) hyper_complete
  have lift {f : F α} (p : Pure f) : Built Atomic.letter f := by
    induction p with
    | letter a => exact .letter a
    | bot => exact .bot
    | imp _ _ ha hb => exact .imp ha hb
  exact fun s hs => ⟨fun f hf => lift ((clean s hs).1 f hf), fun f hf => lift ((clean s hs).2 f hf)⟩
theorem valid_iff_derivable (h : List (S α)) (prop : ∀ s ∈ h, IsPropositional s) :
    Valid h ↔ Derives h :=
  ⟨complete h prop, fun d M => d.sound M Empty.elim⟩

end Wei.Propositional
