import Wei.Calculus
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Wei

structure Model (L : Language) where
  Carrier : Type
  inhabited : Nonempty Carrier
  func : ∀ {n}, L.func n → (Fin n → Carrier) → Carrier
  pred : ∀ {n}, L.pred n → (Fin n → Carrier) → Set.Icc (0 : ℝ) 1

instance (M : Model L) : Nonempty M.Carrier := M.inhabited

def Term.eval (M : Model L) (ρ : V → M.Carrier) : Term L V → M.Carrier
  | .var v => ρ v
  | .app f args => M.func f (fun i => (args i).eval M ρ)

noncomputable def Formula.eval (M : Model L) (ρ : V → M.Carrier) : Formula L V → ℝ
  | .atom p args => (M.pred p (fun i => (args i).eval M ρ)).val
  | .bot => 1
  | .imp a b => max (b.eval M ρ - a.eval M ρ) 0
  | .ex a => ⨅ m, a.eval M (fun v => v.elim m ρ)

theorem Formula.eval_mem (M : Model L) (a : Formula L V) (ρ : V → M.Carrier) :
    a.eval M ρ ∈ Set.Icc (0 : ℝ) 1 := by
  induction a with
  | atom p args => exact (M.pred p _).property
  | bot => exact ⟨zero_le_one, le_rfl⟩
  | imp a b ha hb =>
    obtain ⟨a₀, _⟩ := ha ρ
    obtain ⟨_, b₁⟩ := hb ρ
    exact ⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩
  | ex a ih =>
    let f := fun m => a.eval M (fun v => v.elim m ρ)
    have bounds (m) : f m ∈ Set.Icc (0 : ℝ) 1 := ih _
    have lb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨m, rfl⟩; exact (bounds m).1⟩
    exact ⟨le_ciInf (fun m => (bounds m).1),
      (ciInf_le lb (Classical.choice M.inhabited)).trans (bounds _).2⟩

noncomputable def Sequent.score (M : Model L) (ρ : V → M.Carrier) (s : Sequent L V) : ℝ :=
  (s.rhs.map (Formula.eval M ρ)).sum - (s.lhs.map (Formula.eval M ρ)).sum

theorem Sequent.score_join (M : Model L) (ρ : V → M.Carrier) (s t : Sequent L V) :
    (s.join t).score M ρ = s.score M ρ + t.score M ρ := by
  simp [score, join, List.sum_append]
  ring

theorem Sequent.score_copies (M : Model L) (ρ : V → M.Carrier) (s : Sequent L V) (n : Nat) :
    (s.copies n).score M ρ = n * s.score M ρ := by
  induction n with
  | zero => simp [copies, score]
  | succ n ih => rw [copies, score_join, ih, Nat.cast_succ]; ring

theorem Sequent.score_approx (M : Model L) (ρ : V → M.Carrier) (s : Sequent L V) (n : Nat) :
    (s.approx n).score M ρ = n * s.score M ρ - 1 := by
  rw [← score_copies]
  simp [approx, score, Formula.eval]
  ring

def Holds (M : Model L) (ρ : V → M.Carrier) (h : Hyper L V) : Prop :=
  ∃ s ∈ h, s.score M ρ ≤ 0

def Valid (h : Hyper L Empty) : Prop := ∀ M, Holds M Empty.elim h

/-- Finiteness lets one positive gap exclude every component at a common precision. -/
private theorem uniform_gap {f : α → ℝ} (xs : List α) (pos : ∀ x ∈ xs, 0 < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ xs, δ ≤ f x := by
  induction xs with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons x xs ih =>
    obtain ⟨δ, hδ, lower⟩ := ih (fun y hy => pos y (by simp [hy]))
    refine ⟨min (f x) δ, lt_min (pos x (by simp)) hδ, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (lower y hy)

theorem valid_iff_approx (h : Hyper L Empty) :
    Valid h ↔ ∀ n : Nat, 0 < n → Valid (approximate h n) := by
  constructor
  · intro valid n _ M
    obtain ⟨s, hs, good⟩ := valid M
    exact ⟨s.approx n, List.mem_map.mpr ⟨s, hs, rfl⟩, by
      rw [Sequent.score_approx]
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) good
      linarith⟩
  · intro allApprox M
    by_contra bad
    obtain ⟨δ, pos, lower⟩ := uniform_gap h (f := Sequent.score M Empty.elim)
      (fun s hs => lt_of_not_ge (fun hle => bad ⟨s, hs, hle⟩))
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have gap : 1 < (k+1 : Nat) * δ := by
      have := (div_lt_iff₀ pos).mp hk
      rw [Nat.cast_add_one]
      linarith
    obtain ⟨_, hs, small⟩ := allApprox (k+1) (Nat.zero_lt_succ _) M
    obtain ⟨s, hsOrig, rfl⟩ := List.mem_map.mp (show _ ∈ h.map (fun s => s.approx (k+1)) from hs)
    rw [Sequent.score_approx] at small
    have := mul_le_mul_of_nonneg_left (lower s hsOrig) (Nat.cast_nonneg (α := ℝ) (k+1))
    linarith

/-- The assertion of Theorem 4.15. -/
def ApproximateCompleteness (L : Language) : Prop :=
  ∀ h : Hyper L Empty, Valid h → ∀ n : Nat, 0 < n → Derives (approximate h n)

end Wei

