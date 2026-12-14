import Wei.Elimination

namespace Wei.Elimination

abbrev Interval := Set.Icc (0 : ℝ) 1

def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Interval × Cube n

inductive Affine : Nat → Type
  | const (b : ℝ) : Affine 0
  | coord (slope : ℤ) (rest : Affine n) : Affine (n+1)

namespace Affine

def eval : {n : Nat} → Affine n → Cube n → ℝ
  | _, .const b, _ => b
  | _, .coord a r, p => a * p.1.val + r.eval p.2

def slope : Affine (n+1) → ℤ | .coord a _ => a
def rest : Affine (n+1) → Affine n | .coord _ r => r

theorem decompose (f : Affine (n+1)) (p : Cube (n+1)) :
    f.eval p = f.slope * p.1.val + f.rest.eval p.2 := by cases f; rfl

noncomputable def shift (b : ℝ) : Affine n → Affine n
  | .const c => .const (b+c)
  | .coord a r => .coord a (r.shift b)

theorem eval_shift (b : ℝ) (r : Affine n) (p : Cube n) :
    (r.shift b).eval p = b + r.eval p := by
  induction r with
  | const => rfl
  | coord a r ih => simp only [shift, eval, ih]; ring

noncomputable def combine (a b : ℕ) : {n : Nat} → Affine n → Affine n → Affine n
  | _, .const x, .const y => .const (a*x + b*y)
  | _, .coord c r, .coord d s => .coord (a*c + b*d) (combine a b r s)

theorem eval_combine (a b : ℕ) (r s : Affine n) (p : Cube n) :
    (combine a b r s).eval p = a*r.eval p + b*s.eval p := by
  induction r with
  | const => cases s; rfl
  | coord c r ih =>
    cases s
    simp only [combine, eval, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih]
    ring

end Affine

/-- Eliminate all coordinates, preserving upper bounds on a certificate.
P is upward closed and closed under positive integral combinations. -/
theorem solve {X : Type} (P : (X → ℝ) → Prop)
    (mono : ∀ {f g}, P f → (∀ x, f x ≤ g x) → P g)
    (add : ∀ {f g} (a b : ℕ), 0 < a → 0 < b → P f → P g →
      P (fun x => a * f x + b * g x)) (n : Nat)
    (point : X → Cube n) (rows : List (Affine n))
    (available : ∀ f ∈ rows, P (fun x => f.eval (point x)))
    (cover : ∀ p : Cube n, ∃ f ∈ rows, f.eval p ≤ 0) : P (fun _ => 0) := by
  classical
  induction n with
  | zero =>
    obtain ⟨f, hf, small⟩ := cover ()
    exact mono (available f hf) (fun x => by cases f; exact small)
  | succ n ih =>
    let single := fun (f : Affine (n+1)) => f.rest.shift (max (f.slope : ℝ) 0)
    let pair := fun (f g : Affine (n+1)) =>
      Affine.combine (-g.slope).toNat f.slope.toNat f.rest g.rest
    let positive := rows.filter (fun f => decide (0 < f.slope))
    let negative := rows.filter (fun f => decide (f.slope < 0))
    let pairs := positive.flatMap (fun f => negative.map (pair f))
    apply ih (fun x => (point x).2) (rows.map single ++ pairs)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
        apply mono (available f hf)
        intro x
        rw [Affine.decompose]
        simp only [single, Affine.eval_shift, add_le_add_iff_right]
        have h₀ := (point x).1.property.1
        have h₁ := (point x).1.property.2
        rcases le_total (f.slope : ℝ) 0 with neg | pos
        · rw [max_eq_right neg]; exact mul_nonpos_of_nonpos_of_nonneg neg h₀
        · rw [max_eq_left pos]; simpa using mul_le_mul_of_nonneg_left h₁ pos
      · obtain ⟨f,hf,hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
        have hf' : f ∈ rows ∧ 0 < f.slope := by simpa [positive] using hf
        have hg' : g ∈ rows ∧ g.slope < 0 := by simpa [negative] using hg
        apply mono (add (-g.slope).toNat f.slope.toNat (by omega) (by omega)
          (available _ hf'.1) (available _ hg'.1))
        intro x
        simp only [pair, Affine.eval_combine, Affine.decompose f, Affine.decompose g]
        have hfCast : (f.slope.toNat : ℝ) = f.slope := by exact_mod_cast Int.toNat_of_nonneg hf'.2.le
        have hgCast : ((-g.slope).toNat : ℝ) = - (g.slope : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -g.slope by omega)
        rw [hfCast, hgCast]
        linarith only
    · intro p
      have hh (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : ∃ f ∈ rows, (f.slope : ℝ) * t + f.rest.eval p ≤ 0 := by
        obtain ⟨f, hf, small⟩ := cover (⟨t,h₀,h₁⟩, p)
        exact ⟨f, hf, by cases f; exact small⟩
      rcases project rows (fun f => (f.slope : ℝ)) (fun f => f.rest.eval p) hh with one | two
      · obtain ⟨f,hf,small⟩ := one
        exact ⟨single f, List.mem_append_left _ (List.mem_map.mpr ⟨f,hf,rfl⟩),
          by simpa [single, Affine.eval_shift, add_comm] using small⟩
      · obtain ⟨f,hf,g,hg,pos,neg,small⟩ := two
        have pos' : 0 < f.slope := by exact_mod_cast pos
        have neg' : g.slope < 0 := by exact_mod_cast neg
        refine ⟨pair f g, List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨f, by simp [positive,hf,pos'], List.mem_map.mpr ⟨g,by simp [negative,hg,neg'],rfl⟩⟩), ?_⟩
        have hfCast : (f.slope.toNat : ℝ) = f.slope := by exact_mod_cast Int.toNat_of_nonneg pos'.le
        have hgCast : ((-g.slope).toNat : ℝ) = -(g.slope : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -g.slope by omega)
        simpa only [pair, Affine.eval_combine, hfCast, hgCast] using small

end Wei.Elimination


