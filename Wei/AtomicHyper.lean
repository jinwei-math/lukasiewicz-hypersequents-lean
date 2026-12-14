import Wei.Certificate
import Wei.Affine

namespace Wei.Atomic
open Elimination

private def total (v : α → Interval) (xs : List (Atom α)) : ℝ :=
  (xs.map (fun x => x.elim 1 (fun a => (v a).val))).sum

private def value (v : α → Interval) (r : Row α) := total v r.right - total v r.left

private def toModel (v : α → Interval) : Model (language α) where
  Carrier := Unit
  inhabited := inferInstance
  func := fun f => f.elim
  pred := fun {n} => match n with
    | 0 => fun a _ => v a
    | _+1 => fun p => p.elim

private theorem score_eq (v : α → Interval) (r : Row α) :
    (r.toSequent letter).score (toModel v) Empty.elim = value v r := by
  have side (xs : List (Atom α)) :
      ((xs.map (formula letter)).map (Formula.eval (toModel v) Empty.elim)).sum = total v xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp only [List.map_cons, List.sum_cons, total] at * <;> rw [ih] <;> rfl
  exact congrArg₂ (· - ·) (side r.right) (side r.left)

private def zeroPoint : Interval := ⟨0, by simp⟩

private def encode (v : α → Interval) : (xs : List α) → Cube xs.length
  | [] => ()
  | x :: xs => (v x, encode v xs)

private def decode [DecidableEq α] : (xs : List α) → Cube xs.length → α → Interval
  | [], _, _ => zeroPoint
  | x :: xs, p, a => if a = x then p.1 else decode xs p.2 a

private theorem decode_encode [DecidableEq α] (v : α → Interval) (xs : List α) (a : α) (ha : a ∈ xs) :
    decode xs (encode v xs) a = v a := by
  induction xs with
  | nil => simp_all
  | cons x xs ih =>
    by_cases h : a = x <;> simp_all [decode, encode]

private noncomputable def constant (c : ℝ) : (n : Nat) → Affine n
  | 0 => .const c
  | n+1 => .coord 0 (constant c n)

private theorem constant_eval (c : ℝ) (n) (p : Cube n) : (constant c n).eval p = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constant, Affine.eval, ih]

/-- Add one signed occurrence directly to the affine coefficient vector. -/
private noncomputable def occurrence [DecidableEq α] (a : α) (k : ℤ) :
    (xs : List α) → Affine xs.length
  | [] => .const 0
  | x :: xs => if a = x then .coord k (constant 0 xs.length) else .coord 0 (occurrence a k xs)

private theorem occurrence_eval [DecidableEq α] (a : α) (k : ℤ) (xs : List α) (p : Cube xs.length) :
    (occurrence a k xs).eval p = k * (decode xs p a).val := by
  induction xs with
  | nil => simp [occurrence, Affine.eval, decode, zeroPoint]
  | cons x xs ih =>
    by_cases h : a = x <;> simp [h, occurrence, decode, Affine.eval, constant_eval, ih]

private noncomputable def sideForm [DecidableEq α] (xs : List α) (k : ℤ) :
    List (Atom α) → Affine xs.length
  | [] => constant 0 _
  | none :: ys => (sideForm xs k ys).shift k
  | some a :: ys => Affine.combine 1 1 (occurrence a k xs) (sideForm xs k ys)

private theorem side_eval [DecidableEq α] (xs : List α) (k : ℤ) (ys : List (Atom α))
    (p : Cube xs.length) : (sideForm xs k ys).eval p = k * total (decode xs p) ys := by
  induction ys with
  | nil => simp [sideForm, constant_eval, total]
  | cons y ys ih =>
    cases y <;> simp [sideForm, Affine.eval_shift, Affine.eval_combine, occurrence_eval, total,
      ih, mul_add]

private noncomputable def rowForm [DecidableEq α] (xs : List α) (r : Row α) :=
  Affine.combine 1 1 (sideForm xs 1 r.right) (sideForm xs (-1) r.left)

private theorem row_eval [DecidableEq α] (xs : List α) (r : Row α) (p : Cube xs.length) :
    (rowForm xs r).eval p = value (decode xs p) r := by
  simp [rowForm, Affine.eval_combine, side_eval, value, sub_eq_add_neg]

private def Supported (rows : List (Row α)) (f : (α → Interval) → ℝ) :=
  ∃ ts : List (Row α), ts ≠ [] ∧ ts ⊆ rows ∧ ∀ v, (ts.map (value v)).sum ≤ f v

private theorem add_supported {rows : List (Row α)} {f g}
    (hf : Supported rows f) (hg : Supported rows g) : Supported rows (fun v => f v + g v) := by
  obtain ⟨xs,hn,hx,hf⟩ := hf
  obtain ⟨ys,_,hy,hg⟩ := hg
  exact ⟨xs ++ ys, by simp [hn], List.append_subset.mpr ⟨hx,hy⟩,
    fun v => by simpa [List.sum_append] using add_le_add (hf v) (hg v)⟩

private theorem scale_supported {rows : List (Row α)} {f} (hf : Supported rows f) (n : Nat)
    (pos : 0 < n) : Supported rows (fun v => n * f v) := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      simpa only [Nat.cast_add_one, Nat.cast_one, add_mul, one_mul]
        using add_supported (ih (by omega)) hf

private theorem aggregate_value (v : α → Interval) (s : Row α) (ts : List (Row α)) :
    value v (aggregate s ts) = ((s :: ts).map (value v)).sum := by
  induction ts generalizing s with
  | nil => simp [aggregate]
  | cons t ts ih =>
    have joinVal (s t : Row α) : value v (s.join t) = value v s + value v t := by
      simp [value, Row.join, total, List.sum_append]; ring
    simp [aggregate, joinVal, ih]

/-- Completeness for arbitrary finite hypersequents of propositional atoms and bottom. -/
theorem hyper_substitute (i : α → Formula L V) (rows : List (Row α)) (valid : Valid (rows.map (Row.toSequent letter))) :
    Derives (rows.map (Row.toSequent i)) := by
  classical
  let vars := rows.flatMap (fun r => (r.left ++ r.right).filterMap id)
  have lookup (r : Row α) (hr : r ∈ rows) (v : α → Interval) :
      value (decode vars (encode v vars)) r = value v r := by
    have side (ys : List (Atom α)) (sub : ys ⊆ r.left ++ r.right) :
        total (decode vars (encode v vars)) ys = total v ys := by
      unfold total
      congr 1
      apply List.map_congr_left
      intro y hy
      cases y with
      | none => rfl
      | some a =>
        have mem : a ∈ vars := List.mem_flatMap.mpr ⟨r, by assumption,
          List.mem_filterMap.mpr ⟨some a, sub hy, rfl⟩⟩
        simp [decode_encode v vars a mem]
    exact congrArg₂ (· - ·) (side _ (List.subset_append_right ..)) (side _ (List.subset_append_left ..))
  have cert := solve (Supported rows)
    (fun hf le => by obtain ⟨ts, hn, hs, hb⟩ := hf; exact ⟨ts,hn,hs,fun v => (hb v).trans (le v)⟩)
    (fun a b ha hb hf hg => add_supported (scale_supported hf a ha) (scale_supported hg b hb))
    vars.length (fun v => encode v vars) (rows.map (rowForm vars))
    (by intro f hf; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
        exact ⟨[r], by simp, by simpa using hr, fun v => by simp [row_eval, lookup r hr]⟩)
    (by intro p
        obtain ⟨s,hs,small⟩ := valid (toModel (decode vars p))
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
        exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩, by simpa [row_eval,score_eq] using small⟩)
  obtain ⟨ts,hn,hs,hb⟩ := cert
  cases ts with
  | nil => contradiction
  | cons s ts =>
    apply derive_certificate i rows s ts hs
    intro w hw
    let v : α → Interval := fun a => ⟨w a, Nat.cast_nonneg _, by exact_mod_cast hw a⟩
    have eqWeight (ys : List (Atom α)) : total v ys = (weight w ys : ℝ) := by
      induction ys with
      | nil => simp [total, weight]
      | cons y ys ih => cases y <;> simp [total, weight, v] at * <;> exact ih
    have small := hb v
    rw [← aggregate_value, value, eqWeight, eqWeight] at small
    exact_mod_cast (sub_nonpos.mp small)

theorem hyper_complete (rows : List (Row α)) (valid : Valid (rows.map (Row.toSequent letter))) :
    Derives (rows.map (Row.toSequent letter)) :=
  hyper_substitute letter rows valid

end Wei.Atomic
