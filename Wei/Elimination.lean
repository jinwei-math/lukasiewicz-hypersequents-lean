import Wei.Semantics

/-! Elimination of one cube coordinate from a finite system of strict affine
inequalities. The surviving rows are endpoint tests and positive combinations
of opposite-slope rows. -/
namespace Wei.Elimination

private theorem greatest (xs : List ℝ) (base : ℝ) :
    ∃ a ∈ base :: xs, ∀ b ∈ base :: xs, b ≤ a := by
  induction xs generalizing base with
  | nil => exact ⟨base, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha, bound⟩ := ih (max base x)
    refine ⟨a, ?_, ?_⟩
    · rcases List.mem_cons.mp ha with eq | mem
      · rcases le_total base x with le | le
        · simp_all
        · simp_all
      · simp [mem]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (le_max_left b x).trans (bound _ (by simp))
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (le_max_right base b).trans (bound _ (by simp))
      · exact bound b (by simp [hb])

private theorem between_lists (lo hi : List ℝ)
    (sep : ∀ a ∈ 0 :: lo, ∀ b ∈ 1 :: hi, a < b) :
    ∃ t : ℝ, (∀ a ∈ 0 :: lo, a < t) ∧ (∀ b ∈ 1 :: hi, t < b) := by
  obtain ⟨a, ha, largest⟩ := greatest lo 0
  obtain ⟨c, hc, bound⟩ := greatest (hi.map Neg.neg) (-1)
  have hc' : -c ∈ 1 :: hi := by
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      simp [hu]
  obtain ⟨t, at', tc⟩ := exists_between (sep a ha _ hc')
  refine ⟨t, fun b hb => (largest b hb).trans_lt at', ?_⟩
  intro b hb
  have negMem : -b ∈ -1 :: hi.map Neg.neg := by
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have := bound _ negMem
  linarith

/-- Exact one-coordinate alternative. A valid family has either one row
nonpositive throughout the interval, or an increasing and a decreasing row
whose slope-cancelling positive combination is nonpositive. -/
theorem project {ι : Type} (rows : List ι) (slope offset : ι → ℝ)
    (cover : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ i ∈ rows, slope i * t + offset i ≤ 0) :
    (∃ i ∈ rows, offset i + max (slope i) 0 ≤ 0) ∨
    (∃ i ∈ rows, ∃ j ∈ rows, 0 < slope i ∧ slope j < 0 ∧
      (-slope j) * offset i + slope i * offset j ≤ 0) := by
  classical
  by_contra! no
  obtain ⟨single, pair⟩ := no
  let root := fun i => -offset i / slope i
  let up := (rows.filter (fun i => decide (0 < slope i))).map root
  let down := (rows.filter (fun i => decide (slope i < 0))).map root
  have up_mem (a) (ha : a ∈ up) : ∃ i ∈ rows, 0 < slope i ∧ root i = a := by
    simpa [up, and_assoc] using ha
  have down_mem (a) (ha : a ∈ down) : ∃ i ∈ rows, slope i < 0 ∧ root i = a := by
    simpa [down, and_assoc] using ha
  have sep : ∀ a ∈ 0 :: up, ∀ b ∈ 1 :: down, a < b := by
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · norm_num
    · obtain ⟨j,hj,sj,rfl⟩ := down_mem _ hb
      have off := single j hj
      rw [max_eq_right sj.le] at off
      exact (lt_div_iff_of_neg sj).mpr (by linarith)
    · obtain ⟨i,hi,si,rfl⟩ := up_mem _ ha
      have off := single i hi
      rw [max_eq_left si.le] at off
      exact (div_lt_iff₀ si).mpr (by linarith)
    · obtain ⟨i,hi,si,rfl⟩ := up_mem _ ha
      obtain ⟨j,hj,sj,rfl⟩ := down_mem _ hb
      have cross := pair i hi j hj si sj
      change -offset i / slope i < -offset j / slope j
      rw [lt_div_iff_of_neg sj]
      rw [div_mul_eq_mul_div, lt_div_iff₀ si]
      linarith only [cross]
  obtain ⟨t, low, high⟩ := between_lists up down sep
  obtain ⟨i, hi, fail⟩ := cover t (low 0 (by simp)).le (high 1 (by simp)).le
  rcases lt_trichotomy (slope i) 0 with neg | zero | pos
  · have mem : root i ∈ down := List.mem_map.mpr ⟨i, by simp [hi, neg], rfl⟩
    have := (lt_div_iff_of_neg neg).mp (high _ (List.mem_cons_of_mem _ mem))
    linarith only [this, fail]
  · have := single i hi
    simp [zero] at this fail
    linarith
  · have mem : root i ∈ up := List.mem_map.mpr ⟨i, by simp [hi, pos], rfl⟩
    have := (div_lt_iff₀ pos).mp (low _ (List.mem_cons_of_mem _ mem))
    linarith only [this, fail]

end Wei.Elimination

