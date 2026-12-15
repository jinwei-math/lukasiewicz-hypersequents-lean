import Wei.Reconstruction

/-! Reduction of a finite product of labelled choices, as in §4.13.
Each local reduction must work with an arbitrary side hypersequent. -/

namespace Wei.Reconstruction

private theorem swapBlocks {L : Language} {V : Type} {a b side : Hyper L V}
    (d : Derives (a ++ (b ++ side))) : Derives (b ++ (a ++ side)) := by
  rw [← List.append_assoc] at d ⊢
  exact .exchange (List.perm_append_comm.append_right side) d

/-- Replace the children by their parents one label at a time. Distinct
labels let us vary a single choice without changing the other blocks. -/
theorem reduce_choices {L : Language} {V : Type} {I : Type*}
    (indices : List I) (nodup : indices.Nodup)
    (children parents : I → List (Hyper L V))
    (reduce : ∀ i ∈ indices, ∀ p ∈ parents i, ∀ side : Hyper L V,
      (∀ c ∈ children i, Derives (c ++ side)) → Derives (p ++ side))
    (side : Hyper L V)
    (all : ∀ pick : I → Hyper L V, (∀ i ∈ indices, pick i ∈ children i) →
      Derives ((indices.flatMap pick) ++ side)) :
    ∀ pick : I → Hyper L V, (∀ i ∈ indices, pick i ∈ parents i) →
      Derives ((indices.flatMap pick) ++ side) := by
  classical
  induction indices generalizing side with
  | nil => intro pick _; exact all pick (by simp)
  | cons i rest ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp nodup
    intro pick hp
    rw [List.flatMap_cons, List.append_assoc]
    apply reduce i (by simp) (pick i) (hp i (by simp))
    intro c hc
    apply swapBlocks
    refine ih distinct (fun j hj => reduce j (List.mem_cons_of_mem _ hj))
      (c ++ side) ?_ pick (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    intro choose valid
    let extend : I → Hyper L V := fun j => if j = i then c else choose j
    have head : extend i = c := by simp [extend]
    have tail : ∀ j ∈ rest, extend j = choose j := by
      intro j hj
      have ne : j ≠ i := fun eq => fresh (eq ▸ hj)
      simp [extend, ne]
    have d := all extend (by
      intro j hj
      rcases List.mem_cons.mp hj with h | h
      · subst j
        rwa [head]
      · rw [tail j h]
        exact valid j h)
    rw [List.flatMap_cons, head, List.flatMap_congr tail, List.append_assoc] at d
    exact swapBlocks d

end Wei.Reconstruction
