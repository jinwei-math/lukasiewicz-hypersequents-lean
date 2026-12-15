import Wei.Frontier
import Wei.SkolemReplace

/-! A label is a path of concrete families from the root. When two paths
reach the same family, all future choices there agree on the diagonal.
Thus it suffices to retain one shortest label per family. -/
namespace Wei.Reconstruction
open Henkin
open scoped Classical

variable {L : Language}

abbrev Reached (R F : Family L) := Relation.ReflTransGen (Step tag) R F

private inductive Walk (R : Family L) : Nat → Family L → Prop
  | start : Walk R 0 R
  | next : Walk R k P → Step tag P F → Walk R (k+1) F

private theorem traced {R F : Family L} (d : Reached R F) : ∃ k, Walk R k F := by
  induction d with
  | refl => exact ⟨0,.start⟩
  | tail _ step ih =>
    obtain ⟨k,w⟩ := ih
    exact ⟨k+1,.next w step⟩

private theorem Walk.reached {R F : Family L} {k} (d : Walk R k F) : Reached R F := by
  induction d with
  | start => exact .refl
  | next _ step ih => exact ih.tail step

noncomputable def depth (R F : Family L) : Nat :=
  if d : Reached R F then Nat.find (traced d) else 0

private theorem prior {R F : Family L} (d : Reached R F) (ne : F ≠ R) :
    ∃ P, Reached R P ∧ depth R P < depth R F ∧ Step tag P F := by
  have short : Walk R (depth R F) F := by
    rw [depth, dite_eq_left d]
    exact Nat.find_spec (traced d)
  generalize depth R F = k at short ⊢
  cases short with
  | start => exact (ne rfl).elim
  | @next k P _ w s =>
    refine ⟨P,w.reached,?_,s⟩
    rw [depth, dite_eq_left w.reached]
    exact Nat.lt_succ_of_le (Nat.find_min' (traced w.reached) w)

noncomputable def parent (R F : Family L) : Family L :=
  if d : Reached R F ∧ F ≠ R then (prior d.1 d.2).choose else R

theorem parent_spec {R F : Family L} (d : Reached R F) (ne : F ≠ R) :
    Reached R (parent R F) ∧ depth R (parent R F) < depth R F ∧
    Step tag (parent R F) F := by
  rw [parent, dite_eq_left (And.intro d ne)]
  exact (prior d ne).choose_spec

/-- Lemma 4.14 with coinciding families identified. If a parent is
already present, dropping the second copy only decreases the sum. -/
theorem depth_decreases {R F : Family L} {w : Finset (Family L)}
    (d : Reached R F) (ne : F ≠ R) (mem : F ∈ w) :
    (∑ G ∈ insert (parent R F) (w.erase F), depth R G) < ∑ G ∈ w, depth R G := by
  have small := (parent_spec d ne).2.1
  calc
    _ ≤ depth R (parent R F) + ∑ G ∈ w.erase F, depth R G := by
      by_cases existsAlready : parent R F ∈ w.erase F
      · rw [Finset.insert_eq_of_mem existsAlready]
        exact Nat.le_add_left _ _
      · rw [Finset.sum_insert existsAlready]
    _ < depth R F + ∑ G ∈ w.erase F, depth R G := Nat.add_lt_add_right small _
    _ = _ := Finset.add_sum_erase _ _ mem

end Wei.Reconstruction
