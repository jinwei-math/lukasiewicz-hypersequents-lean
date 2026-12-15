import Wei.HerbrandCover
import Wei.Schedule

/-! Reconstruction from the full product of witness and path choices.
A finite set carries the distinct current families. If the new parent
already occurs, use its chosen path twice before contracting the duplicate.
This is the diagonal restriction needed in the mixed-branch example. -/
namespace Wei.Reconstruction
open Henkin
open scoped Classical

variable {L : Language} {n : Nat}

/-- One reduction of the full product, with side conditions restricted
to the blocks actually selected at the other labels. -/
theorem reduce_label {w : Finset (Family L)} {F P : Family L} (d : ProductProof n w)
    (rev : ∀ side, Away n w F side → Back n P F side) :
    ProductProof n (insert P (w.erase F)) := by
  intro choose valid
  let rest := w.erase F
  let side := rest.toList.flatMap (fun G => approximate (choose G) n)
  have tail (G) (hg : G ∈ rest) := valid G (Finset.mem_insert_of_mem hg)
  have away : Away n w F side := by
    intro s hs
    obtain ⟨G,mem,h⟩ := List.mem_flatMap.mp hs
    have hg : G ∈ rest := Finset.mem_toList.mp mem
    obtain ⟨diff,inside⟩ := Finset.mem_erase.mp hg
    exact ⟨G,inside,diff,choose G,tail G hg,h⟩
  have merged : Derives (approximate (choose P) n ++ side) := by
    apply rev side away (choose P) (valid P (Finset.mem_insert_self _ _))
    intro c hc
    let pick : Family L → Hyper L (U L) := fun G => if G = F then c else choose G
    have validPick : ∀ G ∈ w, pick G ∈ G := by
      intro G hg
      by_cases eq : G = F
      · subst G
        simpa [pick] using hc
      · simpa [pick,eq] using tail G (Finset.mem_erase.mpr ⟨eq,hg⟩)
    apply derive_of_subset (d pick validPick)
    intro s hs
    obtain ⟨G,mem,inBlock⟩ := List.mem_flatMap.mp hs
    by_cases eq : G = F
    · exact List.mem_append_left _ (by simpa [pick,eq] using inBlock)
    · apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨G,Finset.mem_toList.mpr
        (Finset.mem_erase.mpr ⟨eq,Finset.mem_toList.mp mem⟩),by simpa [pick,eq] using inBlock⟩
  apply derive_of_subset merged
  intro s hs
  rcases List.mem_append.mp hs with head | other
  · exact List.mem_flatMap.mpr ⟨P,Finset.mem_toList.mpr (Finset.mem_insert_self _ _),head⟩
  · obtain ⟨G,hg,h⟩ := List.mem_flatMap.mp other
    exact List.mem_flatMap.mpr ⟨G,Finset.mem_toList.mpr
      (Finset.mem_insert_of_mem (Finset.mem_toList.mp hg)),h⟩

/-- Iterate reduction down to the root. The measure is the sum of the
lengths of shortest labels, strictly decreasing even at a merger. -/
theorem reconstruct {R : Family L} (closed : ClosedFamily R)
    (w : Finset (Family L)) (paths : ∀ F ∈ w, Reached R F)
    (product : ProductProof n w) : ∀ h ∈ R, Derives (approximate h n) := by
  by_cases more : ∃ F ∈ w, F ≠ R
  · obtain ⟨F,mem,ne,rev⟩ := schedule closed n w paths more
    have next : ∀ G ∈ insert (parent R F) (w.erase F), Reached R G := by
      intro G hg
      rcases Finset.mem_insert.mp hg with rfl | old
      · exact (parent_spec (paths F mem) ne).1
      · exact paths G (Finset.mem_erase.mp old).2
    exact reconstruct closed _ next (reduce_label product rev)
  · intro h hh
    have valid (G) (hg : G ∈ w) : h ∈ G := by
      have eq : G = R := Classical.byContradiction (fun ne => more ⟨G,hg,ne⟩)
      exact eq.symm ▸ hh
    apply derive_of_subset (product (fun _ => h) valid)
    intro s hs
    obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp hs
    exact mem
termination_by ∑ G ∈ w, depth R G
decreasing_by exact depth_decreases (paths F mem) ne mem

end Wei.Reconstruction
