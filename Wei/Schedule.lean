import Wei.Distance
import Wei.Reverse

/-! Scheduling the reductions of Definition 4.13.
When every non-root label awaits a left existential, choose a parent
of maximal parameter stage. Two pending labels with the same tag have
the same entire child family. A finite set already identifies them, so
the tag is fresh throughout every remaining block. -/
namespace Wei.Reconstruction
open Henkin
open scoped Classical
variable {L : Language}

def ClosedFamily (R : Family L) := ∀ x, ∀ h ∈ R, FreshAt x h

/-- A side context drawn from the remaining labels, in any order. -/
def Away (n : Nat) (w : Finset (Family L)) (F : Family L) (side : Hyper L (U L)) :=
  ∀ s ∈ side, ∃ G ∈ w, G ≠ F ∧ ∃ g ∈ G, s ∈ approximate g n

/-- Either we can undo a rule with no eigenvariable condition, or one
of the pending eigenvariables can be abstracted in every choice of side. -/
theorem schedule {R : Family L} (closed : ClosedFamily R) (n : Nat)
    (w : Finset (Family L)) (paths : ∀ F ∈ w, Reached R F)
    (more : ∃ F ∈ w, F ≠ R) :
    ∃ F ∈ w, F ≠ R ∧ ∀ side, Away n w F side → Back n (parent R F) F side := by
  by_cases easy : ∃ F ∈ w, F ≠ R ∧ ∀ side, Back n (parent R F) F side
  · obtain ⟨F,hF,ne,rev⟩ := easy
    exact ⟨F,hF,ne,fun side _ => rev side⟩
  have waiting (G) (hg : G ∈ w) (ne : G ≠ R) :
      Marked (parent R G) G ∧
        ∀ side, FreshAt (tag (parent R G)) side → Back n (parent R G) G side :=
    (reverse_step (parent_spec (paths G hg) ne).2.2 n).resolve_left
      (fun back => easy ⟨G,hg,ne,back⟩)
  have active : (w.erase R).Nonempty := by
    obtain ⟨F,hF,ne⟩ := more
    exact ⟨F,Finset.mem_erase.mpr ⟨ne,hF⟩⟩
  obtain ⟨F,member,maximal⟩ := Finset.exists_max_image (w.erase R)
    (fun G => (tag (parent R G)).1) active
  obtain ⟨ne,hF⟩ := Finset.mem_erase.mp member
  obtain ⟨marked,rev⟩ := waiting F hF ne
  refine ⟨F,hF,ne,fun side away => rev side ?_⟩
  intro s hs
  obtain ⟨G,hG,diff,g,hg,mem⟩ := away s hs
  by_cases root : G = R
  · subst G
    exact fresh_approx n (closed _ g hg) s mem
  have other := (waiting G hG root).1
  have lower := maximal G (Finset.mem_erase.mpr ⟨root,hG⟩)
  have distinct : tag (parent R G) ≠ tag (parent R F) := by
    intro same
    have eq := tag_injective same
    exact diff (marked_unique (eq ▸ other : Marked (parent R F) G) marked)
  exact marked_fresh other lower distinct n g hg s mem

end Wei.Reconstruction
