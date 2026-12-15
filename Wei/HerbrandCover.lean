import Wei.Frontier

/-! A finite Herbrand cover by concrete terminal families. A valuation
selects one family that works simultaneously for every path in it. -/

namespace Wei.Reconstruction
open Henkin

/-- Every choice of one path from each family gives a derivable
hypersequent after taking the componentwise approximations. -/
def ProductProof {L : Language} (n : Nat) (w : Finset (Family L)) :=
  ∀ choose : Family L → Hyper L (U L), (∀ F ∈ w, choose F ∈ F) →
    Derives (w.toList.flatMap (fun F => approximate (choose F) n))

private theorem open_terminal {L : Language} (F : Family L) (terminal : Terminal F)
    (ε : ℝ) : IsOpen {v : Assignment L (U L) |
      ∀ h ∈ F, Search.Below (termModel v) Term.var h ε} := by
  classical
  have single (h : Hyper L (U L)) (hh : h ∈ F) :
      IsOpen {v : Assignment L (U L) | Search.Below (termModel v) Term.var h ε} := by
    convert isOpen_iUnion (fun s : {s // s ∈ h} =>
      isOpen_lt (continuous_score s.val (terminal h hh s.val s.property))
        (continuous_const (y := ε))) using 1
    ext v
    simp [Search.Below]
  have eqSet : {v : Assignment L (U L) | ∀ h ∈ F, Search.Below (termModel v) Term.var h ε} =
      ⋂ h ∈ F.toFinset, {v : Assignment L (U L) | Search.Below (termModel v) Term.var h ε} := by
    ext v
    simp
  rw [eqSet]
  exact F.toFinset.finite_toSet.isOpen_biInter (fun h hh => single h (by simpa using hh))

/-- Compactness selects finitely many possible terminal families. For
any choice of paths, their union covers every valuation, so atomic
completeness yields a derivation of the corresponding approximation. -/
theorem herbrand_cover {L : Language} (possible : Family L → Prop) (n : Nat) (pos : 0 < n)
    (cover : ∀ v : Assignment L (U L), ∃ F, possible F ∧ Terminal F ∧
      ∀ h ∈ F, Search.Below (termModel v) Term.var h (1 / (n : ℝ))) :
    ∃ w : Finset (Family L), w.Nonempty ∧ (∀ F ∈ w, possible F) ∧ ProductProof n w := by
  classical
  let Index := {F : Family L // possible F ∧ Terminal F}
  let basic := fun i : Index => {v : Assignment L (U L) |
    ∀ h ∈ i.val, Search.Below (termModel v) Term.var h (1 / (n : ℝ))}
  have openBasic (i : Index) : IsOpen (basic i) := open_terminal i.val i.property.2 _
  have covers : Set.univ ⊆ ⋃ i, basic i := by
    intro v _
    obtain ⟨F,ok,terminal,small⟩ := cover v
    exact Set.mem_iUnion.mpr ⟨⟨F,ok,terminal⟩,small⟩
  obtain ⟨indices,subcover⟩ := isCompact_univ.elim_finite_subcover basic openBasic covers
  let w := indices.image Subtype.val
  have members (F) (hF : F ∈ w) : possible F ∧ Terminal F := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hF
    exact i.property
  have finiteCover (v : Assignment L (U L)) :
      ∃ F ∈ w, ∀ h ∈ F, Search.Below (termModel v) Term.var h (1 / (n : ℝ)) := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (subcover (Set.mem_univ v))
    obtain ⟨mem,small⟩ := Set.mem_iUnion.mp hi
    exact ⟨i.val,Finset.mem_image.mpr ⟨i,mem,rfl⟩,small⟩
  obtain ⟨F,hF,_⟩ := finiteCover (fun _ => ⟨0,by simp⟩)
  refine ⟨w,⟨F,hF⟩,fun G hG => (members G hG).1,?_⟩
  intro choose valid
  apply derive_cover
  · intro s hs
    obtain ⟨G,hG,mem⟩ := List.mem_flatMap.mp hs
    have inW : G ∈ w := by simpa using hG
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (show s ∈ (choose G).map (fun t => t.approx n) from mem)
    exact approx_atomic n ((members G inW).2 _ (valid G inW) t ht)
  · intro v
    obtain ⟨G,hG,small⟩ := finiteCover v
    obtain ⟨s,hs,bound⟩ := small _ (valid G hG)
    refine ⟨s.approx n,List.mem_flatMap.mpr ⟨G,by simpa using hG,List.mem_map.mpr ⟨s,hs,rfl⟩⟩,?_⟩
    have positive : 0 < (n : ℝ) := by exact_mod_cast pos
    exact (Sequent.score_approx (termModel v) Term.var s n).trans_le (by
      rw [mul_comm]
      exact sub_nonpos.mpr ((lt_div_iff₀ positive).mp bound).le)

end Wei.Reconstruction
