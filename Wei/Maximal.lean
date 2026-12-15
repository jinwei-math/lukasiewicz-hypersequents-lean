import Wei.Closure
import Wei.Certificate
import Wei.ApproxImp
import Wei.ApproxEx

/-! A countermodel construction at a fixed approximation index. Keeping
the old components during search is justified by external contraction. -/
namespace Wei.Henkin
variable {L : Language} {V : Type} {n : Nat} {S T : Set (Sequent L V)}

/-- No finite selection admits a derivation at precision n. -/
def Bad (n : Nat) (S : Set (Sequent L V)) : Prop :=
  ∀ h : Hyper L V, (∀ s ∈ h, s ∈ S) → ¬ Derives (approximate h n)

theorem bad_start {h : Hyper L V} (d : ¬ Derives (approximate h n)) :
    Bad n {s | s ∈ h} := by
  intro g incl proof
  apply d
  exact derive_of_subset proof (List.map_subset _ (fun s hs => incl s hs))

theorem Bad.mono (ht : Bad n T) (incl : S ⊆ T) : Bad n S :=
  fun h mem => ht h (fun s hs => incl (mem s hs))

/-- The order-theoretic compactness used to extend an underivable family. -/
theorem bad_union {ι : Type*} (sets : ι → Set (Sequent L V))
    (nonempty : Nonempty ι)
    (directed : ∀ i j, ∃ k, sets i ⊆ sets k ∧ sets j ⊆ sets k)
    (bad : ∀ i, Bad n (sets i)) : Bad n (⋃ i, sets i) := by
  intro h sub
  have common : ∃ i, ∀ s ∈ h, s ∈ sets i := by
    induction h with
    | nil => exact ⟨Classical.choice nonempty,by simp⟩
    | cons s h ih =>
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (sub s (by simp))
      obtain ⟨j,hj⟩ := ih (fun t ht => sub t (by simp [ht]))
      obtain ⟨k,ik,jk⟩ := directed i j
      refine ⟨k,fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | mem
      · exact ik hi
      · exact jk (hj t mem)
  obtain ⟨i,hi⟩ := common
  exact bad i h hi

theorem maximal_extension (bad : Bad n S) (allowed : Set (Sequent L V)) (incl : S ⊆ allowed) :
    ∃ T, S ⊆ T ∧ Maximal (fun t => Bad n t ∧ t ⊆ allowed) T := by
  apply zorn_subset_nonempty {t | Bad n t ∧ t ⊆ allowed} _ S ⟨bad,incl⟩
  intro chain mem ordered ne
  let sets := fun i : chain => i.val
  refine ⟨⋃ i, sets i, ⟨bad_union sets ne.to_subtype ?_ (fun i => (mem i.property).1),
    Set.iUnion_subset (fun i => (mem i.property).2)⟩,fun s hs => Set.subset_iUnion sets ⟨s,hs⟩⟩
  intro i j
  rcases ordered.total i.property j.property with ij | ji
  · exact ⟨j,ij,Set.Subset.rfl⟩
  · exact ⟨i,Set.Subset.rfl,ji⟩

/-- If adding s destroys finite underivability, collect one finite context
from the old set that suffices to derive s. -/
theorem context_of_insert {s : Sequent L V} (fail : ¬ Bad n (insert s S)) :
    ∃ h : Hyper L V, (∀ t ∈ h, t ∈ S) ∧ Derives (s.approx n :: approximate h n) := by
  classical
  unfold Bad at fail
  push Not at fail
  obtain ⟨g,sub,d⟩ := fail
  refine ⟨g.filter (fun t => decide (t ∈ S)),fun t ht => by simpa using (List.mem_filter.mp ht).2,?_⟩
  apply derive_of_subset d
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  rcases sub t ht with rfl | hS
  · exact .head _
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,by simp [ht,hS],rfl⟩)

private theorem reject (bad : Bad n S) {s : Sequent L V} (hs : s ∈ S)
    {h : Hyper L V} (mem : ∀ t ∈ h, t ∈ S) : ¬ Derives (s.approx n :: approximate h n) :=
  bad (s :: h) (by simpa using And.intro hs mem)

theorem saturate (maximal : Maximal (Bad n) S)
    (witness : ∀ {l r a}, Sequent.mk (.ex a :: l) r ∈ S →
      ∃ t : Term L V, Sequent.mk (a.inst t :: l) r ∈ S) : Saturated S := by
  have missing {s} (hs : s ∉ S) := context_of_insert (n := n) (S := S) (s := s)
    (fun ext => hs (maximal.2 ext (Set.subset_insert s S) (Set.mem_insert s S)))
  refine ⟨?_,?_,?_,witness,?_⟩
  · intro l r l' r' parent pl pr
    by_contra absent
    obtain ⟨h,mem,d⟩ := missing absent
    exact reject maximal.1 parent mem (ApproxImp.permute n pl.symm pr.symm d)
  · intro l r a b parent
    constructor
    · by_contra absent
      obtain ⟨h,mem,d⟩ := missing absent
      exact reject maximal.1 parent mem (ApproxImp.impL n (.exchange (.swap _ _ _) (.weaken d)))
    · by_contra absent
      obtain ⟨h,mem,d⟩ := missing absent
      exact reject maximal.1 parent mem (ApproxImp.impL n (.weaken d))
  · intro l r a b parent
    by_contra! absent
    obtain ⟨h,mh,dh⟩ := missing absent.1
    obtain ⟨g,mg,dg⟩ := missing absent.2
    have mem : ∀ t ∈ h ++ g, t ∈ S := by
      intro t ht
      exact (List.mem_append.mp ht).elim (mh t) (mg t)
    apply reject maximal.1 parent mem
    apply ApproxImp.impR n
    · exact derive_of_subset dh (List.cons_subset_cons _ (List.map_subset _ (List.subset_append_left ..)))
    · exact derive_of_subset dg (List.cons_subset_cons _ (List.map_subset _ (List.subset_append_right ..)))
  · intro l r a parent t
    by_contra absent
    obtain ⟨h,mem,d⟩ := missing absent
    exact reject maximal.1 parent mem (approx_exR ⟨l,r⟩ a t _ n d)

end Wei.Henkin
