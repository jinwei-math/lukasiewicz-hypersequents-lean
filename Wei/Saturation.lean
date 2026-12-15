import Wei.Witness

/-! Saturation with fresh names. A stage is maximal among sequents using
only earlier names. The next stage first adds all requested witnesses and
then takes a maximal extension. Any finite sequent is eligible eventually. -/
namespace Wei.Henkin

variable {L : Language} {n k : Nat}

private structure Stage (L : Language) (n k : Nat) where
  carrier : Set (Sequent L (U L))
  maximal : Maximal (fun t => Bad n t ∧ t ⊆ {s | Bounded k s}) carrier

private theorem nextStage (A : Stage L n k) :
    ∃ B : Stage L n (k+1), A.carrier ⊆ B.carrier ∧
      ∀ r : Request L, r.parent ∈ A.carrier → r.child k ∈ B.carrier := by
  obtain ⟨T,inc,bad,bounded,witness⟩ :=
    extend_witnesses A.maximal.1.1 (k := k) (fun _ hs => A.maximal.1.2 hs)
  obtain ⟨S,sub,maximal⟩ := maximal_extension bad {s | Bounded (k+1) s} (fun _ hs => bounded _ hs)
  exact ⟨⟨S,maximal⟩,inc.trans sub,fun r h => sub (witness r h)⟩

private theorem finite_bound (h : Hyper L (U L)) : ∃ k, ∀ s ∈ h, Bounded k s := by
  induction h with
  | nil => exact ⟨0,by simp⟩
  | cons s h ih =>
    obtain ⟨a,ha⟩ := eventually_bounded s
    obtain ⟨b,hb⟩ := ih
    refine ⟨max a b,fun t ht x hx => ?_⟩
    rcases List.mem_cons.mp ht with rfl | mem
    · exact ha x (by omega)
    · exact hb t mem x (by omega)

/-- A failed approximation extends to one saturated, finitely underivable
set. The use of maximality allows arbitrary, even uncountable, signatures. -/
theorem saturated_extension (h : Hyper L (U L)) (fail : ¬ Derives (approximate h n)) :
    ∃ S, (∀ s ∈ h, s ∈ S) ∧ Bad n S ∧ Saturated S := by
  classical
  obtain ⟨k,bounded⟩ := finite_bound h
  obtain ⟨initial,inc,maximal⟩ := maximal_extension (bad_start fail)
    {s | Bounded k s} (fun s hs => bounded s hs)
  let stages : ∀ i : Nat, Stage L n (k+i) :=
    Nat.rec (motive := fun i => Stage L n (k+i)) ⟨initial,maximal⟩
      (fun _ A => (nextStage A).choose)
  let sets := fun i => (stages i).carrier
  have step (i : Nat) : sets i ⊆ sets (i+1) ∧
      ∀ r : Request L, r.parent ∈ sets i → r.child (k+i) ∈ sets (i+1) :=
    (nextStage (stages i)).choose_spec
  have mono : Monotone sets := monotone_nat_of_le_succ (fun i => (step i).1)
  let S := ⋃ i, sets i
  have incl (i) : sets i ⊆ S := Set.subset_iUnion sets i
  have good : Bad n S := bad_union sets ⟨0⟩
    (fun i j => ⟨max i j,mono (le_max_left ..),mono (le_max_right ..)⟩)
    (fun i => (stages i).maximal.1.1)
  refine ⟨S,fun s hs => incl 0 (inc hs),good,saturate ⟨good,?_⟩ ?_⟩
  · intro T bad sub s hs
    obtain ⟨i,bi⟩ := eventually_bounded s
    have old : (stages i).carrier ⊆ T := (incl i).trans sub
    have boundedInsert : insert s (sets i) ⊆ {s | Bounded (k+i) s} := by
      rintro t (rfl | ht)
      · exact fun x hx => bi x (by omega)
      · exact (stages i).maximal.1.2 ht
    have ins : insert s (sets i) ⊆ T := Set.insert_subset hs old
    exact incl i ((stages i).maximal.2 ⟨bad.mono ins,boundedInsert⟩
      (Set.subset_insert _ _) (Set.mem_insert _ _))
  · intro l r a hs
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
    let req : Request L := ⟨a,⟨l,r⟩⟩
    exact ⟨.var (req.name (k+i)),incl (i+1) ((step i).2 req hi)⟩

end Wei.Henkin
