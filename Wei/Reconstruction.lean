import Wei.Search

/-! A freshness obstruction for Definition 4.13(4) of arXiv:2412.04843v1.
The component on the long implication branch retains a nullary atom on the left and bottom on the right. Both branches share the distinguished parameter from the same
left-existential step. The later right-existential step has already been
reversed. Equal copies on the all-left branch can be contracted; the two
components in the mixed branch cannot be contracted with each other. -/
namespace Wei.Reconstruction

private def L : Language where
  func := fun _ => Bool
  pred := fun _ => Unit

private def p (t : Term L V) : Formula L V := .atom (n := 1) () (fun _ => t)
private def body : Formula L (Option V) := p (.var none)
private def e : Formula L V := .ex body

private def q : Formula L V := .atom (n := 0) () Fin.elim0

private def root : Sequent L Empty := ⟨[.bot,e],[.imp q .bot,e]⟩

theorem example_root_valid : Valid [root] := by
  intro M
  refine ⟨root,by simp,?_⟩
  have hq := (Formula.eval_mem M (q : Formula L Empty) Empty.elim).1
  simp [root, Sequent.score, Formula.eval] at *
  grind

private def shortBranch : Sequent L (Option Empty) := ⟨[body,.bot],[e]⟩
private def longBranch : Sequent L (Option Empty) := ⟨[body,q,.bot],[.bot,e]⟩

/-- Detect an occurrence of the parameter as an immediate predicate argument.
This partial occurrence test suffices to refute freshness. -/
private def parameterAtom : Formula L (Option Empty) → Prop
  | .atom _ args => ∃ j, args j = .var none
  | _ => False

private def usesParameter (s : Sequent L (Option Empty)) := ∃ a ∈ s.lhs, parameterAtom a

private theorem lift_absent (s : Sequent L Empty) : ¬ usesParameter s.liftVars := by
  rintro ⟨_,mem,used⟩
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (show _ ∈ s.lhs.map _ from mem)
  cases a with
  | bot | imp | ex => exact used
  | atom sym args =>
    obtain ⟨j,hj⟩ := used
    cases he : args j with
    | var v => exact v.elim
    | app f ts => simp [he, Term.subst] at hj

private theorem approx_uses (s : Sequent L (Option Empty)) (mem : body ∈ s.lhs) :
    usesParameter (s.approx 1) :=
  ⟨body,by simpa [Sequent.approx, Sequent.copies, Sequent.join] using Or.inr mem,
    ⟨(0 : Fin 1),rfl⟩⟩

/-- Neither choice of principal component makes the other component an
eigenvariable-free side context, even after contracting identical copies. -/
theorem mixed_freshness_obstruction :
    longBranch.approx 1 ≠ shortBranch.approx 1 ∧
    (∀ s : Sequent L Empty, s.liftVars ≠ (shortBranch.approx 1)) ∧
    (∀ s : Sequent L Empty, s.liftVars ≠ (longBranch.approx 1)) := by
  refine ⟨fun eq => ?_,fun s eq => lift_absent s (eq ▸ approx_uses _ (by simp [shortBranch])),
    fun s eq => lift_absent s (eq ▸ approx_uses _ (by simp [longBranch]))⟩
  have := congrArg (fun s : Sequent L (Option Empty) => s.lhs.length) eq
  contradiction

/-- If components depend only on a projected witness, restrict the full
product of choices to assignments constant on each fiber. External
contraction then removes repetitions, keeping all choices on the image. -/
theorem project_choices {K : Language} {V I J B : Type}
    (indices : List I) (keys : List J) (key : I → J)
    (covered : ∀ i ∈ indices, key i ∈ keys)
    (block : J → B → Hyper K V) (side : Hyper K V)
    (all : ∀ choose : I → B,
      Derives (indices.flatMap (fun i => block (key i) (choose i)) ++ side)) :
    ∀ choose : J → B, Derives (keys.flatMap (fun j => block j (choose j)) ++ side) := by
  intro choose
  apply derive_of_subset (all (fun i => choose (key i)))
  intro s hs
  rcases List.mem_append.mp hs with source | tail
  · obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp source
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨key i,covered i hi,mem⟩)
  · exact List.mem_append_right _ tail

/-- At the shared eigenvariable step, select equal branches, contract,
then introduce the existential with the remaining side context. -/
theorem diagonal_exL {K : Language} {V B : Type}
    (base : B → Sequent K V) (a : Formula K (Option V)) (side : Hyper K V)
    (all : ∀ i j : B, Derives
      (⟨a :: (base i).liftVars.lhs, (base i).liftVars.rhs⟩ ::
       ⟨a :: (base j).liftVars.lhs, (base j).liftVars.rhs⟩ ::
       side.map Sequent.liftVars)) (i : B) :
    Derives (⟨.ex a :: (base i).lhs, (base i).rhs⟩ :: side) :=
  .exL (base i) a side (.contract (all i i))

/-- Resolve the mixed example from the two diagonal premises alone.
The proof uses the actual eigenvariable rule and then implication right. -/
theorem reconstruct_example
    (long : Derives [longBranch.approx 1,longBranch.approx 1])
    (short : Derives [shortBranch.approx 1,shortBranch.approx 1]) :
    Derives [root.approx 1] := by
  let leftBase : Sequent L Empty := ⟨[.bot,q,.bot],[.bot,e]⟩
  let rightBase : Sequent L Empty := ⟨[.bot,.bot],[e]⟩
  have left := Derives.exL leftBase body []
    (by
      have liftQ : (q : Formula L Empty).subst (fun v => .var (some v)) = q := by
        unfold q
        apply congrArg (Formula.atom (L := L) (V := Option Empty) (n := 0) ())
        funext j
        exact Fin.elim0 j
      simp only [leftBase, Sequent.liftVars, List.map_cons, List.map_nil, liftQ]
      exact .permute (.swap _ _ _) (.refl _) (.contract long))
  have right := Derives.exL rightBase body []
    (.permute (.swap _ _ _) (.refl _) (.contract short))
  have moved : Derives (L := L) (V := Empty) [⟨[q,e,.bot,.bot],[.bot,e]⟩] :=
    .permute (List.perm_middle (l₁ := [e,.bot]) (l₂ := [.bot])) (.refl _) left
  have combined : Derives (L := L) (V := Empty) [⟨[e,.bot,.bot],[.imp q .bot,e]⟩] := .impR moved right
  exact .permute (List.perm_middle (a := (e : Formula L Empty)) (l₁ := [.bot,.bot]) (l₂ := [])).symm (.refl _) combined

end Wei.Reconstruction
