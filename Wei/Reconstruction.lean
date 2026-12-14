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

end Wei.Reconstruction

