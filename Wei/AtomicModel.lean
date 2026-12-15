import Wei.Ground
import Wei.Closure

/-! Compactness for a set of atomic sequents over a fixed supply of parameters.
The model is the free term algebra on those parameters. Only predicate
interpretations vary in the compact space. -/
namespace Wei.Henkin

variable {L : Language} {U : Type}

private structure Key (L : Language) (U : Type) where
  arity : Nat
  symbol : L.pred arity
  args : Fin arity → Term L U

private abbrev Assignment (L : Language) (U : Type) := Key L U → Herbrand.Truth

private def Key.asFormula (a : Key L U) : Formula L U := .atom a.symbol a.args

private def encode : Formula L U → Atomic.Atom (Key L U)
  | .atom p args => some ⟨_,p,args⟩
  | _ => none

private def asRow (s : Sequent L U) : Atomic.Row (Key L U) :=
  ⟨s.lhs.map encode, s.rhs.map encode⟩

private def IsAtomic (s : Sequent L U) := ∀ a ∈ s.lhs ++ s.rhs, AtomicFormula a

private theorem asRow_inverse {s : Sequent L U} (q : IsAtomic s) :
    (asRow s).toSequent Key.asFormula = s := by
  have side (xs : List (Formula L U)) (ok : ∀ a ∈ xs, AtomicFormula a) :
      (xs.map encode).map (Atomic.formula Key.asFormula) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, ih (fun a ha => ok a (by simp [ha]))]
      cases ok x (by simp) <;> rfl
  change Sequent.mk _ _ = _
  exact congrArg₂ Sequent.mk (side s.lhs (fun a ha => q a (by simp [ha])))
    (side s.rhs (fun a ha => q a (by simp [ha])))

private theorem approx_atomic (n : Nat) {s : Sequent L U} (q : IsAtomic s) :
    IsAtomic (s.approx n) := by
  have copies (k : Nat) : IsAtomic (s.copies k) := by
    induction k with
    | zero => simp [IsAtomic, Sequent.copies]
    | succ k ih =>
      simp only [IsAtomic, Sequent.copies, Sequent.join, List.mem_append] at *
      grind
  have copied := copies n
  simp only [IsAtomic, Sequent.approx, List.mem_append, List.mem_cons] at *
  grind [AtomicFormula.bot]

variable [Nonempty U]

private def termModel (v : Assignment L U) : Model L where
  Carrier := Term L U
  inhabited := ⟨.var (Classical.choice ‹Nonempty U›)⟩
  func := Term.app
  pred := fun p args => v ⟨_,p,args⟩

private theorem eval_term (v : Assignment L U) (t : Term L U) :
    t.eval (termModel v) Term.var = t := by
  induction t with
  | var => rfl
  | app f args ih => exact congrArg (Term.app f) (funext ih)

private theorem eval_key (v : Assignment L U) (a : Key L U) :
    a.asFormula.eval (termModel v) Term.var = (v a).val := by
  cases a with
  | mk n p args =>
    change (v ⟨n,p,fun j => (args j).eval (termModel v) Term.var⟩).val = _
    simp only [eval_term]

private theorem continuous_score (s : Sequent L U) (q : IsAtomic s) :
    Continuous (fun v : Assignment L U => s.score (termModel v) Term.var) := by
  have atom (a : Formula L U) (ok : AtomicFormula a) :
      Continuous (fun v : Assignment L U => a.eval (termModel v) Term.var) := by
    cases ok with
    | atom p args =>
      let key : Key L U := ⟨_,p,args⟩
      change Continuous (fun v : Assignment L U => key.asFormula.eval (termModel v) Term.var)
      simp only [eval_key]
      have coord : Continuous (fun v : Assignment L U => v key) := continuous_apply _
      exact coord.subtype_val
    | bot => exact continuous_const
  have side (xs : List (Formula L U)) (ok : ∀ a ∈ xs, AtomicFormula a) :
      Continuous (fun v : Assignment L U => (xs.map (Formula.eval (termModel v) Term.var)).sum) := by
    induction xs with
    | nil => exact continuous_const
    | cons x xs ih =>
      exact (atom x (ok x (by simp))).add (ih (fun a ha => ok a (by simp [ha])))
  exact (side _ (fun a ha => q a (by simp [ha]))).sub (side _ (fun a ha => q a (by simp [ha])))

private theorem score_transfer (M : Model (Atomic.language (Key L U))) (r : Atomic.Row (Key L U)) :
    let v : Assignment L U := fun a => M.pred (n := 0) a Fin.elim0
    (r.toSequent Key.asFormula).score (termModel v) Term.var =
      (r.toSequent Atomic.letter).score M Empty.elim := by
  intro v
  have side (xs : List (Atomic.Atom (Key L U))) :
      ((xs.map (Atomic.formula Key.asFormula)).map (Formula.eval (termModel v) Term.var)).sum =
      ((xs.map (Atomic.formula Atomic.letter)).map (Formula.eval M Empty.elim)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_left_inj]
      cases x with
      | none => rfl
      | some a =>
        apply (eval_key v a).trans
        change (M.pred (n := 0) a Fin.elim0).val = (M.pred (n := 0) a _).val
        congr 2
        funext j
        exact Fin.elim0 j
  exact congrArg₂ (· - ·) (side r.right) (side r.left)

/-- A finite family of atomic sequents that covers the space of predicate
valuations has a derivation over the original variables and signature. -/
private theorem derive_cover (h : Hyper L U) (atomic : ∀ s ∈ h, IsAtomic s)
    (cover : ∀ v : Assignment L U, Holds (termModel v) Term.var h) : Derives h := by
  have recover : (h.map asRow).map (Atomic.Row.toSequent Key.asFormula) = h := by
    rw [List.map_map]
    apply Eq.trans _ (List.map_id _)
    apply List.map_congr_left
    exact fun s hs => asRow_inverse (atomic s hs)
  rw [← recover]
  apply Atomic.hyper_substitute
  intro M
  let v : Assignment L U := fun a => M.pred (n := 0) a Fin.elim0
  obtain ⟨s,hs,small⟩ := cover v
  refine ⟨_,List.mem_map.mpr ⟨asRow s,List.mem_map.mpr ⟨s,hs,rfl⟩,rfl⟩,?_⟩
  rw [← score_transfer M, asRow_inverse (atomic s hs)]
  exact small

/-- A set with no derivable finite approximation has a term model in
which every atomic member fails by at least the common margin 1/n. -/
theorem atomic_model {L : Language} {U : Type} [Nonempty U] (n : Nat) (hn : 0 < n)
    (S : Set (Sequent L U))
    (bad : ∀ h : Hyper L U, (∀ s ∈ h, s ∈ S) → ¬ Derives (approximate h n)) :
    ∃ (M : Model L) (ρ : U → M.Carrier), Function.Surjective (fun t : Term L U => t.eval M ρ) ∧
      ∀ s ∈ S, (∀ a ∈ s.lhs ++ s.rhs, AtomicFormula a) → 1 / (n:ℝ) ≤ s.score M ρ := by
  classical
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  let Index := {s : Sequent L U // s ∈ S ∧ IsAtomic s}
  let basic := fun s : Index => {v : Assignment L U | s.val.score (termModel v) Term.var < 1 / (n:ℝ)}
  have openBasic (s : Index) : IsOpen (basic s) :=
    isOpen_lt (continuous_score s.val s.property.2) continuous_const
  by_contra no
  have covers : Set.univ ⊆ ⋃ s, basic s := by
    intro v _
    by_contra missing
    apply no
    refine ⟨termModel v, Term.var, fun t => ⟨t,eval_term v t⟩, fun s hs q => ?_⟩
    exact le_of_not_gt (fun lt => missing (Set.mem_iUnion.mpr ⟨⟨s,hs,q⟩,lt⟩))
  obtain ⟨w, hw⟩ := isCompact_univ.elim_finite_subcover basic openBasic covers
  let h := w.toList.map Subtype.val
  have members (s) (hs : s ∈ h) : s ∈ S ∧ IsAtomic s := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
    exact u.property
  apply bad h (fun s hs => (members s hs).1)
  apply derive_cover
  · intro s hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (show s ∈ h.map (fun t => t.approx n) from hs)
    exact approx_atomic n (members u hu).2
  · intro v
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (hw (Set.mem_univ v))
    obtain ⟨mem,small⟩ := Set.mem_iUnion.mp hu
    have inH : u.val ∈ h := List.mem_map.mpr ⟨u,by simpa using mem,rfl⟩
    refine ⟨u.val.approx n, List.mem_map.mpr ⟨_,inH,rfl⟩,?_⟩
    have bound := (lt_div_iff₀ pos).mp (show u.val.score (termModel v) Term.var < 1 / (n:ℝ) from small)
    exact (Sequent.score_approx (termModel v) Term.var u.val n).trans_le (by
      rw [mul_comm]
      exact sub_nonpos.mpr bound.le)

end Wei.Henkin
