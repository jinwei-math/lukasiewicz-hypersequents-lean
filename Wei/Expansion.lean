import Wei.SharedRight

/-! Terminating expansion of one family in a single free term interpretation.
At each step we may focus any non-atomic occurrence. The strict semantic
bound lets a right existential choose a term even for an unattained infimum. -/

namespace Wei.Reconstruction
open Henkin

variable {L : Language}

private def connectives : Formula L V → Nat
  | .atom .. | .bot => 0
  | .imp a b => connectives a + connectives b + 1
  | .ex a => connectives a + 1

private theorem connectives_subst (a : Formula L V) (σ : V → Term L W) :
    connectives (a.subst σ) = connectives a := by
  induction a generalizing W with
  | atom | bot => rfl
  | imp a b ha hb => simp only [Formula.subst, connectives, ha, hb]
  | ex a ha => simp only [Formula.subst, connectives, ha]

private def weight (s : Sequent L V) :=
  3 ^ ((s.lhs.map connectives).sum + (s.rhs.map connectives).sum)

private def branchWeight (h : Hyper L V) := 3 ^ (h.map weight).sum
private def measure (F : Family L) := (F.map branchWeight).sum

/-- Left implication duplicates a sequent and right implication duplicates
a branch. Use the same strict decrease estimate at the two different levels. -/
private theorem two_smaller {a b c : Nat} (ha : a < c) (hb : b < c) :
    3 ^ a + 3 ^ b < 3 ^ c := by
  cases c with
  | zero => omega
  | succ c =>
    have h₁ : 3 ^ a ≤ (3 : Nat) ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : 3 ^ b ≤ (3 : Nat) ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    have pos : 0 < (3 : Nat) ^ c := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

private def GoodAt (M : Model L) (ρ : U L → M.Carrier) (ε : ℝ) (F : Family L) :=
  ∀ h ∈ F, Search.Below M ρ h ε

private theorem good_cons {M : Model L} {ρ : U L → M.Carrier} {ε : ℝ}
    {h : Hyper L (U L)} {F : Family L} :
    GoodAt M ρ ε (h :: F) ↔ Search.Below M ρ h ε ∧ GoodAt M ρ ε F := by
  simp [GoodAt]

private theorem below_cons {M : Model L} {ρ : U L → M.Carrier} {ε : ℝ}
    {s : Sequent L (U L)} {h : Hyper L (U L)} :
    Search.Below M ρ (s :: h) ε ↔ s.score M ρ < ε ∨ Search.Below M ρ h ε := by
  simp [Search.Below]

private theorem eval_instance (M : Model L) (ρ : U L → M.Carrier)
    (a : Formula L (Option (U L))) (t : Term L (U L)) :
    (a.inst t).eval M ρ = a.eval M (fun v => v.elim (t.eval M ρ) ρ) := by
  unfold Formula.inst
  rw [Formula.eval_subst]
  congr 1
  funext v
  cases v <;> rfl

section Bounds
variable {a b : Formula L (U L)} {l r : List (Formula L (U L))}
  {h : Hyper L (U L)} {body : Formula L (Option (U L))}

private theorem impL_lt :
    branchWeight (⟨b :: l,a :: r⟩ :: ⟨l,r⟩ :: h) <
      branchWeight (⟨.imp a b :: l,r⟩ :: h) := by
  simp only [branchWeight, weight, List.map_cons, List.sum_cons, connectives, ← Nat.add_assoc]
  apply Nat.pow_lt_pow_right (by decide)
  apply Nat.add_lt_add_right
  apply two_smaller <;> omega

private theorem impR_lt :
    branchWeight (⟨a :: l,b :: r⟩ :: h) + branchWeight (⟨l,r⟩ :: h) <
      branchWeight (⟨l,.imp a b :: r⟩ :: h) := by
  simp only [branchWeight, weight, List.map_cons, List.sum_cons, connectives, ← Nat.add_assoc]
  apply two_smaller <;> apply Nat.add_lt_add_right <;>
    apply Nat.pow_lt_pow_right (by decide) <;> omega

private theorem exL_lt (t : Term L (U L)) :
    branchWeight (⟨body.inst t :: l,r⟩ :: h) < branchWeight (⟨.ex body :: l,r⟩ :: h) := by
  simp only [branchWeight, weight, List.map_cons, List.sum_cons, Formula.inst, connectives,
    connectives_subst]
  apply Nat.pow_lt_pow_right (by decide)
  apply Nat.add_lt_add_right
  apply Nat.pow_lt_pow_right (by decide)
  omega

private theorem exR_lt (t : Term L (U L)) :
    branchWeight (⟨l,body.inst t :: r⟩ :: h) < branchWeight (⟨l,.ex body :: r⟩ :: h) := by
  simp only [branchWeight, weight, List.map_cons, List.sum_cons, Formula.inst, connectives,
    connectives_subst]
  apply Nat.pow_lt_pow_right (by decide)
  apply Nat.add_lt_add_right
  apply Nat.pow_lt_pow_right (by decide)
  omega

private theorem acts_le {op : Action L} {G : Family L} (d : Acts op h G) :
    measure G ≤ branchWeight h := by
  cases d <;> simp only [measure, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  · exact le_rfl
  · exact impL_lt.le
  · exact impR_lt.le
  · exact (exL_lt _).le
  · exact (exR_lt _).le

private theorem sync_le (op : Action L) (F : Family L) : measure (sync op F) ≤ measure F := by
  induction F with
  | nil => exact le_rfl
  | cons g F ih =>
    simp only [sync, List.flatMap_cons, measure, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    exact Nat.add_le_add (acts_le (acts op g)) ih
end Bounds

/-- All but the right existential preserve the strict bound without
choosing a near-minimizer. The same action runs across all paths. -/
private theorem preserve {M : Model L} {ρ : U L → M.Carrier} {ε : ℝ}
    (op : Action L) (safe : ∀ a t, op ≠ .exR a t)
    {F : Family L} (good : GoodAt M ρ ε F) : GoodAt M ρ ε (sync op F) := by
  intro g hg
  obtain ⟨h,hh,mem⟩ := List.mem_flatMap.mp hg
  have one := good h hh
  have local_step : ∀ G, Acts op h G → ∀ u ∈ G, Search.Below M ρ u ε := by
    intro G step
    cases step with
    | skip => simpa only [List.forall_mem_singleton] using one
    | impL | impR =>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        below_cons, Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at *
      grind
    | @exL a x l r tail =>
      have bound : (Formula.ex a).eval M ρ ≤ (a.inst (.var x)).eval M ρ := by
        rw [eval_instance, Formula.eval]
        apply ciInf_le
        refine ⟨0, ?_⟩
        rintro _ ⟨m,rfl⟩
        exact (a.eval_mem ..).1
      simp only [List.forall_mem_singleton, below_cons, Sequent.score,
        List.map_cons, List.sum_cons] at one ⊢
      grind
    | exR => exact (safe _ _ rfl).elim
  exact local_step _ (acts op h) g mem

private def Progress (name : Family L → U L) (M : Model L) (ρ : U L → M.Carrier)
    (ε : ℝ) (F : Family L) :=
  ∃ G, Relation.ReflTransGen (Step name) F G ∧ measure G < measure F ∧ GoodAt M ρ ε G

private theorem before {name : Family L → U L} {M : Model L} {ρ : U L → M.Carrier}
    {ε : ℝ} {F G : Family L} (step : Step name F G) (eq : measure F = measure G)
    (next : Progress name M ρ ε G) : Progress name M ρ ε F := by
  obtain ⟨H,trace,lt,good⟩ := next
  exact ⟨H,.head step trace,eq.symm ▸ lt,good⟩

private theorem left_progress (name : Family L → U L) {M : Model L} {ρ : U L → M.Carrier}
    {ε : ℝ} {a : Formula L (U L)} {l r : List (Formula L (U L))}
    {h : Hyper L (U L)} {F : Family L} (complex : ¬ AtomicFormula a)
    (good : GoodAt M ρ ε ((⟨a :: l,r⟩ :: h) :: F)) :
    Progress name M ρ ε ((⟨a :: l,r⟩ :: h) :: F) := by
  cases a with
  | atom p args => exact (complex (.atom p args)).elim
  | bot => exact (complex .bot).elim
  | imp a b =>
    refine ⟨_,.single .impL,?_,?_⟩
    · simp only [measure, List.map_cons, List.sum_cons]
      exact Nat.add_lt_add_of_lt_of_le impL_lt (sync_le _ _)
    · simpa only [sync, List.flatMap_cons, children, ite_true, List.singleton_append] using
        preserve (.impL a b) (by intro _ _ eq; cases eq) good
  | ex a =>
    refine ⟨_,.single .exL,?_,?_⟩
    · simp only [measure, List.map_cons, List.sum_cons]
      exact Nat.add_lt_add_of_lt_of_le (exL_lt _) (sync_le _ _)
    · let x := name ((⟨.ex a :: l,r⟩ :: h) :: F)
      simpa only [sync, List.flatMap_cons, children, ite_true, List.singleton_append] using
        preserve (.exL a x) (by intro _ _ eq; cases eq) good

private theorem right_progress (name : Family L → U L) {M : Model L} {ρ : U L → M.Carrier}
    (onto : Function.Surjective (fun t : Term L (U L) => t.eval M ρ))
    {ε : ℝ} {a : Formula L (U L)} {l r : List (Formula L (U L))}
    {h : Hyper L (U L)} {F : Family L} (complex : ¬ AtomicFormula a)
    (good : GoodAt M ρ ε ((⟨l,a :: r⟩ :: h) :: F)) :
    Progress name M ρ ε ((⟨l,a :: r⟩ :: h) :: F) := by
  cases a with
  | atom p args => exact (complex (.atom p args)).elim
  | bot => exact (complex .bot).elim
  | imp a b =>
    refine ⟨_,.single .impR,?_,?_⟩
    · simp only [measure, List.map_cons, List.sum_cons, ← Nat.add_assoc]
      exact Nat.add_lt_add_of_lt_of_le impR_lt (sync_le _ _)
    · simpa only [sync, List.flatMap_cons, children, ite_true, List.cons_append, List.nil_append] using
        preserve (.impR a b) (by intro _ _ eq; cases eq) good
  | ex a =>
    obtain ⟨t,choice⟩ := shared_right onto a _ good
    refine ⟨_,.single (.exR t),?_,?_⟩
    · simp only [measure, List.map_cons, List.sum_cons]
      exact Nat.add_lt_add_of_lt_of_le (exR_lt _) (sync_le _ _)
    · have step : GoodAt M ρ ε (sync (.exR a t) ((⟨l,.ex a :: r⟩ :: h) :: F)) := by
        intro g hg
        obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp hg
        exact choice u hu g mem
      simpa only [sync, List.flatMap_cons, children, ite_true, List.singleton_append] using step

private theorem progress (name : Family L → U L) {M : Model L} {ρ : U L → M.Carrier}
    (onto : Function.Surjective (fun t : Term L (U L) => t.eval M ρ))
    {ε : ℝ} {F : Family L} (good : GoodAt M ρ ε F) (more : ¬ Terminal F) :
    Progress name M ρ ε F := by
  classical
  unfold Terminal Henkin.IsAtomic at more
  push Not at more
  obtain ⟨h,hh,s,hs,a,ha,complex⟩ := more
  have pf := List.perm_cons_erase hh
  apply before (.reorder pf) ((pf.map branchWeight).sum_eq)
  have tail : GoodAt M ρ ε (F.erase h) :=
    fun g hg => good g (List.mem_of_mem_erase hg)
  have ph := List.perm_cons_erase hs
  apply before (.exchange ph)
  · simp only [measure, List.map_cons, List.sum_cons, branchWeight, (ph.map weight).sum_eq]
  have front : Search.Below M ρ (s :: h.erase s) ε := by
    obtain ⟨u,hu,small⟩ := good h hh
    exact ⟨u,ph.mem_iff.mp hu,small⟩
  obtain ⟨l,r⟩ := s
  rcases List.mem_append.mp ha with hl | hr
  · change a ∈ l at hl
    have pl := List.perm_cons_erase hl
    apply before (.permute pl (.refl _))
    · simp only [measure, branchWeight, weight, List.map_cons, List.sum_cons,
        (pl.map connectives).sum_eq]
    apply left_progress name complex
    apply good_cons.mpr
    exact ⟨by simpa only [below_cons, Sequent.score, (pl.map _).sum_eq] using front,tail⟩
  · change a ∈ r at hr
    have pr := List.perm_cons_erase hr
    apply before (.permute (.refl _) pr)
    · simp only [measure, branchWeight, weight, List.map_cons, List.sum_cons,
        (pr.map connectives).sum_eq]
    apply right_progress name onto complex
    apply good_cons.mpr
    exact ⟨by simpa only [below_cons, Sequent.score, (pr.map _).sum_eq] using front,tail⟩

/-- Each valuation admits a finite trace to an atomic family, preserving
the same strict bound on every branch. -/
theorem expand (name : Family L → U L) (v : Assignment L (U L)) (ε : ℝ) (F : Family L)
    (good : ∀ h ∈ F, Search.Below (termModel v) Term.var h ε) :
    ∃ G, Relation.ReflTransGen (Step name) F G ∧ Terminal G ∧
      ∀ h ∈ G, Search.Below (termModel v) Term.var h ε := by
  by_cases done : Terminal F
  · exact ⟨F,.refl,done,good⟩
  have onto : Function.Surjective (fun t : Term L (U L) => t.eval (termModel v) Term.var) :=
    fun t => ⟨t,eval_term v t⟩
  obtain ⟨G,trace,lt,child⟩ := progress name onto good done
  obtain ⟨H,rest,terminal,last⟩ := expand name v ε G child
  exact ⟨H,trace.trans rest,terminal,last⟩
termination_by measure F

end Wei.Reconstruction
