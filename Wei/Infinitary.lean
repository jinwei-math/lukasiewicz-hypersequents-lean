import Wei.Original

/-! Corollaries 4.17 and 4.18 of arXiv:2412.04843. The approximation rule
can be used at any depth. The Boolean index enables the cut rule for
the statement of admissibility. -/

namespace Wei.Infinitary

/-- Finite derivations embed as leaves. Every ordinary rule can also
be applied to infinitary premises. -/
inductive Proof {L : Language} (allowCut : Bool) : {V : Type} → Hyper L V → Prop where
  | finite : Derives h → Proof allowCut h
  | exchange : h.Perm g → Proof allowCut h → Proof allowCut g
  | permute : l.Perm l' → r.Perm r' → Proof allowCut (⟨l,r⟩ :: h) →
      Proof allowCut (⟨l',r'⟩ :: h)
  | contract : Proof allowCut (s :: s :: h) → Proof allowCut (s :: h)
  | weaken : Proof allowCut h → Proof allowCut (s :: h)
  | split : Proof allowCut (s.join t :: h) → Proof allowCut (s :: t :: h)
  | mix : Proof allowCut (s :: h) → Proof allowCut (t :: h) → Proof allowCut (s.join t :: h)
  | weakenL : Proof allowCut (⟨l,r⟩ :: h) → Proof allowCut (⟨a :: l,r⟩ :: h)
  | impL : Proof allowCut (⟨b :: l,a :: r⟩ :: ⟨l,r⟩ :: h) →
      Proof allowCut (⟨.imp a b :: l,r⟩ :: h)
  | impR : Proof allowCut (⟨a :: l,b :: r⟩ :: h) → Proof allowCut (⟨l,r⟩ :: h) →
      Proof allowCut (⟨l,.imp a b :: r⟩ :: h)
  | exR : Proof allowCut (⟨l,a.inst t :: r⟩ :: h) → Proof allowCut (⟨l,.ex a :: r⟩ :: h)
  | exL (s : Sequent L V) (a : Formula L (Option V)) (h : Hyper L V) :
      Proof allowCut (⟨a :: s.liftVars.lhs,s.liftVars.rhs⟩ :: h.map Sequent.liftVars) →
      Proof allowCut (⟨.ex a :: s.lhs,s.rhs⟩ :: h)
  | apx : (∀ n : Nat, 0 < n → Proof allowCut (approximate h n)) → Proof allowCut h
  | cut : allowCut = true → Proof allowCut (⟨a :: l,a :: r⟩ :: h) → Proof allowCut (⟨l,r⟩ :: h)

variable {L : Language} {V : Type} {h : Hyper L V} {allowCut : Bool}

/-- A finite family of strictly positive scores has a common failing
precision, independently of the witnesses chosen at individual precisions. -/
private theorem escape (M : Model L) (ρ : V → M.Carrier) (bad : ¬ Holds M ρ h) :
    ∃ n : Nat, 0 < n ∧ ∀ k ≥ n, ∀ s ∈ h, 1 < (k : ℝ) * s.score M ρ := by
  induction h with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons s h ih =>
    obtain ⟨n,pos,escapeTail⟩ := ih (fun ⟨t,mem,small⟩ => bad ⟨t,by simp [mem],small⟩)
    have large : 0 < s.score M ρ := lt_of_not_ge (fun small => bad ⟨s,by simp,small⟩)
    obtain ⟨m,hm⟩ := exists_nat_gt (1 / s.score M ρ)
    refine ⟨max m n, by omega,fun k hk t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | mem
    · exact (div_lt_iff₀ large).mp (hm.trans_le (by exact_mod_cast (show m ≤ k by omega)))
    · exact escapeTail k (by omega) t mem

private theorem at_head (M : Model L) (ρ : V → M.Carrier) (s : Sequent L V) (h : Hyper L V) :
    Holds M ρ (s :: h) ↔ s.score M ρ ≤ 0 ∨ Holds M ρ h := by simp [Holds]

private theorem lift_score (M : Model L) (ρ : V → M.Carrier) (m) (s : Sequent L V) :
    s.liftVars.score M (fun v => v.elim m ρ) = s.score M ρ := by
  simp [Sequent.score, Sequent.liftVars, List.map_map, Function.comp_def,
    Formula.eval_subst, Term.eval]

/-- Soundness even with cuts and nested applications of the infinitary rule. -/
theorem Proof.sound (d : Proof allowCut h) (M : Model L) (ρ : V → M.Carrier) : Holds M ρ h := by
  induction d with
  | finite d => exact d.sound M ρ
  | apx _ ih =>
    by_contra bad
    obtain ⟨n,pos,gap⟩ := escape M ρ bad
    obtain ⟨_,mem,small⟩ := ih n pos ρ
    unfold approximate at mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    rw [Sequent.score_approx] at small
    exact (gap n le_rfl s hs).not_ge (sub_nonpos.mp small)
  | cut _ _ ih =>
    simpa only [at_head, Sequent.score, List.map_cons, List.sum_cons, add_sub_add_left_eq_sub]
      using ih ρ
  | exchange p _ ih =>
    obtain ⟨s,mem,small⟩ := ih ρ
    exact ⟨s,p.mem_iff.mp mem,small⟩
  | permute pl pr _ ih =>
    simpa only [at_head, Sequent.score, (pl.map _).sum_eq, (pr.map _).sum_eq] using ih ρ
  | contract _ ih => simpa only [at_head, or_self_left] using ih ρ
  | weaken _ ih => exact (at_head ..).mpr (.inr (ih ρ))
  | split _ ih =>
    specialize ih ρ
    simp only [at_head, Sequent.score_join] at ih ⊢
    grind
  | mix _ _ ih₁ ih₂ =>
    specialize ih₁ ρ
    specialize ih₂ ρ
    simp only [at_head, Sequent.score_join] at ih₁ ih₂ ⊢
    grind
  | weakenL _ ih =>
    rename_i a _
    have nonneg := (a.eval_mem M ρ).1
    specialize ih ρ
    simp only [at_head, Sequent.score, List.map_cons, List.sum_cons] at ih ⊢
    grind
  | impL _ ih =>
    specialize ih ρ
    simp only [at_head, Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at ih ⊢
    grind
  | impR _ _ ih₁ ih₂ =>
    specialize ih₁ ρ
    specialize ih₂ ρ
    simp only [at_head, Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at ih₁ ih₂ ⊢
    grind
  | exR _ ih =>
    rename_i a t _
    specialize ih ρ
    have lb : BddBelow (Set.range (fun m => a.eval M (fun v => v.elim m ρ))) :=
      ⟨0, by rintro _ ⟨m,rfl⟩; exact (a.eval_mem ..).1⟩
    have witness := ciInf_le lb (t.eval M ρ)
    simp only [at_head, Sequent.score, List.map_cons, List.sum_cons, Formula.eval,
      Formula.inst, Formula.eval_subst] at ih ⊢
    grind [Term.eval, Option.elim]
  | exL s a h _ ih =>
    apply (at_head ..).mpr
    by_cases tail : Holds M ρ h
    · exact .inr tail
    left
    have lower (m : M.Carrier) : s.score M ρ ≤ a.eval M (fun v => v.elim m ρ) := by
      rcases (at_head ..).mp (ih (fun v => v.elim m ρ)) with head | rest
      · have eq := lift_score M ρ m s
        simp only [Sequent.score, List.map_cons, List.sum_cons] at head eq ⊢
        linarith
      · obtain ⟨_,mem,small⟩ := rest
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
        exact (tail ⟨t,ht,by rwa [lift_score] at small⟩).elim
    have bound := le_ciInf lower
    simp only [Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at bound ⊢
    linarith

/-- Corollary 4.17. A single final approximation rule suffices. -/
theorem complete [Nonempty (Term L Empty)] (g : Hyper L Empty) :
    Valid g ↔ Proof false g :=
  ⟨fun valid => .apx (fun n hn => .finite (Reconstruction.approximate_completeness L g valid n hn)),
    fun proof M => proof.sound M Empty.elim⟩

/-- Corollary 4.18. Even nested cuts can be omitted from a proof of a
closed hypersequent. The argument establishes admissibility by soundness
and completeness. -/
theorem cut_admissible [Nonempty (Term L Empty)] {g : Hyper L Empty}
    (proof : Proof true g) : Proof false g :=
  (complete g).mp (fun M => proof.sound M Empty.elim)

private theorem valid_of_lifted {g : Hyper L Empty}
    (proof : Proof allowCut (g.map Sequent.liftVars)) : Valid g := by
  intro M
  let m := Classical.choice M.inhabited
  obtain ⟨_,mem,small⟩ := proof.sound M (fun v => v.elim m Empty.elim)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  exact ⟨s,hs,by rwa [lift_score] at small⟩

/-- The parameter convention works for every signature. -/
theorem complete_with_spare (g : Hyper L Empty) :
    Valid g ↔ Proof false (g.map Sequent.liftVars) :=
  ⟨fun valid => .apx (fun n hn => .finite (Reconstruction.complete_with_parameter g valid n hn)),
    valid_of_lifted⟩

theorem cut_admissible_with_spare {g : Hyper L Empty}
    (proof : Proof true (g.map Sequent.liftVars)) : Proof false (g.map Sequent.liftVars) :=
  (complete_with_spare g).mp (valid_of_lifted proof)

end Wei.Infinitary
