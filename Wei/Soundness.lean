import Wei.Semantics

namespace Wei

theorem Term.eval_subst (M : Model L) (ρ : W → M.Carrier) (σ : V → Term L W) (t : Term L V) :
    (t.subst σ).eval M ρ = t.eval M (fun v => (σ v).eval M ρ) := by
  induction t with
  | var => rfl
  | app f args ih => simp only [subst, eval, ih]

theorem Formula.eval_subst (M : Model L) (a : Formula L V) (ρ : W → M.Carrier)
    (σ : V → Term L W) : (a.subst σ).eval M ρ = a.eval M (fun v => (σ v).eval M ρ) := by
  induction a generalizing W with
  | atom => simp only [subst, eval, Term.eval_subst]
  | bot => rfl
  | imp a b ha hb => simp only [subst, eval, ha, hb]
  | ex a ih =>
    simp only [subst, eval]
    congr 1
    funext m
    rw [ih]
    congr 1
    funext v
    cases v <;> simp [Term.eval_subst, Term.eval]

private theorem holds_cons (M : Model L) (ρ : V → M.Carrier) (s : Sequent L V) (h : Hyper L V) :
    Holds M ρ (s :: h) ↔ s.score M ρ ≤ 0 ∨ Holds M ρ h := by
  simp [Holds]

private theorem score_lift (M : Model L) (ρ : V → M.Carrier) (m : M.Carrier) (s : Sequent L V) :
    s.liftVars.score M (fun v => v.elim m ρ) = s.score M ρ := by
  simp [Sequent.score, Sequent.liftVars, List.map_map, Function.comp_def,
    Formula.eval_subst, Term.eval]

theorem Derives.sound {L : Language} {V : Type} {h : Hyper L V} (d : Derives h)
    (M : Model L) (ρ : V → M.Carrier) : Holds M ρ h := by
  induction d with
  | id => simp [Holds, Sequent.score]
  | empty => simp [Holds, Sequent.score]
  | bottom a => simpa [Holds, Sequent.score, Formula.eval] using (a.eval_mem M ρ).2
  | exchange perm _ ih =>
    obtain ⟨s, hs, good⟩ := ih ρ
    exact ⟨s, perm.mem_iff.mp hs, good⟩
  | permute pl pr _ ih =>
    specialize ih ρ
    rw [holds_cons] at ih ⊢
    simpa [Sequent.score, (pl.map _).sum_eq, (pr.map _).sum_eq] using ih
  | contract _ ih => simpa only [holds_cons, or_self_left] using ih ρ
  | weaken _ ih => exact (holds_cons ..).2 (.inr (ih ρ))
  | split _ ih =>
    specialize ih ρ
    simp only [holds_cons, Sequent.score_join] at *
    grind
  | mix _ _ ih₁ ih₂ =>
    specialize ih₁ ρ
    specialize ih₂ ρ
    simp only [holds_cons, Sequent.score_join] at *
    grind
  | weakenL _ ih =>
    specialize ih ρ
    rename_i a _
    have := (a.eval_mem M ρ).1
    simp only [holds_cons, Sequent.score, List.map_cons, List.sum_cons] at *
    grind
  | impL _ ih =>
    specialize ih ρ
    simp only [holds_cons, Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at *
    grind [le_max_left, le_max_right]
  | impR _ _ ih₁ ih₂ =>
    specialize ih₁ ρ
    specialize ih₂ ρ
    simp only [holds_cons, Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at *
    grind
  | exR _ ih =>
    specialize ih ρ
    rename_i a t _
    have bound (m) := (a.eval_mem M (fun v => v.elim m ρ)).1
    have lb : BddBelow (Set.range (fun m => a.eval M (fun v => v.elim m ρ))) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact bound m⟩
    have witness := ciInf_le lb (t.eval M ρ)
    simp only [holds_cons, Sequent.score, List.map_cons, List.sum_cons, Formula.eval,
      Formula.inst, Formula.eval_subst] at *
    grind [Term.eval, Option.elim]
  | exL s a h _ ih =>
    rw [holds_cons]
    by_cases tail : Holds M ρ h
    · exact .inr tail
    left
    have each (m : M.Carrier) := (holds_cons ..).mp (ih (fun v => v.elim m ρ))
    have scoreBound (m : M.Carrier) : s.score M ρ ≤ a.eval M (fun v => v.elim m ρ) := by
      rcases each m with good | other
      · have lifted := score_lift M ρ m s
        simp only [Sequent.score, List.map_cons, List.sum_cons] at good lifted ⊢
        linarith
      · obtain ⟨_, hs, good⟩ := other
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
        exact (tail ⟨u, hu, by rwa [score_lift] at good⟩).elim
    have lower := le_ciInf scoreBound
    simp only [Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at *
    linarith

/-- The soundness direction of the approximate completeness equivalence. -/
theorem valid_of_approx_derivable (h : Hyper L Empty)
    (d : ∀ n : Nat, 0 < n → Derives (approximate h n)) : Valid h :=
  (valid_iff_approx h).2 (fun n hn M => (d n hn).sound M Empty.elim)

end Wei



