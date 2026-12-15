import Wei.Calculus

/-! Capture-avoiding substitution under the two existential rules. -/
namespace Wei

variable {L : Language} {U V W : Type}

def Term.liftSubst (σ : V → Term L W) : Option V → Term L (Option W)
  | none => .var none
  | some v => (σ v).subst (fun w => .var (some w))

theorem Term.subst_comp (σ : U → Term L V) (τ : V → Term L W) (t : Term L U) :
    (t.subst σ).subst τ = t.subst (fun u => (σ u).subst τ) := by
  induction t with
  | var => rfl
  | app f args ih => simp only [subst, ih]

theorem Term.liftSubst_comp (σ : U → Term L V) (τ : V → Term L W) :
    (fun u => (liftSubst σ u).subst (liftSubst τ)) =
    liftSubst (fun u => (σ u).subst τ) := by
  funext u
  cases u with
  | none => rfl
  | some u =>
    simp only [liftSubst, subst_comp]
    rfl

theorem Formula.subst_ex (σ : V → Term L W) (a : Formula L (Option V)) :
    (Formula.ex a).subst σ = .ex (a.subst (Term.liftSubst σ)) := rfl

theorem Formula.subst_comp (σ : U → Term L V) (τ : V → Term L W) (a : Formula L U) :
    (a.subst σ).subst τ = a.subst (fun u => (σ u).subst τ) := by
  induction a generalizing V W with
  | atom => simp only [subst, Term.subst_comp]
  | bot => rfl
  | imp a b ha hb => simp only [subst, ha, hb]
  | ex a ih => rw [subst_ex, subst_ex, subst_ex, ih, Term.liftSubst_comp]

theorem Term.subst_var (t : Term L V) : t.subst Term.var = t := by
  induction t with
  | var => rfl
  | app f args ih => simp only [subst, ih]

theorem Formula.subst_var (a : Formula L V) : a.subst Term.var = a := by
  induction a with
  | atom => simp only [subst, Term.subst_var]
  | bot => rfl
  | imp a b ha hb => simp only [subst, ha, hb]
  | @ex V a ih =>
    have eq : Term.liftSubst (L := L) (V := V) Term.var = Term.var := by
      funext v
      cases v <;> rfl
    rw [subst_ex, eq, ih]

theorem Formula.subst_inst (σ : V → Term L W) (a : Formula L (Option V)) (t : Term L V) :
    (a.inst t).subst σ = (a.subst (Term.liftSubst σ)).inst (t.subst σ) := by
  unfold inst
  rw [subst_comp, subst_comp]
  congr 1
  funext v
  cases v with
  | none => rfl
  | some v =>
    simp only [Term.liftSubst, Term.subst_comp]
    exact (Term.subst_var (σ v)).symm

def Sequent.subst (σ : V → Term L W) (s : Sequent L V) : Sequent L W :=
  ⟨s.lhs.map (Formula.subst σ), s.rhs.map (Formula.subst σ)⟩

theorem Sequent.subst_liftVars (σ : V → Term L W) (s : Sequent L V) :
    s.liftVars.subst (Term.liftSubst σ) = (s.subst σ).liftVars := by
  simp only [liftVars, subst, List.map_map, Function.comp_def, Formula.subst_comp]
  rfl

theorem Sequent.subst_join (σ : V → Term L W) (s t : Sequent L V) :
    (s.join t).subst σ = (s.subst σ).join (t.subst σ) := by
  simp [join, subst]

/-- Every derivation is closed under simultaneous substitution. The fresh
variable for a left existential stays separate from the images of σ. -/
theorem Derives.substitute {h : Hyper L V} (σ : V → Term L W) (d : Derives h) :
    Derives (h.map (Sequent.subst σ)) := by
  induction d generalizing W with
  | id => exact .id _
  | empty => exact .empty
  | bottom => exact .bottom _
  | exchange p _ ih => exact .exchange (p.map _) (ih σ)
  | permute p q _ ih => exact .permute (p.map _) (q.map _) (ih σ)
  | contract _ ih => exact .contract (ih σ)
  | weaken _ ih => exact .weaken (ih σ)
  | split _ ih =>
    specialize ih σ
    rw [List.map_cons, Sequent.subst_join] at ih
    exact .split ih
  | mix _ _ ih₁ ih₂ =>
    rw [List.map_cons, Sequent.subst_join]
    exact .mix (ih₁ σ) (ih₂ σ)
  | weakenL _ ih => exact .weakenL (ih σ)
  | impL _ ih => exact .impL (ih σ)
  | impR _ _ ih₁ ih₂ => exact .impR (ih₁ σ) (ih₂ σ)
  | exR _ ih =>
    specialize ih σ
    simp only [List.map_cons, Sequent.subst, Formula.subst_inst] at ih
    exact .exR ih
  | exL s a h _ ih =>
    apply Derives.exL (s.subst σ) (a.subst (Term.liftSubst σ)) (h.map (Sequent.subst σ))
    specialize ih (Term.liftSubst σ)
    have eq : (h.map Sequent.liftVars).map (Sequent.subst (Term.liftSubst σ)) =
        (h.map (Sequent.subst σ)).map Sequent.liftVars := by
      simp only [List.map_map, Function.comp_def, Sequent.subst_liftVars]
    rw [List.map_cons, eq] at ih
    have e := Sequent.subst_liftVars σ s
    rw [← e]
    exact ih

end Wei
