import Wei.Ground

namespace Wei.Search

/-- A common assignment must work for every branch on the level. The
component witnessing the strict bound can depend on the branch. -/
def Below (M : Model L) (ρ : V → M.Carrier) (h : Hyper L V) (ε : ℝ) :=
  ∃ s ∈ h, s.score M ρ < ε

def LevelBound (family : List (Hyper L V)) :=
  ∀ (M : Model L) (ε : ℝ), 0 < ε → ∃ ρ : V → M.Carrier, ∀ h ∈ family, Below M ρ h ε

private theorem below_cons (M : Model L) (ρ : V → M.Carrier) (s : Sequent L V) (h : Hyper L V)
    (ε : ℝ) : Below M ρ (s :: h) ε ↔ s.score M ρ < ε ∨ Below M ρ h ε := by simp [Below]

private theorem instance_le (M : Model L) (ρ : V → M.Carrier) (a : Formula L (Option V))
    (t : Term L V) : (Formula.ex a).eval M ρ ≤ (a.inst t).eval M ρ := by
  let f := fun m => a.eval M (fun v => v.elim m ρ)
  have lb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨m,rfl⟩; exact (a.eval_mem ..).1⟩
  have hh := ciInf_le lb (t.eval M ρ)
  unfold Formula.inst
  rw [Formula.eval_subst]
  convert hh using 2
  congr 1
  funext v
  cases v <;> rfl

/-- In a step that introduces no free variable, each child may choose either
right-implication premise, split a left implication, instantiate a left
existential, or leave its parent unchanged. Components can be rearranged. -/
inductive Local {L : Language} {V : Type} : Hyper L V → Hyper L V → Prop
  | exchange (p : h.Perm g) : Local h g
  | permute (p : l.Perm l') (q : r.Perm r') : Local (⟨l,r⟩ :: h) (⟨l',r'⟩ :: h)
  | impL : Local (⟨.imp a b :: l,r⟩ :: h) (⟨b :: l,a :: r⟩ :: ⟨l,r⟩ :: h)
  | impR₁ : Local (⟨l,.imp a b :: r⟩ :: h) (⟨a :: l,b :: r⟩ :: h)
  | impR₂ : Local (⟨l,.imp a b :: r⟩ :: h) (⟨l,r⟩ :: h)
  | exL (t : Term L V) : Local (⟨.ex a :: l,r⟩ :: h) (⟨a.inst t :: l,r⟩ :: h)

private theorem local_bound {parent child : Hyper L V} (step : Local parent child) (M : Model L) (ρ : V → M.Carrier)
    (ε : ℝ) (good : Below M ρ parent ε) : Below M ρ child ε := by
  cases step with
  | exchange p =>
    obtain ⟨s,hs,small⟩ := good
    exact ⟨s,p.mem_iff.mp hs,small⟩
  | permute p q =>
    simpa [Below, Sequent.score, (p.map _).sum_eq, (q.map _).sum_eq] using good
  | impL | impR₁ | impR₂ =>
    simp only [below_cons, Sequent.score, List.map_cons, List.sum_cons, Formula.eval] at *
    grind
  | exL t =>
    rename_i a _ _ _
    have bound := instance_le M ρ a t
    simp only [below_cons, Sequent.score, List.map_cons, List.sum_cons] at *
    grind

/-- Right-existential steps share a body and add one fresh variable across
the whole level. Branches without that occurrence only lift their contexts. -/
inductive Fresh (a : Formula L (Option V)) : Hyper L V → Hyper L (Option V) → Prop
  | skip (h) : Fresh a h (h.map Sequent.liftVars)
  | openRight (s : Sequent L V) (h : Hyper L V) :
      Fresh a (⟨s.lhs,.ex a :: s.rhs⟩ :: h)
        (⟨s.liftVars.lhs,a :: s.liftVars.rhs⟩ :: h.map Sequent.liftVars)

private theorem lifted (M : Model L) (ρ : V → M.Carrier) (m) (s : Sequent L V) :
    s.liftVars.score M (fun v => v.elim m ρ) = s.score M ρ := by
  simp [Sequent.score, Sequent.liftVars, List.map_map, Function.comp_def,
    Formula.eval_subst, Term.eval]

private theorem liftBelow {M : Model L} {ρ : V → M.Carrier} {h : Hyper L V} (good : Below M ρ h δ) (m) :
    Below M (fun v => v.elim m ρ) (h.map Sequent.liftVars) δ := by
  obtain ⟨s,hs,small⟩ := good
  exact ⟨s.liftVars,List.mem_map.mpr ⟨s,hs,rfl⟩,by rwa [lifted]⟩

theorem fresh_bound {family : List (Hyper L V)} {children : List (Hyper L (Option V))} (base : LevelBound family) (a : Formula L (Option V))
    (related : ∀ h ∈ children, ∃ g ∈ family, Fresh a g h) : LevelBound children := by
  intro M ε positive
  obtain ⟨ρ,all⟩ := base M (ε/2) (half_pos positive)
  let f := fun m => a.eval M (fun v => v.elim m ρ)
  have near : ∃ m, f m < (Formula.ex a).eval M ρ + ε/2 := by
    by_contra! lower
    have hh := le_ciInf lower
    change (Formula.ex a).eval M ρ + ε/2 ≤ (Formula.ex a).eval M ρ at hh
    linarith
  obtain ⟨m,hm⟩ := near
  refine ⟨fun v => v.elim m ρ,fun h hh => ?_⟩
  obtain ⟨g,hg,step⟩ := related h hh
  have good := all g hg
  have widen {t : Hyper L V} (ok : Below M ρ t (ε/2)) :
      Below M (fun v => v.elim m ρ) (t.map Sequent.liftVars) ε := by
    obtain ⟨s,hs,small⟩ := liftBelow ok m
    exact ⟨s,hs,by linarith⟩
  cases step with
  | skip => exact widen good
  | openRight s tail =>
    rw [below_cons] at good ⊢
    rcases good with good | good
    · left
      have eq := lifted M ρ m s
      simp only [Sequent.score, List.map_cons, List.sum_cons] at good eq ⊢
      dsimp only [f] at hm
      linarith
    · exact .inr (widen good)

/-- Semantic invariant for levels reached by the synchronized search rules.
The constructors describe level transitions; they do not choose a search
order or impose the syntactic conditions needed for reconstruction. -/
inductive Reachable {L : Language} : {V : Type} → List (Hyper L V) → Prop
  | root (h : Hyper L Empty) (valid : Valid h) : Reachable [h]
  | localStep : Reachable family → (∀ h ∈ children, ∃ g ∈ family, Local g h) → Reachable children
  | freshStep (a : Formula L (Option V)) : Reachable family →
      (∀ h ∈ children, ∃ g ∈ family, Fresh a g h) → Reachable children

theorem level_bound (tree : Reachable family) : LevelBound family := by
  induction tree with
  | root h valid =>
    intro M ε pos
    obtain ⟨s,hs,small⟩ := valid M
    exact ⟨Empty.elim,by intro g hg; obtain rfl := List.mem_singleton.mp hg; exact ⟨s,hs,small.trans_lt pos⟩⟩
  | localStep _ relation ih =>
    intro M ε pos
    obtain ⟨ρ,good⟩ := ih M ε pos
    refine ⟨ρ,fun h hh => ?_⟩
    obtain ⟨g,hg,step⟩ := relation h hh
    exact local_bound step M ρ ε (good g hg)
  | freshStep a _ relation ih => exact fresh_bound ih a relation

/-- Every reachable quantifier-free level admits a finite family of ground
witnesses with derivations for all choices of leaves. -/
theorem derive_reachable_leaves [Nonempty (Herbrand.Ground L)] {family : List (Hyper L V)}
    (reached : Reachable family) (free : Herbrand.FreeFamily family) (n : Nat) (hn : 0 < n) :
    ∃ w : Finset (V → Herbrand.Ground L), w.Nonempty ∧
      ∀ choose : (V → Herbrand.Ground L) → Hyper L V, (∀ σ ∈ w, choose σ ∈ family) →
        Derives (w.toList.flatMap (fun σ => approximate ((choose σ).map (Herbrand.instantiate σ)) n)) := by
  apply Herbrand.derive_leaves family free _ n hn
  intro M k hk δ hδ
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨ρ,all⟩ := level_bound reached M (1 / k) (one_div_pos.mpr pos)
  refine ⟨ρ,fun h hh => ?_⟩
  obtain ⟨s,hs,small⟩ := all h hh
  refine ⟨s.approx k,List.mem_map.mpr ⟨s,hs,rfl⟩,?_⟩
  rw [Sequent.score_approx]
  have lt := (lt_div_iff₀ pos).mp small
  linarith only [lt,hδ]

end Wei.Search
