import Wei.Soundness
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

namespace Wei.Herbrand

abbrev Ground (L : Language) := Term L Empty
abbrev Truth := Set.Icc (0 : ℝ) 1

structure GroundAtom (L : Language) where
  arity : Nat
  symbol : L.pred arity
  args : Fin arity → Ground L

abbrev Valuation (L : Language) := GroundAtom L → Truth

def termModel [Nonempty (Ground L)] (v : Valuation L) : Model L where
  Carrier := Ground L
  inhabited := inferInstance
  func := Term.app
  pred := fun {n} p args => v ⟨n,p,args⟩

def induced (M : Model L) (a : GroundAtom L) : Truth :=
  M.pred a.symbol (fun i => (a.args i).eval M Empty.elim)

inductive QuantifierFree {L : Language} {V : Type} : Formula L V → Prop
  | atom (p : L.pred n) (args : Fin n → Term L V) : QuantifierFree (.atom p args)
  | bot : QuantifierFree .bot
  | imp : QuantifierFree a → QuantifierFree b → QuantifierFree (.imp a b)

def FreeFamily (family : List (Hyper L V)) : Prop :=
  ∀ h ∈ family, ∀ s ∈ h, ∀ a ∈ s.lhs ++ s.rhs, QuantifierFree a

private theorem term_eq [Nonempty (Ground L)] (v : Valuation L) (σ : V → Ground L)
    (t : Term L V) : t.eval (termModel v) σ = t.subst σ := by
  induction t with
  | var => rfl
  | app f args ih => exact congrArg (Term.app f) (funext ih)

private theorem continuous_eval [Nonempty (Ground L)] (σ : V → Ground L) (qa : QuantifierFree a) :
    Continuous (fun v : Valuation L => a.eval (termModel v) σ) := by
  induction qa with
  | atom p args =>
    change Continuous (fun v : Valuation L => (v ⟨_,p,fun i => (args i).eval (termModel v) σ⟩).val)
    simp only [term_eq]
    have coord : Continuous (fun v : Valuation L => v ⟨_,p,fun i => (args i).subst σ⟩) :=
      continuous_apply _
    exact coord.subtype_val
  | bot => exact continuous_const
  | imp _ _ ha hb => exact (hb.sub ha).max continuous_const

private theorem eval_induced [Nonempty (Ground L)] (M : Model L) (σ : V → Ground L)
    (qa : QuantifierFree a) :
    a.eval (termModel (induced M)) σ = (a.subst σ).eval M Empty.elim := by
  induction qa with
  | atom p args =>
    change (M.pred p (fun i => ((args i).eval (termModel (induced M)) σ).eval M Empty.elim)).val = _
    simp only [term_eq, Formula.eval, Formula.subst]
  | bot => rfl
  | imp _ _ ha hb => simp only [Formula.eval, Formula.subst, ha, hb]

def instantiate (σ : V → Ground L) (s : Sequent L V) : Sequent L Empty :=
  ⟨s.lhs.map (Formula.subst σ), s.rhs.map (Formula.subst σ)⟩

private theorem continuous_score [Nonempty (Ground L)] (σ : V → Ground L) (s : Sequent L V)
    (q : ∀ a ∈ s.lhs ++ s.rhs, QuantifierFree a) :
    Continuous (fun v : Valuation L => s.score (termModel v) σ) := by
  have side (xs : List (Formula L V)) (ok : ∀ a ∈ xs, QuantifierFree a) :
      Continuous (fun v : Valuation L => (xs.map (Formula.eval (termModel v) σ)).sum) := by
    induction xs with
    | nil => exact continuous_const
    | cons a xs ih =>
      exact (continuous_eval σ (ok a (by simp))).add (ih (fun a ha => ok a (by simp [ha])))
  exact (side _ (fun a ha => q a (by simp [ha]))).sub (side _ (fun a ha => q a (by simp [ha])))

private theorem score_induced [Nonempty (Ground L)] (M : Model L) (σ : V → Ground L)
    (s : Sequent L V) (q : ∀ a ∈ s.lhs ++ s.rhs, QuantifierFree a) :
    s.score (termModel (induced M)) σ = (instantiate σ s).score M Empty.elim := by
  have side (xs : List (Formula L V)) (ok : ∀ a ∈ xs, QuantifierFree a) :
      (xs.map (Formula.eval (termModel (induced M)) σ)).sum =
        ((xs.map (Formula.subst σ)).map (Formula.eval M Empty.elim)).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [eval_induced M σ (ok a (by simp)), ih (fun a ha => ok a (by simp [ha]))]
  exact congrArg₂ (· - ·) (side _ (fun a ha => q a (by simp [ha])))
    (side _ (fun a ha => q a (by simp [ha])))

/-- One finite set of substitutions works in every structure at the given
strict threshold. At a fixed model, the same substitution works for every
hypersequent in the family. -/
theorem finite_witnesses [Nonempty (Ground L)] (family : List (Hyper L V))
    (q : FreeFamily family) (threshold : ℝ)
    (possible : ∀ M : Model L, ∃ ρ : V → M.Carrier,
      ∀ h ∈ family, ∃ s ∈ h, s.score M ρ < threshold) :
    ∃ witnesses : Finset (V → Ground L), ∀ M : Model L, ∃ σ ∈ witnesses,
      ∀ h ∈ family, ∃ s ∈ h, (instantiate σ s).score M Empty.elim < threshold := by
  classical
  let U := fun (σ : V → Ground L) => {v : Valuation L |
    ∀ h ∈ family, ∃ s ∈ h, s.score (termModel v) σ < threshold}
  have openU (σ) : IsOpen (U σ) := by
    have single (h : Hyper L V) (hh : h ∈ family) :
        IsOpen {v : Valuation L | ∃ s ∈ h, s.score (termModel v) σ < threshold} := by
      convert isOpen_iUnion (fun s : {s // s ∈ h} =>
        isOpen_lt (continuous_score σ s.val (q h hh s.val s.property)) (continuous_const (y := threshold))) using 1
      ext v
      simp
    have eqSet : U σ = ⋂ h ∈ family.toFinset,
        {v : Valuation L | ∃ s ∈ h, s.score (termModel v) σ < threshold} := by ext v; simp [U]
    rw [eqSet]
    exact family.toFinset.finite_toSet.isOpen_biInter (fun h hh => single h (by simpa using hh))
  have covers : Set.univ ⊆ ⋃ σ, U σ := by
    intro v _
    obtain ⟨σ,good⟩ := possible (termModel v)
    exact Set.mem_iUnion.mpr ⟨σ,good⟩
  obtain ⟨w, hw⟩ := isCompact_univ.elim_finite_subcover U openU covers
  refine ⟨w, fun M => ?_⟩
  obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp (hw (Set.mem_univ (induced M)))
  obtain ⟨mem,good⟩ := Set.mem_iUnion.mp hσ
  refine ⟨σ,mem, fun h hh => ?_⟩
  obtain ⟨s,hs,small⟩ := good h hh
  exact ⟨s,hs,by rwa [← score_induced M σ s (q h hh s hs)]⟩

/-- Uniform-error form of the approximate Herbrand bound. The common bound
lies strictly below the requested threshold even after taking a supremum
over structures. -/
theorem uniform_witnesses [Nonempty (Ground L)] (family : List (Hyper L V))
    (q : FreeFamily family) (d ε : ℝ) (positive : 0 < ε)
    (possible : ∀ (M : Model L) (δ : ℝ), 0 < δ → ∃ ρ : V → M.Carrier,
      ∀ h ∈ family, ∃ s ∈ h, s.score M ρ < d + δ) :
    ∃ (bound : ℝ) (w : Finset (V → Ground L)), bound < d + ε ∧
      ∀ M : Model L, ∃ σ ∈ w, ∀ h ∈ family, ∃ s ∈ h,
        (instantiate σ s).score M Empty.elim ≤ bound := by
  obtain ⟨w,good⟩ := finite_witnesses family q (d + ε/2)
    (fun M => possible M _ (half_pos positive))
  refine ⟨d + ε/2,w,by linarith,fun M => ?_⟩
  obtain ⟨σ,mem,all⟩ := good M
  refine ⟨σ,mem,fun h hh => ?_⟩
  obtain ⟨s,hs,small⟩ := all h hh
  exact ⟨s,hs,small.le⟩

/-- The witness consequence of Theorem 4.5 used for the leaves of the
Skolemization tree. Any choice of one leaf per witness gives a valid
concatenation of approximated ground instances. -/
theorem approximate_leaves [Nonempty (Ground L)] (family : List (Hyper L V))
    (q : FreeFamily family)
    (possible : ∀ (M : Model L) (ε : ℝ), 0 < ε → ∃ ρ : V → M.Carrier,
      ∀ h ∈ family, ∃ s ∈ h, s.score M ρ < ε) (n : Nat) (hn : 0 < n) :
    ∃ w : Finset (V → Ground L), w.Nonempty ∧
      ∀ choose : (V → Ground L) → Hyper L V, (∀ σ ∈ w, choose σ ∈ family) →
        Valid (w.toList.flatMap (fun σ => approximate ((choose σ).map (instantiate σ)) n)) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨w, hw⟩ := finite_witnesses family q (1 / n) (fun M => possible M _ (one_div_pos.mpr pos))
  let v : Valuation L := fun _ => ⟨0, by simp⟩
  obtain ⟨σ,hσ,_⟩ := hw (termModel v)
  refine ⟨w,⟨σ,hσ⟩,fun choose member M => ?_⟩
  obtain ⟨τ,hτ,good⟩ := hw M
  obtain ⟨s,hs,small⟩ := good (choose τ) (member τ hτ)
  refine ⟨(instantiate τ s).approx n, List.mem_flatMap.mpr ⟨τ,by simpa using hτ,?_⟩,?_⟩
  · exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,rfl⟩
  · rw [Sequent.score_approx]
    have := (lt_div_iff₀ pos).mp small
    linarith only [this]

/-- Convert the strict-threshold formulation of Lemma 4.4 on approximated
leaves to the hypothesis on unscaled scores used by approximate_leaves. -/
theorem unscale_leaf_bounds (family : List (Hyper L V))
    (bounds : ∀ (M : Model L) (k : Nat), 0 < k → ∀ δ : ℝ, 0 < δ →
      ∃ ρ : V → M.Carrier, ∀ h ∈ family, ∃ s ∈ approximate h k, s.score M ρ < δ)
    (M : Model L) (ε : ℝ) (positive : 0 < ε) :
    ∃ ρ : V → M.Carrier, ∀ h ∈ family, ∃ s ∈ h, s.score M ρ < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / ε)
  have large := (div_lt_iff₀ positive).mp hk
  have pos : 0 < (k : ℝ) := lt_trans (div_pos (by norm_num) positive) hk
  obtain ⟨ρ,all⟩ := bounds M k (by exact_mod_cast pos) 1 zero_lt_one
  refine ⟨ρ,fun h hh => ?_⟩
  obtain ⟨_,hs,small⟩ := all h hh
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp (show _ ∈ h.map (fun s => s.approx k) from hs)
  rw [Sequent.score_approx] at small
  exact ⟨s,mem,lt_of_mul_lt_mul_left (by linarith only [large,small] :
    (k : ℝ) * s.score M ρ < k * ε) pos.le⟩

end Wei.Herbrand




