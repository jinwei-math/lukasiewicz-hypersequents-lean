import Wei.Propositional
import Wei.Herbrand

namespace Wei.Herbrand
open Atomic

def GroundAtom.formula (a : GroundAtom L) : Formula L Empty := .atom a.symbol a.args

/-- Adjoin a dummy domain element. This also realizes propositional valuations
in signatures without a single closed term. -/
private noncomputable def onTuple (f : (Fin n → A) → B) (fallback : B)
    (xs : Fin n → Option A) : B := by
  classical
  exact if h : ∃ ys, xs = fun i => some (ys i) then f h.choose else fallback

private theorem onTuple_some (f : (Fin n → A) → B) (b : B) (ys : Fin n → A) :
    onTuple f b (fun i => some (ys i)) = f ys := by
  classical
  unfold onTuple
  split
  next h =>
    congr 1
    funext j
    exact Option.some.inj (congrFun h.choose_spec j).symm
  next h => exact (h ⟨ys,rfl⟩).elim

private noncomputable def realize (v : Valuation L) : Model L where
  Carrier := Option (Ground L)
  inhabited := ⟨none⟩
  func := fun f => onTuple (fun ts => some (Term.app f ts)) none
  pred := fun p => onTuple (fun ts => v ⟨_,p,ts⟩) ⟨0,by simp⟩

private theorem eval_realize (v : Valuation L) (t : Ground L) :
    t.eval (realize v) Empty.elim = some t := by
  induction t with
  | var x => exact x.elim
  | app f ts ih =>
    change onTuple (fun us => some (Term.app f us)) none (fun j => (ts j).eval (realize v) Empty.elim) = some (Term.app f ts)
    simp only [ih, onTuple_some]

private theorem atomic_realization (v : Valuation L) (a : GroundAtom L) :
    a.formula.eval (realize v) Empty.elim = (v a).val := by
  cases a with
  | mk n p args =>
    change (onTuple (fun us => v ⟨n,p,us⟩) (⟨0,by simp⟩ : Truth) (fun j => (args j).eval (realize v) Empty.elim)).val = _
    simp only [eval_realize, onTuple_some]

private theorem transfer (rows : List (Row (GroundAtom L)))
    (valid : Valid (rows.map (Row.toSequent GroundAtom.formula))) :
    Valid (rows.map (Row.toSequent Atomic.letter)) := by
  intro M
  let v : Valuation L := fun a => M.pred (n := 0) a Fin.elim0
  obtain ⟨_,hs,small⟩ := valid (realize v)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  refine ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,?_⟩
  have side (xs : List (Atom (GroundAtom L))) :
      ((xs.map (Atomic.formula GroundAtom.formula)).map (Formula.eval (realize v) Empty.elim)).sum =
      ((xs.map (Atomic.formula Atomic.letter)).map (Formula.eval M Empty.elim)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_left_inj]
      cases x with
      | none => rfl
      | some a =>
        apply (atomic_realization v a).trans
        change (M.pred (n := 0) a Fin.elim0).val = (M.pred (n := 0) a _).val
        congr 2
        funext j
        exact Fin.elim0 j
  change _ - _ ≤ 0 at small ⊢
  exact (congrArg₂ (· - ·) (side r.right) (side r.left)) ▸ small

/-- Quantifier-free completeness over the original first-order signature.
Syntactically distinct ground atoms may be assigned independent values in
the model used for the propositional reduction. -/
theorem ground_complete (h : Hyper L Empty)
    (q : ∀ s ∈ h, ∀ f ∈ s.lhs ++ s.rhs, QuantifierFree f) : Valid h → Derives h := by
  apply Propositional.complete_from_atoms GroundAtom.formula (fun _ _ _ e => by cases e)
    (fun rows valid => hyper_substitute _ rows (transfer rows valid))
  have lift {f : Formula L Empty} (p : QuantifierFree f) :
      Propositional.Built GroundAtom.formula f := by
    induction p with
    | atom p args => exact Propositional.Built.letter (i := GroundAtom.formula) (⟨_,p,args⟩ : GroundAtom L)
    | bot => exact .bot
    | imp _ _ ha hb => exact .imp ha hb
  exact fun s hs => ⟨fun f hf => lift (q s hs f (by simp [hf])),
    fun f hf => lift (q s hs f (by simp [hf]))⟩

private theorem QuantifierFree.substitute (σ : V → Term L W) (p : QuantifierFree f) :
    QuantifierFree (f.subst σ) := by
  induction p with
  | atom p args => exact .atom _ _
  | bot => exact .bot
  | imp _ _ ha hb => exact .imp ha hb

private theorem copies_free (s : Sequent L V) (q : ∀ f ∈ s.lhs ++ s.rhs, QuantifierFree f)
    (n : Nat) : ∀ f ∈ (s.copies n).lhs ++ (s.copies n).rhs, QuantifierFree f := by
  induction n with
  | zero => simp [Sequent.copies]
  | succ n ih =>
    simp only [Sequent.copies, Sequent.join, List.mem_append] at *
    grind

/-- Derivable ground leaf instances for every simultaneous choice of leaves,
assuming the semantic estimate of Lemma 4.4 at the leaf level. -/
theorem derive_leaves [Nonempty (Ground L)] (family : List (Hyper L V))
    (q : FreeFamily family)
    (bounds : ∀ (M : Model L) (k : Nat), 0 < k → ∀ δ : ℝ, 0 < δ →
      ∃ ρ : V → M.Carrier, ∀ h ∈ family, ∃ s ∈ approximate h k, s.score M ρ < δ)
    (n : Nat) (positive : 0 < n) :
    ∃ w : Finset (V → Ground L), w.Nonempty ∧
      ∀ choose : (V → Ground L) → Hyper L V, (∀ σ ∈ w, choose σ ∈ family) →
        Derives (w.toList.flatMap (fun σ => approximate ((choose σ).map (instantiate σ)) n)) := by
  obtain ⟨w,hn,valid⟩ := approximate_leaves family q (unscale_leaf_bounds family bounds) n positive
  refine ⟨w,hn,fun choose member => ground_complete _ ?_ (valid choose member)⟩
  intro s hs
  obtain ⟨σ,hσ,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨_,hinst,rfl⟩ := List.mem_map.mp (show s ∈ ((choose σ).map (instantiate σ)).map (fun u => u.approx n) from hs)
  obtain ⟨s,hs0,rfl⟩ := List.mem_map.mp hinst
  have base : ∀ a ∈ (instantiate σ s).lhs ++ (instantiate σ s).rhs, QuantifierFree a := by
    intro a ha
    change a ∈ s.lhs.map _ ++ s.rhs.map _ at ha
    rw [← List.map_append] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (q _ (member σ (by simpa using hσ)) _ hs0 _ hb).substitute σ
  have copied := copies_free _ base n
  simp only [Sequent.approx, List.mem_append, List.mem_cons] at *
  grind [QuantifierFree.bot]

end Wei.Herbrand
