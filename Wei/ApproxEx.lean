import Wei.Renaming

/-! Wei, Lemma 4.8. The eigenvariable rule for repeated copies follows by
averaging two renamings, isolating one fresh occurrence at each step. -/
namespace Wei

variable {L : Language} {V : Type}

namespace ApproxEx

private theorem count_left [DecidableEq (Formula L V)] (s : Sequent L V)
    (n : Nat) (x : Formula L V) : (s.copies n).lhs.count x = n * s.lhs.count x := by
  induction n with
  | zero => simp [Sequent.copies]
  | succ n ih => simp only [Sequent.copies, Sequent.join, List.count_append, ih, Nat.succ_mul]; omega

private theorem count_right [DecidableEq (Formula L V)] (s : Sequent L V)
    (n : Nat) (x : Formula L V) : (s.copies n).rhs.count x = n * s.rhs.count x := by
  induction n with
  | zero => simp [Sequent.copies]
  | succ n ih => simp only [Sequent.copies, Sequent.join, List.count_append, ih, Nat.succ_mul]; omega

private def left (s : Sequent L V) (a : Formula L V) (n : Nat) : Sequent L V :=
  ⟨List.replicate n a ++ s.lhs, s.rhs⟩

private def right (s : Sequent L V) (a : Formula L V) (n : Nat) : Sequent L V :=
  ⟨s.lhs, List.replicate n a ++ s.rhs⟩

private theorem perm_iff {s t : Sequent L V} (h : Hyper L V) (pl : s.lhs.Perm t.lhs)
    (pr : s.rhs.Perm t.rhs) : Derives (s :: h) ↔ Derives (t :: h) :=
  ⟨fun d => .permute pl pr d, fun d => .permute pl.symm pr.symm d⟩

private theorem left_iff (s : Sequent L V) (a : Formula L V) (n : Nat) (h : Hyper L V) :
    Derives ((Sequent.mk (a :: s.lhs) s.rhs).approx n :: h) ↔
    Derives (left (s.approx n) a n :: h) := by
  classical
  apply perm_iff
  · apply List.perm_iff_count.mpr
    intro x
    simp only [left, Sequent.approx, List.count_cons, List.count_append, List.count_replicate,
      count_left, Nat.mul_add]
    split <;> simp <;> omega
  · apply List.perm_iff_count.mpr
    intro x
    simp only [left, Sequent.approx, count_right]

private theorem right_iff (s : Sequent L V) (a : Formula L V) (n : Nat) (h : Hyper L V) :
    Derives ((Sequent.mk s.lhs (a :: s.rhs)).approx n :: h) ↔
    Derives (right (s.approx n) a n :: h) := by
  classical
  apply perm_iff
  · apply List.perm_iff_count.mpr
    intro x
    simp only [right, Sequent.approx, List.count_cons, count_left]
  · apply List.perm_iff_count.mpr
    intro x
    simp only [right, Sequent.approx, List.count_cons, List.count_append, List.count_replicate,
      count_right, Nat.mul_add]
    split <;> simp <;> omega

/-- Average k copies of the first derivation with one of the second.
After division, exactly one occurrence of b remains. -/
private theorem isolate (s : Sequent L V) (h : Hyper L V) (a b : Formula L V) (k : Nat)
    (da : Derives (left s a (k+1) :: h)) (db : Derives (left s b (k+1) :: h)) :
    Derives (⟨b :: (left s a k).lhs,s.rhs⟩ :: h) := by
  classical
  cases k with
  | zero => exact db
  | succ k =>
    apply divide (k+1)
    refine .permute ?_ ?_ (.mix (multiply da k) db)
    · apply List.perm_iff_count.mpr
      intro x
      simp only [left, List.count_append, count_left, List.count_replicate,
        List.count_cons]
      split <;> split <;> simp [Nat.mul_add, Nat.add_mul] <;> omega
    · apply List.perm_iff_count.mpr
      intro x
      simp only [left, List.count_append, count_right, Nat.succ_mul]
      omega

private theorem lift_copies (s : Sequent L V) (n : Nat) :
    (s.copies n).liftVars = s.liftVars.copies n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Sequent.copies, Sequent.copies, ← ih]
    simp [Sequent.join, Sequent.liftVars]

private theorem lift_approx (s : Sequent L V) (n : Nat) :
    (s.approx n).liftVars = s.liftVars.approx n := by
  rw [Sequent.approx, Sequent.approx, ← lift_copies]
  rfl

private theorem left_many (s : Sequent L V) (a : Formula L (Option V))
    (h : Hyper L V) (n : Nat)
    (d : Derives (left s.liftVars a (n+1) :: h.map Sequent.liftVars)) :
    Derives (left s (.ex a) (n+1) :: h) := by
  induction n generalizing s with
  | zero => exact .exL s a h d
  | succ n ih =>
    let lift : V → Term L (Option V) := fun v => .var (some v)
    let old := a.subst (fun v => .var (some v))
    let fresh := a.subst (Term.liftSubst lift)
    have rename (σ : Option V → Term L (Option (Option V)))
        (eq : ∀ u : Sequent L V, u.liftVars.subst σ = u.liftVars.liftVars) :
        Derives (left s.liftVars.liftVars (a.subst σ) (n+2) ::
          (h.map Sequent.liftVars).map Sequent.liftVars) := by
      have sub := d.substitute σ
      have ctx : (h.map Sequent.liftVars).map (Sequent.subst σ) =
          (h.map Sequent.liftVars).map Sequent.liftVars := by
        simp only [List.map_map, Function.comp_def, eq]
      rw [List.map_cons, ctx] at sub
      rw [← eq s]
      simpa only [Sequent.subst, left, List.map_append, List.map_replicate] using sub
    have dOld := rename (fun v => .var (some v)) (by intro u; rfl)
    have dFresh := rename (Term.liftSubst lift) (Sequent.subst_liftVars lift)
    have single := isolate s.liftVars.liftVars _ old fresh (n+1) dOld dFresh
    have opened : Derives (⟨fresh :: (left s.liftVars a (n+1)).liftVars.lhs,
        (left s.liftVars a (n+1)).liftVars.rhs⟩ :: (h.map Sequent.liftVars).map Sequent.liftVars) := by
      simpa only [left, Sequent.liftVars, List.map_append, List.map_replicate, old] using single
    have closed := Derives.exL (left s.liftVars a (n+1)) fresh _ opened
    let extended : Sequent L V := ⟨.ex a :: s.lhs,s.rhs⟩
    have rest := ih extended (.permute List.perm_middle.symm (.refl _) closed)
    exact .permute List.perm_middle (.refl _) rest

private theorem right_many (s : Sequent L V) (a : Formula L (Option V))
    (t : Term L V) (h : Hyper L V) (n : Nat)
    (d : Derives (right s (a.inst t) n :: h)) :
    Derives (right s (.ex a) n :: h) := by
  induction n generalizing s with
  | zero => exact d
  | succ n ih =>
    have closed := Derives.exR (a := a) (t := t) (l := s.lhs)
      (r := (right s (a.inst t) n).rhs) (h := h) d
    let extended : Sequent L V := ⟨s.lhs,.ex a :: s.rhs⟩
    have rest := ih extended (.permute (.refl _) List.perm_middle.symm closed)
    exact .permute (.refl _) List.perm_middle rest

end ApproxEx

open ApproxEx

/-- Wei, Lemma 4.8. The additional variable in the premise is fresh in
the entire remaining hypersequent. -/
theorem approx_exL (s : Sequent L V) (a : Formula L (Option V)) (h : Hyper L V) (n : Nat)
    (d : Derives ((Sequent.mk (a :: s.liftVars.lhs) s.liftVars.rhs).approx n ::
      h.map Sequent.liftVars)) :
    Derives ((Sequent.mk (.ex a :: s.lhs) s.rhs).approx n :: h) := by
  cases n with
  | zero =>
    clear d
    have base : Derives (⟨[Formula.bot],[]⟩ :: h) := by
      induction h with
      | nil => exact .weakenL .empty
      | cons t ts ih => exact .exchange (.swap _ _ _) (.weaken ih)
    exact base
  | succ n =>
    apply (left_iff s _ _ _).mpr
    apply left_many (s.approx (n+1)) a h n
    rw [lift_approx]
    exact (left_iff s.liftVars _ _ _).mp d

/-- Wei, Lemma 4.8. The same witness term can be used repeatedly on the right. -/
theorem approx_exR (s : Sequent L V) (a : Formula L (Option V)) (t : Term L V)
    (h : Hyper L V) (n : Nat)
    (d : Derives ((Sequent.mk s.lhs (a.inst t :: s.rhs)).approx n :: h)) :
    Derives ((Sequent.mk s.lhs (.ex a :: s.rhs)).approx n :: h) := by
  apply (right_iff s _ _ _).mpr
  exact right_many _ a t _ _ ((right_iff s _ _ _).mp d)

end Wei
