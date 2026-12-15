import Wei.Original

/-! Corollary 4.16. We use zero for truth, as in Definition 2.3.
The proof that the sequent approximations imply the formula approximations
uses only the finite rules. -/
namespace Wei.Formula
variable {L : Language} {V : Type}

def neg (a : Formula L V) := a.imp .bot
def oplus (a b : Formula L V) := a.neg.imp b
def odot (a b : Formula L V) := (a.neg.oplus b.neg).neg

def power (a : Formula L V) : Nat → Formula L V
  | 0 => neg .bot
  | n+1 => a.odot (a.power n)

def goal (a : Formula L V) : Hyper L V := [⟨[],[a]⟩]

private theorem leftNeg {a : Formula L V} {l r : List (Formula L V)}
    (d : Derives [⟨l,a :: r⟩]) : Derives [⟨a.neg :: l,.bot :: r⟩] := by
  have mixed := Derives.mix (Derives.id .bot) d
  apply Derives.impL
  exact .exchange (.swap _ _ _) (.weaken (.permute (.refl _) (.swap _ _ _) mixed))

private theorem doubleNeg {a : Formula L V} {l r : List (Formula L V)}
    (d : Derives [⟨l,a :: r⟩]) (base : Derives [⟨l,r⟩]) :
    Derives [⟨l,a.neg.neg :: r⟩] := .impR (leftNeg d) base

private theorem productRight {a b : Formula L V} {l r : List (Formula L V)}
    (full : Derives [⟨l,a :: b :: r⟩]) (part : Derives [⟨l,b :: r⟩])
    (base : Derives [⟨l,r⟩]) : Derives [⟨l,a.odot b :: r⟩] := by
  have first : Derives [⟨l,b :: a.neg.neg :: r⟩] :=
    .permute (.refl _) (.swap _ _ _) (doubleNeg full part)
  have second : Derives [⟨b.neg :: l,a.neg.neg :: .bot :: r⟩] :=
    .permute (.refl _) (.swap _ _ _) (leftNeg first)
  exact .impR (.impL (.exchange (.swap _ _ _) (.weaken second))) base

private theorem copies_singleton (a : Formula L V) (n : Nat) :
    (Sequent.mk [] [a]).copies n = ⟨[],List.replicate n a⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Sequent.copies,ih,List.replicate_succ]; rfl

theorem formula_of_sequents (a : Formula L V)
    (proofs : ∀ n : Nat, 0 < n → Derives (approximate (goal a) n)) (n : Nat) :
    Derives (goal (a.oplus (a.power n))) := by
  have copies (m : Nat) : Derives [⟨[.bot],List.replicate m a⟩] := by
    cases m with
    | zero => exact .weakenL .empty
    | succ k =>
      have d := proofs (k+1) (Nat.zero_lt_succ _)
      simpa only [approximate,goal,List.map_cons,List.map_nil,Sequent.approx,copies_singleton] using d
  have powers (k m : Nat) : Derives [⟨[.bot],a.power k :: List.replicate m a⟩] := by
    induction k generalizing m with
    | zero => exact .impR (.mix (.id .bot) (copies m)) (copies m)
    | succ k ih =>
      apply productRight _ (ih m) (copies m)
      have more := ih (m+1)
      rw [List.replicate_succ] at more
      exact .permute (.refl _) (.swap _ _ _) more
  have both : Derives [⟨[.bot],[a,a.power n]⟩] := .permute (.refl _) (.swap _ _ _) (powers n 1)
  exact .impR (.impL (.exchange (.swap _ _ _) (.weaken both))) .empty

theorem eval_power (a : Formula L V) (M : Model L) (ρ : V → M.Carrier) (n : Nat) :
    (a.power n).eval M ρ = min 1 (n * a.eval M ρ) := by
  induction n with
  | zero => simp [power,neg,eval]
  | succ n ih =>
    obtain ⟨lo,hi⟩ := a.eval_mem M ρ
    obtain ⟨plo,phi⟩ := (a.power n).eval_mem M ρ
    simp only [power,odot,oplus,neg,eval]
    rw [Nat.cast_add_one,add_mul,one_mul]
    grind

theorem zero_of_formula_proofs (a : Formula L V) (M : Model L) (ρ : V → M.Carrier)
    (proofs : ∀ n : Nat, Derives (goal (a.oplus (a.power n)))) : a.eval M ρ = 0 := by
  obtain ⟨lo,hi⟩ := a.eval_mem M ρ
  by_contra ne
  have pos := lt_of_le_of_ne lo (Ne.symm ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / a.eval M ρ)
  have large := (div_lt_iff₀ pos).mp hn
  have valid := (proofs n).sound M ρ
  simp [goal,Holds,Sequent.score,oplus,neg,eval,eval_power,min_eq_left large.le] at valid
  grind

/-- Validity is equivalent to all finite sequent approximations and to
all formula approximations. The parameter is unused in the conclusion. -/
theorem corollary_4_16 (a : Formula L Empty) :
    let b := a.subst (fun x => Term.var (some x))
    ((∀ M : Model L, a.eval M Empty.elim = 0) ↔
      ∀ n : Nat, 0 < n → Derives (approximate (goal b) n)) ∧
    ((∀ M : Model L, a.eval M Empty.elim = 0) ↔
      ∀ n : Nat, Derives (goal (b.oplus (b.power n)))) := by
  intro b
  have first : (∀ M : Model L, a.eval M Empty.elim = 0) ↔
      ∀ n : Nat, 0 < n → Derives (approximate (goal b) n) := by
    change _ ↔ ∀ n : Nat, 0 < n → Derives (approximate ((goal a).map Sequent.liftVars) n)
    rw [← Reconstruction.valid_iff_approx_with_parameter]
    simp [Valid,Holds,goal,Sequent.score]
    exact forall_congr' (fun M => ⟨fun h => h.le,fun h => le_antisymm h (a.eval_mem ..).1⟩)
  refine ⟨first,fun valid => formula_of_sequents b (first.mp valid),fun d M => ?_⟩
  let ρ : Option Empty → M.Carrier := fun _ => Classical.choice M.inhabited
  have zero := zero_of_formula_proofs b M ρ d
  unfold b at zero
  rw [eval_subst] at zero
  have eq : (fun x : Empty => ρ (some x)) = Empty.elim := by funext x; exact x.elim
  simpa only [Term.eval,eq] using zero

/-- For signatures with a ground term, both equivalences hold in the
empty variable context itself. -/
theorem corollary_4_16_closed [Nonempty (Term L Empty)] (a : Formula L Empty) :
    ((∀ M : Model L, a.eval M Empty.elim = 0) ↔
      ∀ n : Nat, 0 < n → Derives (approximate (goal a) n)) ∧
    ((∀ M : Model L, a.eval M Empty.elim = 0) ↔
      ∀ n : Nat, Derives (goal (a.oplus (a.power n)))) := by
  have first : (∀ M : Model L, a.eval M Empty.elim = 0) ↔
      ∀ n : Nat, 0 < n → Derives (approximate (goal a) n) := by
    rw [← Reconstruction.valid_iff_approx_derivable]
    simp [Valid,Holds,goal,Sequent.score]
    exact forall_congr' (fun M => ⟨fun h => h.le,fun h => le_antisymm h (a.eval_mem ..).1⟩)
  exact ⟨first,fun valid => formula_of_sequents a (first.mp valid),
    fun proofs M => zero_of_formula_proofs a M Empty.elim proofs⟩

end Wei.Formula
