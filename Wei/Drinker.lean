import Wei.Original

/-! Section 4, Example 1 of arXiv:2412.04843. In addition to applying
approximate completeness, we derive the indicated chain of n instances
directly by mixing identities and splitting off the edges. -/
namespace Wei.Drinker

variable {L : Language} {V : Type}

/-- Application of the unary predicate P. -/
def holdsAt (p : L.pred 1) (t : Term L V) : Formula L V :=
  .atom (n := 1) p (fun _ => t)

/-- Universal quantification expressed as ¬∃y ¬P(y). -/
def everyone (p : L.pred 1) : Formula L V :=
  .imp (.ex (.imp (holdsAt p (.var none)) .bot)) .bot

def sentence (p : L.pred 1) : Formula L Empty :=
  .ex (.imp (holdsAt p (.var none)) (everyone p))

def goal (p : L.pred 1) : Hyper L Empty := [⟨[],[sentence p]⟩]

/-- The gap to the supremum has infimum zero, even when the supremum
is not attained by any individual. -/
theorem eval_zero (p : L.pred 1) (M : Model L) : (sentence p).eval M Empty.elim = 0 := by
  let w := fun m : M.Carrier => (M.pred (n := 1) p (fun _ => m)).val
  let b := fun m => max (1 - w m) 0
  let s := ⨅ m, b m
  let gap := fun m => max (max (1 - s) 0 - w m) 0
  change (⨅ m, gap m) = 0
  have bdd : BddBelow (Set.range b) := ⟨0,by rintro _ ⟨m,rfl⟩; exact le_max_right _ _⟩
  have gapBdd : BddBelow (Set.range gap) := ⟨0,by rintro _ ⟨m,rfl⟩; exact le_max_right _ _⟩
  have lower : (⨅ m, gap m) + s ≤ s := by
    apply le_ciInf
    intro m
    have hs : s ≤ b m := ciInf_le bdd m
    have hgap := ciInf_le gapBdd m
    have hw : 0 ≤ w m := (M.pred (n := 1) p (fun _ => m)).property.1
    have point : gap m + s ≤ b m := by
      unfold gap b at *
      grind
    exact (add_le_add_left hgap s).trans point
  exact le_antisymm (by linarith) (le_ciInf (fun _ => le_max_right _ _))

theorem valid (p : L.pred 1) : Valid (goal p) := by
  intro M
  simp [goal, Holds, Sequent.score, eval_zero]

/-- Theorem 4.15 applied by the labelled Herbrand reconstruction route. -/
theorem approximate_drinker (p : L.pred 1) (n : Nat) (hn : 0 < n) :
    Derives (approximate ((goal p).map Sequent.liftVars) n) :=
  Reconstruction.complete_with_parameter _ (valid p) n hn

/-- Iterate the unary Skolem function from an arbitrary starting term. -/
def iterate (f : L.func 1) (x : Term L V) : Nat → Term L V
  | 0 => x
  | i+1 => .app (n := 1) f (fun _ => iterate f x i)

private def step (a : Nat → Formula L V) (i : Nat) : Sequent L V :=
  ⟨[a i],[a (i+1)]⟩

/-- The concrete n links P(fⁱ(x)) ⇒ P(fⁱ⁺¹(x)), each approximated at 1/n. -/
def chain (p : L.pred 1) (f : L.func 1) (x : Term L V) (n : Nat) : Hyper L V :=
  approximate ((List.range n).map (step (fun i => holdsAt p (iterate f x i)))) n

theorem chain_length (p : L.pred 1) (f : L.func 1) (x : Term L V) (n : Nat) :
    (chain p f x n).length = n := by simp [chain, approximate]

private theorem uniform (a b : Formula L V) (n : Nat)
    (d : Derives [⟨[a],[b]⟩]) : Derives [⟨List.replicate n a,List.replicate n b⟩] := by
  induction n with
  | zero => exact .empty
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact .mix d ih

private theorem edge (a : Nat → Formula L V) (n i : Nat) :
    (step a i).approx n = ⟨.bot :: List.replicate n (a i), List.replicate n (a (i+1))⟩ := by
  have copies : (step a i).copies n =
      ⟨List.replicate n (a i), List.replicate n (a (i+1))⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Sequent.copies, ih, List.replicate_succ, List.replicate_succ]
      rfl
  rw [Sequent.approx, copies]

/-- The combined inequality from the initial point to the k-th point. -/
private def span (a : Nat → Formula L V) (n k : Nat) : Sequent L V :=
  ⟨List.replicate k .bot ++ List.replicate n (a 0), List.replicate n (a k)⟩

private theorem peel (a : Nat → Formula L V) (n k : Nat) (h : Hyper L V)
    (d : Derives (span a n (k+1) :: h)) :
    Derives ((List.range (k+1)).map (fun i => (step a i).approx n) ++ h) := by
  induction k generalizing h with
  | zero =>
    rw [List.range_one, List.map_singleton, edge]
    exact d
  | succ k ih =>
    have mid : Derives (⟨List.replicate n (a (k+1)), List.replicate n (a (k+1))⟩ :: h) :=
      derive_of_subset (uniform (a (k+1)) (a (k+1)) n (.id _)) (by simp)
    have parts : Derives (span a n (k+1) :: (step a (k+1)).approx n :: h) := by
      rw [edge]
      apply Derives.split
      have mixed := Derives.mix d mid
      unfold span at mixed ⊢
      rw [List.replicate_succ (n := k+1)] at mixed
      exact .permute List.perm_middle.symm List.perm_append_comm mixed
    rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    exact ih _ parts

/-- Mix and split the links of any sequence of formulas. -/
private theorem derive_links (a : Nat → Formula L V) (n : Nat) (hn : 0 < n) :
    Derives ((List.range n).map (fun i => (step a i).approx n)) := by
  have last := uniform .bot (a n) n (.bottom _)
  have weaken (xs : List (Formula L V)) :
      Derives [⟨xs ++ List.replicate n .bot, List.replicate n (a n)⟩] := by
    induction xs with
    | nil => exact last
    | cons b xs ih => exact .weakenL ih
  have d : Derives [span a n n] :=
    .permute List.perm_append_comm (.refl _) (weaken (List.replicate n (a 0)))
  cases n with
  | zero => omega
  | succ k =>
    simpa only [List.append_nil] using peel a (k+1) k [] d

/-- Syntactic proof of the Herbrand chain. This applies to every x,
including a variable, and uses no semantic completeness theorem. -/
theorem derive_chain (p : L.pred 1) (f : L.func 1) (x : Term L V) (n : Nat) (hn : 0 < n) :
    Derives (chain p f x n) := by
  simpa only [chain, approximate, List.map_map, Function.comp_def] using
    derive_links (fun i => holdsAt p (iterate f x i)) n hn

section Direct
open Henkin Reconstruction

/- Use fresh parameters for the successive Skolem terms. In the last link
only the right endpoint is new. After reconstructing that link, the closed
goal no longer refers to either endpoint. -/

private def point (L : Language) (i : Nat) : U L := (i,.base)
private def atPoint (p : L.pred 1) (i : Nat) : Formula L (U L) :=
  holdsAt p (.var (point L i))

private def target (p : L.pred 1) : Sequent L (U L) :=
  ⟨[],[.ex (.imp (holdsAt p (.var none)) (everyone p))]⟩

private theorem empty_right (l : List (Formula L V)) (n : Nat) (side : Hyper L V) :
    Derives ((Sequent.mk l []).approx n :: side) := by
  have emptyRhs : ((Sequent.mk l []).copies n).rhs = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Sequent.copies, Sequent.join, ih, List.nil_append]
  have aux (xs : List (Formula L V)) : Derives [⟨xs,[]⟩] := by
    induction xs with
    | nil => exact .empty
    | cons _ _ ih => exact .weakenL ih
  simp only [Sequent.approx, emptyRhs]
  exact derive_of_subset (aux (.bot :: ((Sequent.mk l []).copies n).lhs)) (by simp)

private theorem close_link (p : L.pred 1) (n i : Nat) (hn : 0 < n)
    (side : Hyper L (U L)) (fresh : FreshAt (point L (i+1)) side)
    (d : Derives ((step (atPoint p) i).approx n :: side)) :
    Derives ((target p).approx n :: side) := by
  let a := atPoint p i
  let b := atPoint p (i+1)
  let u : Formula L (Option (U L)) := .imp (holdsAt p (.var none)) .bot
  have idn : Derives (((Sequent.mk [.bot] [.bot] : Sequent L (U L)).copies n) :: side) := by
    cases n with
    | zero => omega
    | succ k => exact multiply (derive_of_subset (.id .bot) (by simp)) k
  have plus : Derives ((Sequent.mk [.bot,a] [.bot,b]).approx n :: side) :=
    (ApproxImp.arrange ⟨[.bot],[.bot]⟩ ⟨[a],[b]⟩ n).mpr (.mix idn d)
  have changeOrder : Derives ((Sequent.mk [.bot,a] [b,.bot]).approx n :: side) :=
    ApproxImp.permute n (.refl _) (.swap _ _ _) plus
  have neg : Derives ((Sequent.mk [.imp b .bot,a] [.bot]).approx n :: side) :=
    ApproxImp.impL n (.exchange (.swap _ _ _) (.weaken changeOrder))
  have ne : point L i ≠ point L (i+1) := by
    intro eq
    have := congrArg Prod.fst eq
    simp [point] at this
  have quantified : Derives ((Sequent.mk [.ex u,a] [.bot]).approx n :: side) := by
    apply close_skolem ⟨[a],[.bot]⟩ u side (point L (i+1)) n _ fresh neg
    simp [a, u, atPoint, holdsAt, Sequent.subst, Sequent.liftVars, Formula.subst,
      Term.subst, abstractAt, ne]
  have allP : Derives ((Sequent.mk [a] [everyone p]).approx n :: side) :=
    ApproxImp.impR n quantified (empty_right [a] n side)
  have body : Derives ((Sequent.mk [] [.imp a (everyone p)]).approx n :: side) :=
    ApproxImp.impR n allP (empty_right [] n side)
  exact approx_exR ⟨[],[]⟩ (.imp (holdsAt p (.var none)) (everyone p))
    (.var (point L i)) side n body

private def links (p : L.pred 1) (n k : Nat) : Hyper L (U L) :=
  (List.range k).map (fun i => (step (atPoint p) i).approx n)

private theorem rewind (p : L.pred 1) (n : Nat) (hn : 0 < n) (k : Nat)
    (d : Derives (links p n k ++ [(target p).approx n])) :
    Derives [(target p).approx n] := by
  induction k with
  | zero => exact d
  | succ k ih =>
    have fresh : FreshAt (point L (k+1)) (links p n k ++ [(target p).approx n]) := by
      intro s hs
      rcases List.mem_append.mp hs with prior | last
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp prior
        have lt := List.mem_range.mp hi
        have ne (j : Nat) (hj : j ≤ k) : point L j ≠ point L (k+1) := by
          intro eq
          have e : j = k+1 := congrArg Prod.fst eq
          omega
        rw [Sequent.subst_approx]
        change _ = ((step (atPoint p) i).approx n).subst (fun v => .var (some v))
        rw [Sequent.subst_approx]
        simp [step, atPoint, holdsAt, Sequent.subst, Formula.subst, Term.subst, abstractAt,
          ne i (by omega), ne (i+1) (by omega)]
      · obtain rfl := List.mem_singleton.mp last
        exact fresh_approx n (root_closed (goal p) _ _ (.head _)) _ (.head _)
    have focus : Derives ((step (atPoint p) k).approx n :: (links p n k ++ [(target p).approx n])) := by
      unfold links at d
      rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc] at d
      exact .exchange List.perm_middle d
    have next := close_link p n k hn _ fresh focus
    apply ih
    apply derive_of_subset next
    intro s hs
    rcases List.mem_cons.mp hs with rfl | old
    · exact List.mem_append_right _ (.head _)
    · exact old

/-- Example 1 from the finite chain alone. No completeness or validity
hypothesis is used to introduce the quantifiers. -/
theorem direct_drinker (p : L.pred 1) (n : Nat) (hn : 0 < n) :
    Derives (approximate ((goal p).map Sequent.liftVars) n) := by
  have seed : Derives (links p n n ++ [(target p).approx n]) :=
    derive_of_subset (derive_links (atPoint p) n hn) (fun _ hs => List.mem_append_left _ hs)
  have result := rewind p n hn n seed
  exact Closed.specialize (goal p) Empty.elim (fun _ : U L => .var none)
    (fun x => .var (some x)) n result

end Direct
end Wei.Drinker
