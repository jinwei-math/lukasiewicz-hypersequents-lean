import Wei.Closed
import Wei.Expansion
import Wei.LabelReduction

/-!
# Approximate completeness by finite Herbrand expansion and reconstruction

This is the proof route of §4 of arXiv:2412.04843, with a strengthened
choice invariant. Labels are concrete paths. Instead of adding Skolem
symbols to the signature, their applications are represented by fresh
parameters indexed by the focused family. We expand to atomic leaves
before taking the finite cover. Neither saturation nor the countermodel
theorem is used.
-/
namespace Wei.Reconstruction
open Henkin

variable {L : Language}

def rootBlock (h : Hyper L Empty) : Hyper L (U L) :=
  h.map (Sequent.subst Empty.elim)

theorem root_closed (h : Hyper L Empty) : ClosedFamily [rootBlock h] := by
  intro x g hg s hs
  obtain rfl := List.mem_singleton.mp hg
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs
  have eq : (fun y : Empty => (Empty.elim y : Term L (U L)).subst (abstractAt x)) =
      (fun y : Empty => (Empty.elim y : Term L (U L)).subst (fun v => .var (some v))) :=
    by funext y; exact y.elim
  simp only [Sequent.subst, Sequent.liftVars, List.map_map, Function.comp_def,
    Formula.subst_comp, eq]

/-- The initial labelled product of §§4.5, 4.11–4.12. We retain both
reachability and atomicity for each member of the finite cover. -/
theorem labelled_leaves (h : Hyper L Empty) (valid : Valid h) (n : Nat) (hn : 0 < n) :
    ∃ w : Finset (Family L), w.Nonempty ∧
      (∀ F ∈ w, Reached [rootBlock h] F ∧ Terminal F) ∧ ProductProof n w := by
  apply herbrand_cover (fun F => Reached [rootBlock h] F ∧ Terminal F) n hn
  intro v
  have small : Search.Below (termModel v) Term.var (rootBlock h) (1 / (n : ℝ)) := by
    obtain ⟨s,hs,ok⟩ := valid (termModel v)
    refine ⟨s.subst Empty.elim,List.mem_map.mpr ⟨s,hs,rfl⟩,?_⟩
    refine lt_of_eq_of_lt (Closed.closed_score (termModel v)
      (Term.var : U L → Term L (U L)) s Empty.elim) ?_
    exact ok.trans_lt (one_div_pos.mpr (by exact_mod_cast hn))
  obtain ⟨F,path,atomic,bound⟩ := expand tag v (1 / (n : ℝ)) [rootBlock h]
    (by intro g hg; obtain rfl := List.mem_singleton.mp hg; exact small)
  exact ⟨F,⟨path,atomic⟩,atomic,bound⟩

/-- Reconstruct the root at the same precision used to extract the cover. -/
theorem derive_root (h : Hyper L Empty) (valid : Valid h) (n : Nat) (hn : 0 < n) :
    Derives (approximate (rootBlock h) n) := by
  obtain ⟨w,_,leaves,product⟩ := labelled_leaves h valid n hn
  exact reconstruct (root_closed h) w (fun F hf => (leaves F hf).1)
    product _ (.head _)

/-- Theorem 4.15 by the Herbrand route, with one spare parameter. -/
theorem complete_with_parameter (h : Hyper L Empty) (valid : Valid h)
    (n : Nat) (hn : 0 < n) :
    Derives (approximate (h.map Sequent.liftVars) n) :=
  Closed.specialize h Empty.elim (fun _ : U L => .var none)
    (fun x => .var (some x)) n (derive_root h valid n hn)

/-- The closed-term version of Theorem 4.15. -/
theorem approximate_completeness (L : Language) [Nonempty (Term L Empty)] :
    ApproximateCompleteness L := by
  intro h valid n hn
  have d := Closed.specialize h Empty.elim
    (fun _ : U L => Classical.choice (inferInstance : Nonempty (Term L Empty)))
    Term.var n (derive_root h valid n hn)
  have identity : Sequent.subst (Term.var : Empty → Term L Empty) = id := by
    funext s
    simp [Sequent.subst, show Formula.subst (Term.var : Empty → Term L Empty) =
      id from funext Formula.subst_var]
  simpa only [identity, List.map_id] using d

theorem valid_iff_approx_with_parameter (h : Hyper L Empty) :
    Valid h ↔ ∀ n : Nat, 0 < n → Derives (approximate (h.map Sequent.liftVars) n) :=
  ⟨complete_with_parameter h, Closed.valid_of_parameter h⟩

theorem valid_iff_approx_derivable [Nonempty (Term L Empty)] (h : Hyper L Empty) :
    Valid h ↔ ∀ n : Nat, 0 < n → Derives (approximate h n) :=
  ⟨approximate_completeness L h, valid_of_approx_derivable h⟩

end Wei.Reconstruction
