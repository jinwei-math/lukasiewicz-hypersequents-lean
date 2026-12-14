import Wei.Atomic

namespace Wei

/-- External weakening and contraction permit any change of multiplicities
that preserves the presence of every original component. -/
theorem derive_of_subset {h g : Hyper L V} (d : Derives h) (sub : h ⊆ g) : Derives g := by
  have add (xs : Hyper L V) : Derives (xs ++ h) := by
    induction xs with
    | nil => exact d
    | cons s xs ih => exact .weaken ih
  have remove (xs : Hyper L V) (incl : xs ⊆ g) (p : Derives (xs ++ g)) : Derives g := by
    induction xs with
    | nil => exact p
    | cons s xs ih =>
      have mem : s ∈ xs ++ g := List.mem_append_right _ (incl (by simp))
      classical
      have perm := List.perm_cons_erase mem
      have paired := Derives.exchange (perm.cons s) p
      exact ih (fun _ hx => incl (List.mem_cons_of_mem _ hx))
        (.exchange perm.symm (.contract paired))
  exact remove h sub (.exchange List.perm_append_comm (add g))

namespace Atomic

structure Row (α : Type) where
  left : List (Atom α)
  right : List (Atom α)
deriving DecidableEq

def Row.toSequent (i : α → Formula L V) (s : Row α) := sequent i s.left s.right

def Row.join (s t : Row α) : Row α := ⟨s.left ++ t.left, s.right ++ t.right⟩

private theorem join_eq (i : α → Formula L V) (s t : Row α) :
    (s.join t).toSequent i = (s.toSequent i).join (t.toSequent i) := by
  simp [Row.join, Row.toSequent, sequent, Sequent.join]

/-- A nonempty multiset of selected rows encodes the nonnegative integer
multipliers, with repetition recording multiplicity. -/
def aggregate (s : Row α) : List (Row α) → Row α
  | [] => s
  | t :: ts => s.join (aggregate t ts)

private theorem unpack (i : α → Formula L V) (s : Row α) (ts : List (Row α))
    (h : Hyper L V) (d : Derives ((aggregate s ts).toSequent i :: h)) :
    Derives (((s :: ts).map (Row.toSequent i)) ++ h) := by
  induction ts generalizing s h with
  | nil => exact d
  | cons t ts ih =>
    rw [aggregate, join_eq] at d
    have pieces := Derives.split d
    have rest := ih t (s.toSequent i :: h) (.exchange (.swap _ _ _) pieces)
    exact .exchange List.perm_middle rest

/-- The integer-certificate direction of atomic hypersequent completeness.
The combined inequality need only be checked at endpoint assignments. -/
theorem derive_certificate (i : α → Formula L V) (rows : List (Row α))
    (s : Row α) (ts : List (Row α)) (selected : s :: ts ⊆ rows)
    (bound : ∀ v : α → Nat, (∀ a, v a ≤ 1) →
      weight v (aggregate s ts).right ≤ weight v (aggregate s ts).left) :
    Derives (rows.map (Row.toSequent i)) := by
  have d := derive i _ _ bound
  have expanded := unpack i s ts [] d
  rw [List.append_nil] at expanded
  apply derive_of_subset expanded
  intro u hu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  exact List.mem_map.mpr ⟨r, selected hr, rfl⟩

end Atomic
end Wei
