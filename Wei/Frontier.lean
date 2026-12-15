import Wei.Search
import Wei.AtomicModel
import Wei.Support

/-! Concrete instances of the levels in §4. A family lists the possible paths
for a single witness. We focus the principal formula, sequent and path by
exchange. The same action, including its quantifier witness, is applied to
every branch whose focused occurrence matches. Other branches are padded. -/
namespace Wei.Reconstruction
open Henkin
open scoped Classical

abbrev Family (L : Language) := List (Hyper L (U L))

inductive Action (L : Language) where
  | impL (a b : Formula L (U L))
  | impR (a b : Formula L (U L))
  | exL (a : Formula L (Option (U L))) (x : U L)
  | exR (a : Formula L (Option (U L))) (t : Term L (U L))

/-- The possible changes at one position in a synchronized level. -/
inductive Acts {L : Language} : Action L → Hyper L (U L) → Family L → Prop
  | skip : Acts op h [h]
  | impL : Acts (.impL a b) (⟨.imp a b :: l,r⟩ :: h) [⟨b :: l,a :: r⟩ :: ⟨l,r⟩ :: h]
  | impR : Acts (.impR a b) (⟨l,.imp a b :: r⟩ :: h) [⟨a :: l,b :: r⟩ :: h,⟨l,r⟩ :: h]
  | exL : Acts (.exL a x) (⟨.ex a :: l,r⟩ :: h) [⟨a.inst (.var x) :: l,r⟩ :: h]
  | exR : Acts (.exR a t) (⟨l,.ex a :: r⟩ :: h) [⟨l,a.inst t :: r⟩ :: h]

variable {L : Language}

noncomputable def children : Action L → Hyper L (U L) → Family L
  | .impL a b, ⟨f :: l,r⟩ :: h =>
    if f = .imp a b then [⟨b :: l,a :: r⟩ :: ⟨l,r⟩ :: h] else [⟨f :: l,r⟩ :: h]
  | .impR a b, ⟨l,f :: r⟩ :: h =>
    if f = .imp a b then [⟨a :: l,b :: r⟩ :: h,⟨l,r⟩ :: h] else [⟨l,f :: r⟩ :: h]
  | .exL a x, ⟨f :: l,r⟩ :: h =>
    if f = .ex a then [⟨a.inst (.var x) :: l,r⟩ :: h] else [⟨f :: l,r⟩ :: h]
  | .exR a t, ⟨l,f :: r⟩ :: h =>
    if f = .ex a then [⟨l,a.inst t :: r⟩ :: h] else [⟨l,f :: r⟩ :: h]
  | _, h => [h]

theorem acts (op : Action L) (h : Hyper L (U L)) : Acts op h (children op h) := by
  unfold children
  split
  all_goals first | exact .skip | split
  all_goals first | exact .skip | subst_vars; constructor

noncomputable def sync (op : Action L) (F : Family L) := F.flatMap (children op)

inductive Step {L : Language} (name : Family L → U L) : Family L → Family L → Prop
  | reorder (p : F.Perm G) : Step name F G
  | exchange (p : h.Perm g) : Step name (h :: F) (g :: F)
  | permute (p : l.Perm l') (q : r.Perm r') :
      Step name ((⟨l,r⟩ :: h) :: F) ((⟨l',r'⟩ :: h) :: F)
  | impL : Step name ((⟨.imp a b :: l,r⟩ :: h) :: F)
      ((⟨b :: l,a :: r⟩ :: ⟨l,r⟩ :: h) :: sync (.impL a b) F)
  | impR : Step name ((⟨l,.imp a b :: r⟩ :: h) :: F)
      ((⟨a :: l,b :: r⟩ :: h) :: (⟨l,r⟩ :: h) :: sync (.impR a b) F)
  | exR (t : Term L (U L)) : Step name ((⟨l,.ex a :: r⟩ :: h) :: F)
      ((⟨l,a.inst t :: r⟩ :: h) :: sync (.exR a t) F)
  | exL : Step name ((⟨.ex a :: l,r⟩ :: h) :: F)
      ((⟨a.inst (.var (name ((⟨.ex a :: l,r⟩ :: h) :: F))) :: l,r⟩ :: h) ::
        sync (.exL a (name ((⟨.ex a :: l,r⟩ :: h) :: F))) F)

def Terminal {L : Language} (F : Family L) := ∀ h ∈ F, ∀ s ∈ h, IsAtomic s

end Wei.Reconstruction
