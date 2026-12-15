import Wei.Search
import Wei.AtomicModel
import Wei.Support

/-! Concrete instances of the levels in §4. A family lists the possible paths
for a single witness. We may expand one path at a time, keeping both choices
at a right implication. Before a logical step we move its principal formula,
sequent and path to the front, so the entire focused family identifies the
Skolem application unambiguously. -/
namespace Wei.Reconstruction
open Henkin

abbrev Family (L : Language) := List (Hyper L (U L))

inductive Step {L : Language} (name : Family L → U L) : Family L → Family L → Prop
  | reorder (p : F.Perm G) : Step name F G
  | exchange (p : h.Perm g) : Step name (h :: F) (g :: F)
  | permute (p : l.Perm l') (q : r.Perm r') :
      Step name ((⟨l,r⟩ :: h) :: F) ((⟨l',r'⟩ :: h) :: F)
  | impL : Step name ((⟨.imp a b :: l,r⟩ :: h) :: F)
      ((⟨b :: l,a :: r⟩ :: ⟨l,r⟩ :: h) :: F)
  | impR : Step name ((⟨l,.imp a b :: r⟩ :: h) :: F)
      ((⟨a :: l,b :: r⟩ :: h) :: (⟨l,r⟩ :: h) :: F)
  | exR (t : Term L (U L)) : Step name ((⟨l,.ex a :: r⟩ :: h) :: F)
      ((⟨l,a.inst t :: r⟩ :: h) :: F)
  | exL : Step name ((⟨.ex a :: l,r⟩ :: h) :: F)
      ((⟨a.inst (.var (name ((⟨.ex a :: l,r⟩ :: h) :: F))) :: l,r⟩ :: h) :: F)

def Terminal {L : Language} (F : Family L) := ∀ h ∈ F, ∀ s ∈ h, IsAtomic s

end Wei.Reconstruction
