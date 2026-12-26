/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignDecode
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A checkable incidence list for integral and renormalization templates
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

namespace Layout

/-- Vertices start at one. Zero is external. Photon slots and external
indices start at zero, in the order in the Wick model. Fermions are
directed and photon edges are listed in just one orientation. -/
abbrev Kind := Wick.VertexKind × ℕ
abbrev Slot := ℕ × ℕ
abbrev Edge := ℕ × ℕ
abbrev Photon := Slot × Slot

structure Plan where
  sites : List Kind
  paths : List Edge
  lights : List Photon
  deriving DecidableEq

def both (v : List Photon) := v ++ v.map Prod.swap

abbrev FPort (nf : ℕ) {N : ℕ} (κ : Fin N → Wick.VertexKind) :=
  Fin nf ⊕ Wick.FermionVertex κ

abbrev PPort (na : ℕ) {N : ℕ} (κ : Fin N → Wick.VertexKind) :=
  Fin na ⊕ Wick.PhotonSlot κ
variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ} {M : Plan} {p : Fin N → ℕ}

def fs (nf : ℕ) (κ : Fin N → Wick.VertexKind) : List (FPort nf κ) :=
  ((List.finRange nf).map Sum.inl) ++
  (List.finRange N).filterMap fun i =>
    if h : κ i ≠ .photonCt then some (.inr ⟨i,h⟩) else none

def ps (na : ℕ) (κ : Fin N → Wick.VertexKind) : List (PPort na κ) :=
  ((List.finRange na).map Sum.inl) ++
  (List.finRange N).flatMap fun i =>
    (List.finRange (κ i).photonSlots).map fun j => .inr ⟨i,j⟩

def fname (p : Fin N → ℕ) : FPort nf κ → ℕ := Sum.elim (fun _ => 0) (fun v => p v.val)
def pname (p : Fin N → ℕ) : PPort na κ → Slot :=
  Sum.elim (fun j => (0,j.val)) (fun v => (p v.1,v.2.val))

def fpairs (p : Fin N → ℕ) (C : Contraction nf na κ) :=
  (fs nf κ).map fun t => (fname p t,fname p (C.1.1 t))

def ppairs (p : Fin N → ℕ) (C : Contraction nf na κ) :=
  (ps na κ).map fun t => (pname p t,pname p (C.1.2 t))

def Represents (M : Plan) (p : Fin N → ℕ) (C : Contraction nf na κ) (g : Graded.Grading κ) :=
  nf ≤ 1 ∧ M.sites.length = N ∧ ((List.finRange N).map p).Perm (List.range' 1 N) ∧
  (∀ t, M.sites[p t - 1]? = some (κ t,OpenCatalogue.cost g t)) ∧
  (fpairs p C).Perm M.paths ∧ (ppairs p C).Perm (both M.lights)

instance (M : Plan) (p : Fin N → ℕ) (C : Contraction nf na κ) (g : Graded.Grading κ) :
    Decidable (Represents M p C g) := by unfold Represents; infer_instance

theorem fs_mem (x : FPort nf κ) : x ∈ fs nf κ := by
  rcases x with j|⟨i,h⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨i,List.mem_finRange _,by rw [dite_eq_left h]⟩)

theorem ps_mem (x : PPort na κ) : x ∈ ps na κ := by
  rcases x with j|⟨i,t⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩⟩)

end Layout

end Campaign

end
end QED.OrderNine
end
