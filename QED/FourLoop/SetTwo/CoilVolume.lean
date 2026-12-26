/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilCriteria
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Regroup the host variables and the separate polarization variables
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}

abbrev E (L : ℕ) := PowerCounting.Loops L
abbrev Side (H : Host) := (i : Fin H.r) → E (H.A i).d
abbrev Bundle (H : Host) := E H.s × Side H

def flat (H : Host) : Side H ≃ᵐ (Local H → Vec) where
  toEquiv := (Equiv.piCurry (fun (i : Fin H.r) (_ : Fin (H.A i).d) => Vec)).symm
  measurable_toFun := Measurable.of_eval fun i =>
    (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  measurable_invFun := Measurable.of_eval fun i =>
    Measurable.of_eval fun j => measurable_pi_apply (⟨i,j⟩ : Local H)

theorem flat_volume (H : Host) : MeasurePreserving (flat H) := by
  refine ⟨(flat H).measurable,?_⟩
  refine (Measure.pi_eq (μ:=fun _ => (volume : Measure Vec)) (fun s _ => ?_)).symm
  rw [MeasurableEquiv.map_apply]
  have he : (flat H) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i : Fin H.r => Set.pi Set.univ (fun j => s ⟨i,j⟩)) := by
    ext y
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Sigma.forall]
    rfl
  rw [he,volume_pi_pi]
  simp only [volume_pi_pi,Fintype.prod_sigma]

def scatter (s : Function.Bijective (branches H)) : Bundle H ≃ᵐ E H.l :=
  ((MeasurableEquiv.refl (E H.s)).prodCongr (flat H)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Vec)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => Vec) (Equiv.ofBijective (branches H) s)))

theorem scatter_volume (s : Function.Bijective (branches H)) :
    MeasurePreserving (scatter s) :=
  (volume_measurePreserving_piCongrLeft (fun _ => Vec) (Equiv.ofBijective (branches H) s)).comp
    ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => Vec)).comp
      ((MeasurePreserving.id (volume : Measure (E H.s))).prod (flat_volume H)))

theorem main (s : Function.Bijective (branches H)) (y : Bundle H) (i : Fin H.s) :
    scatter s y (H.mainLoop i) = y.1 i := by
  let e := Equiv.ofBijective _ s
  rw [scatter,MeasurableEquiv.trans_apply,MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_piCongrLeft]
  change Equiv.piCongrLeft (fun _ => Vec) e _ (e (.inl i)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem side (s : Function.Bijective (branches H)) (y : Bundle H) (i : Fin H.r)
    (j : Fin (H.A i).d) :
    scatter s y (H.localLoop i j) = y.2 i j := by
  let e := Equiv.ofBijective _ s
  rw [scatter,MeasurableEquiv.trans_apply,MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_piCongrLeft]
  change Equiv.piCongrLeft (fun _ => Vec) e _ (e (.inr ⟨i,j⟩)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl
end
end QED.ChainPilot.Marked.Coil
end
