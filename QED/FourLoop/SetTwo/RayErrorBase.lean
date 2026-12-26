/-
Released under Apache 2.0.
-/
module

public import QED.GradedProof.RPi4MajTiltM
public import QED.GradedProof.RPi4Wire2Asm
public import QED.GradedProof.RPi4FaceRateIncW11
public import QED.GradedProof.RPi4FaceRateIncAClass
public import QED.GradedProof.RPi4FaceIdDone
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Polarization bounds at every positive fermion mass scale
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

/-- The lower bound is a mass in the original units. It may be smaller than one. -/
structure Config (P : Params) (Φ : Lepton.Flavors F) (rep : F → F) (m : ℝ) : Prop where
  he : P.e ≠ 0
  hm : 0 < m
  mass : ∀ g, m ≤ Φ.mass g
  repr : ∀ f, rep (rep f) = rep f
  pv₁ : ∀ b, rep b = b → ∑ f with rep f = b, Φ.coeff f = 0
  pv₂ : ∀ b, rep b = b → ∑ f with rep f = b, Φ.coeff f * Φ.mass f ^ 2 = 0

variable (h : Config P Φ rep m)
include h

theorem tilt (g : F) : MajTiltRay (fLim Φ rep P.e (Pi.single g 1)) :=
  maj_tiltRay_fLim_pos P Φ rep h.repr h.pv₁ h.pv₂ h.hm h.mass h.he (Pi.single g 1)

/-- A logarithmic bound for the subtracted value, uniform in both photon cutoffs. -/
theorem values : MajRayVal Φ rep P.e := by
  have face := faceIdRate_of_ray Φ rep h.hm h.mass h.repr h.pv₁ h.pv₂ P h.he
    (wire2_faceIdRateRay_VA Φ h.hm h.mass P.e)
    (wire2_faceIdRateRay_VB Φ h.hm h.mass P.e)
    (wire2_faceIdRateRay_VC Φ h.hm h.mass P.e) (tilt h)
  exact maj_rayVal_of_inputs Φ rep h.hm h.mass h.repr h.pv₁ h.pv₂ P h.he
    (faceId_decFaceGen_all P.e)
    (majL_vVal_VA Φ h.hm h.mass P.e 2 3)
    (majL_vVal_VB Φ h.hm h.mass P.e 2 3)
    (majL_vVal_VC Φ h.hm h.mass P.e 2 3)
    (wire2_majDRay_VA Φ h.hm h.mass P.e)
    (wire2_majDRay_VB Φ h.hm h.mass P.e)
    (wire2_majDRay_VC Φ h.hm h.mass P.e) face (tilt h)

/-- A uniform increment bound in the region of large spacelike momentum. -/
theorem increments : MajRayInc Φ rep P.e := by
  have qA := faceRateIncPieces_aq_of_AB _ _ _ P.e (isOddG_aVA · · · ·)
    (tcov_vNumA P.e 0 1 baseVA cVA) (faceRateIncAQ_piecesAB_VA h.hm P.e)
  have bA := faceRateIncPieces_b_VA_of_pos h.hm P.e
  have qB := faceRateIncPieces_aq_of_AB _ _ _ P.e (isOddG_aVB · · · ·)
    (tcov_vNumB P.e 0 1 baseVB cVB) (faceRateIncAQ_piecesAB_VB h.hm P.e)
  have bB := faceRateIncPieces_b_VB_of_pos h.hm P.e
  have qC := faceRateIncPieces_aq_of_AB _ _ _ P.e (isOddG_aVC · · · ·)
    (tcov_vNumC P.e 0 1 baseVC cVC) (faceRateIncAQ_piecesAB_VC h.hm P.e)
  have bC := faceRateIncPieces_b_VC_of_pos h.hm P.e
  have face := faceRateInc_of_ray Φ rep h.hm h.mass h.repr h.pv₁ h.pv₂ P.e
    (wire2_faceIdRateRay_VA Φ h.hm h.mass P.e)
    (wire2_faceIdRateRay_VB Φ h.hm h.mass P.e)
    (wire2_faceIdRateRay_VC Φ h.hm h.mass P.e)
    (faceRateInc_cls_of_pieces _ _ _ P.e 2 3 h.hm (wire2_aPow_of_aq qA) bA Φ h.mass)
    (faceRateInc_cls_of_pieces _ _ _ P.e 2 3 h.hm (wire2_aPow_of_aq qB) bB Φ h.mass)
    (faceRateInc_cls_of_pieces _ _ _ P.e 2 3 h.hm (wire2_aPow_of_aq qC) bC Φ h.mass)
    (tilt h)
  exact majLip_rayInc_of_inputs Φ rep h.hm h.mass h.repr h.pv₁ h.pv₂ P h.he
    (majL_vVal_VA Φ h.hm h.mass P.e 2 3)
    (majL_vVal_VB Φ h.hm h.mass P.e 2 3)
    (majL_vVal_VC Φ h.hm h.mass P.e 2 3)
    (majLInc_vVal_VA Φ h.hm h.mass P.e 2 3)
    (majLInc_vVal_VB Φ h.hm h.mass P.e 2 3)
    (majLInc_vVal_VC Φ h.hm h.mass P.e 2 3)
    (wire2_majDRay_VA Φ h.hm h.mass P.e)
    (wire2_majDRay_VB Φ h.hm h.mass P.e)
    (wire2_majDRay_VC Φ h.hm h.mass P.e)
    (faceRateIncAQ_majDRayInc_vDens _ _ _ P.e 2 3 h.hm qA bA Φ h.mass)
    (faceRateIncAQ_majDRayInc_vDens _ _ _ P.e 2 3 h.hm qB bB Φ h.mass)
    (faceRateIncAQ_majDRayInc_vDens _ _ _ P.e 2 3 h.hm qC bC Φ h.mass)
    face (tilt h)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
