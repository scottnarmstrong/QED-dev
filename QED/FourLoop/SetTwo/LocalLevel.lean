/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalNormalize
public import QED.FourLoop.SetOne.CubicResolved
public import QED.GradedProof.LevelZeroWard
public import QED.ChainProof.SetCRegBndSCMass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Identify the two local coefficients from lower-order renormalization
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}
open QED.ChainProof.HCBB2 QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalfAtAssembly
open QED.OneLoop.VertexLimit
open QED.Integration (feynmanMeasure)
open scoped Real
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open QED.ChainPilot.Cubic (charge)
open QED.TwoLoop.UnitLLink (ladderDeltaOne four_pi_sq_mul_eq_ladderDeltaOne)
open QED.GradedProof

theorem level (hp : Regulated P) (hd : lower P D) :
    d₁ P D = d₂ P D ∧ d₁ P D = -chargeA0 P.e P.m P.mγ P.Λ ∧
      d₂ P D - dm P D = cb01B P P.mγ P.Λ := by
  let f : Fields := .inl 0
  obtain ⟨ho,hc⟩ := (hd.2 1 le_rfl (by decide)).1 f rfl
  have hm : 0 < (flavors P).mass f := hp.hm
  have h := d₁_eq_d₂_zero' P (flavors P) D f hp.he hm hp.hγ hp.hΛ ho hc
  refine ⟨congrArg (P.e^2 * ·) h,?_,?_⟩
  · have h' := (isChargeNormalizedAt_one_iff' P (flavors P) D f hm hp.hγ hp.hΛ).1 hc
    have hz := eq_chargeZ_of_isChargeNormalized hp.he hm hp.hγ hp.hΛ h'
    change 1 + d₁ P D = 1 - chargeA0 P.e P.m P.mγ P.Λ at hz
    exact add_left_cancel (hz.trans (sub_eq_add_neg _ _))
  · let Q := {P with δ₂ := d₂ P D,δm := dm P D}
    have h' := (isOnShellAt_one_iff' P (flavors P) D f hm hp.hγ hp.hΛ).1 ho
    obtain ⟨h₂,hₘ⟩ := (Scaling.isElectronOnShell_iff Q hp.hm hp.hγ hp.hΛ).1 h'
    exact congrArg₂ (· - ·) h₂ hₘ

def ladder (P : Params) := ladderDeltaOne 1 (P.mγ/P.m) (P.Λ/P.m)
def massPart (P : Params) := UnitSCLimit.scMassCt (P.mγ/P.m) (P.Λ/P.m)

theorem level_charge (hp : Regulated P) (hd : lower P D) :
    (d₁ P D:ℂ) = Photon.alpha P * ladder P := by
  have hγ := div_pos hp.hγ hp.hm
  have hΛ := div_pos hp.hΛ hp.hm
  have h := isChargeNormalized_chargeZ (e:=1) one_pos hγ hΛ
  rw [chargeZ,sub_eq_add_neg] at h
  have hl := four_pi_sq_mul_eq_ladderDeltaOne one_pos hγ hΛ h
  have hs := MassScaling.chargeA0_mul (s:=P.m⁻¹) (inv_ne_zero hp.hm.ne') 1 P.m P.mγ P.Λ
  rw [inv_mul_cancel₀ hp.hm.ne',← div_eq_inv_mul,← div_eq_inv_mul] at hs
  rw [Photon.alpha,← ofReal_mul,ladder,← hl,hs,(level hp hd).2.1,Scaling.chargeA0_eq P.e]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem level_mass (hp : Regulated P) (hd : lower P D) :
    ((d₂ P D - dm P D:ℝ):ℂ) = Photon.alpha P * massPart P / 2 := by
  rw [(level hp hd).2.2,massPart,← normalized_cb01B_eq_scMassCt hp.he hp.hm hp.hγ hp.hΛ,
    Photon.alpha]
  have he := ofReal_ne_zero.mpr hp.he
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
