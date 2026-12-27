/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLocalSlope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All four local readings on an ordinary photon difference
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Site
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

theorem oneTerm (hs : 0 < s) (a : ℝ) :
    HasDerivAt (fun t => 1/(t+a^2)) (-(1/(s+a^2))^2) s := by
  refine ((hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_id' s).add_const (a^2))
    (by positivity)).congr_deriv ?_
  simp [neg_div]

theorem insertion (hx : x ∈ Ioo (0:ℝ) 1) (ha : 0 < a) :
    x * (inv a x + shellArg 1 x * (-(inv a x)^2)) = W a x := by
  have hp := ladderInnerMass_pos one_pos ha (Ioo_subset_Icc_self hx)
  have h := (sub_pos.mpr hx.2).ne'
  rw [inv,shellArg,photonVar,W]
  field_simp
  unfold ladderInnerMass
  ring

theorem mass (ha : 0 < a) (hb : 0 < b) :
    massVal (photonD a b) = selfVm a - selfVm b := by
  rw [massVal,← wValue ha,← wValue hb,← intervalIntegral.integral_sub (wInt ha) (wInt hb)]
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hd := ((oneTerm (shell_pos hx) a).sub (oneTerm (shell_pos hx) b)).deriv
  change deriv (photonD a b) _ = _ at hd
  rw [massAt,D hx,hd,shell hx,shell hx,← insertion hx ha,← insertion hx hb]
  ring

theorem slope (ha : 0 < a) (hab : a ≤ b) :
    seShellSlope (photonD a b) 1 = 2 * ladderDeltaOne 1 a b := by
  have hb := ha.trans_le hab
  have he : seShellSlope (photonD a b) 1 =
      (∫ x in (0:ℝ)..1, slopeRow a x) - ∫ x in (0:ℝ)..1, slopeRow b x := by
    rw [← intervalIntegral.integral_sub (slopeInt ha) (slopeInt hb)]
    simp only [seShellSlope,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [D hx,delta hx ha hab,Real.log_div
      (ladderInnerMass_pos one_pos hb (Ioo_subset_Icc_self hx)).ne'
      (ladderInnerMass_pos one_pos ha (Ioo_subset_Icc_self hx)).ne',slopeRow,slopeRow]
    ring
  rw [he,slopeValue ha,slopeValue hb,ladderDeltaOne_eq ha hb]
  ring

theorem four (ha : 0 < a) (hab : a ≤ b) :
    val (photonD a b) = oneLoopF2 1 a - oneLoopF2 1 b ∧
    massVal (photonD a b) = selfVm a - selfVm b ∧
    seShellVal (photonD a b) 1 = scMassCt a b ∧
    seShellSlope (photonD a b) 1 = 2 * ladderDeltaOne 1 a b :=
  ⟨charge ha (ha.trans_le hab),mass ha (ha.trans_le hab),value ha hab,slope ha hab⟩
end
end QED.ChainPilot.Twin.Site
end
