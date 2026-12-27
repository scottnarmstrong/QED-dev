/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeResult
public import QED.FourLoop.SetTwo.CenterAxisBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Ordinary spectator photons on the unit-mass shell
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

def inv (a x : ℝ) := (1-x) / ladderInnerMass 1 a x

theorem shell (hx : x ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    1 / (shellArg 1 x + a^2) = inv a x := by
  have h : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
  rw [inv,shellArg,photonVar,one_pow,one_mul,div_add' _ _ _ h,div_div_eq_mul_div,one_mul,
    ladderInnerMass,one_pow,mul_one,mul_comm (a^2)]

theorem D (hx : x ∈ Ioo (0:ℝ) 1) (a b : ℝ) :
    photonD a b (shellArg 1 x) = inv a x - inv b x := by
  rw [photonD,shell hx,shell hx]

theorem delta (hx : x ∈ Ioo (0:ℝ) 1) (ha : 0 < a) (hab : a ≤ b) :
    photonTail (photonD a b) (shellArg 1 x) =
      log (ladderInnerMass 1 b x / ladderInnerMass 1 a x) := by
  have hs := shell_pos hx
  have hh (μ : ℝ) : ladderInnerMass 1 μ x = (1-x) * (shellArg 1 x + μ^2) := by
    have h : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
    unfold ladderInnerMass shellArg photonVar
    field_simp
  rw [photonTail_photonD (by positivity) (pow_le_pow_left₀ ha.le hab 2),hh,hh,
    mul_div_mul_left _ _ (sub_pos.mpr hx.2).ne']

theorem charge (ha : 0 < a) (hb : 0 < b) :
    val (photonD a b) = oneLoopF2 1 a - oneLoopF2 1 b := by
  rw [val,oneLoopF2,oneLoopF2,← intervalIntegral.integral_sub
    (intervalIntegrable_oneLoopF2_integrand one_pos ha)
    (intervalIntegrable_oneLoopF2_integrand one_pos hb)]
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [valueAt,D hx,inv,inv]
  ring

theorem value (ha : 0 < a) (hab : a ≤ b) :
    seShellVal (photonD a b) 1 = scMassCt a b := by
  simp only [seShellVal,scMassCt,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [delta hx ha hab]
end
end QED.ChainPilot.Twin.Site
end
