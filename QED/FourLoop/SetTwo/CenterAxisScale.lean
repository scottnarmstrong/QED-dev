/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisShell
public import QED.FourLoop.SetTwo.CenterAxisLocal
public import QED.FourLoop.SetTwo.HostMixCriterion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Restore the electron mass without changing the shell subtractions
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

variable {ψ : ℝ → ℝ}
open QED.TwoLoop.UnitLLink

open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose

open SpectralLift

theorem normalize_restore (hm : 0 < P.m) (R : ℝ → ℝ) :
    Frame.normalize P (restore P R) = R := by
  funext s
  have h := pow_ne_zero 2 hm.ne'
  rw [Frame.normalize,restore,mul_div_cancel_left₀ _ h,mul_div_cancel₀ _ h]

theorem restored_tail (hm : 0 < P.m) (R : ℝ → ℝ) (x : ℝ) :
    photonTail (restore P R) (shellArg P.m x) = photonTail R (shellArg 1 x) := by
  have hs : shellArg P.m x = P.m^2 * shellArg 1 x := by simp only [shellArg,one_pow,one_mul]
  rw [photonTail_eq_Ioi,photonTail_eq_Ioi,hs]
  calc
    _ = P.m^2 * ∫ s in Ioi (shellArg 1 x), restore P R (P.m^2*s) := by
      simpa only [smul_eq_mul] using
        (integral_comp_mul_left_Ioi' (restore P R) (shellArg 1 x) (sq_pos_of_pos hm)).symm
    _ = _ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => congrFun (normalize_restore hm R) s

theorem restored_val (hm : 0 < P.m) (R : ℝ → ℝ) :
    seShellVal (restore P R) P.m = seShellVal R 1 := by
  unfold seShellVal
  simp_rw [restored_tail hm R]

theorem restored_slope (hm : 0 < P.m) (R : ℝ → ℝ) :
    seShellSlope (restore P R) P.m = seShellSlope R 1 := by
  have he (x : ℝ) :
      2 * P.m^2 * x * (1+x) * restore P R (shellArg P.m x) =
        2 * (1:ℝ)^2 * x * (1+x) * R (shellArg 1 x) := by
    rw [restore,shellArg,shellArg,one_pow,one_mul,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hm.ne')]
    field_simp [hm.ne']
  unfold seShellSlope
  simp_rw [he,restored_tail hm R]

theorem value_as_val (R : ℝ → ℝ) : (∫ x, valueAt R x ∂interval) = val R := by
  rw [val,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem mass_as_val (R : ℝ → ℝ) : (∫ x, massAt R x ∂interval) = massVal R := by
  rw [massVal,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
end
end QED.ChainPilot.Centered
end
