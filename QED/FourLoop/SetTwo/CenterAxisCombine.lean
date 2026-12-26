/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisShell
public import QED.FourLoop.SetTwo.CenterAxisMass
import all QED.ChainProof.SetCRegBndShell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cancellation of the shared tail and heavy logarithms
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

theorem slope_error (h : Ready T R) (hT : 1 ≤ T) (a b : ℝ) :
    |(oneLoopF2 1 a - oneLoopF2 1 b) * (seShellSlope R 1 + 1/2 * photonTail R 0) / 2|
      ≤ 8 / √T := by
  have hf : |oneLoopF2 1 a - oneLoopF2 1 b| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_oneLoopF2_le_one _ _)
      (norm_oneLoopF2_le_one _ _)).trans_eq (by norm_num))
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs := norm_seShellSlope_add_tail_le h hT
  rw [Real.norm_eq_abs] at hs
  exact (div_le_div_of_nonneg_right (mul_le_mul hf hs (abs_nonneg _) (by norm_num))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem val_error (h : Ready T R) (a b : ℝ) :
    |(selfVm a - selfVm b) * (seShellVal R 1 - 3/2 * photonTail R 0)| ≤ 48 / √T := by
  have hv : |selfVm a - selfVm b| ≤ 6 := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans
      ((add_le_add (norm_selfVm_le_three _) (norm_selfVm_le_three _)).trans (by norm_num))
  have hs := norm_seShellVal_sub_tail_le h
  rw [Real.norm_eq_abs] at hs
  rw [abs_mul]
  exact (mul_le_mul hv hs (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The shared term `Q` and both occurrences of the heavy logarithm `L`
cancel exactly. No separate regulator bound on either one enters the estimate. -/
theorem combine {A So Si Co Ci F V Q L W Z D M U B : ℝ}
    (hL : |A + D * Z - F / 4 * Q| ≤ 234 / √T)
    (hSo : |2 * So - (3 * L * W - L * Z)| ≤ 250 / √T)
    (hSi : |2 * Si - (-F / 2 + 3 * V / 2) * Q| ≤ 200 / √T)
    (hCo : |2 * Co - L * Z| ≤ 250 / √T)
    (hCi : |2 * Ci - F / 2 * Q| ≤ 200 / √T)
    (hM : |M * W - 3 * L * W| ≤ 9 / 2 / √T)
    (hU : |F * (U + 1/2 * Q) / 2| ≤ 8 / √T)
    (hB : |V * (B - 3/2 * Q)| ≤ 48 / √T) :
    |A + 2 * (Co + Ci + So + Si) + (D * Z - M * W + (F * U / 2 - V * B))| ≤
       (2389/2) / √T := by
  rw [abs_le] at *
  constructor
  · linear_combination hL.1 + hSo.1 + hSi.1 + hCo.1 + hCi.1 + hM.2 + hU.1 + hB.2
  · linear_combination hL.2 + hSo.2 + hSi.2 + hCo.2 + hCi.2 + hM.1 + hU.2 + hB.1
end
end QED.ChainPilot.Centered
end
