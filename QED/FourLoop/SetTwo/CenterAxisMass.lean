/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndSCMass.lean,
SetCRegBndSCMassBound.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisLocal
public import QED.FourLoop.SetOne.CubicMass
import all QED.ChainProof.SetCRegBndSCMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The signed mass counterterm after heavy-log subtraction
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

theorem mass_error (hrd : Ready T R) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b)
    (hT : 4 ≤ T) :
    |scMassCt a b * massVal R -
      3 * Real.log b * massVal R| ≤ 9 / 2 / √T := by
  have ht : 0 < T := by linarith only [hT]
  have hs : 0 < √T := Real.sqrt_pos.2 ht
  have hs2 : 2 ≤ √T := by
    have := Real.sq_sqrt ht.le
    nlinarith only [hT, this, hs]
  rw [← sub_mul, abs_mul]
  calc
    _ ≤ (9 / 4) * (4 / T) := mul_le_mul (abs_scMassCt_sub_log_le ha ha1 hb)
      (mass_bound hrd) (abs_nonneg _) (by norm_num)
    _ ≤ 9 / 2 / √T := by
      rw [← mul_div_assoc, div_le_div_iff₀ ht hs]
      calc
        _ ≤ 9 / 2 * (√T) ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hs2 hs.le]
        _ = _ := by rw [Real.sq_sqrt ht.le]
end
end QED.ChainPilot.Centered
end
