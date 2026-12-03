/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential sector estimate with signed powers of U

The lifted numerator changes the net power of the first Symanzik polynomial.
Both the upper and lower single-monomial bounds have the same order within a
sector, so the bound uses the appropriate one for the sign of that net power.
-/

public section

namespace QED.ChainProof.SetDModel

/-- Exponential majorant for a numerator, one signed power, and a natural
denominator power. -/
theorem sdModel_exp_signedSector_le {num U F CN CL CH CF h u f : ℝ}
    (hCN : 0 ≤ CN) (hCL : 0 < CL) (hCH : 0 < CH) (hCF : 0 < CF)
    (hn : num ≤ CN * Real.exp h) (hU₁ : CL * Real.exp (-u) ≤ U)
    (hU₂ : U ≤ CH * Real.exp (-u)) (hF : CF * Real.exp (-f) ≤ F) (a : ℝ) (b : ℕ) :
    num * U ^ (-a) / F ^ b ≤
      (CN * (if 0 ≤ a then CL else CH) ^ (-a) / CF ^ b) *
        Real.exp (h + a * u + (b : ℝ) * f) := by
  let C := if 0 ≤ a then CL else CH
  have hc : 0 < C := by dsimp [C]; split <;> assumption
  have huv : 0 < U := (mul_pos hCL (Real.exp_pos _)).trans_le hU₁
  have hf₀ : 0 < CF * Real.exp (-f) := mul_pos hCF (Real.exp_pos _)
  have hf : 0 < F := hf₀.trans_le hF
  have hu : U ^ (-a) ≤ (C * Real.exp (-u)) ^ (-a) := by
    by_cases ha : 0 ≤ a
    · simpa only [C, ite_eq_left ha] using
        Real.rpow_le_rpow_of_nonpos (mul_pos hCL (Real.exp_pos _)) hU₁ (neg_nonpos.mpr ha)
    · simpa only [C, ite_eq_right ha] using Real.rpow_le_rpow huv.le hU₂
        (neg_nonneg.mpr (le_of_not_ge ha))
  have hpos : 0 ≤ (C * Real.exp (-u)) ^ (-a) :=
    Real.rpow_nonneg (mul_pos hc (Real.exp_pos _)).le _
  calc
    _ ≤ (CN * Real.exp h * (C * Real.exp (-u)) ^ (-a)) / F ^ b :=
      div_le_div_of_nonneg_right
        (mul_le_mul hn hu (Real.rpow_nonneg huv.le _) (mul_nonneg hCN (Real.exp_pos _).le))
        (pow_nonneg hf.le _)
    _ ≤ (CN * Real.exp h * (C * Real.exp (-u)) ^ (-a)) / (CF * Real.exp (-f)) ^ b :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hCN (Real.exp_pos _).le) hpos)
        (pow_pos hf₀ _) (pow_le_pow_left₀ hf₀.le hF b)
    _ = _ := by
      rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul, mul_pow, ← Real.exp_nat_mul,
        Real.exp_add, Real.exp_add, show -u * -a = a * u by ring,
        mul_neg, Real.exp_neg, div_eq_mul_inv, mul_inv, inv_inv]
      change _ = (CN * C ^ (-a) / CF ^ b) * _
      ring

end QED.ChainProof.SetDModel
