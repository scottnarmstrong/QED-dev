/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.UnitXCloseNewton
import QED.TwoLoop.UnitXGraphReduce
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Power bounds under a change of dimension

Near four dimensions the change in either denominator contributes a product
of coordinate powers with exponent (1/20). We use the monomial lower
bounds from `QED/TwoLoop/UnitXCloseNewton.lean`.
-/

public section

namespace QED.DimReg.CrossedBridge

open Complex QED.TwoLoop.UnitXClose QED.TwoLoop.UnitXGraph

private theorem gXU_le_one {A M c a b : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : A + M + c + a + b = 1) :
    gXU A M c a b ≤ 1 := by
  have hn : 0 ≤ (A + M + c + a + b) ^ 2 - gXU A M c a b := by
    unfold gXU
    ring_nf
    positivity
  rw [hs, one_pow, sub_nonneg] at hn
  exact hn

private theorem gXEn_le_one {A M c a b : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : A + M + c + a + b = 1) :
    gXEn A M c a b ≤ 1 := by
  have hn : 0 ≤ (A + M + c + a + b) ^ 3 - gXEn A M c a b := by
    unfold gXEn
    ring_nf
    positivity
  rw [hs, one_pow, sub_nonneg] at hn
  exact hn

private theorem dimreg_perturbation_bound {A M c a b h : ℝ} (hA : 0 < A) (hM : 0 < M)
    (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hs : ∑ k, gz A M c a b k = 1)
    (hz1 : ∀ k, gz A M c a b k ≤ 1) (hh : |h| ≤ 1 / 100) :
    gXU A M c a b ^ (-(3 * h / 2)) * gXEn A M c a b ^ h ≤
      mono (gz A M c a b) (fun _ => (-1 / 20 : ℝ)) := by
  have hU := gXU_pos hA hM hc ha hb
  have hH : 0 < gXEn A M c a b := by unfold gXEn; positivity
  have hs' : A + M + c + a + b = 1 := by
    simpa only [Fin.sum_univ_five, gz, Matrix.cons_val] using hs
  have hU1 := gXU_le_one hA.le hM.le hc.le ha.le hb.le hs'
  have hH1 := gXEn_le_one hA.le hM.le hc.le ha.le hb.le hs'
  have hU0 : mono (gz A M c a b) (UExpR 0) ≤ gXU A M c a b :=
    mono_UExp_le hA hM hc ha hb 0
  have hH0 : mono (gz A M c a b) (EExpR 0) ≤ gXEn A M c a b :=
    mono_EExp_le hA hM hc ha hb 0
  have hz := gz_pos hA hM hc ha hb
  have hU' := (Real.rpow_le_rpow_of_exponent_ge hU hU1
    (show -(3 / 200 : ℝ) ≤ -(3 * h / 2) by linarith [(abs_le.mp hh).2])).trans
    (Real.rpow_le_rpow_of_nonpos (mono_pos hz _) hU0 (by norm_num))
  have hH' := (Real.rpow_le_rpow_of_exponent_ge hH hH1
    (show -(1 / 100 : ℝ) ≤ h by linarith [(abs_le.mp hh).1])).trans
    (Real.rpow_le_rpow_of_nonpos (mono_pos hz _) hH0 (by norm_num))
  calc
    _ ≤ mono (gz A M c a b) (UExpR 0) ^ (-(3 / 200 : ℝ)) *
        mono (gz A M c a b) (EExpR 0) ^ (-(1 / 100 : ℝ)) :=
      mul_le_mul hU' hH' (by positivity) (Real.rpow_nonneg (mono_pos hz _).le _)
    _ ≤ _ := by
      rw [← mono_smul hz, ← mono_smul hz, ← mono_add hz]
      apply mono_le_of_le_one hz hz1
      intro i
      fin_cases i <;>
        norm_num [UExpR, EExpR, UExp, EExp, Matrix.cons_val, Pi.add_apply, Pi.smul_apply]

private theorem norm_weight_eq (d : ℂ) (m : ℕ) {U H : ℝ} (hU : 0 < U) (hH : 0 < H) :
    ‖(U : ℂ) ^ (-(d / 2)) * (↑(H / U) : ℂ) ^ (d - (↑m + 4)) / (U : ℂ) ^ (m + 2)‖ =
      (U ^ (-(3 * (d.re - 4) / 2)) * H ^ (d.re - 4)) / (U ^ 4 * H ^ m) := by
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hU,
    norm_cpow_eq_rpow_re_of_pos (div_pos hH hU), norm_pow, norm_real,
    Real.norm_eq_abs, abs_of_pos hU, neg_re, div_ofNat_re, sub_re, add_re,
    natCast_re, show (4 : ℂ).re = 4 by norm_num, Real.div_rpow hH.le hU.le]
  rw [← Real.rpow_natCast U (m + 2), ← Real.rpow_natCast U 4, ← Real.rpow_natCast H m]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  have eU :
      -(d.re / 2) - (d.re - ((m : ℝ) + 4)) - ((m : ℝ) + 2) =
        -(3 * (d.re - 4) / 2) - 4 := by ring
  have eH : d.re - ((m : ℝ) + 4) = (d.re - 4) - m := by ring
  calc
    _ = U ^ (-(d.re / 2) - (d.re - ((m : ℝ) + 4)) - ((m : ℝ) + 2)) *
        H ^ (d.re - ((m : ℝ) + 4)) := by
      rw [Real.rpow_sub hU _ ((m : ℝ) + 2), Real.rpow_sub hU _ (d.re - ((m : ℝ) + 4))]
      ring
    _ = _ := by
      rw [eU, eH, Real.rpow_sub hU _ (4 : ℝ), Real.rpow_sub hH _ (m : ℝ)]
      ring

/-- The shifted denominator is bounded by the central denominator with a fixed power loss. -/
theorem norm_xDimensionWeight_le (m : ℕ) {A M c a b : ℝ} (hA : 0 < A) (hM : 0 < M)
    (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hs : ∑ k, gz A M c a b k = 1)
    (hz1 : ∀ k, gz A M c a b k ≤ 1) {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 100) :
    ‖(gXU A M c a b : ℂ) ^ (-(d / 2)) * (gXE A M c a b : ℂ) ^
        (d - (↑m + 4)) / (gXU A M c a b : ℂ) ^ (m + 2)‖ ≤
      mono (gz A M c a b) (fun _ => (-1 / 20 : ℝ)) /
        (gXU A M c a b ^ 4 * gXEn A M c a b ^ m) := by
  have hU := gXU_pos hA hM hc ha hb
  have hH : 0 < gXEn A M c a b := by unfold gXEn; positivity
  have hh : |d.re - 4| ≤ 1 / 100 := by
    simpa only [sub_re, show (4 : ℂ).re = 4 by norm_num] using (abs_re_le_norm (d - 4)).trans hd
  rw [gXE, norm_weight_eq d m hU hH]
  exact div_le_div_of_nonneg_right
    (dimreg_perturbation_bound hA hM hc ha hb hs hz1 hh) (by positivity)

end QED.DimReg.CrossedBridge
