/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import QED.FourLoop.SetTwoB.TwinSpaceStartConst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The logarithms of two and three with 150 decimals

`log 2` and `log 3` follow from `log (9/8) = 2 log 3 - 3 log 2` and `log (4/3) = 2 log 2 - log 3`,
and these two from the series of `log (1 - x)` at `x = 1/9` and `x = 1/4`.
-/

@[expose] public section

open Real

namespace QED.ChainPilot.Twin.Space.Start.Log
noncomputable section

/-- The partial sum with `n` terms of the series of `-log (1 - 1/m)`. -/
def series (m n : ℕ) : ℚ := ∑ i ∈ Finset.range n, (1 / m) ^ (i + 1) / (i + 1)

theorem series_near {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    |(series m n : ℝ) + log (1 - 1 / m)| ≤ 2 / m ^ (n + 1) := by
  have h₀ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h₀
  have h₂ : (0 : ℝ) < 1 / m := by positivity
  have h₃ : |(1 : ℝ) / m| = 1 / m := abs_of_pos h₂
  have h := abs_log_sub_add_sum_range_le (x := 1 / (m : ℝ)) (by rw [h₃]; linarith) n
  have e : ∑ i ∈ Finset.range n, (1 / (m : ℝ)) ^ (i + 1) / (i + 1) = (series m n : ℝ) := by
    rw [series]; push_cast; rfl
  rw [e, h₃] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith), one_div_pow, div_mul_eq_mul_div, one_div]
  have h₄ : (0 : ℝ) < ((m : ℝ) ^ (n + 1))⁻¹ := by positivity
  rw [div_eq_mul_inv]
  nlinarith

/-- `log 2` with 156 decimals. -/
def logTwo : ℚ :=
  (693147180559945309417232121458176568075500134360255254120680009493393621969694 * 10 ^ 78 +
    715605863326996418687542001481020570685733685520235758130557032670751635075962) / 10 ^ 156

/-- `log 3` with 156 decimals. -/
def logThree : ℚ :=
  (1098612288668109691395245236922525704647490557822749451734694333637494293218608 * 10 ^ 78 +
    966873615754813732088787970029065957865742368004225930519821052801870767277411) / 10 ^ 156

/-- The first linear combination against the partial sum, by a computation with rational numbers. -/
theorem nine : |2 * logThree - 3 * logTwo - series 9 160| ≤ 1 / 10 ^ 152 := by decide +kernel
/-- The second linear combination against the partial sum. -/
theorem four : |2 * logTwo - logThree - series 4 255| ≤ 1 / 10 ^ 152 := by decide +kernel

theorem combine {a b x y u v e : ℝ} (h₁ : |2 * y - 3 * x - u| ≤ e) (h₂ : |2 * x - y - v| ≤ e)
    (h₃ : |u + (3 * a - 2 * b)| ≤ e) (h₄ : |v + (b - 2 * a)| ≤ e) :
    |a - x| ≤ 6 * e ∧ |b - y| ≤ 14 * e := by
  rw [abs_le] at h₁ h₂ h₃ h₄
  refine ⟨abs_le.mpr ?_, abs_le.mpr ?_⟩ <;> constructor <;>
    linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

theorem both : |log 2 - logTwo| ≤ 6 * (1 / 10 ^ 152) ∧
    |log 3 - logThree| ≤ 14 * (1 / 10 ^ 152) := by
  have h₁ := (Rat.cast_le (K := ℝ)).mpr nine
  have h₂ := (Rat.cast_le (K := ℝ)).mpr four
  have h₃ := series_near (m := 9) (by norm_num) 160
  have h₄ := series_near (m := 4) (by norm_num) 255
  have e₁ : log (1 - 1 / (9 : ℕ)) = 3 * log 2 - 2 * log 3 := by
    rw [show (1 - 1 / (9 : ℕ) : ℝ) = 2 ^ 3 / 3 ^ 2 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow, log_pow]
    norm_num
  have e₂ : log (1 - 1 / (4 : ℕ)) = log 3 - 2 * log 2 := by
    rw [show (1 - 1 / (4 : ℕ) : ℝ) = 3 / 2 ^ 2 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow]
    norm_num
  push_cast at h₁ h₂
  rw [e₁] at h₃
  rw [e₂] at h₄
  exact combine h₁ h₂ (h₃.trans (by norm_num)) (h₄.trans (by norm_num))

/-- **`log 2` with 150 decimals.** -/
theorem log_two_near : |log 2 - logTwo| ≤ 1 / 10 ^ 150 := both.1.trans (by norm_num)

/-- **`log 3` with 150 decimals.** -/
theorem log_three_near : |log 3 - logThree| ≤ 1 / 10 ^ 150 := both.2.trans (by norm_num)

/-- The approximations with 150 decimals. -/
def sharp : Logs := ⟨logTwo, logThree, 1 / 10 ^ 150, 1 / 10 ^ 150⟩

theorem sharp_near : sharp.Near where
  two := by simpa [sharp] using log_two_near
  three := by simpa [sharp] using log_three_near
  small := by decide +kernel
  coarse := by decide +kernel

end
end QED.ChainPilot.Twin.Space.Start.Log
end
