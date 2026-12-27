/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import QED.FourLoop.Quadrature.EtaCert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The start values at `s = 4/3`: the logarithms

Enclosures of `log 2` and `log 3` with one hundred decimals. The second follows from the first and
from the series of `log (1 - x)` at `x = 1/9`, since `log (9/8) = 2 log 3 - 3 log 2`.
-/

@[expose] public section

open Real

namespace QED.ChainPilot.Twin.Space.Start
noncomputable section

/-- One hundred decimals of `log 2`. -/
def logTwo : ℚ :=
  (69314718055994530941723212145817656807550013436025 * 10 ^ 50 +
    52541206800094933936219696947156058633269964186875) / 10 ^ 100

/-- One hundred decimals of `log 3`. -/
def logThree : ℚ :=
  (109861228866810969139524523692252570464749055782274 * 10 ^ 50 +
    94517346943336374942932186089668736157548137320887) / 10 ^ 100

theorem log_two_near : |log 2 - logTwo| ≤ 1 / 10 ^ 100 := by
  have h := QFT.MomentBounds.logTwo
  rw [abs_le, logTwo]
  push_cast
  constructor <;> linarith only [h.1, h.2]

/-- The partial sum of the series of `-log (1 - 1/9)`. -/
def series : ℚ := ∑ i ∈ Finset.range 110, (1 / 9) ^ (i + 1) / (i + 1)

/-- The value of the partial sum, by a computation with rational numbers. -/
theorem series_near : |2 * logThree - 3 * logTwo - series| ≤ 3 / 10 ^ 100 := by
  decide +kernel

theorem log_three_near : |log 3 - logThree| ≤ 4 / 10 ^ 100 := by
  have h₁ := abs_log_sub_add_sum_range_le (x := 1 / 9) (by norm_num [abs_of_pos]) 110
  have h₂ : log (1 - 1 / 9) = 3 * log 2 - 2 * log 3 := by
    rw [show (1 - 1 / 9 : ℝ) = 2 ^ 3 / 3 ^ 2 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow, log_pow]
    norm_num
  have h₃ : ∑ i ∈ Finset.range 110, (1 / 9 : ℝ) ^ (i + 1) / (i + 1) = (series : ℝ) := by
    rw [series]; push_cast; rfl
  have h₄ : |(1 / 9 : ℝ)| ^ (110 + 1) / (1 - |(1 / 9 : ℝ)|) ≤ 1 / 10 ^ 100 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  have h₅ : |2 * (logThree : ℝ) - 3 * logTwo - series| ≤ 3 / 10 ^ 100 := by
    have := (Rat.cast_le (K := ℝ)).mpr series_near
    push_cast at this
    exact this
  have h₆ := log_two_near
  rw [h₂, h₃] at h₁
  have h₇ := h₁.trans h₄
  rw [abs_le] at h₅ h₆ h₇ ⊢
  constructor <;> linarith [h₅.1, h₅.2, h₆.1, h₆.2, h₇.1, h₇.2]

/-! ### Enclosures of the two logarithms -/

/-- Rational approximations of `log 2` and `log 3` with bounds of their errors. -/
structure Logs where
  two : ℚ
  three : ℚ
  errTwo : ℚ
  errThree : ℚ

/-- The approximations have the stated errors. The last two fields are coarse bounds. -/
structure Logs.Near (l : Logs) : Prop where
  two : |Real.log 2 - l.two| ≤ l.errTwo
  three : |Real.log 3 - l.three| ≤ l.errThree
  small : l.errTwo ≤ 1 / 10
  coarse : |l.three| + l.errThree ≤ 2

theorem Logs.Near.log_three_le {l : Logs} (h : l.Near) : |Real.log 3| ≤ 2 := by
  have h₁ := (Rat.cast_le (K := ℝ)).mpr h.coarse
  push_cast at h₁
  have h₂ := abs_sub_abs_le_abs_sub (Real.log 3) (l.three : ℝ)
  linarith [h.three]

/-- The approximations with one hundred decimals. -/
def logsHundred : Logs := ⟨logTwo, logThree, 1 / 10 ^ 100, 4 / 10 ^ 100⟩

theorem logsHundred_near : logsHundred.Near where
  two := by simpa [logsHundred] using log_two_near
  three := by simpa [logsHundred] using log_three_near
  small := by decide +kernel
  coarse := by decide +kernel

end
end QED.ChainPilot.Twin.Space.Start
end
