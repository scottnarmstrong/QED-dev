/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassOne
public import QED.FourLoop.SetOneD.ElectronMassTwo
import QED.FourLoop.SetOneD.ElectronPieceBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first mass counterterm without the leading term of a flavour

The counterterm `massOne` is the one of the electron for every flavour, but the leading term that is
subtracted for a flavour of mass `M` (in units of the electron mass) is
`3 exp (-M ^ 2 t) / (4 t)`. `restOn M` is minus the counterterm without this term, set to zero for
`t ≤ 0`.

* `restOn_measurable`: it is measurable on the whole line;
* `restOn_bound`: for `1 ≤ M` it is at most a constant times `logMajor (1 / 2)`.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-- The difference of the exponentials at mass one and at mass `M`. -/
def expGap (M t : ℝ) : ℝ := exp (-t) - exp (-(M ^ 2 * t))

/-- Minus the first mass counterterm, without the leading term at mass `M`, for `0 < t`, and zero
for `t ≤ 0`. -/
def restOn (M : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator fun t => -massOne t - 3 * exp (-(M ^ 2 * t)) / (4 * t)

variable {M t : ℝ}

theorem restOn_pos (ht : 0 < t) : restOn M t = -massOne t - 3 * exp (-(M ^ 2 * t)) / (4 * t) :=
  indicator_of_mem ht _

theorem restOn_split (ht : 0 < t) : restOn M t = massRest t + 3 * expGap M t / (4 * t) := by
  rw [restOn_pos ht, massRest, massLead, expGap]
  ring

theorem restOn_one (ht : 0 < t) : restOn 1 t = massRest t := by
  rw [restOn_split ht, expGap]
  simp

/-- **The first mass counterterm without its leading term is measurable** on the whole line. -/
theorem restOn_measurable (M : ℝ) : Measurable (restOn M) := by
  have hk : StronglyMeasurable fun p : ℝ × ℝ => massKernel p.1 p.2 := by
    refine Measurable.stronglyMeasurable ?_
    unfold massKernel
    fun_prop
  have h1 : StronglyMeasurable fun t : ℝ => ∫ b in Ioi 0, massKernel t b :=
    hk.integral_prod_right (ν := volume.restrict (Ioi 0))
  have h2 : Measurable fun t : ℝ => 3 * exp (-(M ^ 2 * t)) / (4 * t) := by fun_prop
  have h3 := ((h1.measurable.div_const 4).sub h2).indicator (measurableSet_Ioi (a := (0 : ℝ)))
  convert h3 using 1
  refine indicator_congr fun t ht => ?_
  rw [massOne_eq ht]
  simp only [Pi.sub_apply]
  ring

/-! ### Bounds -/

theorem min_inv_pos (ht : 0 < t) : 0 < min t t⁻¹ := lt_min ht (inv_pos.mpr ht)

theorem min_inv_le_one (_ : 0 < t) : min t t⁻¹ ≤ 1 := by
  rcases le_total t 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)

theorem logMajor_mono {δ ε : ℝ} (h : δ ≤ ε) (ht : 0 < t) : logMajor ε t ≤ logMajor δ t :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge (min_inv_pos ht) (min_inv_le_one ht) h)
    (inv_pos.mpr ht).le

/-- `1 / t` times the smaller of `t` and `1 / t` is below every majorant with exponent at most
one. -/
theorem min_le_logMajor {δ : ℝ} (h : δ ≤ 1) (ht : 0 < t) : t⁻¹ * min t t⁻¹ ≤ logMajor δ t := by
  refine le_trans (le_of_eq ?_) (logMajor_mono h ht)
  rw [logMajor, rpow_one]

theorem expGap_nonneg (hM : 1 ≤ M) (ht : 0 < t) : 0 ≤ expGap M t := by
  have h : 1 ≤ M ^ 2 := one_le_pow₀ hM
  exact sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))

theorem exp_neg_le_inv (ht : 0 < t) : exp (-t) ≤ t⁻¹ := by
  rw [exp_neg]
  exact inv_anti₀ ht (by linarith [add_one_le_exp t])

theorem expGap_le (hM : 1 ≤ M) (ht : 0 < t) : expGap M t ≤ M ^ 2 * min t t⁻¹ := by
  have h : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have h1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h2 := add_one_le_exp (-(M ^ 2 * t))
  have h3 := exp_pos (-(M ^ 2 * t))
  have h4 : 0 < t⁻¹ := inv_pos.mpr ht
  rw [mul_min_of_nonneg _ _ (by positivity), expGap]
  refine le_min (by linarith) ?_
  have := exp_neg_le_inv ht
  nlinarith

/-- **The bound of the first mass counterterm without the leading term at mass `M`.** -/
theorem restOn_bound (hM : 1 ≤ M) (ht : 0 < t) :
    |restOn M t| ≤ (4 + M ^ 2) * logMajor (1 / 2) t := by
  have h1 := massRest_bound ht
  have h2 := expGap_nonneg hM ht
  have h3 := mul_le_mul_of_nonneg_left (expGap_le hM ht) (inv_pos.mpr ht).le
  have h4 := mul_le_mul_of_nonneg_left (min_le_logMajor (δ := 1 / 2) (by norm_num) ht)
    (sq_nonneg M)
  have h5 : 3 * expGap M t / (4 * t) = 3 / 4 * (t⁻¹ * expGap M t) := by field_simp
  have h6 : 0 ≤ t⁻¹ * expGap M t := mul_nonneg (inv_pos.mpr ht).le h2
  rw [restOn_split ht, h5]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 3 / 4 * (t⁻¹ * expGap M t))]
  linarith

end

end QED.FourLoop.QuenchedLoop.Electron

end
