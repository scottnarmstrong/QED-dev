/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.Wheel.Triangle
public import QED.Polylog.Zeta5
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The period of the wheel with four spokes

* `lintegral_angle`: the integral over the angle;
* `lintegral_logs`: the integrals over the three radii, as a series;
* `lintegral_period`: **the period is `20 ζ(5)`**.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.LoopD.Wheel

/-- The denominator `1 - 2 s cos θ + s ^ 2` is positive. -/
theorem den_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : 0 < 1 - 2 * s * Real.cos θ + s ^ 2 := by
  nlinarith [mul_nonneg hs.1.le (sub_nonneg.2 (Real.cos_le_one θ)),
    mul_pos (sub_pos.2 hs.2) (sub_pos.2 hs.2)]

/-- An antiderivative of `sin θ ^ 2 / (1 - 2 s cos θ + s ^ 2)`. -/
noncomputable def anglePrim (s θ : ℝ) : ℝ :=
  θ / 2 + Real.sin θ / (2 * s) -
    (1 - s ^ 2) / (2 * s ^ 2) * Real.arctan (s * Real.sin θ / (1 - s * Real.cos θ))

/-- The derivative of `anglePrim`. -/
theorem hasDerivAt_anglePrim {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (anglePrim s) (Real.sin θ ^ 2 / (1 - 2 * s * Real.cos θ + s ^ 2)) θ := by
  have hD := den_pos hs θ
  obtain ⟨hs0, hs1⟩ := hs
  have hv : 0 < 1 - s * Real.cos θ := by nlinarith [Real.cos_le_one θ]
  have hq := ((Real.hasDerivAt_sin θ).const_mul s).div
    (((Real.hasDerivAt_cos θ).const_mul s).const_sub 1) hv.ne'
  have h := (((hasDerivAt_id θ).div_const 2).add ((Real.hasDerivAt_sin θ).div_const (2 * s))).sub
    (hq.arctan.const_mul ((1 - s ^ 2) / (2 * s ^ 2)))
  refine h.congr_deriv ?_
  have hc := Real.sin_sq_add_cos_sq θ
  have e : 1 + (s * Real.sin θ / (1 - s * Real.cos θ)) ^ 2 =
      (1 - 2 * s * Real.cos θ + s ^ 2) / (1 - s * Real.cos θ) ^ 2 := by
    field_simp
    linear_combination s ^ 2 * hc
  have e2 : 1 / (1 + (s * Real.sin θ / (1 - s * Real.cos θ)) ^ 2) *
      ((s * Real.cos θ * (1 - s * Real.cos θ) - s * Real.sin θ * -(s * -Real.sin θ)) /
        (1 - s * Real.cos θ) ^ 2) =
      (s * Real.cos θ - s ^ 2) / (1 - 2 * s * Real.cos θ + s ^ 2) := by
    rw [e]
    field_simp
    linear_combination (-s) * hc
  simp only [Pi.div_apply] at *
  have hy : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  rw [e2, hy]
  obtain ⟨D, hDe⟩ : ∃ D, D = 1 - 2 * s * Real.cos θ + s ^ 2 := ⟨_, rfl⟩
  rw [← hDe] at hD ⊢
  field_simp
  rw [hDe]
  ring

/-- The integral over the angle. -/
theorem lintegral_angle {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≠ t) :
    ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ ^ 2 /
      ((1 - 2 * s * Real.cos θ + s ^ 2) * (1 - 2 * t * Real.cos θ + t ^ 2))) =
        ENNReal.ofReal (Real.pi / 2 / (1 - s * t)) := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have ht0 : t ≠ 0 := ht.1.ne'
  have h1 : 1 - s * t ≠ 0 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : t - s ≠ 0 := sub_ne_zero.2 hst.symm
  have hd : ∀ θ, HasDerivAt (fun θ => s * t / ((t - s) * (1 - s * t)) *
      (anglePrim t θ / s - anglePrim s θ / t)) (Real.sin θ ^ 2 /
      ((1 - 2 * s * Real.cos θ + s ^ 2) * (1 - 2 * t * Real.cos θ + t ^ 2))) θ := by
    intro θ
    have hD := (den_pos hs θ).ne'
    have hE := (den_pos ht θ).ne'
    refine ((((hasDerivAt_anglePrim ht θ).div_const s).sub
      ((hasDerivAt_anglePrim hs θ).div_const t)).const_mul _).congr_deriv ?_
    obtain ⟨D, hDe⟩ : ∃ D, D = 1 - 2 * s * Real.cos θ + s ^ 2 := ⟨_, rfl⟩
    obtain ⟨E, hEe⟩ : ∃ E, E = 1 - 2 * t * Real.cos θ + t ^ 2 := ⟨_, rfl⟩
    rw [← hDe] at hD ⊢
    rw [← hEe] at hE ⊢
    field_simp
    rw [hDe, hEe]
    ring
  rw [lintegral_Ioo_deriv Real.pi_pos.le (fun θ _ => (hd θ).continuousAt.continuousWithinAt)
    (fun θ _ => hd θ) fun θ _ => by
      have := den_pos hs θ
      have := den_pos ht θ
      positivity]
  congr 1
  simp only [anglePrim, Real.sin_pi, Real.sin_zero, mul_zero, zero_div, Real.arctan_zero]
  field_simp
  ring

/-- The integral of a power times the logarithm. -/
theorem lintegral_pow_log {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (n : ℕ) :
    ∫⁻ s in Ioo 0 r, ENNReal.ofReal (s ^ n * -Real.log s) =
      ENNReal.ofReal (r ^ (n + 1) * (1 / ((n : ℝ) + 1) ^ 2 - Real.log r / ((n : ℝ) + 1))) := by
  have hm : (n : ℝ) + 1 ≠ 0 := by positivity
  have hc : Continuous fun s : ℝ =>
      s ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - s ^ n * (s * Real.log s) / ((n : ℝ) + 1) :=
    ((continuous_pow _).div_const _).sub
      (((continuous_pow _).mul Real.continuous_mul_log).div_const _)
  rw [lintegral_Ioo_deriv hr.le hc.continuousOn]
  · congr 1
    simp only [zero_mul, mul_zero, zero_div, sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, not_false_eq_true, zero_pow]
    ring
  · intro s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have h := (((hasDerivAt_pow (n + 1) s).div_const (((n : ℝ) + 1) ^ 2)).sub
      (((hasDerivAt_pow (n + 1) s).mul (Real.hasDerivAt_log hs0)).div_const ((n : ℝ) + 1)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · push_cast
      field_simp
      ring
    · simp only [Pi.sub_apply, Pi.mul_apply]
      ring
  · intro s hs
    have := Real.log_nonpos hs.1.le (hs.2.le.trans hr1)
    exact mul_nonneg (pow_nonneg hs.1.le _) (by linarith)

/-- The last of the integrals over the radii. -/
theorem lintegral_pow_log_sq (n : ℕ) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * n + 1) *
      (1 / ((n : ℝ) + 1) ^ 2 - Real.log r / ((n : ℝ) + 1)) ^ 2) =
        ENNReal.ofReal (5 / 4 * (1 / ((n : ℝ) + 1) ^ 5)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) + 1 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by rw [hm]; positivity
  rw [← hm]
  have hc : Continuous fun r : ℝ => 5 / (4 * m ^ 5) * r ^ (2 * n + 2) -
      3 / (2 * m ^ 4) * (r ^ (2 * n + 1) * (r * Real.log r)) +
      1 / (2 * m ^ 3) * (r ^ (2 * n) * (r * Real.log r) ^ 2) := by
    have := Real.continuous_mul_log
    fun_prop
  rw [lintegral_Ioo_deriv zero_le_one hc.continuousOn]
  · congr 1
    simp only [Real.log_one, one_pow, mul_zero, zero_mul, ne_eq, Nat.add_eq_zero_iff,
      OfNat.ofNat_ne_zero, and_false, not_false_eq_true, zero_pow]
    field_simp
    ring
  · intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hl := Real.hasDerivAt_log hr0
    have hp := hasDerivAt_pow (2 * n + 2) r
    have h := ((hp.const_mul (5 / (4 * m ^ 5))).sub
      ((hp.mul hl).const_mul (3 / (2 * m ^ 4)))).add
      ((hp.mul (hl.pow 2)).const_mul (1 / (2 * m ^ 3)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · have e : ((2 * n + 2 : ℕ) : ℝ) = 2 * m := by rw [hm]; push_cast; ring
      have e2 : 2 * n + 2 - 1 = 2 * n + 1 := rfl
      rw [e, e2]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
      field_simp
      ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      ring
  · intro r hr
    have := hr.1
    positivity

/-- The integrals over two radii, as a series. -/
theorem lintegral_two {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∫⁻ s in Ioo 0 r, ∫⁻ t in Ioo 0 r,
      ENNReal.ofReal (Real.log s * Real.log t / (r * (1 - s * t))) =
        ∑' n : ℕ, ENNReal.ofReal (r ^ (2 * n + 1) *
          (1 / ((n : ℝ) + 1) ^ 2 - Real.log r / ((n : ℝ) + 1)) ^ 2) := by
  have hj : ∀ n : ℕ, Measurable fun s : ℝ => ENNReal.ofReal (s ^ n * -Real.log s) := by
    intro n
    fun_prop
  have h1 : ∀ s ∈ Ioo 0 r, ∀ t ∈ Ioo 0 r,
      ENNReal.ofReal (Real.log s * Real.log t / (r * (1 - s * t))) =
        ∑' n : ℕ, ENNReal.ofReal (1 / r) *
          (ENNReal.ofReal (s ^ n * -Real.log s) * ENNReal.ofReal (t ^ n * -Real.log t)) := by
    intro s hs t ht
    have hs0 : 0 < s := hs.1
    have ht0 : 0 < t := ht.1
    have ls : 0 ≤ -Real.log s := by linarith [Real.log_nonpos hs0.le (hs.2.trans hr1).le]
    have lt : 0 ≤ -Real.log t := by linarith [Real.log_nonpos ht0.le (ht.2.trans hr1).le]
    have hst : s * t < 1 := by nlinarith [hs.2, ht.2]
    have hg := (hasSum_geometric_of_lt_one (mul_pos hs0 ht0).le hst).mul_left
      (1 / r * (-Real.log s * -Real.log t))
    have e : Real.log s * Real.log t / (r * (1 - s * t)) =
        1 / r * (-Real.log s * -Real.log t) * (1 - s * t)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [e, ← hg.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hg.summable]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo fun s hs =>
    setLIntegral_congr_fun measurableSet_Ioo (h1 s hs)]
  have h2 : ∀ s : ℝ, ∫⁻ t in Ioo 0 r, ∑' n : ℕ, ENNReal.ofReal (1 / r) *
      (ENNReal.ofReal (s ^ n * -Real.log s) * ENNReal.ofReal (t ^ n * -Real.log t)) =
      ∑' n : ℕ, ENNReal.ofReal (1 / r) * (ENNReal.ofReal (s ^ n * -Real.log s) *
        ∫⁻ t in Ioo 0 r, ENNReal.ofReal (t ^ n * -Real.log t)) := by
    intro s
    rw [lintegral_tsum fun n => (((hj n).const_mul _).const_mul _).aemeasurable]
    refine tsum_congr fun n => ?_
    rw [lintegral_const_mul _ ((hj n).const_mul _), lintegral_const_mul _ (hj n)]
  simp only [h2]
  rw [lintegral_tsum fun n => (((hj n).mul_const _).const_mul _).aemeasurable]
  refine tsum_congr fun n => ?_
  have hl : 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 - Real.log r / ((n : ℝ) + 1) := by
    have : Real.log r / ((n : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hr.le hr1.le) (by positivity)
    have : 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    linarith
  rw [lintegral_const_mul _ ((hj n).mul_const _), lintegral_mul_const _ (hj n),
    lintegral_pow_log hr hr1.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- The integrals over the radii. -/
theorem lintegral_logs :
    ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo 0 r, ∫⁻ t in Ioo 0 r,
      ENNReal.ofReal (Real.log s * Real.log t / (r * (1 - s * t))) =
        ENNReal.ofReal (5 / 4 * Polylog.zeta5) := by
  have hz := Polylog.hasSum_zeta5.mul_left (5 / 4)
  rw [setLIntegral_congr_fun measurableSet_Ioo fun r hr => lintegral_two hr.1 hr.2,
    lintegral_tsum fun n => by fun_prop, ← hz.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hz.summable]
  exact tsum_congr lintegral_pow_log_sq

/-- The integral over the angle in `lintegral_period`, for a radius below `1`. -/
theorem lintegral_radius {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (4 / Real.pi * r * Real.sin θ ^ 2) *
        tri (r ^ 2) (1 - 2 * r * Real.cos θ + r ^ 2) ^ 2 =
      ENNReal.ofReal 8 * ∫⁻ s in Ioo 0 r, ∫⁻ t in Ioo 0 r,
        ENNReal.ofReal (Real.log s * Real.log t / (r * (1 - s * t))) := by
  have hpi := Real.pi_pos
  have hsub : ∀ {s : ℝ}, s ∈ Ioo 0 r → s ∈ Ioo (0 : ℝ) 1 := fun hs => ⟨hs.1, hs.2.trans hr1⟩
  have hA : ∀ θ : ℝ, Measurable fun s : ℝ =>
      ENNReal.ofReal (-2 * Real.log s / (1 - 2 * s * Real.cos θ + s ^ 2)) := by
    intro θ
    fun_prop
  calc _ = ∫⁻ θ in Ioo 0 Real.pi, (∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (4 / Real.pi * r * Real.sin θ ^ 2) * (ENNReal.ofReal (1 / r) ^ 2 *
            (ENNReal.ofReal (-2 * Real.log p.1 / (1 - 2 * p.1 * Real.cos θ + p.1 ^ 2)) *
              ENNReal.ofReal (-2 * Real.log p.2 / (1 - 2 * p.2 * Real.cos θ + p.2 ^ 2))))
            ∂((volume.restrict (Ioo 0 r)).prod (volume.restrict (Ioo 0 r)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
        have hsin := Real.sin_pos_of_mem_Ioo hθ
        have hc : |Real.cos θ| < 1 := by
          rw [← sq_lt_one_iff_abs_lt_one]
          nlinarith [Real.sin_sq_add_cos_sq θ]
        change ENNReal.ofReal _ * tri _ _ ^ 2 = _
        rw [tri_eq hr hr1 hc, lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop),
          lintegral_prod_mul (hA θ).aemeasurable (hA θ).aemeasurable, mul_pow, sq (lintegral _ _)]
    _ = ∫⁻ p : ℝ × ℝ, (∫⁻ θ in Ioo 0 Real.pi,
          ENNReal.ofReal (4 / Real.pi * r * Real.sin θ ^ 2) * (ENNReal.ofReal (1 / r) ^ 2 *
            (ENNReal.ofReal (-2 * Real.log p.1 / (1 - 2 * p.1 * Real.cos θ + p.1 ^ 2)) *
              ENNReal.ofReal (-2 * Real.log p.2 / (1 - 2 * p.2 * Real.cos θ + p.2 ^ 2)))))
            ∂((volume.restrict (Ioo 0 r)).prod (volume.restrict (Ioo 0 r))) :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))
    _ = ∫⁻ s in Ioo 0 r, ∫⁻ t in Ioo 0 r, ∫⁻ θ in Ioo 0 Real.pi,
          ENNReal.ofReal (4 / Real.pi * r * Real.sin θ ^ 2) * (ENNReal.ofReal (1 / r) ^ 2 *
            (ENNReal.ofReal (-2 * Real.log s / (1 - 2 * s * Real.cos θ + s ^ 2)) *
              ENNReal.ofReal (-2 * Real.log t / (1 - 2 * t * Real.cos θ + t ^ 2)))) := by
        refine lintegral_prod _ (Measurable.aemeasurable ?_)
        refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (4 / Real.pi * r * Real.sin q.2 ^ 2) * (ENNReal.ofReal (1 / r) ^ 2 *
            (ENNReal.ofReal (-2 * Real.log q.1.1 /
                (1 - 2 * q.1.1 * Real.cos q.2 + q.1.1 ^ 2)) *
              ENNReal.ofReal (-2 * Real.log q.1.2 /
                (1 - 2 * q.1.2 * Real.cos q.2 + q.1.2 ^ 2))))) ?_
        fun_prop
    _ = ∫⁻ s in Ioo 0 r, ∫⁻ t in Ioo 0 r, ENNReal.ofReal 8 *
          ENNReal.ofReal (Real.log s * Real.log t / (r * (1 - s * t))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        refine lintegral_congr_ae ?_
        have hne : ∀ᵐ t ∂(volume.restrict (Ioo 0 r)), t ≠ s :=
          ae_restrict_of_ae (Measure.ae_ne volume s)
        filter_upwards [hne, ae_restrict_mem measurableSet_Ioo] with t hts ht
        have ls : 0 ≤ -Real.log s := by
          linarith [Real.log_nonpos hs.1.le (hsub hs).2.le]
        have lt : 0 ≤ -Real.log t := by
          linarith [Real.log_nonpos ht.1.le (hsub ht).2.le]
        have hst : 0 < 1 - s * t := by nlinarith [hs.1, ht.1, (hsub hs).2, (hsub ht).2]
        have e : ∀ θ : ℝ, ENNReal.ofReal (4 / Real.pi * r * Real.sin θ ^ 2) *
            (ENNReal.ofReal (1 / r) ^ 2 *
              (ENNReal.ofReal (-2 * Real.log s / (1 - 2 * s * Real.cos θ + s ^ 2)) *
                ENNReal.ofReal (-2 * Real.log t / (1 - 2 * t * Real.cos θ + t ^ 2)))) =
            ENNReal.ofReal (16 / (Real.pi * r) * (-Real.log s * -Real.log t)) *
              ENNReal.ofReal (Real.sin θ ^ 2 / ((1 - 2 * s * Real.cos θ + s ^ 2) *
                (1 - 2 * t * Real.cos θ + t ^ 2))) := by
          intro θ
          have hD := den_pos (hsub hs) θ
          have hE := den_pos (hsub ht) θ
          have h2 : 0 ≤ -2 * Real.log s / (1 - 2 * s * Real.cos θ + s ^ 2) :=
            div_nonneg (by linarith) hD.le
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul h2,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
        simp only [e]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_angle (hsub hs) (hsub ht) hts.symm,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        field_simp
        ring
    _ = _ := by
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The image of the unit interval under the inversion. -/
theorem image_inv : (fun r : ℝ => r⁻¹) '' Ioo 0 1 = Ioi 1 := by
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (one_lt_inv₀ hr.1).2 hr.2
  · intro hx
    have hx : 1 < x := hx
    exact ⟨x⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ hx⟩, inv_inv x⟩

/-- **The period.** -/
theorem lintegral_period :
    ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 Real.pi,
      ENNReal.ofReal (4 / Real.pi * r * Real.sin θ ^ 2) *
        tri (r ^ 2) (1 - 2 * r * Real.cos θ + r ^ 2) ^ 2 =
          ENNReal.ofReal (20 * Polylog.zeta5) := by
  have hpi := Real.pi_pos
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ENNReal, g = fun r => ∫⁻ θ in Ioo 0 Real.pi,
      ENNReal.ofReal (4 / Real.pi * r * Real.sin θ ^ 2) *
        tri (r ^ 2) (1 - 2 * r * Real.cos θ + r ^ 2) ^ 2 := ⟨_, rfl⟩
  have h1 : ∫⁻ r in Ioo (0 : ℝ) 1, g r = ENNReal.ofReal (10 * Polylog.zeta5) := by
    rw [hg, setLIntegral_congr_fun measurableSet_Ioo fun r hr => lintegral_radius hr.1 hr.2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_logs,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have h2 : ∫⁻ r in Ioi (1 : ℝ), g r = ∫⁻ r in Ioo (0 : ℝ) 1, g r := by
    rw [← image_inv, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun r hr => (hasDerivAt_inv hr.1.ne').hasDerivWithinAt) inv_injective.injOn]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr0 : 0 < r := hr.1
    simp only [hg]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hQ : 0 ≤ 1 - 2 * r⁻¹ * Real.cos θ + r⁻¹ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (r⁻¹ - Real.cos θ), sq_nonneg (Real.sin θ)]
    have e1 : 1 / r⁻¹ ^ 2 = r ^ 2 := by field_simp
    have e2 : (1 - 2 * r⁻¹ * Real.cos θ + r⁻¹ ^ 2) / r⁻¹ ^ 2 =
        1 - 2 * r * Real.cos θ + r ^ 2 := by
      field_simp
      ring
    have e3 : |-(r ^ 2)⁻¹| = (r ^ 2)⁻¹ := by rw [abs_neg, abs_of_pos (by positivity)]
    change ENNReal.ofReal _ * (ENNReal.ofReal _ * tri _ _ ^ 2) = ENNReal.ofReal _ * tri _ _ ^ 2
    rw [tri_inv (by positivity) hQ, e1, e2, e3, mul_pow, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have h3 : ∫⁻ r in Ioi (0 : ℝ), g r =
      (∫⁻ r in Ioo (0 : ℝ) 1, g r) + ∫⁻ r in Ioi (1 : ℝ), g r := by
    rw [← Ioo_union_Ici_eq_Ioi (zero_lt_one' ℝ), lintegral_union measurableSet_Ici
      (Set.disjoint_left.2 fun x hx hy => absurd hx.2 (not_lt.2 hy)),
      setLIntegral_congr Ioi_ae_eq_Ici]
  have hz := Polylog.zeta5_pos
  rw [hg] at h1 h2 h3
  rw [h3, h2, h1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end QED.FourLoop.LoopD.Wheel

end
