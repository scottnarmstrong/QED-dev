/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonNumBase
import QED.Polylog.LiCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The photon integral of the one-loop vacuum polarization

For `0 < b ≤ 1/100`, `∫₀¹ Π̂⁽²⁾(b (1-s)²/s) ds = b ((log (1/b) - 1/2)/15 + 47/450)` up to
`b² (6 + 2 log (1 + 1/b))/15`. The integrals are interchanged, and in the inner one
`log (1 + g (1-s)²/s) = log (s+g) - log s - g (2-s) + e` with `-5g² ≤ e ≤ 2g²/(s+g)`.
-/

public section

open Real MeasureTheory Set Filter Topology QED.ThreeLoop

namespace QED.TotalProof.VPNum

theorem ae_Ioo : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ∈ Ioo (0 : ℝ) 1 := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

/-- A pointwise bound of the difference on `(0, 1)` bounds the difference of the integrals. -/
theorem abs_integral_sub_le {f g W : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (hW : IntervalIntegrable W volume 0 1)
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, |f s - g s| ≤ W s) :
    |(∫ s in (0 : ℝ)..1, f s) - ∫ s in (0 : ℝ)..1, g s| ≤ ∫ s in (0 : ℝ)..1, W s := by
  rw [← intervalIntegral.integral_sub hf hg, ← Real.norm_eq_abs,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact norm_integral_le_of_norm_le
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hW) (ae_Ioo.mono h)

theorem integral_inv_add {c : ℝ} (hc : 0 < c) :
    IntervalIntegrable (fun s : ℝ => (s + c)⁻¹) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, (s + c)⁻¹ = log (1 + 1 / c) := by
  constructor
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_)
    rw [uIcc_of_le zero_le_one] at hs
    linarith [hs.1]
  · rw [intervalIntegral.integral_comp_add_right (fun x => x⁻¹) c,
      integral_inv_of_pos (by linarith) (by linarith)]
    congr 1
    field_simp
    ring

/-- The inner logarithm with its error. -/
theorem abs_log_photon_sub_le {b τ s : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 100) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    |log (1 + τ * phU b s) - (log (s + τ * b) - log s - τ * b * (2 - s))| ≤
      τ * b ^ 2 * (5 + 2 * (s + b)⁻¹) := by
  obtain ⟨h0, h1⟩ := hs
  have hg : 0 < τ * b := by positivity
  have hgb : τ * b ≤ 1 / 100 := by nlinarith
  have hsg : 0 < s + τ * b := by positivity
  set r := -(τ * b * (s * (2 - s)) / (s + τ * b)) with hr
  have hr0 : r ≤ 0 := by
    rw [hr]; have : 0 < 2 - s := by linarith
    exact neg_nonpos.2 (by positivity)
  have hr1 : -(2 * (τ * b)) ≤ r := by
    rw [hr, neg_le_neg_iff, div_le_iff₀ hsg]
    nlinarith [mul_pos hg h0, mul_pos hg hg, mul_pos (mul_pos hg h0) h0]
  have hr2 : 0 < 1 + r := by linarith
  have e1 : 1 + τ * phU b s = (s + τ * b) * (1 + r) / s := by
    rw [hr]; unfold phU; field_simp; ring
  have e2 : log (1 + τ * phU b s) = log (s + τ * b) + log (1 + r) - log s := by
    rw [e1, log_div (by positivity) h0.ne', log_mul hsg.ne' hr2.ne']
  have e3 : r + τ * b * (2 - s) = (τ * b) ^ 2 * (2 - s) / (s + τ * b) := by
    rw [hr]; field_simp; ring
  have u1 : log (1 + r) ≤ r := by linarith [log_le_sub_one_of_pos hr2]
  have l1 : r - 5 * (τ * b) ^ 2 ≤ log (1 + r) := by
    have h := one_sub_inv_le_log_of_pos hr2
    have h2 : r - 5 * (τ * b) ^ 2 ≤ 1 - (1 + r)⁻¹ := by
      rw [show 1 - (1 + r)⁻¹ = r / (1 + r) by field_simp; ring, le_div_iff₀ hr2]
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) (neg_nonneg.2 hr0), sq_nonneg (τ * b)]
    linarith
  have h3 : (τ * b) ^ 2 * (2 - s) / (s + τ * b) ≤ τ * b ^ 2 * (2 * (s + b)⁻¹) := by
    rw [show τ * b ^ 2 * (2 * (s + b)⁻¹) = τ * b ^ 2 * 2 / (s + b) by ring,
      div_le_div_iff₀ hsg (by positivity)]
    have h4 : τ * (s + b) ≤ s + τ * b := by nlinarith
    have h5 : τ * (s + b) * (2 - s) ≤ (s + τ * b) * 2 :=
      mul_le_mul h4 (by linarith) (by linarith) hsg.le
    calc (τ * b) ^ 2 * (2 - s) * (s + b) = τ * b ^ 2 * (τ * (s + b) * (2 - s)) := by ring
      _ ≤ τ * b ^ 2 * ((s + τ * b) * 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = τ * b ^ 2 * 2 * (s + τ * b) := by ring
  have h6 : 0 ≤ (τ * b) ^ 2 * (2 - s) / (s + τ * b) := by
    have : 0 < 2 - s := by linarith
    positivity
  have h7 : (τ * b) ^ 2 ≤ τ * b ^ 2 := by nlinarith [mul_pos hτ (pow_pos hb 2)]
  have h8 : 0 ≤ τ * b ^ 2 * (2 * (s + b)⁻¹) := by positivity
  rw [e2, abs_le]
  constructor <;> nlinarith [mul_pos hτ (pow_pos hb 2)]

/-- The Fubini integrand. -/
noncomputable def phF (b s t : ℝ) : ℝ := t * (1 - t) * log (1 + t * (1 - t) * phU b s)

theorem phF_bounds {b s t : ℝ} (hb : 0 ≤ b) (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |phF b s t| ≤ √b * (√s)⁻¹ := by
  have h : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (by linarith [ht.2])
  have h1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
  have hu := phU_nonneg hb hs.1
  have h2 := log_one_add_le_sqrt (mul_nonneg h hu)
  have h3 : √(t * (1 - t) * phU b s) ≤ √(phU b s) :=
    sqrt_le_sqrt (mul_le_of_le_one_left hu h1)
  have h4 : √(phU b s) ≤ √b * (√s)⁻¹ := by
    rw [sqrt_phU hb hs, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_of_le_one_right (sqrt_nonneg b) (by linarith [hs.1])
  have h5 : 0 ≤ log (1 + t * (1 - t) * phU b s) := log_nonneg (by nlinarith [mul_nonneg h hu])
  unfold phF
  rw [abs_of_nonneg (mul_nonneg h h5)]
  exact (mul_le_of_le_one_left h5 h1).trans (h2.trans (h3.trans h4))

theorem integrable_phF {b : ℝ} (hb : 0 ≤ b) :
    Integrable (Function.uncurry (phF b))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hi : Integrable (fun s : ℝ => √b * (√s)⁻¹) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegrable_inv_sqrt.1.const_mul _)
  refine Integrable.mono' (hi.comp_fst _) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold phF phU Function.uncurry
    fun_prop
  · rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact phF_bounds hb hs ht

theorem piHatTwo_phU_eq (b s : ℝ) :
    piHatTwo (phU b s) = 2 * ∫ t in Ioo (0 : ℝ) 1, phF b s t := by
  unfold piHatTwo phF
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem intervalIntegrable_piHatTwo_phU {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun s => piHatTwo (phU b s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  simp only [piHatTwo_phU_eq]
  exact (integrable_phF hb).integral_prod_left.const_mul 2

theorem intervalIntegrable_outer {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..1, phF b s t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrable_phF hb).integral_prod_right.congr (Eventually.of_forall fun t => ?_)
  simp only [Function.uncurry_apply_pair]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem integral_piHatTwo_phU_eq {b : ℝ} (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..1, piHatTwo (phU b s) =
      2 * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, phF b s t := by
  simp only [piHatTwo_phU_eq, intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_Ioc_eq_integral_Ioo]
  rw [integral_integral_swap (integrable_phF hb)]

/-- The inner integral. -/
theorem abs_inner_sub_le {b t : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 100) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |(∫ s in (0 : ℝ)..1, phF b s t) -
        (t * (1 - t)) ^ 2 * b * (-(log t + log (1 - t)) - log b - 1 / 2)| ≤
      b ^ 2 * (6 + 2 * log (1 + 1 / b)) * (t * (1 - t)) ^ 2 := by
  have hm : 0 < 1 - t := by linarith [ht.2]
  have hτ : 0 < t * (1 - t) := mul_pos ht.1 hm
  have hτ1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
  have hl : log (t * (1 - t)) = log t + log (1 - t) := log_mul ht.1.ne' hm.ne'
  rw [← hl]
  unfold phF
  rw [intervalIntegral.integral_const_mul]
  generalize t * (1 - t) = τ at *
  have hg : 0 < τ * b := by positivity
  -- integrability
  have i0 : IntervalIntegrable (fun s : ℝ => log s) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'
  have i1 : IntervalIntegrable (fun s : ℝ => log (s + τ * b)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.log (by fun_prop) fun s hs => ?_)
    rw [uIcc_of_le zero_le_one] at hs
    linarith [hs.1]
  have i2 : IntervalIntegrable (fun s : ℝ => τ * b * (2 - s)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have iF : IntervalIntegrable (fun s => log (1 + τ * phU b s)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegrable_inv_sqrt.1.const_mul (√b))
    refine Integrable.mono' hi ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      unfold phU
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hu := phU_nonneg hb.le hs.1
      have h2 := log_one_add_le_sqrt (mul_nonneg hτ.le hu)
      have h3 : √(τ * phU b s) ≤ √(phU b s) := sqrt_le_sqrt (mul_le_of_le_one_left hu hτ1)
      have h4 : √(phU b s) ≤ √b * (√s)⁻¹ := by
        rw [sqrt_phU hb.le hs, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_of_le_one_right (sqrt_nonneg b) (by linarith [hs.1])
      rw [Real.norm_of_nonneg (log_nonneg (by nlinarith [mul_nonneg hτ.le hu]))]
      exact h2.trans (h3.trans h4)
  obtain ⟨iv, vv⟩ := integral_inv_add hb
  have h := abs_integral_sub_le iF ((i1.sub i0).sub i2)
    (((intervalIntegrable_const (c := 5)).add (iv.const_mul 2)).const_mul (τ * b ^ 2))
    fun s hs => abs_log_photon_sub_le hb hb1 hτ hτ1 hs
  -- the elementary integrals
  have v0 : ∫ s in (0 : ℝ)..1, log s = -1 := by rw [integral_log]; simp
  have v1 : ∫ s in (0 : ℝ)..1, log (s + τ * b) =
      (1 + τ * b) * log (1 + τ * b) - τ * b * log (τ * b) - 1 := by
    rw [intervalIntegral.integral_comp_add_right (fun x => log x), integral_log]
    ring_nf
  have v2 : ∫ s in (0 : ℝ)..1, τ * b * (2 - s) = 3 / 2 * (τ * b) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id]
    norm_num
    ring
  have v3 : ∫ s in (0 : ℝ)..1, τ * b ^ 2 * (5 + 2 * (s + b)⁻¹) =
      τ * b ^ 2 * (5 + 2 * log (1 + 1 / b)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const (iv.const_mul 2), intervalIntegral.integral_const_mul, vv]
    norm_num
  have v4 : ∫ s in (0 : ℝ)..1, (log (s + τ * b) - log s - τ * b * (2 - s)) =
      (1 + τ * b) * log (1 + τ * b) - τ * b * log (τ * b) - 3 / 2 * (τ * b) := by
    rw [intervalIntegral.integral_sub (i1.sub i0) i2, intervalIntegral.integral_sub i1 i0, v0, v1,
      v2]
    ring
  rw [v3, v4] at h
  have k1 : τ * b ≤ (1 + τ * b) * log (1 + τ * b) := by
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + τ * b by positivity)
    have h2 := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + τ * b by positivity)
    have e : (1 + τ * b) * (1 - (1 + τ * b)⁻¹) = τ * b := by field_simp; ring
    rwa [e] at h2
  have k2 : (1 + τ * b) * log (1 + τ * b) ≤ τ * b + τ * b ^ 2 := by
    have := log_le_sub_one_of_pos (show 0 < 1 + τ * b by positivity)
    have h2 := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + τ * b by positivity)
    have h7 : (τ * b) ^ 2 ≤ τ * b ^ 2 := by nlinarith [mul_pos hτ (pow_pos hb 2)]
    nlinarith
  rw [log_mul hτ.ne' hb.ne'] at h
  generalize (∫ s in (0 : ℝ)..1, log (1 + τ * phU b s)) = J at *
  have h9 : |J - τ * b * (-log τ - log b - 1 / 2)| ≤ τ * b ^ 2 * (6 + 2 * log (1 + 1 / b)) := by
    rw [abs_le] at h ⊢
    constructor <;> nlinarith [h.1, h.2]
  calc |τ * J - τ ^ 2 * b * (-log τ - log b - 1 / 2)|
      = τ * |J - τ * b * (-log τ - log b - 1 / 2)| := by
        rw [← abs_of_pos hτ, ← abs_mul, abs_of_pos hτ]; congr 1; ring
    _ ≤ τ * (τ * b ^ 2 * (6 + 2 * log (1 + 1 / b))) := mul_le_mul_of_nonneg_left h9 hτ.le
    _ = b ^ 2 * (6 + 2 * log (1 + 1 / b)) * τ ^ 2 := by ring

theorem integral_tau_sq_log :
    IntervalIntegrable (fun t : ℝ => (t * (1 - t)) ^ 2 * log t) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 2 * log t = -(47 / 1800) := by
  have hi : IntervalIntegrable (fun t : ℝ => (t * (1 - t)) ^ 2 * log t) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (by fun_prop)
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1)
    (f := fun t : ℝ => (t ^ 2 / 3 - t ^ 3 / 2 + t ^ 4 / 5) * (t * log t) -
      (t ^ 3 / 9 - t ^ 4 / 8 + t ^ 5 / 25)) (f' := fun t => (t * (1 - t)) ^ 2 * log t)
    zero_le_one ?_ ?_ hi
  · rw [h]; norm_num
  · have := continuous_mul_log
    exact Continuous.continuousOn (by fun_prop)
  · intro t ht
    have hl : HasDerivAt (fun t : ℝ => t * log t) (log t + 1) t := hasDerivAt_mul_log ht.1.ne'
    have pw : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ n) (n * t ^ (n - 1)) t := fun n =>
      hasDerivAt_pow n t
    have := (((((pw 2).div_const 3).sub ((pw 3).div_const 2)).add ((pw 4).div_const 5)).mul
      hl).sub ((((pw 3).div_const 9).sub ((pw 4).div_const 8)).add ((pw 5).div_const 25))
    refine this.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    push_cast
    ring

/-- **The photon integral of the one-loop vacuum polarization.** -/
theorem abs_integral_piHatTwo_sub_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1 / 100) :
    |(∫ s in (0 : ℝ)..1, piHatTwo (phU b s)) - b * ((-log b - 1 / 2) / 15 + 47 / 450)| ≤
      b ^ 2 * (6 + 2 * log (1 + 1 / b)) / 15 := by
  obtain ⟨i1, v1⟩ := integral_tau_sq_log
  have i2 : IntervalIntegrable (fun t : ℝ => (t * (1 - t)) ^ 2 * log (1 - t)) volume 0 1 := by
    have := i1.comp_sub_left 1
    simp only [sub_sub_cancel, sub_zero, sub_self] at this
    exact this.symm.congr fun t _ => by simp only [mul_comm]
  have v2 : ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 2 * log (1 - t) = -(47 / 1800) := by
    rw [← v1, integral_photon_eq (fun t => (t * (1 - t)) ^ 2 * log t)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [sub_sub_cancel, mul_comm]
  have i3 : IntervalIntegrable (fun t : ℝ => (t * (1 - t)) ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e : ∀ t : ℝ, (t * (1 - t)) ^ 2 * b * (-(log t + log (1 - t)) - log b - 1 / 2) =
      b * (-log b - 1 / 2) * (t * (1 - t)) ^ 2 - b * ((t * (1 - t)) ^ 2 * log t) -
        b * ((t * (1 - t)) ^ 2 * log (1 - t)) := fun t => by ring
  have hG : IntervalIntegrable (fun t : ℝ => (t * (1 - t)) ^ 2 * b *
      (-(log t + log (1 - t)) - log b - 1 / 2)) volume 0 1 := by
    simp only [e]
    exact ((i3.const_mul _).sub (i1.const_mul b)).sub (i2.const_mul b)
  have vG : ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 2 * b *
      (-(log t + log (1 - t)) - log b - 1 / 2) = b * ((-log b - 1 / 2) / 30 + 47 / 900) := by
    simp only [e]
    rw [intervalIntegral.integral_sub ((i3.const_mul _).sub (i1.const_mul b)) (i2.const_mul b),
      intervalIntegral.integral_sub (i3.const_mul _) (i1.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, v1, v2, integral_tau_sq]
    ring
  have h := abs_integral_sub_le (intervalIntegrable_outer hb.le) hG (i3.const_mul _)
    fun t ht => abs_inner_sub_le hb hb1 ht
  rw [vG, intervalIntegral.integral_const_mul, integral_tau_sq] at h
  rw [integral_piHatTwo_phU_eq hb.le]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

end QED.TotalProof.VPNum

end
