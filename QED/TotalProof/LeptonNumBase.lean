/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A3Six
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary bounds of the one-loop vacuum polarization and the term with two heavy leptons

For `u ≥ 0`: `u/15 - u²/(15(8+u)) ≤ Π̂⁽²⁾(u) ≤ min (u/15) (√u/6)`, from
`2v/(2+v) ≤ log (1+v) ≤ min v √v`. The upper bounds give `0 ≤ a3Six y z ≤ 2yz²/45`, hence the
numerical bound of `a3Six` at the muon and tau mass ratios.
-/

public section

open Real MeasureTheory Set QED.ThreeLoop

namespace QED.TotalProof.VPNum

/-! ### The logarithm -/

theorem log_one_add_le_sqrt {v : ℝ} (hv : 0 ≤ v) : log (1 + v) ≤ √v := by
  have h1 : 1 + v ≤ (1 + √v / 2 + √v ^ 2 / 8) ^ 2 := by
    have := sq_sqrt hv
    nlinarith [sqrt_nonneg v, pow_nonneg (sqrt_nonneg v) 3, pow_nonneg (sqrt_nonneg v) 4,
      sq_nonneg (√v - 2), mul_nonneg (sqrt_nonneg v) (sq_nonneg (√v - 2))]
  have h2 : 1 + √v / 2 + √v ^ 2 / 8 ≤ exp (√v / 2) := by
    have := quadratic_le_exp_of_nonneg (x := √v / 2) (by positivity)
    linarith
  have h3 : 1 + v ≤ exp (√v) := by
    have e : exp (√v) = exp (√v / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
  exact (log_le_iff_le_exp (by positivity)).2 h3

theorem two_mul_div_le_log_one_add {v : ℝ} (hv : 0 ≤ v) : 2 * v / (2 + v) ≤ log (1 + v) := by
  have := le_log_one_add_of_nonneg hv
  rwa [add_comm 2 v]

/-! ### Bounds of `Π̂⁽²⁾` -/

/-- The integrand of `Π̂⁽²⁾` is continuous in the Feynman parameter on `[0, 1]`. -/
theorem continuousOn_piHatTwo_integrand {u : ℝ} (hu : 0 ≤ u) :
    ContinuousOn (fun t : ℝ => t * (1 - t) * log (1 + t * (1 - t) * u)) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun t ht => ?_)
  have : 0 ≤ t * (1 - t) * u := mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) hu
  linarith

theorem intervalIntegrable_piHatTwo_integrand {u : ℝ} (hu : 0 ≤ u) :
    IntervalIntegrable (fun t : ℝ => t * (1 - t) * log (1 + t * (1 - t) * u)) volume 0 1 :=
  (continuousOn_piHatTwo_integrand hu).intervalIntegrable

theorem integral_tau_sq : ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ 2 = 1 / 30 := by
  have : ∀ t : ℝ, (t * (1 - t)) ^ 2 = t ^ 2 - 2 * t ^ 3 + t ^ 4 := fun t => by ring
  simp only [this]
  have hc : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 1 := fun h =>
    h.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_sub (hc (by fun_prop)) (hc (by fun_prop)),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

theorem integral_tau : ∫ t in (0 : ℝ)..1, t * (1 - t) = 1 / 6 := by
  have : ∀ t : ℝ, t * (1 - t) = t - t ^ 2 := fun t => by ring
  simp only [this]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id, integral_pow]
  norm_num

theorem piHatTwo_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ piHatTwo u := by
  refine mul_nonneg two_pos.le (intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_)
  have h : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  exact mul_nonneg h (log_nonneg (by nlinarith [mul_nonneg h hu]))

theorem piHatTwo_le_linear {u : ℝ} (hu : 0 ≤ u) : piHatTwo u ≤ u / 15 := by
  have h : ∫ t in (0 : ℝ)..1, t * (1 - t) * log (1 + t * (1 - t) * u) ≤
      ∫ t in (0 : ℝ)..1, u * (t * (1 - t)) ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_piHatTwo_integrand hu)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have h : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have h1 : log (1 + t * (1 - t) * u) ≤ t * (1 - t) * u := by
      linarith [log_le_sub_one_of_pos (show 0 < 1 + t * (1 - t) * u by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 h]
  rw [intervalIntegral.integral_const_mul, integral_tau_sq] at h
  unfold piHatTwo
  linarith

theorem piHatTwo_le_sqrt {u : ℝ} (hu : 0 ≤ u) : piHatTwo u ≤ √u / 6 := by
  have h : ∫ t in (0 : ℝ)..1, t * (1 - t) * log (1 + t * (1 - t) * u) ≤
      ∫ t in (0 : ℝ)..1, √u / 2 * (t * (1 - t)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_piHatTwo_integrand hu)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have h : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have h4 : √(t * (1 - t)) ≤ 1 / 2 :=
      sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (t - 1 / 2)]⟩
    have h1 := log_one_add_le_sqrt (mul_nonneg h hu)
    rw [sqrt_mul h] at h1
    have h2 : log (1 + t * (1 - t) * u) ≤ √u / 2 := by nlinarith [sqrt_nonneg u]
    nlinarith [mul_le_mul_of_nonneg_left h2 h]
  rw [intervalIntegral.integral_const_mul, integral_tau] at h
  unfold piHatTwo
  linarith

theorem le_piHatTwo {u : ℝ} (hu : 0 ≤ u) : u / 15 - u ^ 2 / (15 * (8 + u)) ≤ piHatTwo u := by
  have h : ∫ t in (0 : ℝ)..1, (u - u ^ 2 / (8 + u)) * (t * (1 - t)) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, t * (1 - t) * log (1 + t * (1 - t) * u) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_piHatTwo_integrand hu) fun t ht => ?_
    have h : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have h4 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    generalize t * (1 - t) = τ at *
    have h1 := two_mul_div_le_log_one_add (mul_nonneg h hu)
    have h2 : (u - u ^ 2 / (8 + u)) * τ ≤ 2 * (τ * u) / (2 + τ * u) := by
      rw [show u - u ^ 2 / (8 + u) = 8 * u / (8 + u) by field_simp; ring, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg h (sq_nonneg u)) (sub_nonneg.2 h4)]
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) h]
  rw [intervalIntegral.integral_const_mul, integral_tau_sq] at h
  unfold piHatTwo
  have e : u ^ 2 / (15 * (8 + u)) = u ^ 2 / (8 + u) / 15 := by rw [div_div, mul_comm]
  rw [e]
  linarith

/-- `Π̂⁽²⁾` is continuous on `[0, ∞)`. -/
theorem continuousOn_piHatTwo : ContinuousOn piHatTwo (Ici 0) := by
  have h : Continuous fun u : ℝ =>
      2 * ∫ t in (0 : ℝ)..1, t * (1 - t) * log (1 + |t * (1 - t)| * |u|) := by
    refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u t : ℝ => t * (1 - t) * log (1 + |t * (1 - t)| * |u|)) ?_ 0 1)
    refine Continuous.mul (by fun_prop) (Continuous.log (by fun_prop) fun p => ?_)
    positivity
  refine h.continuousOn.congr fun u hu => ?_
  have hu : 0 ≤ u := hu
  unfold piHatTwo
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have h : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  simp only [abs_of_nonneg h, abs_of_nonneg hu]

/-! ### The photon variable -/

/-- `y² x²/(1-x)` at `x = 1 - s`, with `b = y²`. -/
@[expose] noncomputable def phU (b s : ℝ) : ℝ := b * ((1 - s) ^ 2 / s)

theorem phU_nonneg {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) : 0 ≤ phU b s := by
  unfold phU; positivity

theorem continuousOn_phU (b : ℝ) : ContinuousOn (phU b) (Ioo 0 1) := by
  unfold phU
  exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => hs.1.ne')

theorem sqrt_phU {b s : ℝ} (hb : 0 ≤ b) (hs : s ∈ Ioo (0 : ℝ) 1) :
    √(phU b s) = √b * (1 - s) / √s := by
  unfold phU
  rw [sqrt_mul hb, sqrt_div (sq_nonneg _), sqrt_sq (by linarith [hs.2])]
  ring

theorem piHatTwo_phU_le {b s : ℝ} (hb : 0 ≤ b) (hs : s ∈ Ioo (0 : ℝ) 1) :
    piHatTwo (phU b s) ≤ √b / 6 * (√s)⁻¹ := by
  have h := piHatTwo_le_sqrt (phU_nonneg hb hs.1)
  rw [sqrt_phU hb hs] at h
  refine h.trans ?_
  have h1 : 0 ≤ √b * s * (√s)⁻¹ := by have := hs.1; positivity
  have e : √b * (1 - s) / √s / 6 = √b / 6 * (√s)⁻¹ - √b * s * (√s)⁻¹ / 6 := by ring
  rw [e]
  linarith

/-- The photon integral in the variable `s = 1 - x`, on the open interval. -/
theorem integral_photon_eq (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x = ∫ s in (0 : ℝ)..1, f (1 - s) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => f x) (1 : ℝ)]
  norm_num

theorem intervalIntegrable_inv_sqrt :
    IntervalIntegrable (fun s : ℝ => (√s)⁻¹) volume 0 1 ∧ ∫ s in (0 : ℝ)..1, (√s)⁻¹ = 2 := by
  have e : EqOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (fun s => (√s)⁻¹) (uIcc 0 1) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    simp only [sqrt_eq_rpow, rpow_neg hs.1]
  constructor
  · refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).congr ?_
    exact e.mono uIoc_subset_uIcc
  · rw [← intervalIntegral.integral_congr e, integral_rpow (Or.inl (by norm_num))]
    norm_num

/-! ### Two different heavy leptons -/

/-- `0 ≤ a3Six y z ≤ 2 y z²/45` for `y ≥ 0`. -/
theorem a3Six_mem {y : ℝ} (hy : 0 ≤ y) (z : ℝ) :
    0 ≤ a3Six y z ∧ a3Six y z ≤ 2 * (y * z ^ 2) / 45 := by
  have key : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ s * piHatTwo (phU (y ^ 2) s) * piHatTwo (phU (z ^ 2) s) ∧
      s * piHatTwo (phU (y ^ 2) s) * piHatTwo (phU (z ^ 2) s) ≤ y * z ^ 2 / 90 * (√s)⁻¹ := by
    intro s hs
    have hs0 := hs.1
    have p1 := piHatTwo_nonneg (phU_nonneg (sq_nonneg y) hs.1)
    have p2 := piHatTwo_nonneg (phU_nonneg (sq_nonneg z) hs.1)
    refine ⟨by positivity, ?_⟩
    have q1 := piHatTwo_phU_le (sq_nonneg y) hs
    rw [sqrt_sq hy] at q1
    have q2 : s * piHatTwo (phU (z ^ 2) s) ≤ z ^ 2 / 15 := by
      have h := mul_le_mul_of_nonneg_left
        (piHatTwo_le_linear (phU_nonneg (sq_nonneg z) hs.1)) hs0.le
      have e : s * (phU (z ^ 2) s / 15) = z ^ 2 / 15 * (1 - s) ^ 2 := by unfold phU; field_simp
      rw [e] at h
      have : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs.2]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ z ^ 2 / 15)]
    calc s * piHatTwo (phU (y ^ 2) s) * piHatTwo (phU (z ^ 2) s)
        = piHatTwo (phU (y ^ 2) s) * (s * piHatTwo (phU (z ^ 2) s)) := by ring
      _ ≤ y / 6 * (√s)⁻¹ * (z ^ 2 / 15) := mul_le_mul q1 q2 (by positivity) (by positivity)
      _ = y * z ^ 2 / 90 * (√s)⁻¹ := by ring
  have e : a3Six y z = 2 * ∫ s in (0 : ℝ)..1,
      s * piHatTwo (phU (y ^ 2) s) * piHatTwo (phU (z ^ 2) s) := by
    unfold a3Six
    rw [integral_photon_eq]
    simp only [sub_sub_cancel, phU]
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ∈ Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  obtain ⟨hi, hv⟩ := intervalIntegrable_inv_sqrt
  rw [e]
  constructor
  · refine mul_nonneg two_pos.le ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg_of_ae (hae.mono fun s hs => (key s hs).1)
  · have h : ∫ s in (0 : ℝ)..1, s * piHatTwo (phU (y ^ 2) s) * piHatTwo (phU (z ^ 2) s) ≤
        ∫ s in (0 : ℝ)..1, y * z ^ 2 / 90 * (√s)⁻¹ := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine integral_mono_of_nonneg (hae.mono fun s hs => (key s hs).1) ?_
        (hae.mono fun s hs => (key s hs).2)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hi.const_mul _)
    rw [intervalIntegral.integral_const_mul, hv] at h
    linarith

/-- **The term with one muon and one tau loop** is at most `10⁻⁹` at the physical mass ratios. -/
theorem a3Six_muon_tau_mem {y z : ℝ} (hy : y ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
    (hz : z ∈ Icc (0.000287566 : ℝ) 0.000287604) : 0 ≤ a3Six y z ∧ a3Six y z ≤ 1e-9 := by
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy.1
  have hz0 : 0 ≤ z := le_trans (by norm_num) hz.1
  obtain ⟨h0, h1⟩ := a3Six_mem hy0 z
  refine ⟨h0, h1.trans ?_⟩
  have : y * z ^ 2 ≤ 0.00483633181 * 0.000287604 ^ 2 :=
    mul_le_mul hy.2 (pow_le_pow_left₀ hz0 hz.2 2) (by positivity) (by norm_num)
  norm_num at this ⊢
  linarith

end QED.TotalProof.VPNum

end
