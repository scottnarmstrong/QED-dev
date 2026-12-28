/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.Wheel.Orthant
public import QED.FourLoop.LoopD.Wheel.Triangle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# A Gaussian integral in four dimensions, and a star of three lines

* `lintegral_gauss`: **the integral of the exponential of two squares of distances** over a point
  in four dimensions, in polar coordinates of the half plane;
* `lintegral_star`: **a star of three lines is the function `tri`**.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.LoopD.Wheel

/-! ### The Gaussian integral -/

/-- One coordinate. -/
theorem lintegral_line {s b : ℝ} (hs : 0 < s) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-(s * u ^ 2) + 2 * b * u)) =
      ENNReal.ofReal (√(Real.pi / s) * Real.exp (b ^ 2 / s)) := by
  have h1 (u : ℝ) : ENNReal.ofReal (Real.exp (-(s * u ^ 2) + 2 * b * u)) =
      ENNReal.ofReal (Real.exp (b ^ 2 / s)) *
        ENNReal.ofReal (Real.exp (-s * (u - b / s) ^ 2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp only [h1]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_right_eq_self
    (fun u => ENNReal.ofReal (Real.exp (-s * u ^ 2))), ← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_mul_sq hs) (.of_forall fun u => (Real.exp_pos _).le),
    integral_gaussian, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- The radius of the other three coordinates. -/
theorem lintegral_radial {s : ℝ} (hs : 0 < s) :
    ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ 2 * Real.exp (-(s * v ^ 2))) =
      ENNReal.ofReal (√Real.pi / 4 / (s * √s)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := s) (by norm_num)
    (by norm_num) hs
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2) (b := s) (by norm_num)
    (by norm_num) hs
  have h2 (v : ℝ) : v ^ 2 * Real.exp (-(s * v ^ 2)) =
      v ^ (2 : ℝ) * Real.exp (-s * v ^ (2 : ℝ)) := by
    rw [Real.rpow_two, neg_mul]
  simp only [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun v => by
    beta_reduce; rw [← h2, Pi.zero_apply]; positivity), h]
  congr 1
  have h3 : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have h4 : s ^ (-((2 : ℝ) + 1) / 2) = (s * √s)⁻¹ := by
    rw [show (-((2 : ℝ) + 1) / 2) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hs.le,
      Real.rpow_add hs, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h3, h4]
  field_simp
  norm_num

/-- The integral over the half plane. -/
theorem lintegral_half {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    ∫⁻ u : ℝ, ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (4 / Real.pi * v ^ 2 *
      Real.exp (-(C * (u ^ 2 + v ^ 2)) - R * ((1 - u) ^ 2 + v ^ 2))) =
        ENNReal.ofReal (Real.exp (-(C * R / (C + R))) / (C + R) ^ 2) := by
  have hs : 0 < C + R := by positivity
  have h1 (u v : ℝ) : ENNReal.ofReal (4 / Real.pi * v ^ 2 *
      Real.exp (-(C * (u ^ 2 + v ^ 2)) - R * ((1 - u) ^ 2 + v ^ 2))) =
      ENNReal.ofReal (4 / Real.pi * Real.exp (-R)) *
        ENNReal.ofReal (Real.exp (-((C + R) * u ^ 2) + 2 * R * u)) *
          ENNReal.ofReal (v ^ 2 * Real.exp (-((C + R) * v ^ 2))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show -(C * (u ^ 2 + v ^ 2)) - R * ((1 - u) ^ 2 + v ^ 2) =
      -R + (-((C + R) * u ^ 2) + 2 * R * u) + -((C + R) * v ^ 2) by ring, Real.exp_add,
      Real.exp_add]
    ring
  simp only [h1]
  have h2 (u : ℝ) := lintegral_const_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ENNReal.ofReal (4 / Real.pi * Real.exp (-R)) *
      ENNReal.ofReal (Real.exp (-((C + R) * u ^ 2) + 2 * R * u)))
    (f := fun v => ENNReal.ofReal (v ^ 2 * Real.exp (-((C + R) * v ^ 2)))) (by fun_prop)
  simp only [h2]
  rw [lintegral_radial hs, lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_line hs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : -(C * R / (C + R)) = -R + R ^ 2 / (C + R) := by field_simp; ring
  have h3 : √(C + R) ^ 2 = C + R := Real.sq_sqrt hs.le
  have h4 : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h5 : 0 < √(C + R) := Real.sqrt_pos.2 hs
  have h6 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [e1, Real.exp_add, Real.sqrt_div Real.pi_pos.le]
  have hp := Real.pi_pos
  field_simp
  rw [h3, h4]

/-- **The Gaussian integral over a point in four dimensions**, with its distance `r` from the origin
and its angle `θ` to a unit vector. -/
theorem lintegral_gauss {C R : ℝ} (hC : 0 < C) (hR : 0 < R) :
    ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (4 / Real.pi * r ^ 3 *
      Real.sin θ ^ 2 * Real.exp (-(C * r ^ 2) - R * (1 - 2 * r * Real.cos θ + r ^ 2))) =
        ENNReal.ofReal (Real.exp (-(C * R / (C + R))) / (C + R) ^ 2) := by
  rw [← lintegral_half hC hR]
  let f : ℝ × ℝ → ENNReal := (univ ×ˢ Ioi (0 : ℝ)).indicator fun p => ENNReal.ofReal
    (4 / Real.pi * p.2 ^ 2 * Real.exp (-(C * (p.1 ^ 2 + p.2 ^ 2)) - R * ((1 - p.1) ^ 2 + p.2 ^ 2)))
  have hm : MeasurableSet (univ ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hf : Measurable f := Measurable.indicator (by fun_prop) hm
  have hpos (u v : ℝ) (hv : 0 < v) : f (u, v) = ENNReal.ofReal (4 / Real.pi * v ^ 2 *
      Real.exp (-(C * (u ^ 2 + v ^ 2)) - R * ((1 - u) ^ 2 + v ^ 2))) :=
    indicator_of_mem (show (u, v) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, hv⟩) _
  have hneg (u v : ℝ) (hv : v ≤ 0) : f (u, v) = 0 :=
    indicator_of_notMem (fun h => (not_lt.2 hv) h.2) _
  have h := lintegral_comp_polarCoord_symm f
  have h1 : ∫⁻ p, f p = ∫⁻ u : ℝ, ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (4 / Real.pi * v ^ 2 *
      Real.exp (-(C * (u ^ 2 + v ^ 2)) - R * ((1 - u) ^ 2 + v ^ 2))) := by
    rw [lintegral_indicator hm, Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop),
      Measure.restrict_univ]
  rw [← h1, ← h, polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod _ (by
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).smul
      (hf.comp continuous_polarCoord_symm.measurable)).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have hsub : Ioo 0 Real.pi ⊆ Ioo (-Real.pi) Real.pi := Ioo_subset_Ioo_left (by
    linarith [Real.pi_pos])
  have h2 (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
      ENNReal.ofReal r • f (polarCoord.symm (r, θ)) =
      (Ioo 0 Real.pi).indicator (fun θ => ENNReal.ofReal (4 / Real.pi * r ^ 3 * Real.sin θ ^ 2 *
        Real.exp (-(C * r ^ 2) - R * (1 - 2 * r * Real.cos θ + r ^ 2)))) θ := by
    rw [polarCoord_symm_apply]
    by_cases h0 : 0 < θ
    · have h3 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hθ.2
      rw [indicator_of_mem (show θ ∈ Ioo 0 Real.pi from ⟨h0, hθ.2⟩), hpos _ _ (mul_pos hr h3),
        smul_eq_mul, ← ENNReal.ofReal_mul hr.le]
      congr 1
      have h4 := Real.sin_sq_add_cos_sq θ
      have e1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * h4
      have e2 : (1 - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
          1 - 2 * r * Real.cos θ + r ^ 2 := by linear_combination r ^ 2 * h4
      simp only
      rw [e1, e2]
      ring
    · have h3 : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h0) hθ.1.le
      rw [indicator_of_notMem (fun h => h0 h.1),
        hneg _ _ (mul_nonpos_of_nonneg_of_nonpos hr.le h3), smul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo h2, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub]

/-! ### The star -/

/-- **A star of three lines** as the function of a triangle. -/
theorem lintegral_star {ρ Q : ℝ} (hρ : 0 < ρ) (hQ : 0 < Q) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-((a * b + a * c * ρ + b * c * Q) / (a + b + c))) /
        (a + b + c) ^ 2) = tri ρ Q := by
  have h1 : ∀ a ∈ Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-((a * b + a * c * ρ + b * c * Q) / (a + b + c))) /
        (a + b + c) ^ 2) = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (1 / (s * t + s + t) ^ 2 *
        Real.exp (-((t + ρ * s + Q) / (s * t + s + t) * a))) := by
    intro a ha
    have ha : 0 < a := ha
    rw [lintegral_inversion ha]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : 0 < s := hs
    rw [lintegral_inversion ha, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : (a * (a / s) + a * (a / t) * ρ + a / s * (a / t) * Q) / (a + a / s + a / t) =
        (t + ρ * s + Q) / (s * t + s + t) * a := by
      field_simp
      ring
    rw [e1]
    field_simp
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap (by fun_prop), tri]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  have hp : 0 < (t + ρ * s + Q) / (s * t + s + t) := by positivity
  simp only [ENNReal.ofReal_mul (show 0 ≤ 1 / (s * t + s + t) ^ 2 by positivity)]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_Ioi hp,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end QED.FourLoop.LoopD.Wheel

end
