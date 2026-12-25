/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Polar coordinates for pairs of vectors in dimension three

Tonelli forms, for measurable functions with values in `[0, ∞]`:

* `lintegral_halfPlane`: polar coordinates of the upper half-plane with the cosine as variable;
* `lintegral_dot_three`: a function of `|w|²` and `v · w` on `ℝ³`;
* `lintegral_pair_three`: a function of `|v|²`, `|w|²` and `v · w` on `ℝ³ × ℝ³`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.TotalProof.Lbl

private theorem image_arccos : Real.arccos '' Ioo (-1) 1 = Ioo 0 Real.pi := by
  ext θ
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Real.arccos_pos.2 hx.2, lt_of_le_of_ne (Real.arccos_le_pi x)
      fun h => (Real.arccos_eq_pi.1 h).not_gt hx.1⟩
  · intro h
    refine ⟨Real.cos θ, ⟨?_, ?_⟩, Real.arccos_cos h.1.le h.2.le⟩
    · rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi h.1.le le_rfl h.2
    · rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h.2.le h.1

private theorem lintegral_angle (f : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo 0 Real.pi, f θ =
      ∫⁻ x in Ioo (-1 : ℝ) 1, ENNReal.ofReal (1 / √(1 - x ^ 2)) * f (Real.arccos x) := by
  rw [← image_arccos, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun x => -(1 / √(1 - x ^ 2)))
    (fun x hx => (Real.hasDerivAt_arccos hx.1.ne' hx.2.ne).hasDerivWithinAt)
    (Real.strictAntiOn_arccos.injOn.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  simp only [abs_neg]
  rw [abs_of_nonneg (by positivity)]

/-- Polar coordinates of the upper half-plane, with the cosine as the angular variable. -/
theorem lintegral_halfPlane {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, ∫⁻ r in Ioi 0, f (a, r) = ∫⁻ Q in Ioi 0, ∫⁻ x in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (Q / √(1 - x ^ 2)) * f (Q * x, Q * √(1 - x ^ 2)) := by
  have hS : MeasurableSet (univ ×ˢ Ioi 0 : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
  have h1 : ∫⁻ a, ∫⁻ r in Ioi 0, f (a, r) = ∫⁻ p, (univ ×ˢ Ioi 0).indicator f p := by
    rw [lintegral_indicator hS, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ, lintegral_prod _ hf.aemeasurable]
  rw [h1, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (by
      refine (Measurable.mul (by fun_prop) ?_).aemeasurable
      exact (hf.indicator hS).comp continuous_polarCoord_symm.measurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun Q hQ => ?_
  have hQ' : 0 < Q := hQ
  have h2 (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
      ENNReal.ofReal Q • (univ ×ˢ Ioi 0).indicator f (polarCoord.symm (Q, θ)) =
        (Ioo 0 Real.pi).indicator
          (fun θ => ENNReal.ofReal Q * f (Q * Real.cos θ, Q * Real.sin θ)) θ := by
    by_cases h0 : 0 < θ
    · have hs := mul_pos hQ' (Real.sin_pos_of_pos_of_lt_pi h0 hθ.2)
      rw [indicator_of_mem (show θ ∈ Ioo 0 Real.pi from ⟨h0, hθ.2⟩),
        indicator_of_mem (by simpa [polarCoord_symm_apply] using hs), polarCoord_symm_apply,
        smul_eq_mul]
    · have hs := mul_nonpos_of_nonneg_of_nonpos hQ'.le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h0) hθ.1.le)
      rw [indicator_of_notMem (fun h : θ ∈ Ioo 0 Real.pi => h0 h.1),
        indicator_of_notMem (by simpa [polarCoord_symm_apply] using hs), smul_zero]
  have h3 : Ioo 0 Real.pi ⊆ Ioo (-Real.pi) Real.pi :=
    Ioo_subset_Ioo_left (by linarith [Real.pi_pos])
  rw [setLIntegral_congr_fun measurableSet_Ioo h2, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 h3, lintegral_angle]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [Real.cos_arccos hx.1.le hx.2.le, Real.sin_arccos, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]

/-- Radial functions on the plane. -/
theorem lintegral_radial_two {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y : Fin 2 → ℝ, h (y 0 ^ 2 + y 1 ^ 2) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.pi * ρ) * h (ρ ^ 2) := by
  have h1 : ∫⁻ y : Fin 2 → ℝ, h (y 0 ^ 2 + y 1 ^ 2) = ∫⁻ p : ℝ × ℝ, h (p.1 ^ 2 + p.2 ^ 2) :=
    (volume_preserving_finTwoArrow ℝ).lintegral_comp
      (f := fun p : ℝ × ℝ => h (p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  rw [h1, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (by
      refine (Measurable.mul (by fun_prop) ?_).aemeasurable
      exact (show Measurable fun p : ℝ × ℝ => h (p.1 ^ 2 + p.2 ^ 2) by fun_prop).comp
        continuous_polarCoord_symm.measurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have h2 (θ : ℝ) : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  simp only [polarCoord_symm_apply, h2, smul_eq_mul, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (le_of_lt hρ)]
  congr 2
  ring

/-- Functions of the first component and of the length of the other two. -/
theorem lintegral_axis_three {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ v : Fin 3 → ℝ, h (v 0, v 1 ^ 2 + v 2 ^ 2) = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (2 * Real.pi * s ^ 2) * h (s * c, s ^ 2 * (1 - c ^ 2)) := by
  have h1 : ∫⁻ v : Fin 3 → ℝ, h (v 0, v 1 ^ 2 + v 2 ^ 2) =
      ∫⁻ p : ℝ × (Fin 2 → ℝ), h (p.1, p.2 0 ^ 2 + p.2 1 ^ 2) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).lintegral_comp
      (f := fun p : ℝ × (Fin 2 → ℝ) => h (p.1, p.2 0 ^ 2 + p.2 1 ^ 2)) (by fun_prop)
  rw [h1, Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  simp only [fun z : ℝ => lintegral_radial_two (h := fun u => h (z, u)) (by fun_prop)]
  rw [lintegral_halfPlane
    (f := fun p : ℝ × ℝ => ENNReal.ofReal (2 * Real.pi * p.2) * h (p.1, p.2 ^ 2)) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
  have hs' : 0 < s := hs
  have hc' : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hq : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 hc'
  dsimp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt hc'.le]
  congr 2
  field_simp

/-- A function of `|w|²` and `v · w` on `ℝ³`, for a fixed vector `v`. -/
theorem lintegral_dot_three {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) (v : Fin 3 → ℝ) :
    ∫⁻ w : Fin 3 → ℝ, h (∑ i, w i ^ 2, ∑ i, v i * w i) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (2 * Real.pi * s ^ 2) * h (s ^ 2, √(∑ i, v i ^ 2) * (s * c)) := by
  let V : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  let N : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 ‖V‖
  have hVN : ‖V‖ = ‖N‖ := by simp [N]
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Submodule.span ℝ {V - N})ᗮ.reflection
  have hR : R V = N := Submodule.reflection_sub hVN
  have hV : ‖V‖ = √(∑ i, v i ^ 2) := by simp [V, EuclideanSpace.norm_eq]
  let F : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun w => h (‖w‖ ^ 2, inner ℝ V w)
  let F' : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := fun w => h (‖w‖ ^ 2, inner ℝ N w)
  have hF : Measurable F := by fun_prop
  have hF' : Measurable F' := by fun_prop
  have e1 : ∫⁻ w : Fin 3 → ℝ, h (∑ i, w i ^ 2, ∑ i, v i * w i) = ∫⁻ w, F w := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hF]
    refine lintegral_congr fun w => ?_
    simp only [F, V, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    simp only [mul_comm]
  have e2 : ∫⁻ w, F w = ∫⁻ w, F' w := by
    rw [← R.measurePreserving.lintegral_comp hF']
    refine lintegral_congr fun w => ?_
    simp only [F, F', ← hR, R.norm_map, R.inner_map_map]
  have e3 : ∫⁻ w, F' w = ∫⁻ w : Fin 3 → ℝ,
      h (w 0 ^ 2 + (w 1 ^ 2 + w 2 ^ 2), √(∑ i, v i ^ 2) * w 0) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hF']
    refine lintegral_congr fun w => ?_
    rw [← hV]
    simp only [F', N, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.inner_single_left, conj_trivial, Fin.sum_univ_three, add_assoc]
  rw [e1, e2, e3, lintegral_axis_three
    (h := fun p : ℝ × ℝ => h (p.1 ^ 2 + p.2, √(∑ i, v i ^ 2) * p.1)) (by fun_prop)]
  simp only [show ∀ s c : ℝ, (s * c) ^ 2 + s ^ 2 * (1 - c ^ 2) = s ^ 2 by intros; ring]

/-- A function of `|v|²`, `|w|²` and `v · w` on `ℝ³ × ℝ³`. -/
theorem lintegral_pair_three {h : ℝ × ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ v : Fin 3 → ℝ, ∫⁻ w : Fin 3 → ℝ, h (∑ i, v i ^ 2, ∑ i, w i ^ 2, ∑ i, v i * w i) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (8 * Real.pi ^ 2 * r ^ 2 * s ^ 2) * h (r ^ 2, s ^ 2, r * s * c) := by
  let g : ℝ → ℝ≥0∞ := fun n => ∫⁻ s in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1,
    ENNReal.ofReal (2 * Real.pi * s ^ 2) * h (n, s ^ 2, √n * (s * c))
  have hg : Measurable g := by
    refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ∫⁻ c in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (2 * Real.pi * p.2 ^ 2) * h (p.1, p.2 ^ 2, √p.1 * (p.2 * c))) ?_
    exact Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (2 * Real.pi * p.1.2 ^ 2) * h (p.1.1, p.1.2 ^ 2, √p.1.1 * (p.1.2 * p.2)))
      (by fun_prop)
  have h1 (v : Fin 3 → ℝ) : ∫⁻ w : Fin 3 → ℝ, h (∑ i, v i ^ 2, ∑ i, w i ^ 2, ∑ i, v i * w i) =
      g (∑ i, v i ^ 2) :=
    lintegral_dot_three (h := fun p : ℝ × ℝ => h (∑ i, v i ^ 2, p.1, p.2)) (by fun_prop) v
  simp only [h1]
  have h2 := lintegral_dot_three (h := fun p : ℝ × ℝ => g p.1) (by fun_prop) 0
  rw [h2]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, g]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun s => ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun c => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.sqrt_sq hr'.le, ← mul_assoc r]
  congr 2
  ring

end QED.TotalProof.Lbl

end
