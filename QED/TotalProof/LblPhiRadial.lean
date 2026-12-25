/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Radial coordinates on the Feynman triangle

* `lintegral_triangle`: the substitution `x = ρ (1 - v)`, `y = ρ v` on the triangle;
* `lintegral_inv_linear`: the integral of `1 / (ρ K + (1 - ρ) L)` over `0 < ρ < 1`;
* `integral_triangle_eq`: an iterated integral of a nonnegative function over the triangle from its
  radial form.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.TotalProof.Lbl

/-- The open triangle. -/
private def tri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

private theorem measurableSet_tri : MeasurableSet tri :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))

private theorem lintegral_scale {ρ : ℝ} (hρ : 0 < ρ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ y, h y = ∫⁻ v, ENNReal.ofReal ρ * h (ρ * v) := by
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (f' := fun _ => ρ)
    (f := fun v => ρ * v)
    (fun c _ => by simpa only [id, mul_one] using ((hasDerivAt_id c).const_mul ρ).hasDerivWithinAt)
    (fun c _ c' _ h => mul_left_cancel₀ hρ.ne' h) h
  have hu : (fun v => ρ * v) '' univ = univ :=
    image_univ_of_surjective fun z => ⟨z / ρ, mul_div_cancel₀ z hρ.ne'⟩
  rw [hu, Measure.restrict_univ] at h1
  simpa only [abs_of_pos hρ] using h1

/-- The substitution `x = ρ (1 - v)`, `y = ρ v` on the triangle. -/
theorem lintegral_triangle {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) (1 - x), f (x, y) =
      ∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ρ * f (ρ * (1 - v), ρ * v) := by
  have hF : Measurable (tri.indicator f) := hf.indicator measurableSet_tri
  have e1 : ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) (1 - x), f (x, y) =
      ∫⁻ x, ∫⁻ y, tri.indicator f (x, y) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun y => ?_
      have : (x, y) ∈ tri ↔ y ∈ Ioo 0 (1 - x) :=
        ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
      by_cases h : (x, y) ∈ tri
      · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.2 h')]
    · rw [indicator_of_notMem hx]
      have (y : ℝ) : tri.indicator f (x, y) = 0 :=
        indicator_of_notMem (fun h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩) _
      simp [this]
  have hG : Measurable fun p : ℝ × ℝ => tri.indicator f (p.2 - p.1, p.1) := hF.comp (by fun_prop)
  have e2 : ∫⁻ x, ∫⁻ y, tri.indicator f (x, y) = ∫⁻ ρ, ∫⁻ y, tri.indicator f (ρ - y, y) := by
    rw [lintegral_lintegral_swap (f := fun x y => tri.indicator f (x, y)) hF.aemeasurable,
      ← lintegral_lintegral_swap (f := fun y ρ => tri.indicator f (ρ - y, y)) hG.aemeasurable]
    exact lintegral_congr fun y =>
      (lintegral_sub_right_eq_self (fun x => tri.indicator f (x, y)) y).symm
  have e3 (ρ : ℝ) : ∫⁻ y, tri.indicator f (ρ - y, y) = (Ioo (0 : ℝ) 1).indicator
      (fun ρ => ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal ρ * f (ρ * (1 - v), ρ * v)) ρ := by
    by_cases hρ : ρ ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hρ, lintegral_scale hρ.1, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun v => ?_
      have hiff : (ρ - ρ * v, ρ * v) ∈ tri ↔ v ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · intro h
          have h1 : 0 < ρ - ρ * v := h.1
          exact ⟨pos_of_mul_pos_right h.2.1 hρ.1.le, by nlinarith [hρ.1]⟩
        · intro h
          refine ⟨?_, mul_pos hρ.1 h.1, ?_⟩
          · change 0 < ρ - ρ * v
            nlinarith [mul_pos hρ.1 (sub_pos.2 h.2)]
          · change ρ - ρ * v + ρ * v < 1
            linarith [hρ.2]
      by_cases h : v ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h), mul_one_sub]
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hiff.1 h'), mul_zero]
    · rw [indicator_of_notMem hρ]
      have (y : ℝ) : tri.indicator f (ρ - y, y) = 0 := by
        refine indicator_of_notMem (fun h => hρ ?_) _
        have h1 : 0 < ρ - y := h.1
        have h2 : 0 < y := h.2.1
        have h3 : ρ - y + y < 1 := h.2.2
        exact ⟨by linarith, by linarith⟩
      simp [this]
  rw [e1, e2]
  simp only [e3]
  rw [lintegral_indicator measurableSet_Ioo]
  exact lintegral_lintegral_swap (f := fun ρ v => ENNReal.ofReal ρ * f (ρ * (1 - v), ρ * v))
    (Measurable.aemeasurable (by fun_prop))

/-- The integral over the radial variable. -/
theorem lintegral_inv_linear {K L : ℝ} (hK : 0 < K) (hKL : K < L) :
    ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (ρ * K + (1 - ρ) * L)) =
      ENNReal.ofReal ((Real.log L - Real.log K) / (L - K)) := by
  have hL : 0 < L := hK.trans hKL
  have hpos (ρ : ℝ) (h : ρ ∈ Icc (0 : ℝ) 1) : 0 < ρ * K + (1 - ρ) * L := by
    have a := mul_nonneg h.1 hK.le
    have b := mul_nonneg (sub_nonneg.2 h.2) hK.le
    nlinarith [mul_nonneg (sub_nonneg.2 h.2) (sub_pos.2 hKL).le]
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hc : ContinuousOn (fun ρ : ℝ => 1 / (ρ * K + (1 - ρ) * L)) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun ρ h => (hpos ρ h).ne'
  have hd (ρ : ℝ) (h : ρ ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun ρ => Real.log (ρ * K + (1 - ρ) * L) / (K - L))
        (1 / (ρ * K + (1 - ρ) * L)) ρ := by
    have h1 : HasDerivAt (fun ρ : ℝ => ρ * K + (1 - ρ) * L) (K - L) ρ :=
      (((hasDerivAt_id ρ).mul_const K).add
        (((hasDerivAt_id ρ).const_sub 1).mul_const L)).congr_deriv (by ring)
    refine ((h1.log (hpos ρ (hu ▸ h)).ne').div_const (K - L)).congr_deriv ?_
    have := (hpos ρ (hu ▸ h)).ne'
    have : K - L ≠ 0 := (sub_neg.2 hKL).ne
    field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) ?_,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      rw [← hu] at hc
      exact hc.intervalIntegrable)]
  · congr 1
    have h1 : K - L ≠ 0 := (sub_neg.2 hKL).ne
    have h2 : L - K ≠ 0 := (sub_pos.2 hKL).ne'
    simp only [one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add]
    rw [← sub_div, div_eq_div_iff h1 h2]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ h
    exact one_div_nonneg.2 (hpos ρ (Ioo_subset_Icc_self h)).le

/-- The iterated integral of a nonnegative function over the triangle, from its radial form. -/
theorem integral_triangle_eq {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ x y, 0 < x → 0 < y → x + y < 1 → 0 ≤ f (x, y)) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 1)) (hg0 : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ g v)
    (h : ∀ v ∈ Ioo (0 : ℝ) 1, ∫⁻ ρ in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ρ * ENNReal.ofReal (f (ρ * (1 - v), ρ * v)) = ENNReal.ofReal (g v)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f (x, y) = ∫ v in Ioo (0 : ℝ) 1, g v := by
  have hgn : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv using hg0 v hv
  have hI : ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) (1 - x), ENNReal.ofReal (f (x, y)) =
      ENNReal.ofReal (∫ v in Ioo (0 : ℝ) 1, g v) := by
    rw [lintegral_triangle (f := fun p => ENNReal.ofReal (f p)) hf.ennreal_ofReal,
      setLIntegral_congr_fun measurableSet_Ioo h, ofReal_integral_eq_lintegral_ofReal hg hgn]
  have hJ : Measurable fun x => ∫⁻ y in Ioo (0 : ℝ) (1 - x), ENNReal.ofReal (f (x, y)) := by
    have hS : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) (1 - p.1)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))
    have h2 := (hf.ennreal_ofReal.indicator hS).lintegral_prod_right' (ν := volume)
    convert! h2 using 2 with x
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  have e (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ∫ y in (0 : ℝ)..(1 - x), f (x, y) =
      (∫⁻ y in Ioo (0 : ℝ) (1 - x), ENNReal.ofReal (f (x, y))).toReal := by
    rw [intervalIntegral.integral_of_le (by linarith [hx.2]), integral_Ioc_eq_integral_Ioo,
      integral_eq_lintegral_of_nonneg_ae ?_ (by
        exact (hf.comp measurable_prodMk_left).aestronglyMeasurable)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact h0 x y hx.1 hy.1 (by linarith [hy.2])
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo e, integral_toReal hJ.aemeasurable
      (ae_lt_top hJ (by rw [hI]; exact ENNReal.ofReal_ne_top)), hI,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hgn)]

end QED.TotalProof.Lbl

end
