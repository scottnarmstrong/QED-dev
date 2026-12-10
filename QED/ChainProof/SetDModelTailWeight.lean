/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Descending a factorial weight using a tail bound

Tonelli on the triangle of positive coordinates bounds the lower
weighted norm by the raised weighted norm.
-/

public section

open Complex MeasureTheory Set Filter

namespace QED.ChainProof.SetDModel

/-- The nonnormalized-in-measure factorial density of a positive coordinate. -/
@[expose] noncomputable def sdModelTailWeight (n : ℕ) (t : ℝ) : ℝ :=
  t ^ n / (n.factorial : ℝ)

private theorem tailWeight_continuous (n : ℕ) : Continuous (sdModelTailWeight n) := by
  unfold sdModelTailWeight
  fun_prop

private theorem tailWeight_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sdModelTailWeight n t := by unfold sdModelTailWeight; positivity

private theorem integral_tailWeight (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioo (0 : ℝ) s, sdModelTailWeight n t) = sdModelTailWeight (n + 1) s := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
  simp only [sdModelTailWeight, intervalIntegral.integral_div, integral_pow,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_div, zero_pow (Nat.succ_ne_zero n), sub_zero]

private theorem lintegral_cut_tailWeight (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫⁻ t in Iio s, ENNReal.ofReal (sdModelTailWeight n t) ∂volume.restrict (Ioi 0)) =
      ENNReal.ofReal (sdModelTailWeight (n + 1) s) := by
  have he : Iio s ∩ Ioi (0 : ℝ) = Ioo 0 s := by ext t; simp [and_comm]
  rw [Measure.restrict_restrict measurableSet_Iio, he]
  have hi : IntegrableOn (sdModelTailWeight n) (Ioo (0 : ℝ) s) :=
    ((tailWeight_continuous n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact tailWeight_nonneg n ht.1.le), integral_tailWeight n hs]

private theorem lintegral_weight_from_tail (n : ℕ) (f g : ℝ → ℂ) (hg : Measurable g)
    (htail : ∀ t > 0, IntegrableOn g (Ioi t) ∧ f t = ∫ s in Ioi t, g s) :
    let τ := (volume : Measure ℝ).restrict (Ioi 0)
    (∫⁻ t, ENNReal.ofReal ‖(sdModelTailWeight n t : ℂ) * f t‖ ∂τ) ≤
      ∫⁻ s, ENNReal.ofReal ‖(sdModelTailWeight (n + 1) s : ℂ) * g s‖ ∂τ := by
  intro τ
  let W (t : ℝ) := ENNReal.ofReal (sdModelTailWeight n t)
  let G (s : ℝ) := ENNReal.ofReal ‖g s‖
  let L (t s : ℝ) := if t < s then W t * G s else 0
  have hW : Measurable W := (tailWeight_continuous n).measurable.ennreal_ofReal
  have hG : Measurable G := hg.norm.ennreal_ofReal
  have hL : Measurable (Function.uncurry L) := by
    exact ((hW.comp measurable_fst).mul (hG.comp measurable_snd)).ite
      (measurableSet_lt measurable_fst measurable_snd) measurable_const
  have ht_mem : ∀ᵐ t : ℝ ∂τ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  calc
    _ ≤ ∫⁻ t, ∫⁻ s, L t s ∂τ ∂τ := by
      apply lintegral_mono_ae
      filter_upwards [ht_mem] with t ht
      have ht' : 0 < t := ht
      obtain ⟨hi, hf⟩ := htail t ht'
      rw [norm_mul, norm_real, Real.norm_of_nonneg (tailWeight_nonneg n ht'.le),
        ENNReal.ofReal_mul (tailWeight_nonneg n ht'.le), hf]
      have he : L t = (Ioi t).indicator (fun s => W t * G s) := by
        funext s
        simp only [L, indicator, mem_Ioi]
      rw [he, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi ht'.le), lintegral_const_mul _ hG]
      gcongr
      rw [← ofReal_integral_eq_lintegral_ofReal hi.norm
        (Eventually.of_forall fun s => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm g)
    _ = ∫⁻ s, ∫⁻ t, L t s ∂τ ∂τ := lintegral_lintegral_swap hL.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ht_mem] with s hs
      have hs' : 0 < s := hs
      have he : (fun t => L t s) = (Iio s).indicator (fun t => W t * G s) := by
        funext t
        simp only [L, indicator, mem_Iio]
      rw [he, lintegral_indicator measurableSet_Iio, lintegral_mul_const _ hW,
        lintegral_cut_tailWeight n hs', norm_mul, norm_real,
        Real.norm_of_nonneg (tailWeight_nonneg (n + 1) hs'.le), ENNReal.ofReal_mul
          (tailWeight_nonneg (n + 1) hs'.le)]

/-- An absolutely integrable raised weight controls any lower density
represented by the corresponding absolutely convergent tails. -/
theorem sdModel_integrable_weight_from_tail {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] (n : ℕ) (f g : ℝ × Y → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    (htail : ∀ᵐ y ∂ν, ∀ t > 0,
      IntegrableOn (fun s => g (s, y)) (Ioi t) ∧
        f (t, y) = ∫ s in Ioi t, g (s, y))
    (hi : Integrable (fun q => (sdModelTailWeight (n + 1) q.1 : ℂ) * g q)
      ((volume.restrict (Ioi 0)).prod ν)) :
    Integrable (fun q => (sdModelTailWeight n q.1 : ℂ) * f q)
      ((volume.restrict (Ioi 0)).prod ν) := by
  let τ : Measure ℝ := volume.restrict (Ioi 0)
  have hc (k : ℕ) : Measurable (fun q : ℝ × Y => (sdModelTailWeight k q.1 : ℂ)) :=
    continuous_ofReal.measurable.comp ((tailWeight_continuous k).measurable.comp measurable_fst)
  have hm : Measurable (fun q => (sdModelTailWeight n q.1 : ℂ) * f q) := (hc n).mul hf
  have hm' : Measurable (fun q => (sdModelTailWeight (n + 1) q.1 : ℂ) * g q) :=
    (hc (n + 1)).mul hg
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
  have hh := (hasFiniteIntegral_iff_norm _).1 hi.hasFiniteIntegral
  rw [lintegral_prod_symm' _ hm.norm.ennreal_ofReal]
  rw [lintegral_prod_symm' _ hm'.norm.ennreal_ofReal] at hh
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hh
  filter_upwards [htail] with y hy
  exact lintegral_weight_from_tail n (fun t => f (t, y)) (fun t => g (t, y))
    (hg.comp (measurable_id.prodMk measurable_const)) hy

end QED.ChainProof.SetDModel
