/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2Red
import QED.ThreeLoopD.SetDMastersI2P2UlNormalize
import QED.ThreeLoopD.SetDMastersI2P2Integrable

/-!
# Signed mixed moment on the transformed domain

Transport each nonnegative part via the photon and electron substitutions.
The finite absolute integral of the original moment then proves
integrability on the transformed domain and licenses Bochner integration.
-/

public section

open Set Real MeasureTheory Function
open scoped ENNReal

namespace QED.ThreeLoopD

/-- Domain in the coordinates `(u,v,q,θ,z)`. -/
@[expose] def i2P2UlDom : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | let u := p.1
       let v := p.2.1
       let q := p.2.2.1
       let θ := p.2.2.2.1
       let z := p.2.2.2.2
       let s := q - u * v
       u ∈ Ioo 0 1 ∧ v ∈ Ioo 0 (1 - u) ∧ u * v < q ∧
         θ ∈ Ioo (max 0 (1 - s / (v * (1 - u - v)))) (min 1 (s / (u * (1 - u - v)))) ∧
         z ∈ Ioo 0 1}

theorem measurableSet_i2P2UlDom : MeasurableSet i2P2UlDom := by
  let T := ℝ × ℝ × ℝ × ℝ × ℝ
  let u (p : T) := p.1
  let v (p : T) := p.2.1
  let q (p : T) := p.2.2.1
  let θ (p : T) := p.2.2.2.1
  let z (p : T) := p.2.2.2.2
  let s (p : T) := q p - u p * v p
  let A (p : T) := u p * (1 - u p - v p)
  let B (p : T) := v p * (1 - u p - v p)
  have hu : Measurable u := by unfold u T; fun_prop
  have hv : Measurable v := by unfold v T; fun_prop
  have hq : Measurable q := by unfold q T; fun_prop
  have ht : Measurable θ := by unfold θ T; fun_prop
  have hz : Measurable z := by unfold z T; fun_prop
  have hs : Measurable s := hq.sub (hu.mul hv)
  have ha : Measurable A := hu.mul ((measurable_const.sub hu).sub hv)
  have hb : Measurable B := hv.mul ((measurable_const.sub hu).sub hv)
  exact (measurableSet_Ioo.preimage hu).inter
    (((measurableSet_lt measurable_const hv).inter (measurableSet_lt hv
      (measurable_const.sub hu))).inter
    ((measurableSet_lt (hu.mul hv) hq).inter
    (((measurableSet_lt (measurable_const.max (measurable_const.sub (hs.div hb))) ht).inter
      (measurableSet_lt ht (measurable_const.min (hs.div ha)))).inter
    (measurableSet_Ioo.preimage hz))))

theorem i2P2Ul_lint_domain {g : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p in i2P2UlDom, g p =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) (1 - u), ∫⁻ q in Ioi (u * v),
        ∫⁻ θ in Ioo (max 0 (1 - (q - u * v) / (v * (1 - u - v))))
          (min 1 ((q - u * v) / (u * (1 - u - v)))),
          ∫⁻ z in Ioo (0 : ℝ) 1, g (u, v, q, θ, z) := by
  let G := i2P2UlDom.indicator g
  have hm : Measurable G := hg.indicator measurableSet_i2P2UlDom
  rw [← lintegral_indicator measurableSet_i2P2UlDom]
  change (∫⁻ p, G p) = _
  rw [Measure.volume_eq_prod ℝ _, lintegral_prod _ hm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hu]
    have hmu : Measurable fun p : ℝ × ℝ × ℝ × ℝ => G (u, p) :=
      hm.comp measurable_prodMk_left
    rw [Measure.volume_eq_prod ℝ _, lintegral_prod _ hmu.aemeasurable,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ Ioo (0 : ℝ) (1 - u)
    · rw [indicator_of_mem hv]
      have hmv : Measurable fun p : ℝ × ℝ × ℝ => G (u, v, p) :=
        hmu.comp measurable_prodMk_left
      rw [Measure.volume_eq_prod ℝ _, lintegral_prod _ hmv.aemeasurable,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun q => ?_
      by_cases hq : u * v < q
      · rw [indicator_of_mem (show q ∈ Ioi (u * v) from hq)]
        have hmq : Measurable fun p : ℝ × ℝ => G (u, v, q, p) :=
          hmv.comp measurable_prodMk_left
        rw [Measure.volume_eq_prod ℝ _, lintegral_prod _ hmq.aemeasurable,
          ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun θ => ?_
        by_cases ht : θ ∈ Ioo (max 0 (1 - (q - u * v) / (v * (1 - u - v))))
          (min 1 ((q - u * v) / (u * (1 - u - v))))
        · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun z => ?_
          simp only [G, indicator_apply, i2P2UlDom, mem_ofPred_eq, hu, hv, hq, ht,
            true_and]
        · rw [indicator_of_notMem ht]
          simp only [G, indicator_apply, i2P2UlDom, mem_ofPred_eq, hu, hv, hq, ht,
            true_and, false_and, ite_false, lintegral_zero]
      · rw [indicator_of_notMem (show q ∉ Ioi (u * v) from hq)]
        simp only [G, indicator_apply, i2P2UlDom, mem_ofPred_eq, hq, false_and,
          and_false, ite_false, lintegral_zero]
    · rw [indicator_of_notMem hv]
      simp only [G, indicator_apply, i2P2UlDom, mem_ofPred_eq, hv, false_and,
        and_false, ite_false, lintegral_zero]
  · rw [indicator_of_notMem hu]
    simp only [G, indicator_apply, i2P2UlDom, mem_ofPred_eq, hu, false_and, ite_false,
      lintegral_zero]

@[expose] noncomputable def i2P2Ul_normalWeight (φ : ℝ → ℝ → ℝ)
    (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let u := p.1
  let v := p.2.1
  let q := p.2.2.1
  let θ := p.2.2.2.1
  let z := p.2.2.2.2
  let s := q - u * v
  (1 / s) * ((1 / q) *
    φ (q / z * (s / (θ * (1 - θ)))) (1 + q * (1 - z)^2 / z))

private theorem i2P2Ul_lint_normal {φ : ℝ → ℝ → ℝ} (hφ : Measurable (uncurry φ)) :
    ∫⁻ p in i2Dom, ENNReal.ofReal ((1 - p.2.1) *
        φ (i2U p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
          (i2F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 /
            i2U p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) /
          i2U p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ^ 2) =
      ∫⁻ p in i2P2UlDom, ENNReal.ofReal (i2P2Ul_normalWeight φ p) := by
  have hg : Measurable (fun p => ENNReal.ofReal (i2P2Ul_normalWeight φ p)) := by
    unfold i2P2Ul_normalWeight
    exact ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun p :
        ℝ × ℝ × ℝ × ℝ × ℝ => 1 / (p.2.2.1 - p.1 * p.2.1)).mul
      ((by fun_prop : Measurable fun p :
        ℝ × ℝ × ℝ × ℝ × ℝ => 1 / p.2.2.1).mul
          (hφ.comp (Measurable.prodMk (by fun_prop) (by fun_prop)))))
  rw [i2P2Ul_triangle hφ, i2P2Ul_lint_domain hg]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hC := mul_nonneg hu.1.le hv.1.le
  rw [i2P2Ul_qz hφ hC]
  refine setLIntegral_congr_fun measurableSet_Ioi fun q (hq : u * v < q) => ?_
  have hq0 := hC.trans_lt hq
  have hs := sub_pos.mpr hq
  simp only [i2P2Ul_qSlice]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
  unfold i2P2Ul_normalWeight
  rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hq0.le),
    ← ENNReal.ofReal_mul (one_div_nonneg.mpr hs.le)]

/-- The signed mixed term in the normalized coordinates. -/
@[expose] noncomputable def i2P2Ul_normal : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ :=
  i2P2Ul_normalWeight (fun U F => log U * log F)

theorem measurable_i2P2Ul_normal : Measurable i2P2Ul_normal := by
  unfold i2P2Ul_normal i2P2Ul_normalWeight
  fun_prop

theorem integrableOn_i2P2Ul_normal : IntegrableOn i2P2Ul_normal i2P2UlDom := by
  have h := i2P2Ul_lint_normal (φ := fun U F => |log U * log F|)
    (by unfold uncurry; fun_prop)
  have he (p : ℝ × ℝ × ℝ × ℝ × ℝ) (hp : p ∈ i2P2UlDom) :
      i2P2Ul_normalWeight (fun U F => |log U * log F|) p = |i2P2Ul_normal p| := by
    have hu := hp.1.1
    have hv := hp.2.1.1
    have hq := (mul_nonneg hu.le hv.le).trans_lt hp.2.2.1
    have hs := sub_pos.mpr hp.2.2.1
    simp only [i2P2Ul_normal, i2P2Ul_normalWeight, abs_mul,
      abs_of_nonneg (one_div_nonneg.mpr hq.le), abs_of_nonneg (one_div_nonneg.mpr hs.le)]
  have he' (p : ℝ × ℝ × ℝ × ℝ × ℝ) (hp : p ∈ i2Dom) :
      (1 - p.2.1) * |log (i2U p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) *
          log (i2F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 /
            i2U p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)| /
        i2U p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ^ 2 = |i2P2Ul p| := by
    have hw : 0 ≤ 1 - p.2.1 := sub_nonneg.mpr hp.2.1.2.le
    unfold i2P2Ul
    rw [abs_div, abs_mul ((1 - p.2.1) * _), abs_mul (1 - p.2.1), abs_of_nonneg hw,
      abs_of_nonneg (sq_nonneg (i2U p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)), abs_mul,
      mul_assoc]
  have hn := setLIntegral_congr_fun (μ := volume) measurableSet_i2P2UlDom
    (fun p hp => congrArg ENNReal.ofReal (he p hp))
  have ho := setLIntegral_congr_fun (μ := volume) measurableSet_i2Dom
    (fun p hp => congrArg ENNReal.ofReal (he' p hp))
  rw [ho, hn] at h
  refine ⟨measurable_i2P2Ul_normal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  rw [← h]
  simpa only [Real.norm_eq_abs] using
    (hasFiniteIntegral_iff_norm i2P2Ul).1 integrableOn_i2P2Ul.hasFiniteIntegral

/-- Equality of the signed integrals under the two line substitutions. -/
theorem integral_i2P2Ul_eq_normal :
    ∫ p in i2Dom, i2P2Ul p = ∫ p in i2P2UlDom, i2P2Ul_normal p := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part integrableOn_i2P2Ul,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part integrableOn_i2P2Ul_normal]
  have hp := i2P2Ul_lint_normal (φ := fun U F => log U * log F) (by unfold uncurry; fun_prop)
  have hn := i2P2Ul_lint_normal (φ := fun U F => -(log U * log F)) (by unfold uncurry; fun_prop)
  have hp' : (∫⁻ p in i2Dom, ENNReal.ofReal (i2P2Ul p)) =
      ∫⁻ p in i2P2UlDom, ENNReal.ofReal (i2P2Ul_normal p) := by
    simpa only [i2P2Ul, i2P2Ul_normal, mul_assoc] using hp
  have hn' : (∫⁻ p in i2Dom, ENNReal.ofReal (-i2P2Ul p)) =
      ∫⁻ p in i2P2UlDom, ENNReal.ofReal (-i2P2Ul_normal p) := by
    simpa only [i2P2Ul, i2P2Ul_normal, i2P2Ul_normalWeight, mul_neg, neg_div, mul_assoc] using hn
  rw [hp', hn']

end QED.ThreeLoopD
