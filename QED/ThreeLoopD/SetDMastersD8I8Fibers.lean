/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8BubbleRay
public import QED.ThreeLoopD.SetDMastersI8Def
import QED.ThreeLoopD.SetDMastersI3IdentifyI13Uniform
import QED.DimReg.BetaPrimeNested
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Absolute integrability of the I₈ radial and Schwinger variables

The absolute integrals in the five Schwinger variables factor into two
bubbles at the real part of the dimension and an exponential scale.
-/

public section

open MeasureTheory Set Filter Complex QED.DimReg

namespace QED.ThreeLoopD

/-- Two Schwinger pairs and one single Schwinger parameter. -/
abbrev D8I8Params := (ℝ × ℝ) × ((ℝ × ℝ) × ℝ)

/-- The positive quadrant of a pair of Schwinger parameters. -/
abbrev d8I8Pair : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

/-- Domain in the two pairs and the single parameter. -/
abbrev d8I8ParamsDom : Set D8I8Params := d8I8Pair ×ˢ (d8I8Pair ×ˢ Ioi 0)

/-- Domain of squared momentum and the angular cosine. -/
abbrev d8I8RadDom : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-1) 1

/-- The factor common to both orders of the Schwinger and angular integrations. -/
@[expose]
noncomputable def d8I8RadialWt (ε : ℂ) (q : ℝ × ℝ) : ℂ :=
  (q.1 : ℂ) ^ (1 - ε) * ((1 - q.2 ^ 2 : ℝ) : ℂ) ^ (1 / 2 - ε)

/-- The inverse-propagator rate at squared momentum and angle. -/
@[expose]
noncomputable def d8I8Rate (q : ℝ × ℝ) : ℂ :=
  (q.1 : ℂ) - I * ((2 * Real.sqrt q.1 * q.2 : ℝ) : ℂ)

theorem d8I8Rate_re (q : ℝ × ℝ) : (d8I8Rate q).re = q.1 := by
  simp [d8I8Rate, sub_re, mul_re]

/-- Joint density for integrating the two bubbles and the remaining line. -/
@[expose]
noncomputable def d8I8Joint (ε : ℂ) (q : ℝ × ℝ) (p : D8I8Params) : ℂ :=
  d8I8RadialWt ε q *
    (d8BubbleRay ε q.1 p.1 *
      (d8BubbleRay ε q.1 p.2.1 * exp (-(d8I8Rate q) * (p.2.2 : ℂ))))

private noncomputable abbrev μR : Measure (ℝ × ℝ) := volume.restrict d8I8RadDom
private noncomputable abbrev μP : Measure D8I8Params := volume.restrict d8I8ParamsDom

private theorem i8Params_volume :
    (volume : Measure D8I8Params).restrict d8I8ParamsDom =
      (volume.restrict d8I8Pair).prod
        ((volume.restrict d8I8Pair).prod (volume.restrict (Ioi 0))) := by
  have h : (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (d8I8Pair ×ˢ Ioi 0) =
      (volume.restrict d8I8Pair).prod (volume.restrict (Ioi 0)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, h]

private theorem i8Radial_restrict :
    (volume : Measure (ℝ × ℝ)).restrict d8I8RadDom =
      (volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-1) 1)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

private theorem i8Propagator {q : ℝ × ℝ} (ht : 0 < q.1) :
    IntegrableOn (fun s : ℝ => exp (-(d8I8Rate q) * (s : ℂ))) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), exp (-(d8I8Rate q) * (s : ℂ))) = (d8I8Rate q)⁻¹ := by
  have h : (-(d8I8Rate q)).re < 0 := by rw [neg_re, d8I8Rate_re]; linarith
  refine ⟨integrableOn_exp_mul_complex_Ioi h 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi h, ofReal_zero, mul_zero, exp_zero, div_neg_eq_neg_div,
    neg_div, neg_neg, one_div]

private theorem i8Propagator_norm {q : ℝ × ℝ} (ht : 0 < q.1) :
    (∫ s in Ioi (0 : ℝ), ‖exp (-(d8I8Rate q) * (s : ℂ))‖) = q.1⁻¹ := by
  have h (s : ℝ) : ‖exp (-(d8I8Rate q) * (s : ℂ))‖ = Real.exp (-q.1 * s) := by
    simp [norm_exp, mul_re, d8I8Rate_re]
  simp_rw [h]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ht), mul_zero, Real.exp_zero, div_neg_eq_neg_div,
    neg_div, neg_neg, one_div]

private theorem i8Fiber_integrable {ε : ℂ} (hε : 0 < ε.re) {q : ℝ × ℝ} (hq : q ∈ d8I8RadDom) :
    Integrable (d8I8Joint ε q) μP := by
  have hi := (d8_integral_bubbleRay hε hq.1.le).1
  unfold d8I8Joint
  unfold μP
  rw [i8Params_volume]
  exact (hi.mul_prod (hi.mul_prod (i8Propagator hq.1).1)).const_mul _

/-- Integration at fixed squared momentum and angle gives the product of the two bubbles. -/
theorem d8_integral_i8Fiber {ε : ℂ} (hε : 0 < ε.re) {q : ℝ × ℝ} (hq : q ∈ d8I8RadDom) :
    (∫ p in d8I8ParamsDom, d8I8Joint ε q p) =
      Gamma ε ^ 2 * (d8I8RadialWt ε q * i13Bub ε q.1 ^ 2 / d8I8Rate q) := by
  have hi := (d8_integral_bubbleRay hε hq.1.le).2
  rw [i8Params_volume]
  unfold d8I8Joint
  rw [integral_const_mul,
    integral_prod_mul (d8BubbleRay ε q.1) (fun z : (ℝ × ℝ) × ℝ =>
      d8BubbleRay ε q.1 z.1 * exp (-(d8I8Rate q) * (z.2 : ℂ))),
    integral_prod_mul (d8BubbleRay ε q.1) (fun s : ℝ => exp (-(d8I8Rate q) * (s : ℂ))),
    hi, (i8Propagator hq.1).2]
  ring

private noncomputable def i8AbsBubble (ε : ℂ) (t : ℝ) : ℝ :=
  (Gamma (ε.re : ℂ) * i13Bub (ε.re : ℂ) t).re

private theorem i8AbsBubble_nonneg {ε : ℂ} (hε : 0 < ε.re) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ i8AbsBubble ε t := by
  unfold i8AbsBubble
  rw [← d8_integral_norm_bubbleRay hε ht]
  exact integral_nonneg fun _ => norm_nonneg _

private theorem i8Fiber_norm {ε : ℂ} (hε : 0 < ε.re) {q : ℝ × ℝ} (hq : q ∈ d8I8RadDom) :
    (∫ p, ‖d8I8Joint ε q p‖ ∂μP) =
      ‖d8I8RadialWt ε q‖ * (i8AbsBubble ε q.1 ^ 2 * q.1⁻¹) := by
  unfold μP
  rw [i8Params_volume]
  simp only [d8I8Joint, norm_mul]
  rw [integral_const_mul,
    integral_prod_mul (fun p => ‖d8BubbleRay ε q.1 p‖) (fun z : (ℝ × ℝ) × ℝ =>
      ‖d8BubbleRay ε q.1 z.1‖ * ‖exp (-(d8I8Rate q) * (z.2 : ℂ))‖),
    integral_prod_mul (fun p => ‖d8BubbleRay ε q.1 p‖)
      (fun s : ℝ => ‖exp (-(d8I8Rate q) * (s : ℂ))‖),
    d8_integral_norm_bubbleRay hε hq.1.le, i8Propagator_norm hq.1, i8AbsBubble]
  ring

private theorem i8AbsBubble_le {ε : ℂ} (hε : 0 < ε.re) (hε' : ε.re < 1 / 2) {t : ℝ}
    (ht : 0 < t) : i8AbsBubble ε t ≤ ‖Gamma (ε.re : ℂ)‖ ∧
      i8AbsBubble ε t ≤ ‖Gamma (ε.re : ℂ)‖ *
        ((∫ x in Ioo (0 : ℝ) 1, (x * (1 - x)) ^ (-ε.re)) * t ^ (-ε.re)) := by
  have hr : 0 ≤ ((ε.re : ℂ) : ℂ).re := by simp [hε.le]
  have hr₁ : ((ε.re : ℂ) : ℂ).re < 1 := by simp; linarith
  have h := re_le_norm (Gamma (ε.re : ℂ) * i13Bub (ε.re : ℂ) t)
  rw [norm_mul] at h
  have h₀ := mul_le_mul_of_nonneg_left (norm_i13Bub_le_one_of_re_nonneg hr ht.le)
    (norm_nonneg (Gamma (ε.re : ℂ)))
  have hg := d8_norm_i13Bub_le_tail (ε := (ε.re : ℂ)) hr hr₁ ht
  simp only [ofReal_re] at hg
  unfold i8AbsBubble
  constructor
  · rw [mul_one] at h₀
    exact h.trans h₀
  · exact h.trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))

private theorem i8Weight_norm_le {ε : ℂ} (hε : ε.re ≤ 1 / 2)
    {q : ℝ × ℝ} (hq : q ∈ d8I8RadDom) : ‖d8I8RadialWt ε q‖ ≤ q.1 ^ (1 - ε.re) := by
  have hz : |q.2| < 1 := abs_lt.mpr hq.2
  have hv : 0 < 1 - q.2 ^ 2 := by
    have H := sq_lt_sq.mpr (by simpa using hz : |q.2| < |(1 : ℝ)|)
    linarith
  rw [d8I8RadialWt, norm_mul, norm_cpow_eq_rpow_re_of_pos hq.1, norm_cpow_eq_rpow_re_of_pos hv]
  simp only [sub_re, one_re]
  refine mul_le_of_le_one_right (Real.rpow_nonneg hq.1.le _) (Real.rpow_le_one hv.le ?_ ?_)
  · nlinarith
  · norm_num [div_ofNat_re]
    linarith

private theorem i8_split_radial_integrable {α β C : ℝ} (ha : -1 < α) (hb : β < -1) :
    IntegrableOn (fun t : ℝ => if t < 1 then C * t ^ α else C * t ^ β) (Ioi 0) := by
  rw [show (Ioi (0 : ℝ)) = Ioo 0 1 ∪ Ici 1 by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro h
      by_cases ht : t < 1
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr (le_of_not_gt ht)
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact zero_lt_one.trans_le h, integrableOn_union]
  have hα : IntegrableOn (fun t : ℝ => C * t ^ α) (Ioo 0 1) :=
    (integrableOn_rpow_Ioo ha).const_mul C
  refine ⟨hα.congr_fun (fun t ht => (ite_eq_left ht.2).symm) measurableSet_Ioo, ?_⟩
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hβ : IntegrableOn (fun t : ℝ => C * t ^ β) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hb one_pos).const_mul C
  exact hβ.congr_fun (fun t ht => (ite_eq_right (not_lt.mpr ht.le)).symm) measurableSet_Ioi

private theorem i8Fiber_norm_integrable {ε : ℂ} (ha : 1 / 3 < ε.re) (hb : ε.re < 1 / 2) :
    Integrable (fun q => ∫ p, ‖d8I8Joint ε q p‖ ∂μP) μR := by
  let σ := ε.re
  have hε : 0 < ε.re := (by norm_num : (0 : ℝ) < 1 / 3).trans ha
  let C := ‖Gamma (σ : ℂ)‖
  let B := ∫ x in Ioo (0 : ℝ) 1, (x * (1 - x)) ^ (-σ)
  let K := max (C ^ 2) (C ^ 2 * B ^ 2)
  let M (t : ℝ) := if t < 1 then K * t ^ (-σ) else K * t ^ (-3 * σ)
  have hM : IntegrableOn M (Ioi 0) := i8_split_radial_integrable (by linarith) (by linarith)
  have hQ : Integrable (fun q : ℝ × ℝ => M q.1) μR := by
    unfold μR
    rw [i8Radial_restrict]
    simpa only [mul_one] using hM.mul_prod
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (-1) 1)))
  have hm : Measurable (fun z : (ℝ × ℝ) × D8I8Params => ‖d8I8Joint ε z.1 z.2‖) := by
    unfold d8I8Joint d8I8RadialWt d8I8Rate d8BubbleRay
    fun_prop
  refine hQ.mono' (hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_)
  have ht : 0 < q.1 := hq.1
  have hN := i8Weight_norm_le hb.le hq
  have hF := i8Fiber_norm hε hq
  have hnn := i8AbsBubble_nonneg hε ht.le
  let A := i8AbsBubble ε q.1
  rw [hF, Real.norm_of_nonneg (by positivity)]
  have he : q.1 ^ (1 - σ) * (A ^ 2 * q.1⁻¹) = q.1 ^ (-σ) * A ^ 2 := by
    rw [← Real.rpow_neg_one]
    rw [mul_comm (A ^ 2), ← mul_assoc, ← Real.rpow_add ht]
    congr 2
    ring
  refine (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ A ^ 2 * q.1⁻¹)).trans ?_
  change q.1 ^ (1 - σ) * (A ^ 2 * q.1⁻¹) ≤ M q.1
  rw [he]
  obtain ⟨hC, hB⟩ := i8AbsBubble_le hε hb ht
  by_cases h : q.1 < 1
  · rw [show M q.1 = K * q.1 ^ (-σ) from ite_eq_left h, mul_comm K]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hnn hC 2).trans (le_max_left _ _))
      (Real.rpow_nonneg ht.le _)
  · rw [show M q.1 = K * q.1 ^ (-3 * σ) from ite_eq_right h]
    calc
      _ ≤ q.1 ^ (-σ) * (C * (B * q.1 ^ (-σ))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hB 2) (Real.rpow_nonneg ht.le _)
      _ = C ^ 2 * B ^ 2 * q.1 ^ (-3 * σ) := by
        rw [show -3 * σ = -σ + -σ + -σ by ring, Real.rpow_add ht, Real.rpow_add ht]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)

/-- The joint density is absolutely integrable throughout the common strip. -/
theorem d8_integrable_i8Joint {ε : ℂ} (ha : 1 / 3 < ε.re) (hb : ε.re < 1 / 2) :
    Integrable (fun z : (ℝ × ℝ) × D8I8Params => d8I8Joint ε z.1 z.2)
      ((volume.restrict d8I8RadDom).prod (volume.restrict d8I8ParamsDom)) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × D8I8Params => d8I8Joint ε z.1 z.2) := by
    unfold d8I8Joint d8I8RadialWt d8I8Rate d8BubbleRay
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, i8Fiber_norm_integrable ha hb⟩
  exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo)
    fun _ hq => i8Fiber_integrable ((by norm_num : (0 : ℝ) < 1 / 3).trans ha) hq

end QED.ThreeLoopD
