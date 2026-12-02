/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I5Triangle
public import QED.ThreeLoopD.SetDMastersD8I8Fibers
import QED.ThreeLoopD.SetDMastersI3IdentifyI13Uniform
import QED.ThreeLoopD.SetDMastersI5Small
import QED.ThreeLoopD.SetDMastersI5TriAsy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Absolute integrability of the I₅ Schwinger and angular density

Integrating absolute values in the Schwinger variables gives the bubble,
triangle and propagator at the real part of the dimension. The established
triangle estimates control the two ends of the radial integral.
-/

public section

open Complex MeasureTheory Set Filter QED.DimReg

namespace QED.ThreeLoopD

/-- The massive bubble pair, triangle, and separate electron parameter. -/
abbrev D8I5Params := (ℝ × ℝ) × ((Fin 3 → ℝ) × ℝ)

/-- The positive Schwinger domain in these three groups. -/
abbrev d8I5ParamsDom : Set D8I5Params := d8I8Pair ×ˢ (posOrthant 3 ×ˢ Ioi 0)

/-- Joint density for integrating the bubble, triangle and outer electron. -/
@[expose]
noncomputable def d8I5Joint (ε : ℂ) (q : ℝ × ℝ) (p : D8I5Params) : ℂ :=
  d8I8RadialWt ε q *
    (d8BubbleRay ε q.1 p.1 *
      (d8I5Triangle ε q.1 (i5W q.1 q.2) p.2.1 * exp (-(i5W q.1 q.2) * (p.2.2 : ℂ))))

private noncomputable abbrev μR : Measure (ℝ × ℝ) := volume.restrict d8I8RadDom
private noncomputable abbrev μP : Measure D8I5Params := volume.restrict d8I5ParamsDom

private theorem i5Params_volume :
    (volume : Measure D8I5Params).restrict d8I5ParamsDom =
      (volume.restrict d8I8Pair).prod
        ((volume.restrict (posOrthant 3)).prod (volume.restrict (Ioi 0))) := by
  have h : (volume : Measure ((Fin 3 → ℝ) × ℝ)).restrict (posOrthant 3 ×ˢ Ioi 0) =
      (volume.restrict (posOrthant 3)).prod (volume.restrict (Ioi 0)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, h]

private theorem i5Radial_restrict :
    (volume : Measure (ℝ × ℝ)).restrict d8I8RadDom =
      (volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-1) 1)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

private theorem i5Propagator {q : ℝ × ℝ} (ht : 0 < q.1) :
    IntegrableOn (fun s : ℝ => exp (-(i5W q.1 q.2) * (s : ℂ))) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), exp (-(i5W q.1 q.2) * (s : ℂ))) = (i5W q.1 q.2)⁻¹ := by
  have h : (-(i5W q.1 q.2)).re < 0 := by rw [neg_re, re_i5W]; linarith
  refine ⟨integrableOn_exp_mul_complex_Ioi h 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi h, ofReal_zero, mul_zero, exp_zero, div_neg_eq_neg_div,
    neg_div, neg_neg, one_div]

private theorem i5Propagator_norm {q : ℝ × ℝ} (ht : 0 < q.1) :
    (∫ s in Ioi (0 : ℝ), ‖exp (-(i5W q.1 q.2) * (s : ℂ))‖) = q.1⁻¹ := by
  have h (s : ℝ) : ‖exp (-(i5W q.1 q.2) * (s : ℂ))‖ = Real.exp (-q.1 * s) := by
    simp [norm_exp, mul_re, re_i5W]
  simp_rw [h]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ht), mul_zero, Real.exp_zero, div_neg_eq_neg_div,
    neg_div, neg_neg, one_div]

private theorem i5Fiber_integrable {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ ≤ 1 / 4)
    {q : ℝ × ℝ} (hq : q ∈ d8I8RadDom) : Integrable (d8I5Joint ε q) μP := by
  have hB := (d8_integral_bubbleRay ha hq.1.le).1
  have hT := (d8_integral_i5Triangle ha.le hb hq.1 (re_i5W q.1 q.2)).1
  unfold d8I5Joint μP
  rw [i5Params_volume]
  exact (hB.mul_prod (hT.mul_prod (i5Propagator hq.1).1)).const_mul _

/-- Integration at fixed squared momentum and angle gives the bubble and the master triangle. -/
theorem d8_integral_i5Fiber {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ ≤ 1 / 4)
    {q : ℝ × ℝ} (hq : q ∈ d8I8RadDom) :
    (∫ p in d8I5ParamsDom, d8I5Joint ε q p) =
      (Gamma ε * Gamma (1 + ε)) *
        (d8I8RadialWt ε q * i13Bub ε q.1 * i5Tri ε q.1 (i5W q.1 q.2) / i5W q.1 q.2) := by
  have hB := (d8_integral_bubbleRay ha hq.1.le).2
  have hT := (d8_integral_i5Triangle ha.le hb hq.1 (re_i5W q.1 q.2)).2
  rw [i5Params_volume]
  unfold d8I5Joint
  rw [integral_const_mul,
    integral_prod_mul (d8BubbleRay ε q.1) (fun z : (Fin 3 → ℝ) × ℝ =>
      d8I5Triangle ε q.1 (i5W q.1 q.2) z.1 * exp (-(i5W q.1 q.2) * (z.2 : ℂ))),
    integral_prod_mul (d8I5Triangle ε q.1 (i5W q.1 q.2))
      (fun s : ℝ => exp (-(i5W q.1 q.2) * (s : ℂ))),
    hB, hT, (i5Propagator hq.1).2]
  ring

private noncomputable def i5AbsBubble (ε : ℂ) (t : ℝ) : ℝ :=
  (Gamma (ε.re : ℂ) * i13Bub (ε.re : ℂ) t).re

private noncomputable def i5AbsTriangle (ε : ℂ) (t : ℝ) : ℝ :=
  (Gamma (1 + (ε.re : ℂ)) * i5Tri (ε.re : ℂ) t (t : ℂ)).re

private theorem i5Fiber_norm {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ ≤ 1 / 4)
    {q : ℝ × ℝ} (hq : q ∈ d8I8RadDom) :
    (∫ p, ‖d8I5Joint ε q p‖ ∂μP) =
      ‖d8I8RadialWt ε q‖ * (i5AbsBubble ε q.1 * (i5AbsTriangle ε q.1 * q.1⁻¹)) := by
  unfold μP
  rw [i5Params_volume]
  simp only [d8I5Joint, norm_mul]
  rw [integral_const_mul,
    integral_prod_mul (fun p => ‖d8BubbleRay ε q.1 p‖) (fun z : (Fin 3 → ℝ) × ℝ =>
      ‖d8I5Triangle ε q.1 (i5W q.1 q.2) z.1‖ * ‖exp (-(i5W q.1 q.2) * (z.2 : ℂ))‖),
    integral_prod_mul (fun x => ‖d8I5Triangle ε q.1 (i5W q.1 q.2) x‖)
      (fun s : ℝ => ‖exp (-(i5W q.1 q.2) * (s : ℂ))‖),
    d8_integral_norm_bubbleRay ha hq.1.le, i5Propagator_norm hq.1,
    d8_integral_norm_i5Triangle ha.le hb hq.1 (re_i5W q.1 q.2), i5AbsBubble, i5AbsTriangle]

private theorem i5AbsBubble_bound {ε : ℂ} (ha : 0 < ε.re) {t : ℝ} (ht : 0 < t) :
    0 ≤ i5AbsBubble ε t ∧ i5AbsBubble ε t ≤ ‖Gamma (ε.re : ℂ)‖ := by
  constructor
  · rw [i5AbsBubble, ← d8_integral_norm_bubbleRay ha ht.le]
    exact integral_nonneg fun _ => norm_nonneg _
  · unfold i5AbsBubble
    refine (re_le_norm _).trans ?_
    rw [norm_mul]
    have H := norm_i13Bub_le_one_of_re_nonneg (ε := (ε.re : ℂ))
      (by simpa using ha.le) ht.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H (norm_nonneg (Gamma (ε.re : ℂ)))

private theorem i5Weight_bound {ε : ℂ} (hb : ε.re ≤ 1 / 2)
    {q : ℝ × ℝ} (hq : q ∈ d8I8RadDom) : ‖d8I8RadialWt ε q‖ ≤ q.1 ^ (1 - ε.re) := by
  unfold d8I8RadialWt
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hq.1, sub_re, one_re]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hq.1.le _) (norm_i5Wt_le hb hq.2)

private theorem i5Tri_tail_bound {z : ℂ} (ha : 0 < z.re) (hn : ‖z‖ ≤ 1 / 10) :
    ∃ B ≥ 0, ∀ t ≥ 1, ‖i5Tri z t (t : ℂ)‖ ≤ B * t⁻¹ := by
  have hz : z ≠ 0 := fun h => by rw [h, zero_re] at ha; exact (lt_irrefl _ ha)
  let A := ‖(z * (1 - 2 * z))⁻¹‖
  let C := ‖i13G z / z‖
  refine ⟨|i5CF| + A + C, by positivity, fun t ht => ?_⟩
  have ht₀ := zero_lt_one.trans_le ht
  have h1 : t ^ (-(7 / 5 : ℝ)) ≤ t⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h2 : ‖(t : ℂ) ^ (-1 - z)‖ ≤ t⁻¹ := by
    rw [norm_cpow_eq_rpow_re_of_pos ht₀, sub_re, neg_re, one_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have h3 : ‖i5TriAs z t‖ ≤ (A + C) * t⁻¹ := by
    unfold i5TriAs
    refine (norm_sub_le _ _).trans ?_
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_inv (a := (t : ℂ)), norm_real,
      Real.norm_of_nonneg ht₀.le]
    have H := mul_le_mul_of_nonneg_left h2 (norm_nonneg (i13G z / z))
    unfold A C
    linarith
  have H := norm_i5Tri_sub_asym_le hn hz ht
  have H' := H.trans ((mul_le_mul_of_nonneg_right (le_abs_self i5CF)
    (Real.rpow_nonneg ht₀.le _)).trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
  calc
    ‖i5Tri z t (t : ℂ)‖ = ‖(i5Tri z t (t : ℂ) - i5TriAs z t) + i5TriAs z t‖ := by
      rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add H' h3).trans_eq (by ring))

private theorem i5_split_radial_integrable {α β C : ℝ} (ha : -1 < α) (hb : β < -1) :
    IntegrableOn (fun t : ℝ => if t < 1 then C * t ^ α else C * t ^ β) (Ioi 0) := by
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  have hα : IntegrableOn (fun t : ℝ => C * t ^ α) (Ioo 0 1) :=
    (integrableOn_rpow_Ioo ha).const_mul C
  have hβ : IntegrableOn (fun t : ℝ => C * t ^ β) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hb one_pos).const_mul C
  exact ⟨hα.congr_fun (fun _ ht => (ite_eq_left ht.2).symm) measurableSet_Ioo,
    hβ.congr_fun (fun _ ht => (ite_eq_right (not_lt.mpr ht.le)).symm) measurableSet_Ioi⟩

private theorem i5Fiber_norm_integrable {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 40) :
    Integrable (fun q => ∫ p, ‖d8I5Joint ε q p‖ ∂μP) μR := by
  let σ : ℂ := (ε.re : ℂ)
  have hσ : ‖σ‖ ≤ 1 / 10 := by
    have H := (abs_re_le_norm ε).trans hb.le
    rw [show ‖σ‖ = |ε.re| by simp [σ, norm_real, Real.norm_eq_abs]]
    linarith
  have hε := (re_le_norm ε).trans_lt hb
  have hb' : ‖ε‖ ≤ 1 / 4 := hb.le.trans (by norm_num)
  obtain ⟨B, hB, hBt⟩ := i5Tri_tail_bound (z := σ) (by simpa [σ] using ha) hσ
  let K := ‖Gamma σ‖ * ‖Gamma (1 + σ)‖ * max |i5CT| B
  let M (t : ℝ) := if t < 1 then K * t ^ (-ε.re - 33 / 50) else K * t ^ (-1 - ε.re)
  have hM : IntegrableOn M (Ioi 0) :=
    i5_split_radial_integrable (by linarith) (by linarith)
  have hQ : Integrable (fun q : ℝ × ℝ => M q.1) μR := by
    unfold μR
    rw [i5Radial_restrict]
    simpa only [mul_one] using hM.mul_prod
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (-1) 1)))
  have hm : Measurable (fun z : (ℝ × ℝ) × D8I5Params => ‖d8I5Joint ε z.1 z.2‖) := by
    unfold d8I5Joint d8I8RadialWt i5W d8BubbleRay d8I5Triangle
    fun_prop
  refine hQ.mono' (hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun q hq => ?_)
  let t := q.1
  have ht : 0 < t := hq.1
  obtain ⟨hB₀, hB₁⟩ := i5AbsBubble_bound ha ht
  have hT₀ : 0 ≤ i5AbsTriangle ε t := by
    unfold i5AbsTriangle
    rw [← d8_integral_norm_i5Triangle ha.le hb' ht (ofReal_re t)]
    exact integral_nonneg fun _ => norm_nonneg _
  have hT₁ : i5AbsTriangle ε t ≤ ‖Gamma (1 + σ)‖ * ‖i5Tri σ t (t : ℂ)‖ := by
    unfold i5AbsTriangle
    exact (re_le_norm _).trans_eq (norm_mul _ _)
  have hW := i5Weight_bound (ε := ε) (by linarith) hq
  rw [i5Fiber_norm ha hb' hq, Real.norm_of_nonneg (by positivity)]
  have he : t ^ (1 - ε.re) * t⁻¹ = t ^ (-ε.re) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
    congr 1
    ring
  have H : ‖d8I8RadialWt ε q‖ *
      (i5AbsBubble ε t * (i5AbsTriangle ε t * t⁻¹)) ≤
      ‖Gamma σ‖ * ‖Gamma (1 + σ)‖ * (t ^ (-ε.re) * ‖i5Tri σ t (t : ℂ)‖) := by
    calc
      _ ≤ t ^ (1 - ε.re) * (‖Gamma σ‖ *
          ((‖Gamma (1 + σ)‖ * ‖i5Tri σ t (t : ℂ)‖) * t⁻¹)) := by
        gcongr
      _ = _ := by
        rw [show t ^ (1 - ε.re) * (‖Gamma σ‖ *
            ((‖Gamma (1 + σ)‖ * ‖i5Tri σ t (t : ℂ)‖) * t⁻¹)) =
          ‖Gamma σ‖ * ‖Gamma (1 + σ)‖ * ((t ^ (1 - ε.re) * t⁻¹) *
            ‖i5Tri σ t (t : ℂ)‖) by ring, he]
  refine H.trans ?_
  by_cases h : t < 1
  · rw [show M q.1 = K * t ^ (-ε.re - 33 / 50) from ite_eq_left h]
    have hT := (norm_i5Tri_le_small hσ ht h.le (ofReal_re t)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self i5CT) (Real.rpow_nonneg ht.le _))
    calc
      _ ≤ ‖Gamma σ‖ * ‖Gamma (1 + σ)‖ * (t ^ (-ε.re) * (|i5CT| * t ^ (-(33 / 50 : ℝ)))) := by
        gcongr
      _ = (‖Gamma σ‖ * ‖Gamma (1 + σ)‖ * |i5CT|) * t ^ (-ε.re - 33 / 50) := by
        rw [sub_eq_add_neg, Real.rpow_add ht]
        ring
      _ ≤ _ := by unfold K; gcongr; exact le_max_left _ _
  · have hT := hBt t (le_of_not_gt h)
    rw [show M q.1 = K * t ^ (-1 - ε.re) from ite_eq_right h]
    calc
      _ ≤ ‖Gamma σ‖ * ‖Gamma (1 + σ)‖ * (t ^ (-ε.re) * (B * t⁻¹)) := by gcongr
      _ = (‖Gamma σ‖ * ‖Gamma (1 + σ)‖ * B) * t ^ (-1 - ε.re) := by
        rw [← Real.rpow_neg_one, sub_eq_add_neg, Real.rpow_add ht]
        ring
      _ ≤ _ := by unfold K; gcongr; exact le_max_right _ _

/-- The entire I₅ density admits Fubini near zero on the positive side. -/
theorem d8_integrable_i5Joint {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 40) :
    Integrable (fun z : (ℝ × ℝ) × D8I5Params => d8I5Joint ε z.1 z.2)
      ((volume.restrict d8I8RadDom).prod (volume.restrict d8I5ParamsDom)) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × D8I5Params => d8I5Joint ε z.1 z.2) := by
    unfold d8I5Joint d8I8RadialWt i5W d8BubbleRay d8I5Triangle
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, i5Fiber_norm_integrable ha hb⟩
  exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo)
    fun _ hq => i5Fiber_integrable ha (hb.le.trans (by norm_num)) hq

end QED.ThreeLoopD
