/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadE3Fib
import QED.ThreeLoopD.SetDMastersI12RSecondTri
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Set (d), master `I₁₂`: beta product for `E₃`

Use the triangle `0 < x < t < 1` with `x=ut`, then evaluate the `t` fibre
by `QED.ThreeLoopD.integral_i12HSE3_fibre`. A final integration by parts on
the subtracted power difference gives a product of gamma ratios.
-/

public section

open Set Filter Topology MeasureTheory Complex

namespace QED.ThreeLoopD

private theorem i12HSE3_triangle {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3) :
    i12HSE3 ε =
      ∫ x in Ioo (0 : ℝ) 1, ∫ t in Ioo x 1, i12HSE3Kernel ε t (x / t) / (t : ℂ) := by
  let s := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let f : ℝ × ℝ → ℂ := fun p => i12HSE3Kernel ε p.2 (p.1 / p.2) / (p.2 : ℂ)
  have hM : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hs : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ioo
  have hd : ∀ z ∈ s, HasFDerivWithinAt i12TriMap (i12TriDeriv z) s z :=
    fun z _ => (hasFDerivAt_i12TriMap z).hasFDerivWithinAt
  have hpt : ∀ p ∈ s, |(i12TriDeriv p).det| • f (i12TriMap p) = i12HSE3Kernel ε p.2 p.1 := by
    intro p hp
    rw [det_i12TriDeriv, abs_of_pos hp.2.1, Complex.real_smul]
    dsimp [f, i12TriMap]
    rw [mul_div_cancel_right₀ _ hp.2.1.ne']
    field_simp [ofReal_ne_zero.mpr hp.2.1.ne']
  have hi : IntegrableOn (fun p : ℝ × ℝ => i12HSE3Kernel ε p.2 p.1) s := by
    have H := i12HSE3_integrable h0 h1
    unfold IntegrableOn s at *
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at H ⊢
    exact H.swap
  have hT : IntegrableOn f i12Tri := by
    rw [← image_i12TriMap, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd
      injOn_i12TriMap]
    exact hi.congr_fun (fun p hp => (hpt p hp).symm) hs
  have he : i12HSE3 ε = ∫ p in i12Tri, f p := by
    rw [← image_i12TriMap, integral_image_eq_integral_abs_det_fderiv_smul volume hs hd
      injOn_i12TriMap, setIntegral_congr_fun hs hpt, i12HSE3]
    change (∫ p in s, i12HSE3Kernel ε p.1 p.2) = _
    simp only [s, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integral_prod_swap (fun p : ℝ × ℝ => i12HSE3Kernel ε p.1 p.2)).symm
  let T : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hTmeas : MeasurableSet T := measurableSet_lt measurable_fst measurable_snd
  have hFi : Integrable (T.indicator f) (μ.prod μ) := by
    change Integrable (T.indicator f)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, integrable_indicator_iff hTmeas,
      IntegrableOn, Measure.restrict_restrict hTmeas, inter_comm]
    exact hT
  have heT : (∫ p in i12Tri, f p) = ∫ p, T.indicator f p ∂(μ.prod μ) := by
    change _ = ∫ p, T.indicator f p
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, integral_indicator hTmeas,
      Measure.restrict_restrict hTmeas, inter_comm]
    rfl
  rw [he, heT, integral_prod _ hFi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have heX : (fun t => T.indicator f (x, t)) = (Ioi x).indicator (fun t => f (x, t)) := by
    funext t
    simp only [T, indicator_apply, mem_ofPred_eq, mem_Ioi]
  change (∫ t in Ioo (0 : ℝ) 1, T.indicator f (x, t)) = ∫ t in Ioo x 1, f (x, t)
  rw [heX, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioo (0 : ℝ) 1 ∩ Ioi x = Ioo x 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hx.1.trans h.1, h.2⟩, h.1⟩⟩
  rw [inter_comm, hset]

private noncomputable def i12HSE3B (ε p : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (2 * ε - 1) * ((1 - x : ℝ) : ℂ) ^ (p - 1)

private noncomputable def i12HSE3Delta (a : ℂ) (x : ℝ) : ℂ :=
  ((1 - x : ℝ) : ℂ) ^ (2 * a) - ((1 - x : ℝ) : ℂ) ^ a

private theorem i12HSE3_reduced_diff (ε : ℂ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSE3Reduced ε x - (2 - 3 * ε) * i12HSE3B ε (2 - 3 * ε + 1) x =
      (x : ℂ) ^ (2 * ε - 2) * i12HSE3Delta (2 - 3 * ε) x := by
  let a := 2 - 3 * ε
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
  have hy : ((1 - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
  simp only [i12HSE3Reduced, i12HSE3Bracket, i12HSE3B, i12HSE3Delta, add_sub_cancel_right]
  change (x : ℂ) ^ (2 * ε - 1) * ((1 - x : ℝ) : ℂ) ^ a *
        ((((1 - x : ℝ) : ℂ) ^ a - 1) / (x : ℂ) + a) -
      a * ((x : ℂ) ^ (2 * ε - 1) * ((1 - x : ℝ) : ℂ) ^ a) =
      (x : ℂ) ^ (2 * ε - 2) *
        (((1 - x : ℝ) : ℂ) ^ (2 * a) - ((1 - x : ℝ) : ℂ) ^ a)
  rw [show 2 * a = a + a by ring, cpow_add _ _ hy,
    show 2 * ε - 1 = (2 * ε - 2) + 1 by ring, cpow_add _ _ hx', cpow_one]
  field_simp [hx']
  ring

private theorem hasDerivAt_i12HSE3Delta {a : ℂ} (ha : a ≠ 0) {x : ℝ} (hx : x < 1) :
    HasDerivAt (i12HSE3Delta a)
      (-(2 * a) * ((1 - x : ℝ) : ℂ) ^ (2 * a - 1) +
        a * ((1 - x : ℝ) : ℂ) ^ (a - 1)) x := by
  have ht := (sub_pos.mpr hx).ne'
  have h : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa only [id_eq] using (hasDerivAt_id x).const_sub 1
  have ha₂ : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have d₂ := (hasDerivAt_ofReal_cpow_const ht ha₂).scomp x h
  have d₁ := (hasDerivAt_ofReal_cpow_const ht ha).scomp x h
  refine (d₂.sub d₁).congr_deriv ?_
  simp only [Complex.real_smul, ofReal_neg, ofReal_one]
  ring

private noncomputable def i12HSE3Boundary (ε : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (2 * ε - 1) * i12HSE3Delta (2 - 3 * ε) x

private theorem tendsto_i12HSE3Boundary_zero {ε : ℂ} (h0 : 0 < ε.re) (ha : 2 - 3 * ε ≠ 0) :
    Tendsto (i12HSE3Boundary ε) (𝓝[>] 0) (𝓝 0) := by
  let a := 2 - 3 * ε
  have d := hasDerivAt_i12HSE3Delta ha (x := 0) (by norm_num)
  have hzero : i12HSE3Delta a 0 = 0 := by simp [i12HSE3Delta]
  have h := d.tendsto_slope_zero_right
  simp only [zero_add, sub_zero, show i12HSE3Delta (2 - 3 * ε) 0 = 0 from hzero] at h
  have h₀ : 0 < (2 * ε).re := by simp; linarith
  have hp : Tendsto (fun x : ℝ => (x : ℂ) ^ (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_cpow (show 2 * ε ≠ 0 from fun e => by rw [e, zero_re] at h₀; exact h₀.false)]
      using (continuousAt_ofReal_cpow_const 0 (2 * ε) (Or.inl h₀)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hh := hp.mul h
  simp only [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (show 0 < x from hx).ne'
  simp only [i12HSE3Boundary, Complex.real_smul, ofReal_inv, cpow_sub _ _ hx', cpow_one,
    div_eq_mul_inv]
  ring

private theorem tendsto_i12HSE3Boundary_one {ε : ℂ} (ha : 0 < (2 - 3 * ε).re) :
    Tendsto (i12HSE3Boundary ε) (𝓝[<] 1) (𝓝 0) := by
  let a := 2 - 3 * ε
  have h₂ : 0 < (2 * a).re := by
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    exact mul_pos (by norm_num) ha
  have h₁ : ContinuousAt (fun x : ℝ => 1 - x) 1 := by fun_prop
  have h₂' : ContinuousAt (fun x : ℝ => ((1 - x : ℝ) : ℂ) ^ (2 * a)) 1 := by
    change ContinuousAt ((fun y : ℝ => (y : ℂ) ^ (2 * a)) ∘ (fun x : ℝ => 1 - x)) 1
    exact (continuousAt_ofReal_cpow_const _ _ (Or.inl h₂)).comp h₁
  have h₃' : ContinuousAt (fun x : ℝ => ((1 - x : ℝ) : ℂ) ^ a) 1 := by
    change ContinuousAt ((fun y : ℝ => (y : ℂ) ^ a) ∘ (fun x : ℝ => 1 - x)) 1
    exact (continuousAt_ofReal_cpow_const _ _ (Or.inl ha)).comp h₁
  have hc : ContinuousAt (i12HSE3Boundary ε) 1 :=
    (continuousAt_ofReal_cpow_const _ _ (Or.inr one_ne_zero)).mul (h₂'.sub h₃')
  have hn {p : ℂ} (h : 0 < p.re) : p ≠ 0 := fun e => by rw [e, zero_re] at h; exact h.false
  have he : i12HSE3Boundary ε 1 = 0 := by
    change (1 : ℂ) ^ (2 * ε - 1) * i12HSE3Delta a 1 = 0
    have ha' : 0 < a.re := ha
    simp only [i12HSE3Delta, one_cpow, sub_self, ofReal_zero,
      zero_cpow (hn h₂), zero_cpow (hn ha'), mul_zero]
  simpa only [he] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))

/-- The beta product for the two-dimensional remainder. -/
@[expose] noncomputable def i12HSE3Closed (ε : ℂ) : ℂ :=
  let a := 2 - 3 * ε
  i12HSBeta (2 - 2 * ε) (1 - ε) *
    ((2 * a * i12HSBeta (2 * ε) (2 * a) - a * i12HSBeta (2 * ε) a) / (2 * ε - 1) +
      a * i12HSBeta (2 * ε) (a + 1))

/-- The two-dimensional integral equals the closed beta product on the positive regulator strip. -/
theorem i12HSE3_closed {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 3) :
    i12HSE3 ε = i12HSE3Closed ε := by
  let a := 2 - 3 * ε
  have ha : 0 < a.re := by dsimp [a]; simp; linarith
  have ha₁ : 0 < (a + 1).re := by simp only [add_re, one_re]; linarith
  have ha₂ : 0 < (2 * a).re := by simp; linarith
  have he : 0 < (2 * ε).re := by simp; linarith
  have hn {p : ℂ} (h : 0 < p.re) : p ≠ 0 := fun e => by rw [e, zero_re] at h; exact h.false
  have hm : 2 * ε - 1 ≠ 0 := by
    intro e
    have H := congrArg Complex.re e
    simp at H
    linarith
  obtain ⟨hI₀, hV₀⟩ := i12HS_beta_sub_one he ha₁
  obtain ⟨hI₁, hV₁⟩ := i12HS_beta_sub_one he ha₂
  obtain ⟨hI₂, hV₂⟩ := i12HS_beta_sub_one he ha
  have hi : IntegrableOn (i12HSE3Reduced ε) (Ioo 0 1) := by
    have hi₀ : IntegrableOn (i12HSE3B ε (a + 1)) (Ioo 0 1) := hI₀
    refine (hi₀.norm.const_mul (2 * ‖a‖)).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
    · have hmeas : Measurable (i12HSE3Reduced ε) := by
        unfold i12HSE3Reduced i12HSE3Bracket
        fun_prop
      exact hmeas.aestronglyMeasurable
    · unfold i12HSE3Reduced i12HSE3B
      rw [add_sub_cancel_right, norm_mul, mul_comm (2 * ‖a‖)]
      exact mul_le_mul_of_nonneg_left (norm_i12HSE3Bracket_le h1 hx) (norm_nonneg _)
  let A := fun x => i12HSE3Reduced ε x - a * i12HSE3B ε (a + 1) x
  let B := fun x => 2 * a * i12HSE3B ε (2 * a) x - a * i12HSE3B ε a x
  have hAi : IntegrableOn A (Ioo 0 1) := hi.sub (hI₀.const_mul a)
  have hBi : IntegrableOn B (Ioo 0 1) := (hI₁.const_mul (2 * a)).sub (hI₂.const_mul a)
  have hD : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (i12HSE3Boundary ε) ((2 * ε - 1) * A x - B x) x := by
    intro x hx
    have d := hasDerivAt_ofReal_cpow_const hx.1.ne' hm
    have d₂ := hasDerivAt_i12HSE3Delta (hn ha) hx.2
    refine (d.mul d₂).congr_deriv ?_
    have e : A x = (x : ℂ) ^ (2 * ε - 2) * i12HSE3Delta a x := i12HSE3_reduced_diff ε hx
    rw [e]
    simp only [B, i12HSE3B, show 2 * ε - 1 - 1 = 2 * ε - 2 by ring]
    ring
  have hDi : IntervalIntegrable (fun x => (2 * ε - 1) * A x - B x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ((hAi.const_mul _).sub hBi)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hD hDi
    (tendsto_i12HSE3Boundary_zero h0 (hn ha)) (tendsto_i12HSE3Boundary_one ha)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  have hA : (∫ x in Ioo (0 : ℝ) 1, A x) =
      (∫ x in Ioo (0 : ℝ) 1, i12HSE3Reduced ε x) - a * i12HSBeta (2 * ε) (a + 1) := by
    dsimp [A, i12HSE3B]
    rw [integral_sub hi (hI₀.const_mul a), integral_const_mul, hV₀]
  have hB : (∫ x in Ioo (0 : ℝ) 1, B x) =
      2 * a * i12HSBeta (2 * ε) (2 * a) - a * i12HSBeta (2 * ε) a := by
    dsimp [B, i12HSE3B]
    rw [integral_sub (hI₁.const_mul (2 * a)) (hI₂.const_mul a), integral_const_mul,
      integral_const_mul, hV₁, hV₂]
  rw [integral_sub (hAi.const_mul _) hBi, integral_const_mul, hA, hB, sub_self] at h
  have hv : (∫ x in Ioo (0 : ℝ) 1, i12HSE3Reduced ε x) =
      (2 * a * i12HSBeta (2 * ε) (2 * a) - a * i12HSBeta (2 * ε) a) / (2 * ε - 1) +
        a * i12HSBeta (2 * ε) (a + 1) := by
    rw [← sub_eq_iff_eq_add, eq_div_iff hm]
    linear_combination h
  rw [i12HSE3_triangle h0 h1, setIntegral_congr_fun measurableSet_Ioo
    (fun x hx => integral_i12HSE3_fibre h1 hx), integral_mul_const, hv, i12HSE3Closed]
  ring

end QED.ThreeLoopD
