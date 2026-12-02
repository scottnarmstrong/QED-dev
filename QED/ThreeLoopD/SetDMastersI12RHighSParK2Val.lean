/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParK2Mixed
public import QED.Polylog.ParamHPL
import QED.Polylog.HPLLowWeight
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Set (d), master `I₁₂`: harmonic polylogarithms for the reduced weight-three kernel

The parameter derivative of each moment in
`QED/ThreeLoopD/SetDMastersI12RHighSParK2Mom.lean` evaluates in weights one and two.
The remaining factor `2/(1-x²)` prefixes each word with the letters `1` and `-1`.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

open HPL HPL.Letter ParamHPL

/-- The rational primitive used in the ordinary and logarithmic moments. -/
theorem i12HSQK2_constant_interval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..x, 1 / (1 - y ^ 2)) = i12HSQKA x := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt i12HSQKA (1 / (1 - y ^ 2)) y := by
    intro y hy
    rw [uIcc_of_le hx.1.le] at hy
    exact hasDerivAt_i12HSQKA (by linarith [hy.1]) (hy.2.trans_lt hx.2)
  have hc : ContinuousOn (fun y : ℝ => 1 / (1 - y ^ 2)) (uIcc 0 x) := by
    intro y hy
    rw [uIcc_of_le hx.1.le] at hy
    have hh : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2, hx.2]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    i12HSQKA_zero, sub_zero]

private theorem i12HSQK2_hpl_log_interval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..x, log (1 - y ^ 2) / (1 - y ^ 2)) =
      (-hpl [one, one] x + hpl [one, negOne] x -
        hpl [negOne, one] x + hpl [negOne, negOne] x) / 2 := by
  let f : ℝ → ℝ := fun y => (-hpl [one, one] y + hpl [one, negOne] y -
    hpl [negOne, one] y + hpl [negOne, negOne] y) / 2
  have hd : ∀ y ∈ Ioo (0 : ℝ) x, HasDerivAt f (log (1 - y ^ 2) / (1 - y ^ 2)) y := by
    intro y hy
    have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
    have d₁ := hasDerivAt_hpl_cons (a := one) (w := [one]) hy'
    have d₂ := hasDerivAt_hpl_cons (a := one) (w := [negOne]) hy'
    have d₃ := hasDerivAt_hpl_cons (a := negOne) (w := [one]) hy'
    have d₄ := hasDerivAt_hpl_cons (a := negOne) (w := [negOne]) hy'
    refine ((((d₁.neg.add d₂).sub d₃).add d₄).div_const 2).congr_deriv ?_
    have h₁ := (sub_pos.mpr hy'.2).ne'
    have h₂ : 1 + y ≠ 0 := by linarith [hy.1]
    rw [kernel_one, kernel_negOne, hpl_one hy', hpl_negOne hy',
      show 1 - y ^ 2 = (1 - y) * (1 + y) by ring, log_mul h₁ h₂]
    field_simp
    ring
  have hi : IntervalIntegrable (fun y : ℝ => log (1 - y ^ 2) / (1 - y ^ 2)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    intro y hy
    rw [uIcc_of_le hx.1.le] at hy
    have hh : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2, hx.2]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hl : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h₁ := tendsto_hpl_zero (w := [one, one]) (by simp [AllZero])
    have h₂ := tendsto_hpl_zero (w := [one, negOne]) (by simp [AllZero])
    have h₃ := tendsto_hpl_zero (w := [negOne, one]) (by simp [AllZero])
    have h₄ := tendsto_hpl_zero (w := [negOne, negOne]) (by simp [AllZero])
    simpa only [f, neg_zero, add_zero, sub_zero, zero_div] using
      ((((h₁.neg.add h₂).sub h₃).add h₄).div_const 2)
  have hr : Tendsto f (𝓝[<] x) (𝓝 (f x)) := by
    have hc : ContinuousAt f x :=
      (((((hasDerivAt_hpl_cons (a := one) (w := [one]) hx).neg.add
        (hasDerivAt_hpl_cons (a := one) (w := [negOne]) hx)).sub
        (hasDerivAt_hpl_cons (a := negOne) (w := [one]) hx)).add
        (hasDerivAt_hpl_cons (a := negOne) (w := [negOne]) hx)).div_const 2).continuousAt
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [sub_zero, f] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx.1 hd hi hl hr

private theorem i12HSQK2_Li₂_hpl {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Li₂ (2 * x / (1 + x)) =
      hpl [zero, one] x + hpl [zero, negOne] x -
        hpl [negOne, one] x - hpl [negOne, negOne] x := by
  let F : ℝ → ℝ := fun y => Li₂ (2 * y / (1 + y))
  let G : ℝ → ℝ := fun y => hpl [zero, one] y + hpl [zero, negOne] y -
    hpl [negOne, one] y - hpl [negOne, negOne] y
  let D : ℝ → ℝ := fun y => 2 * i12HSQKA y / (y * (1 + y))
  have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (D y) y := by
    intro y hy
    have hp : 0 < 1 + y := by linarith [hy.1]
    have hs : 0 < 1 - y := sub_pos.mpr hy.2
    have hz : 2 * y / (1 + y) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hy.1]) hp, (div_lt_one hp).2 (by linarith)⟩
    have ha := ((hasDerivAt_id y).const_mul 2).div ((hasDerivAt_id y).const_add 1) hp.ne'
    refine ((hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith [hz.1], hz.2⟩) hz.1.ne').comp y ha)
      |>.congr_deriv ?_
    simp only [id_eq, mul_one]
    rw [show 1 - 2 * y / (1 + y) = (1 - y) / (1 + y) by field_simp; ring,
      log_div hs.ne' hp.ne']
    dsimp [D, i12HSQKA]
    field_simp [hy.1.ne', hp.ne']
    ring
  have hG : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt G (D y) y := by
    intro y hy
    have d₁ := hasDerivAt_hpl_cons (a := zero) (w := [one]) hy
    have d₂ := hasDerivAt_hpl_cons (a := zero) (w := [negOne]) hy
    have d₃ := hasDerivAt_hpl_cons (a := negOne) (w := [one]) hy
    have d₄ := hasDerivAt_hpl_cons (a := negOne) (w := [negOne]) hy
    refine (((d₁.add d₂).sub d₃).sub d₄).congr_deriv ?_
    dsimp [D]
    rw [i12HSQKA, hpl_one hy, hpl_negOne hy]
    have hp : 1 + y ≠ 0 := by linarith [hy.1]
    field_simp [hy.1.ne', hp]
    ring
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => 2 * y / (1 + y)) 0 := by fun_prop (disch := simp)
    have hc' : ContinuousAt F 0 := by
      change ContinuousAt (Li₂ ∘ fun y : ℝ => 2 * y / (1 + y)) 0
      exact ContinuousAt.comp (by simpa using hasDerivAt_Li₂_zero.continuousAt) hc
    simpa [F] using hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h₁ := tendsto_hpl_zero (w := [zero, one]) (by simp [AllZero])
    have h₂ := tendsto_hpl_zero (w := [zero, negOne]) (by simp [AllZero])
    have h₃ := tendsto_hpl_zero (w := [negOne, one]) (by simp [AllZero])
    have h₄ := tendsto_hpl_zero (w := [negOne, negOne]) (by simp [AllZero])
    simpa only [G, add_zero, sub_zero] using (((h₁.add h₂).sub h₃).sub h₄)
  exact eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one hF hG hF0 hG0 hx

/-- HPL words for the derivative of the logarithmic moments after removing
the factor `2/(1-x²)`. -/
@[expose] noncomputable def i12HSQK2MomentWords (a b c : ℝ) : List (ℝ × List Letter) :=
  [(a / 2 + b * log 2, [one]), (a / 2 + b * log 2, [negOne]),
    (-b, [zero, one]), (-b, [zero, negOne]),
    (c - b / 2, [one, one]), (c - b / 2, [one, negOne]),
    (b / 2 - c, [negOne, one]), (b / 2 - c, [negOne, negOne])]

/-- Linear rescaling from the unit interval to the reciprocal parameter. -/
theorem i12HSQK2_rescale {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ σ in Ioo (0 : ℝ) 1, f (x * σ)) = (∫ y in (0 : ℝ)..x, f y) / x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left f hx.1.ne', mul_zero, mul_one, smul_eq_mul]
  ring

/-- The subtracted-logarithm derivative integral in reciprocal coordinates. -/
theorem i12HSQK2Log_integral {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2Log x σ / (1 - x ^ 2 * σ ^ 2)) =
      (hpl [one, one] x + hpl [one, negOne] x -
        hpl [negOne, one] x - hpl [negOne, negOne] x) / (2 * x) := by
  have he : ∀ σ : ℝ, i12HSQK2Log x σ / (1 - x ^ 2 * σ ^ 2) =
      (log (1 - (x * σ) ^ 2) - log (1 - x ^ 2)) / (1 - (x * σ) ^ 2) := by
    intro σ
    rw [mul_pow, i12HSQK2Log]
  simp_rw [he]
  rw [i12HSQK2_rescale hx (fun y => (log (1 - y ^ 2) - log (1 - x ^ 2)) / (1 - y ^ 2))]
  have hc : ContinuousOn (fun y : ℝ => 1 / (1 - y ^ 2)) (uIcc 0 x) := by
    intro y hy
    rw [uIcc_of_le hx.1.le] at hy
    have hh : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2, hx.2]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hl : ContinuousOn (fun y : ℝ => log (1 - y ^ 2) / (1 - y ^ 2)) (uIcc 0 x) := by
    intro y hy
    rw [uIcc_of_le hx.1.le] at hy
    have hh : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2, hx.2]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  simp_rw [sub_div, show ∀ y : ℝ, log (1 - x ^ 2) / (1 - y ^ 2) =
    log (1 - x ^ 2) * (1 / (1 - y ^ 2)) by intro y; ring]
  rw [intervalIntegral.integral_sub hl.intervalIntegrable (hc.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul, i12HSQK2_constant_interval hx,
    i12HSQK2_hpl_log_interval hx]
  have hpos : 0 < 1 + x := by linarith [hx.1]
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
    log_mul (sub_pos.mpr hx.2).ne' hpos.ne', i12HSQKA, hpl_one_one hx, hpl_negOne_negOne hx]
  ring

private theorem i12HSQK2_integral_MomentD {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2MomentD x σ a b c) =
      ((1 - x)⁻¹ + (1 + x)⁻¹) * hplSum (i12HSQK2MomentWords a b c) x := by
  have hc : ContinuousOn (fun σ : ℝ => 1 / (1 - x ^ 2 * σ ^ 2)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro σ hσ
    have hn := (i12HSQK_one_sub_sq_pos hx hσ).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hi : IntervalIntegrable (fun σ : ℝ => log (1 - σ ^ 2)) volume 0 1 := by
    have hi₁ : IntervalIntegrable (fun σ : ℝ => log (1 - σ)) volume 0 1 := by
      simpa using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
    have hi₂ : IntervalIntegrable (fun σ : ℝ => log (1 + σ)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      intro σ hσ
      have hh : 1 + σ ≠ 0 := by linarith [hσ.1]
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (hi₁.add hi₂)).congr_fun ?_ measurableSet_Ioo
    intro σ hσ
    change log (1 - σ) + log (1 + σ) = log (1 - σ ^ 2)
    rw [show 1 - σ ^ 2 = (1 - σ) * (1 + σ) by ring,
      log_mul (sub_pos.mpr hσ.2).ne' (by linarith [hσ.1])]
  have hσlog : IntegrableOn (fun σ : ℝ => log (1 - σ ^ 2) / (1 - x ^ 2 * σ ^ 2))
      (Ioo 0 1) := by
    have h := hi.mul_continuousOn hc
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (by simpa only [div_eq_mul_inv, one_div, one_mul] using h)
  have hξlog : IntegrableOn (fun σ : ℝ =>
      i12HSQK2Log x σ / (1 - x ^ 2 * σ ^ 2)) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro σ hσ
    have hn := (i12HSQK_one_sub_sq_pos hx hσ).ne'
    unfold i12HSQK2Log
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hco : IntegrableOn (fun σ : ℝ => 1 / (1 - x ^ 2 * σ ^ 2)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hc.intervalIntegrable
  have hconst : (∫ σ in Ioo (0 : ℝ) 1, 1 / (1 - x ^ 2 * σ ^ 2)) = i12HSQKA x / x := by
    simp_rw [← mul_pow]
    rw [i12HSQK2_rescale hx (fun y => 1 / (1 - y ^ 2)), i12HSQK2_constant_interval hx]
  have he : ∀ σ : ℝ, i12HSQK2MomentD x σ a b c = (2 * x / (1 - x ^ 2)) *
      (a * (1 / (1 - x ^ 2 * σ ^ 2)) + b * (log (1 - σ ^ 2) / (1 - x ^ 2 * σ ^ 2)) +
        (2 * c) * (i12HSQK2Log x σ / (1 - x ^ 2 * σ ^ 2))) := by
    intro σ
    unfold i12HSQK2MomentD
    rw [div_mul_eq_div_div_swap]
    ring
  simp_rw [he]
  have hiadd : IntegrableOn (fun σ : ℝ => a * (1 / (1 - x ^ 2 * σ ^ 2)) +
      b * (log (1 - σ ^ 2) / (1 - x ^ 2 * σ ^ 2))) (Ioo 0 1) :=
    (hco.const_mul a).add (hσlog.const_mul b)
  rw [integral_const_mul, integral_add hiadd (hξlog.const_mul (2 * c)),
    integral_add (hco.const_mul a) (hσlog.const_mul b)]
  simp_rw [integral_const_mul]
  rw [hconst, integral_i12HSQK2Mixed hx, i12HSQK2Log_integral hx, i12HSQK2_Li₂_hpl hx]
  have hmix := hpl_mul_hpl [one] [negOne] hx
  change hpl [one] x * hpl [negOne] x = hpl [one, negOne] x + (hpl [negOne, one] x + 0)
    at hmix
  have ha : i12HSQKA x = (hpl [one] x + hpl [negOne] x) / 2 := by
    rw [i12HSQKA, hpl_one hx, hpl_negOne hx]
    ring
  have hsq : i12HSQKA x ^ 2 = (hpl [one, one] x + hpl [one, negOne] x +
      hpl [negOne, one] x + hpl [negOne, negOne] x) / 2 := by
    rw [i12HSQKA, hpl_one_one hx, hpl_negOne_negOne hx]
    rw [hpl_one hx, hpl_negOne hx] at hmix
    nlinarith only [hmix]
  rw [hsq, ha]
  simp only [i12HSQK2MomentWords, hplSum_cons, hplSum_nil, add_zero]
  have hm := (sub_pos.mpr hx.2).ne'
  have hp : 1 + x ≠ 0 := by linarith [hx.1]
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  field_simp [hx.1.ne', hm, hp]
  ring

private theorem tendsto_i12HSQK2Moment_zero (a b c : ℝ) :
    Tendsto (fun x => i12HSQK2Moment x a b c) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ → ℝ := fun σ x => (i12HSQK2Log x σ / (1 - σ ^ 2)) *
    (a + b * log (1 - σ ^ 2) + c * i12HSQK2Log x σ)
  let C := |a| + |b| + |c|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hc : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), ContinuousOn (fun σ => g σ x) (Ioo 0 1) := by
    intro x hx σ hσ
    have hu := (i12HSQK_one_sub_sq_pos ⟨hx.1, by linarith [hx.2]⟩
      (Ioo_subset_Icc_self hσ)).ne'
    have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
    dsimp [g, i12HSQK2Log]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hi : IntegrableOn (fun σ : ℝ => C * (1 + |log σ| + |log (1 - σ)|)) (Ioo 0 1) := by
    refine integrableOn_Ioo_of_abs_le_logs zero_le_one hC 1
      ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
        measurableSet_Ioo) (fun σ _ => by rw [pow_one, abs_of_nonneg (by positivity)])
    have hs := hσ.1.ne'
    have ht := (sub_pos.mpr hσ.2).ne'
    fun_prop (disch := assumption)
  have h := tendsto_setIntegral_param (g := g) (g₀ := fun _ => 0) measurableSet_Ioo
    (l := 𝓝[>] (0 : ℝ)) ?_ ?_ hi ?_
  · simp only [integral_zero] at h
    change Tendsto (fun x => ∫ σ in Ioo (0 : ℝ) 1,
      i12HSQK2Log x σ * (a + b * log (1 - σ ^ 2) + c * i12HSQK2Log x σ) /
        (1 - σ ^ 2)) _ _
    simpa only [g, mul_div_right_comm] using h
  · filter_upwards [hb] with x hx using (hc x hx).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hb] with x hx
    intro σ hσ
    have hxinv : 1 < x⁻¹ := by
      rw [← one_div, lt_div_iff₀ hx.1, one_mul]
      linarith [hx.2]
    have hq : 1 ≤ x⁻¹ ^ 2 - 1 := by
      have hh : 2 ≤ x⁻¹ := by
        rw [← one_div, le_div_iff₀ hx.1]
        linarith [hx.2]
      nlinarith
    have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
    have ht' : 1 - σ ^ 2 ≤ 1 := by nlinarith
    obtain ⟨_, _, _, _, _, _, _, hl, hle, _⟩ := i12HSQK2_facts hxinv hσ
    have hLog := i12HSQK2Log_inv hxinv hσ
    rw [inv_inv] at hLog
    rw [← hLog] at hl hle
    have hl' : i12HSQK2Log x σ ≤ 1 - σ ^ 2 := hle.trans (div_le_self ht.le hq)
    have hL : |i12HSQK2Log x σ| ≤ 1 := by rw [abs_of_nonneg hl]; exact hl'.trans ht'
    have hd : |i12HSQK2Log x σ / (1 - σ ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hl ht.le), div_le_iff₀ ht, one_mul]
      exact hl'
    have hf : |log (1 - σ ^ 2)| ≤ |log (1 - σ)| := by
      have ht₀ := sub_pos.mpr hσ.2
      have hs : 1 - σ ≤ 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
      rw [abs_of_nonpos (log_nonpos ht.le ht'),
        abs_of_nonpos (log_nonpos ht₀.le (by linarith [hσ.1]))]
      exact neg_le_neg (log_le_log ht₀ hs)
    have hB : 1 ≤ 1 + |log σ| + |log (1 - σ)| := by
      linarith [abs_nonneg (log σ), abs_nonneg (log (1 - σ))]
    dsimp [g]
    rw [abs_mul]
    calc
      _ ≤ 1 * |a + b * log (1 - σ ^ 2) + c * i12HSQK2Log x σ| :=
        mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ ≤ |a| + |b| * |log (1 - σ ^ 2)| + |c| * |i12HSQK2Log x σ| := by
        rw [one_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        exact add_le_add_left ((abs_add_le _ _).trans_eq (by rw [abs_mul])) _
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left hL (abs_nonneg c)
        have h₂ := mul_le_mul_of_nonneg_left
          (hf.trans (by linarith [abs_nonneg (log σ)] :
            |log (1 - σ)| ≤ 1 + |log σ| + |log (1 - σ)|)) (abs_nonneg b)
        have h₃ := le_mul_of_one_le_right (add_nonneg (abs_nonneg a) (abs_nonneg c)) hB
        dsimp [C]
        linarith only [h₁, h₂, h₃]
  · intro σ hσ
    have hcont : ContinuousAt (g σ) 0 := by
      dsimp [g, i12HSQK2Log]
      fun_prop (disch := norm_num)
    simpa [g, i12HSQK2Log] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- The three logarithmic moments as a finite combination of harmonic polylogarithms. -/
theorem i12HSQK2Moment_eq_hpl {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    i12HSQK2Moment x a b c =
      hplSum (prepend one (i12HSQK2MomentWords a b c) ++
        prepend negOne (i12HSQK2MomentWords a b c)) x := by
  let w := i12HSQK2MomentWords a b c
  have hD : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (hplSum (prepend one w ++ prepend negOne w))
      ((1 - y)⁻¹ * hplSum w y + (1 + y)⁻¹ * hplSum w y) y := by
    intro y hy
    rw [show hplSum (prepend one w ++ prepend negOne w) =
        (fun s => hplSum (prepend one w) s + hplSum (prepend negOne w) s) from
      funext (hplSum_append _ _)]
    exact (hasDerivAt_hplSum_prepend one w hy).add (hasDerivAt_hplSum_prepend negOne w hy)
  have hL : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => i12HSQK2Moment t a b c)
      ((1 - y)⁻¹ * hplSum w y + (1 + y)⁻¹ * hplSum w y) y := by
    intro y hy
    refine (hasDerivAt_i12HSQK2Moment hy a b c).congr_deriv ?_
    rw [i12HSQK2_integral_MomentD hy a b c, add_mul]
  have hR : Tendsto (hplSum (prepend one w ++ prepend negOne w)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_hplSum_zero
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact not_allZero_of_mem_prepend (by decide : one ≠ zero) e he
    · exact not_allZero_of_mem_prepend (by decide : negOne ≠ zero) e he
  exact eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one hL hD
    (tendsto_i12HSQK2Moment_zero a b c) hR hx

/-- Closed HPL form of the weight-three integral in the reduction of `K₂`. -/
theorem integral_i12HSQK2k_hpl {ξ : ℝ} (hξ : 1 < ξ) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2k ξ σ) =
      -hplSum
        (prepend one (i12HSQK2MomentWords (24 * (log 2 - 3 * log (ξ ^ 2 - 1) / 2)) 24 (-18)) ++
          prepend negOne (i12HSQK2MomentWords (24 * (log 2 - 3 * log (ξ ^ 2 - 1) / 2)) 24 (-18)))
        ξ⁻¹ := by
  have hξ₀ : 0 < ξ := by linarith
  have hx : ξ⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hξ₀, inv_lt_one_of_one_lt₀ hξ⟩
  rw [integral_i12HSQK2k_eq hξ, ← i12HSQK2Moment_eq_hpl hx, i12HSQK2Moment]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro σ hσ
  dsimp only
  rw [i12HSQK2Log_inv hξ hσ, i12HSQK2P]
  ring

end QED.ThreeLoopD
