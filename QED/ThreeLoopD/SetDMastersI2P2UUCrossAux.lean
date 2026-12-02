/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UUCrossDeriv
public import QED.Polylog.HPLLowWeight
import QED.Polylog.LiCalculus
import QED.Polylog.ExtraIntegrals
import QED.Polylog.Reflection
import QED.Polylog.Deriv

/-!
# Evaluation of the auxiliary convolution in the squared log-𝒰 moment

Both terms of the differentiated integral have elementary dilogarithmic
primitives. After evaluating them, the reflection formula gives a single
differential equation for the convolution of the two reflected logarithms.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter
open scoped Interval

namespace QED.ThreeLoopD

private theorem i2P2UU_tendsto_continuousOn_left {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
    exact (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 1 from
      Ioo_mem_nhdsGT zero_lt_one).mono fun _ h => Ioo_subset_Icc_self h
  exact (hf 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp h

private theorem i2P2UU_tendsto_continuousOn_right {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
    exact (show ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo 0 1 from
      Ioo_mem_nhdsLT zero_lt_one).mono fun _ h => Ioo_subset_Icc_self h
  exact (hf 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp h

private theorem i2P2UUCross_deriv_first {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let f (v : ℝ) := (log (i2P2UUCrossT v p) - log v) / (1 - v)
    IntegrableOn f (Ioo 0 1) ∧ ∫ v in Ioo 0 1, f v = π ^ 2 / 6 - Li₂ (1 - p) := by
  let f (v : ℝ) := (log (i2P2UUCrossT v p) - log v) / (1 - v)
  let F (v : ℝ) := Li₂ ((1 - p) * (1 - v)) - Li₂ (1 - v)
  have h1p := sub_pos.mpr hp.2
  have hm : MapsTo (fun v : ℝ => (1 - p) * (1 - v)) (Icc 0 1) (Icc (-1) 1) := by
    intro v hv
    have h1v := sub_nonneg.mpr hv.2
    exact ⟨by linarith [mul_nonneg h1p.le h1v],
      (mul_le_of_le_one_left h1v (by linarith [hp.1])).trans (by linarith [hv.1])⟩
  have hm' : MapsTo (fun v : ℝ => 1 - v) (Icc 0 1) (Icc (-1) 1) :=
    fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hF : ContinuousOn F (Icc 0 1) :=
    (continuousOn_Li₂.comp (by fun_prop) hm).sub (continuousOn_Li₂.comp (by fun_prop) hm')
  have hd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f v) v := by
    intro v hv
    have hv1 := sub_pos.mpr hv.2
    have h1 : (1 - p) * (1 - v) < 1 := by
      exact (mul_le_of_le_one_left hv1.le (by linarith [hp.1])).trans_lt (by linarith [hv.1])
    have dg : HasDerivAt (fun v : ℝ => 1 - v) (-1) v :=
      (hasDerivAt_id' v).const_sub 1
    have hd₁ := hasDerivAt_Li_two_comp (dg.const_mul (1 - p))
      (by rw [abs_of_pos (mul_pos h1p hv1)]; exact h1) (mul_pos h1p hv1).ne'
    have hd₂ := hasDerivAt_Li_two_comp dg
      (by rw [abs_of_pos hv1]; linarith [hv.1]) hv1.ne'
    unfold F f
    refine (hd₁.sub hd₂).congr_deriv ?_
    have e : 1 - (1 - p) * (1 - v) = i2P2UUCrossT v p := by unfold i2P2UUCrossT; ring
    simp only [sub_sub_cancel, e]
    field_simp [h1p.ne', hv1.ne']
  have hn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ f v := by
    intro v hv
    have hT : v ≤ i2P2UUCrossT v p := by
      unfold i2P2UUCrossT
      nlinarith [mul_nonneg hp.1.le (sub_pos.mpr hv.2).le]
    exact div_nonneg (sub_nonneg.mpr (log_le_log hv.1 hT)) (sub_pos.mpr hv.2).le
  obtain ⟨hi, he⟩ := intervalIntegrable_and_integral_eq_of_nonneg hd hn
    (i2P2UU_tendsto_continuousOn_left hF) (i2P2UU_tendsto_continuousOn_right hF)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, he]
  simp only [F, sub_self, mul_zero, sub_zero, mul_one, Li₂_one, zero_sub, neg_sub]

private theorem i2P2UUCross_deriv_second {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let f (v : ℝ) := log ((1 - p) * v / i2P2UUCrossT v p) / i2P2UUCrossT v p
    IntegrableOn f (Ioo 0 1) ∧ ∫ v in Ioo 0 1, f v = (Li₂ p - π ^ 2 / 6) / (1 - p) := by
  let T (v : ℝ) := i2P2UUCrossT v p
  let f (v : ℝ) := log ((1 - p) * v / T v) / T v
  let F (v : ℝ) := Li₂ (p / T v) / (1 - p)
  have h1p := sub_pos.mpr hp.2
  have ht (v : ℝ) (hv : v ∈ Icc 0 1) : p ≤ T v := by
    unfold T i2P2UUCrossT
    exact le_add_of_nonneg_right (mul_nonneg h1p.le hv.1)
  have ht' (v : ℝ) (hv : v ∈ Icc 0 1) : 0 < T v := hp.1.trans_le (ht v hv)
  have hm : MapsTo (fun v : ℝ => p / T v) (Icc 0 1) (Icc (-1) 1) :=
    fun v hv => ⟨by linarith [div_pos hp.1 (ht' v hv)], (div_le_one (ht' v hv)).2 (ht v hv)⟩
  have hFc : ContinuousOn F (Icc 0 1) := by
    unfold F
    exact (continuousOn_Li₂.comp
      (continuousOn_const.div (by unfold T i2P2UUCrossT; fun_prop)
        (fun v hv => (ht' v hv).ne')) hm).div_const _
  have hd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f v) v := by
    intro v hv
    have hv' : v ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hv
    have hT := ht' v hv'
    have hT' : p < T v := by
      unfold T i2P2UUCrossT
      exact lt_add_of_pos_right _ (mul_pos h1p hv.1)
    have dT : HasDerivAt T (1 - p) v := by
      change HasDerivAt (fun x => p + (1 - p) * x) (1 - p) v
      exact ((((hasDerivAt_id' v).const_mul (1 - p)).const_add p).congr_deriv (mul_one _))
    have dg := (hasDerivAt_const v p).div dT hT.ne'
    change HasDerivAt (fun x => p / T x) _ v at dg
    have hd₁ := hasDerivAt_Li_two_comp dg
      (by rw [abs_of_pos (div_pos hp.1 hT), div_lt_one hT]; exact hT')
      (div_pos hp.1 hT).ne'
    unfold F f
    refine (hd₁.div_const (1 - p)).congr_deriv ?_
    have e : 1 - p / T v = (1 - p) * v / T v := by
      field_simp [hT.ne']
      unfold T i2P2UUCrossT
      ring
    change (-log (1 - p / T v) * ((0 * T v - p * (1 - p)) / T v ^ 2 / (p / T v))) /
        (1 - p) = _
    rw [e]
    field_simp [h1p.ne', hT.ne', hp.1.ne']
    ring
  have hn : ∀ v ∈ Ioo (0 : ℝ) 1, f v ≤ 0 := by
    intro v hv
    have hT := ht' v (Ioo_subset_Icc_self hv)
    have h := div_nonneg (mul_nonneg h1p.le hv.1.le) hT.le
    have h' : (1 - p) * v / T v ≤ 1 := by
      rw [div_le_one hT]
      exact le_add_of_nonneg_left hp.1.le
    exact div_nonpos_of_nonpos_of_nonneg (log_nonpos h h') hT.le
  obtain ⟨hi, he⟩ := intervalIntegrable_and_integral_eq_of_nonpos hd hn
    (i2P2UU_tendsto_continuousOn_left hFc) (i2P2UU_tendsto_continuousOn_right hFc)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, he]
  have e0 : T 0 = p := by simp [T, i2P2UUCrossT]
  have e1 : T 1 = 1 := by unfold T i2P2UUCrossT; ring
  simp only [F, e0, e1, div_one, div_self hp.1.ne', Li₂_one, sub_div]

private theorem i2P2UUCross_deriv_integral {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∫ v in Ioo (0 : ℝ) 1, i2P2UUCrossDeriv v p) =
      (π ^ 2 / 6 - Li₂ (1 - p)) / p + (Li₂ p - π ^ 2 / 6) / (1 - p) := by
  obtain ⟨hi, he⟩ := i2P2UUCross_deriv_first hp
  obtain ⟨hi', he'⟩ := i2P2UUCross_deriv_second hp
  let f (v : ℝ) := (log (i2P2UUCrossT v p) - log v) / (1 - v)
  let g (v : ℝ) := log ((1 - p) * v / i2P2UUCrossT v p) / i2P2UUCrossT v p
  have h : EqOn (fun v => i2P2UUCrossDeriv v p) (fun v => f v / p + g v) (Ioo 0 1) := by
    intro v _
    simp only [i2P2UUCrossDeriv, f, g]
    rw [div_div, mul_comm p]
  rw [setIntegral_congr_fun measurableSet_Ioo h, integral_add (hi.div_const p) hi',
    integral_div, he, he']

/-- The expected convolution of the two reflected logarithms on `(p, 1)`. -/
noncomputable def i2P2UUCrossValue (p : ℝ) : ℝ :=
  -log p * Li₂ p + 2 * Li₃ p - 2 * hpl [zero, one, one] p

/-- The auxiliary integral in terms of its convolution value and a boundary term. -/
theorem i2P2UUCrossAux_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    i2P2UUCrossAux p = i2P2UUCrossValue p + log (1 - p) * (π ^ 2 / 6 - Li₂ p) := by
  let F (q : ℝ) := i2P2UUCrossValue q + log (1 - q) * (π ^ 2 / 6 - Li₂ q)
  have hF : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt F
      ((π ^ 2 / 6 - Li₂ (1 - q)) / q + (Li₂ q - π ^ 2 / 6) / (1 - q)) q := by
    intro q hq
    have h1q := sub_pos.mpr hq.2
    have habs : |q| < 1 := by rw [abs_of_pos hq.1]; exact hq.2
    have hL := hasDerivAt_log hq.1.ne'
    have h2 := hasDerivAt_Li₂ habs hq.1.ne'
    have h3 := hasDerivAt_Li₃ habs hq.1.ne'
    have hH := hasDerivAt_hpl_cons zero [one, one] hq
    have hM := ((hasDerivAt_id' q).const_sub 1).log h1q.ne'
    unfold F i2P2UUCrossValue
    refine ((((hL.neg.mul h2).add (h3.const_mul 2)).sub (hH.const_mul 2)).add
      (hM.mul (h2.const_sub (π ^ 2 / 6)))).congr_deriv ?_
    have he := Li₂_add_Li₂_one_sub hq.1.le hq.2.le
    simp only [hpl_one_one hq, kernel_zero, Pi.neg_apply]
    field_simp [hq.1.ne', h1q.ne']
    linear_combination 6 * (1 - q) * he
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_log_mul_Li₂_zero
    have hH := tendsto_hpl_zero (w := [zero, one, one]) (by decide)
    have h := (((h0.neg.add (tendsto_Li₃_zero_right.const_mul 2)).sub (hH.const_mul 2)).add
      (tendsto_log_one_sub_zero.mul (tendsto_Li₂_zero_right.const_sub (π ^ 2 / 6))))
    simp only [neg_zero, mul_zero, zero_mul, add_zero, sub_zero] at h
    refine h.congr fun q => ?_
    unfold F i2P2UUCrossValue
    ring
  exact QED.Polylog.ParamHPL.eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
    (fun q hq => (hasDerivAt_i2P2UUCrossAux hq).congr_deriv
      (i2P2UUCross_deriv_integral hq))
    hF tendsto_i2P2UUCrossAux_zero hF0 hp

end QED.ThreeLoopD
