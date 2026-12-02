/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParK2Mom
public import QED.Polylog.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Set (d), master `I₁₂`: the mixed-logarithm derivative integral

Split `log (1 - σ²)` into `log (1 - σ) + log (1 + σ)`. The affine substitutions
`r = (1 - σ)/2` and `r = (1 + σ)/2` join the two integrals into one against
`log (2r)`, with a rational kernel that admits an explicit dilogarithmic primitive.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

open QED.Polylog.ParamHPL

private noncomputable def i12HSQK2MixedD (z r : ℝ) : ℝ :=
  log (1 + (z / (1 - z)) * r) - log (1 - z * r)

private noncomputable def i12HSQK2MixedPrim (z r : ℝ) : ℝ :=
  log (2 * r) * i12HSQK2MixedD z r -
    Li₂ ((z / (1 - z)) * r / (1 + (z / (1 - z)) * r)) -
    log (1 + (z / (1 - z)) * r) ^ 2 / 2 - Li₂ (z * r)

private theorem hasDerivAt_i12HSQK2MixedPrim {z r : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSQK2MixedPrim z)
      (log (2 * r) * ((z / (1 - z)) / (1 + (z / (1 - z)) * r) +
        z / (1 - z * r))) r := by
  let a := z / (1 - z)
  have ha : 0 < a := div_pos hz.1 (sub_pos.mpr hz.2)
  have har : 0 < a * r := mul_pos ha hr.1
  have hp : 0 < 1 + a * r := by linarith
  have hzrp : 0 < z * r := mul_pos hz.1 hr.1
  have hzr : z * r < 1 := (mul_lt_of_lt_one_right hz.1 hr.2).trans hz.2
  have hm : 0 < 1 - z * r := sub_pos.mpr hzr
  have hfrac : a * r / (1 + a * r) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos har hp, (div_lt_one hp).2 (by linarith)⟩
  have da := (hasDerivAt_id r).const_mul a
  have dz := (hasDerivAt_id r).const_mul z
  have dp := da.const_add 1
  have dl := dp.log hp.ne'
  have dm := (dz.const_sub 1).log hm.ne'
  have hr₀ := hr.1
  have d2r : HasDerivAt (fun t : ℝ => log (2 * t)) (1 / r) r := by
    refine (((hasDerivAt_id r).const_mul 2).log (mul_ne_zero (by norm_num) hr.1.ne')).congr_deriv ?_
    dsimp
    field_simp
  have df := da.div dp hp.ne'
  have hg := (hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith [hfrac.1], hfrac.2⟩)
    hfrac.1.ne').comp r df
  have hg' := (hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith, hzr⟩) hzrp.ne').comp r dz
  have hs : 1 - a * r / (1 + a * r) = (1 + a * r)⁻¹ := by
    field_simp
    ring
  change HasDerivAt
    (fun t => log (2 * t) * (log (1 + a * t) - log (1 - z * t)) -
      Li₂ (a * t / (1 + a * t)) - log (1 + a * t) ^ 2 / 2 - Li₂ (z * t)) _ r
  refine ((((d2r.mul (dl.sub dm)).sub hg).sub
    ((dl.pow 2).div_const 2)).sub hg').congr_deriv ?_
  simp only [Pi.sub_apply, id_eq, mul_one, Nat.reduceSub, pow_one, Nat.cast_ofNat,
    hs, log_inv, neg_neg]
  change _ = log (2 * r) * (a / (1 + a * r) + z / (1 - z * r))
  field_simp [ha.ne', hr.1.ne', hp.ne', hm.ne', hz.1.ne']
  ring

private theorem abs_i12HSQK2MixedD_div_le {z r : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    |i12HSQK2MixedD z r / r| ≤ 2 * (z / (1 - z)) := by
  let a := z / (1 - z)
  have ha : 0 < a := div_pos hz.1 (sub_pos.mpr hz.2)
  have hr₀ := hr.1
  have hp : 0 < 1 + a * r := by positivity
  have hzr : z * r < z := mul_lt_of_lt_one_right hz.1 hr.2
  have hm : 0 < 1 - z * r := by linarith [hz.2]
  have hL : 0 ≤ log (1 + a * r) := log_nonneg (by linarith [mul_pos ha hr.1])
  have hR : log (1 - z * r) ≤ 0 := log_nonpos hm.le (by linarith [mul_pos hz.1 hr.1])
  have hL' := log_le_sub_one_of_pos hp
  have hR' : -log (1 - z * r) ≤ a * r := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hm)
    rw [log_inv] at h
    refine h.trans ?_
    rw [inv_eq_one_div, div_sub_one hm.ne']
    calc
      _ = z * r / (1 - z * r) := by ring
      _ ≤ z * r / (1 - z) :=
        div_le_div_of_nonneg_left (mul_nonneg hz.1.le hr.1.le) (sub_pos.mpr hz.2) (by linarith)
      _ = _ := by ring
  change |(log (1 + a * r) - log (1 - z * r)) / r| ≤ 2 * a
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hR.trans hL)) hr.1.le), div_le_iff₀ hr.1]
  linarith

private theorem tendsto_i12HSQK2MixedPrim_zero {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    Tendsto (i12HSQK2MixedPrim z) (𝓝[>] 0) (𝓝 0) := by
  let a := z / (1 - z)
  have ha : 0 < a := div_pos hz.1 (sub_pos.mpr hz.2)
  have hD := tendsto_mul_of_abs_le_logs (f := fun r => log (2 * r) * (i12HSQK2MixedD z r / r))
    (show 0 ≤ log 2 by exact i12HSQK_log_two_nonneg) (show 0 ≤ 2 * a by positivity) 1
    (by
      intro r hr
      rw [abs_mul, mul_comm, pow_one]
      refine mul_le_mul (abs_i12HSQK2MixedD_div_le hz hr) ?_ (abs_nonneg _) (by positivity)
      rw [log_mul (by norm_num) hr.1.ne']
      exact (abs_add_le _ _).trans (by
        rw [abs_of_nonneg i12HSQK_log_two_nonneg]
        linarith [abs_nonneg (log (1 - r))]))
  have hA : Tendsto (fun r => log (2 * r) * i12HSQK2MixedD z r) (𝓝[>] 0) (𝓝 0) := by
    refine hD.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hn : r ≠ 0 := (show 0 < r from hr).ne'
    field_simp
  have hc : ContinuousAt (fun r : ℝ => a * r / (1 + a * r)) 0 := by
    fun_prop (disch := simp)
  have hc' : ContinuousAt (fun r : ℝ => log (1 + a * r) ^ 2 / 2) 0 := by
    fun_prop (disch := simp)
  have h₁ : ContinuousAt (fun r : ℝ => Li₂ (a * r / (1 + a * r))) 0 := by
    change ContinuousAt (Li₂ ∘ fun r : ℝ => a * r / (1 + a * r)) 0
    exact ContinuousAt.comp (by simpa using hasDerivAt_Li₂_zero.continuousAt) hc
  have h₂ : ContinuousAt (fun r : ℝ => Li₂ (z * r)) 0 := by
    change ContinuousAt (Li₂ ∘ fun r : ℝ => z * r) 0
    exact ContinuousAt.comp (by simpa using hasDerivAt_Li₂_zero.continuousAt) (by fun_prop)
  change Tendsto (fun r => log (2 * r) * i12HSQK2MixedD z r -
    Li₂ (a * r / (1 + a * r)) - log (1 + a * r) ^ 2 / 2 - Li₂ (z * r)) _ _
  simpa using
    (((hA.sub (h₁.tendsto.mono_left nhdsWithin_le_nhds)).sub
      (hc'.tendsto.mono_left nhdsWithin_le_nhds)).sub (h₂.tendsto.mono_left nhdsWithin_le_nhds))

private theorem integral_i12HSQK2Mixed_affine {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (∫ r in Ioo (0 : ℝ) 1, log (2 * r) * ((z / (1 - z)) / (1 + (z / (1 - z)) * r) +
      z / (1 - z * r))) =
      -2 * log (1 - z) * log 2 - 2 * Li₂ z - log (1 - z) ^ 2 / 2 := by
  let a := z / (1 - z)
  have ha : 0 < a := div_pos hz.1 (sub_pos.mpr hz.2)
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < 1 + a * r ∧ 0 < 1 - z * r := by
    intro r hr
    have hr₀ := hr.1
    refine ⟨by positivity, ?_⟩
    linarith [mul_le_of_le_one_right hz.1.le hr.2, hz.2]
  have hRat : ContinuousOn (fun r => a / (1 + a * r) + z / (1 - z * r)) (Icc 0 1) := by
    intro r hr
    obtain ⟨hp, hm⟩ := hpos r hr
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hi : IntervalIntegrable (fun r : ℝ => log (2 * r)) volume 0 1 := by
    simpa [zero_mul, mul_zero] using
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 2)).comp_mul_left (c := 2)
  have hI := hi.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact hRat)
  have hn := (sub_pos.mpr hz.2).ne'
  have h₂ : 1 + a = (1 - z)⁻¹ := by dsimp [a]; field_simp [hn]; ring
  have h₁ : a / (1 + a) = z := by rw [h₂]; dsimp [a]; field_simp [hn]
  have hlim : Tendsto (i12HSQK2MixedPrim z) (𝓝[<] 1) (𝓝 (i12HSQK2MixedPrim z 1)) := by
    have hp : 0 < 1 + a := by linarith
    have hm : 0 < 1 - z := sub_pos.mpr hz.2
    have c₁ : ContinuousAt (fun r : ℝ => Li₂ (a * r / (1 + a * r))) 1 := by
      change ContinuousAt (Li₂ ∘ fun r : ℝ => a * r / (1 + a * r)) 1
      refine ContinuousAt.comp ?_ (by fun_prop (disch := positivity))
      rw [mul_one, h₁]
      exact (hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith [hz.1], hz.2⟩) hz.1.ne').continuousAt
    have c₂ : ContinuousAt (fun r : ℝ => Li₂ (z * r)) 1 := by
      change ContinuousAt (Li₂ ∘ fun r : ℝ => z * r) 1
      refine ContinuousAt.comp ?_ (by fun_prop)
      rw [mul_one]
      exact (hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith [hz.1], hz.2⟩) hz.1.ne').continuousAt
    have hc : ContinuousAt (i12HSQK2MixedPrim z) 1 := by
      unfold i12HSQK2MixedPrim i12HSQK2MixedD
      change ContinuousAt (fun r => log (2 * r) * (log (1 + a * r) - log (1 - z * r)) -
        Li₂ (a * r / (1 + a * r)) - log (1 + a * r) ^ 2 / 2 - Li₂ (z * r)) 1
      fun_prop (disch := simp [hp.ne', hm.ne'])
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [setIntegral_Ioo_deriv zero_lt_one (fun _ hr => hasDerivAt_i12HSQK2MixedPrim hz hr)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hI)
    (tendsto_i12HSQK2MixedPrim_zero hz) hlim, sub_zero, i12HSQK2MixedPrim, i12HSQK2MixedD]
  simp only [mul_one]
  change log 2 * (log (1 + a) - log (1 - z)) - Li₂ (a / (1 + a)) -
    log (1 + a) ^ 2 / 2 - Li₂ z = _
  rw [h₁, h₂, log_inv]
  ring

private theorem i12HSQK2Mixed_congr {f g : ℝ → ℝ}
    (h : ∀ r ∈ Ioo (0 : ℝ) 1, f r = g r) :
    (∫ r in (0 : ℝ)..1, f r) = ∫ r in (0 : ℝ)..1, g r := by
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- Dilogarithmic value of the mixed-logarithm derivative integral. -/
theorem integral_i12HSQK2Mixed {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ σ in Ioo (0 : ℝ) 1, log (1 - σ ^ 2) / (1 - x ^ 2 * σ ^ 2)) =
      (2 * i12HSQKA x * log 2 - Li₂ (2 * x / (1 + x)) - i12HSQKA x ^ 2) / x := by
  set F : ℝ → ℝ := fun r => log (2 * r) / (1 - x ^ 2 * (1 - 2 * r) ^ 2)
  have hF : IntervalIntegrable F volume 0 1 := by
    have hi : IntervalIntegrable (fun r : ℝ => log (2 * r)) volume 0 1 := by
      simpa using
        (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 2)).comp_mul_left (c := 2)
    simp only [F, div_eq_mul_inv]
    refine hi.mul_continuousOn ?_
    rw [uIcc_of_le zero_le_one]
    intro r hr
    have h₀ : (1 - 2 * r) ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have h₁ : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have h₂ : 0 < 1 - x ^ 2 * (1 - 2 * r) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h₀ (sq_nonneg x)]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hhalf : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; norm_num
  have hFl := hF.mono_set (uIcc_subset_uIcc_left hhalf)
  have hFr := hF.mono_set (uIcc_subset_uIcc_right hhalf)
  have c₁ : (∫ σ in (0 : ℝ)..1, F ((-1 / 2) * σ + 1 / 2)) =
      2 * ∫ r in (0 : ℝ)..(1 / 2), F r := by
    rw [intervalIntegral.integral_comp_mul_add F (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    norm_num [smul_eq_mul]
    rw [intervalIntegral.integral_symm (f := F) 0 (1 / 2), mul_neg, neg_neg]
  have c₂ : (∫ σ in (0 : ℝ)..1, F ((1 / 2) * σ + 1 / 2)) =
      2 * ∫ r in (1 / 2 : ℝ)..1, F r := by
    rw [intervalIntegral.integral_comp_mul_add F (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num [smul_eq_mul]
  have hi₁ : IntervalIntegrable (fun σ : ℝ => F ((-1 / 2) * σ + 1 / 2)) volume 0 1 := by
    have hi := (hFl.symm.comp_sub_left (1 / 2)).comp_mul_left (c := 1 / 2)
    norm_num at hi
    convert hi using 1
    ext σ
    congr 1
    ring
  have hi₂ : IntervalIntegrable (fun σ : ℝ => F ((1 / 2) * σ + 1 / 2)) volume 0 1 := by
    have hi := (hFr.comp_add_right (1 / 2)).comp_mul_left (c := 1 / 2)
    norm_num at hi
    exact hi
  have hJ : (∫ σ in Ioo (0 : ℝ) 1, log (1 - σ ^ 2) / (1 - x ^ 2 * σ ^ 2)) =
      2 * ∫ r in (0 : ℝ)..1, F r := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      i12HSQK2Mixed_congr (g := fun σ => F ((-1 / 2) * σ + 1 / 2) +
        F ((1 / 2) * σ + 1 / 2)), intervalIntegral.integral_add hi₁ hi₂, c₁, c₂, ← mul_add,
      intervalIntegral.integral_add_adjacent_intervals hFl hFr]
    intro σ hσ
    dsimp [F]
    rw [show 1 - σ ^ 2 = (1 - σ) * (1 + σ) by ring,
      log_mul (sub_pos.mpr hσ.2).ne' (by linarith [hσ.1])]
    rw [show 2 * ((-1 / 2) * σ + 1 / 2) = 1 - σ by ring,
      show 2 * ((1 / 2) * σ + 1 / 2) = 1 + σ by ring]
    simp only [show 1 - (1 - σ) = σ by ring, show 1 - (1 + σ) = -σ by ring, neg_sq]
    rw [add_div]
  set z := 2 * x / (1 + x)
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hp : 0 < 1 + x := by linarith
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hp).2 (by linarith)⟩
  have hzsub : 1 - z = (1 - x) / (1 + x) := by dsimp [z]; field_simp; ring
  have hlog : log (1 - z) = -2 * i12HSQKA x := by
    rw [hzsub, log_div (sub_pos.mpr hx₁).ne' hp.ne', i12HSQKA]
    ring
  have h := integral_i12HSQK2Mixed_affine hz
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    i12HSQK2Mixed_congr (g := fun r => (4 * x) * F r), intervalIntegral.integral_const_mul,
    hlog] at h
  · rw [hJ]
    apply (eq_div_iff hx₀.ne').2
    linarith only [h]
  · intro r hr
    have hm : 0 < 1 - z * r := by linarith [mul_lt_of_lt_one_right hz.1 hr.2, hz.2]
    have ha : 0 < z / (1 - z) := div_pos hz.1 (sub_pos.mpr hz.2)
    have hr₀ := hr.1
    have hpa : 0 < 1 + (z / (1 - z)) * r := by positivity
    have h₀ : (1 - 2 * r) ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have h₁ : x ^ 2 < 1 := by nlinarith
    have h₂ : 0 < 1 - x ^ 2 * (1 - 2 * r) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h₀ (sq_nonneg x)]
    dsimp [F]
    rw [div_eq_mul_inv (log (2 * r)), mul_left_comm (4 * x)]
    congr 1
    have hl : 0 < 1 - x + 2 * x * r := by nlinarith
    have hu : 0 < 1 + x - 2 * x * r := by nlinarith [mul_lt_mul_of_pos_left hr.2 hx₀]
    have hza : z / (1 - z) = 2 * x / (1 - x) := by
      rw [hzsub]
      dsimp [z]
      field_simp
    have he₁ : z / (1 - z) / (1 + z / (1 - z) * r) = 2 * x / (1 - x + 2 * x * r) := by
      rw [hza] at hpa ⊢
      field_simp [hpa.ne', hl.ne', (sub_pos.mpr hx₁).ne']
    have he₂ : z / (1 - z * r) = 2 * x / (1 + x - 2 * x * r) := by
      dsimp [z] at hm ⊢
      field_simp [hm.ne', hu.ne', hp.ne']
    rw [he₁, he₂]
    field_simp [hl.ne', hu.ne', h₂.ne']
    ring

end QED.ThreeLoopD
