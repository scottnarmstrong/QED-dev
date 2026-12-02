/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UUCrossAux
import QED.Polylog.Deriv
import QED.Polylog.LiCalculus
import QED.Polylog.ExtraIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The reflected-log convolution for the squared log-𝒰 moment

Integrating the product of the two reflected logarithms by parts produces
the auxiliary quotient of dilogarithms. Its interval is mapped to the
unit interval by a reciprocal linear change of variables. The boundary
term cancels the dilogarithmic term in the auxiliary value.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

private theorem i2P2UUCrossAux_subst {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let a (s : ℝ) := (Li₂ s - Li₂ p) * p / (s * (s - p))
    IntegrableOn a (Ioo p 1) ∧ (∫ s in Ioo p 1, a s) = i2P2UUCrossAux p := by
  let a (s : ℝ) := (Li₂ s - Li₂ p) * p / (s * (s - p))
  let v (s : ℝ) := (p / s - p) / (1 - p)
  let d (s : ℝ) := -p / ((1 - p) * s ^ 2)
  let g (v : ℝ) := (Li₂ (p / i2P2UUCrossT v p) - Li₂ p) / (1 - v)
  have h1p := sub_pos.mpr hp.2
  have himg : v '' Ioo p 1 = Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs0 := hp.1.trans hs.1
      have h₁ : p < p / s := by
        rw [lt_div_iff₀ hs0]
        exact mul_lt_of_lt_one_right hp.1 hs.2
      have h₂ : p / s < 1 := (div_lt_one hs0).2 hs.1
      exact ⟨div_pos (sub_pos.mpr h₁) h1p, (div_lt_one h1p).2 (by linarith)⟩
    · intro hx
      let q := i2P2UUCrossT x p
      have hq : p < q := by
        unfold q i2P2UUCrossT
        exact lt_add_of_pos_right _ (mul_pos h1p hx.1)
      have hq1 : q < 1 := by
        unfold q i2P2UUCrossT
        nlinarith [mul_pos h1p (sub_pos.mpr hx.2)]
      have hq0 := hp.1.trans hq
      refine ⟨p / q, ⟨(lt_div_iff₀ hq0).2 (mul_lt_of_lt_one_right hp.1 hq1),
        (div_lt_one hq0).2 hq⟩, ?_⟩
      change (p / (p / q) - p) / (1 - p) = x
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hp.1.ne', div_eq_iff h1p.ne']
      unfold q i2P2UUCrossT
      ring
  have hd : ∀ s ∈ Ioo p 1, HasDerivWithinAt v (d s) (Ioo p 1) s := by
    intro s hs
    have hs0 := hp.1.trans hs.1
    have h := (((hasDerivAt_const s p).div (hasDerivAt_id' s) hs0.ne').sub_const p).div_const
      (1 - p)
    refine h.hasDerivWithinAt.congr_deriv ?_
    unfold d
    simp only [zero_mul, mul_one, zero_sub, div_div, mul_comm (s ^ 2)]
  have hinj : InjOn v (Ioo p 1) := by
    intro x hx y hy he
    unfold v at he
    have he' : p / x = p / y := by
      have hh := (div_left_inj' h1p.ne').1 he
      linarith
    simp only [div_eq_mul_inv] at he'
    exact inv_injective (mul_left_cancel₀ hp.1.ne' he')
  have e : EqOn a (fun s => |d s| • g (v s)) (Ioo p 1) := by
    intro s hs
    have hs0 := hp.1.trans hs.1
    have hsp := sub_pos.mpr hs.1
    have e₁ : i2P2UUCrossT (v s) p = p / s := by
      unfold i2P2UUCrossT v
      field_simp [hs0.ne', h1p.ne']
      ring
    have e₂ : p / (p / s) = s := by field_simp [hp.1.ne', hs0.ne']
    have e₃ : 1 - v s = (s - p) / (s * (1 - p)) := by
      unfold v
      field_simp [hs0.ne', h1p.ne']
      ring
    simp only [g, a, d, smul_eq_mul, e₁, e₂, e₃]
    have hd0 : -p / ((1 - p) * s ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1.le) (by positivity)
    rw [abs_of_nonpos hd0]
    field_simp [h1p.ne', hs0.ne', hsp.ne']
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul (g := g)
    measurableSet_Ioo hd hinj
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj g
  rw [himg] at hi hv
  refine ⟨(hi.1 (integrableOn_i2P2UUCrossAux hp)).congr_fun e.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo e, ← hv]
  rfl

private theorem i2P2UU_reflected_logs_integrable {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s => log (1 - s) * log (1 - p / s) / s) (Ioo p 1) := by
  let c := (1 - p) / 2
  have hc : 0 < c := by unfold c; linarith [hp.2]
  have hlog₁ : IntervalIntegrable (fun s : ℝ => log (1 - s)) volume p 1 := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := 1 - p) (b := 0)).comp_sub_left 1
    rwa [sub_sub_cancel, sub_zero] at h
  have hlog₂ : IntervalIntegrable (fun s : ℝ => log (s - p)) volume p 1 := by
    have h := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1 - p)).comp_sub_right p
    rwa [zero_add, sub_add_cancel] at h
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hp.2.le] at hlog₁ hlog₂
  have hi := (hlog₁.abs.add hlog₂.abs).const_mul (|log c| / p)
  have hm : Measurable (fun s : ℝ => log (1 - s) * log (1 - p / s) / s) := by fun_prop
  refine hi.mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_)
  have hs0 := hp.1.trans hs.1
  have hs1 := sub_pos.mpr hs.2
  have hsp := sub_pos.mpr hs.1
  have hr0 := sub_pos.mpr ((div_lt_one hs0).2 hs.1)
  have hr1 : 1 - p / s ≤ 1 := sub_le_self _ (div_nonneg hp.1.le hs0.le)
  have hle : |log (1 - p / s)| ≤ |log (s - p)| := by
    have e : 1 - p / s = (s - p) / s := by field_simp
    rw [abs_of_nonpos (log_nonpos hr0.le hr1), e, log_div hsp.ne' hs0.ne']
    exact (by linarith [log_nonpos hs0.le hs.2.le] :
      -(log (s - p) - log s) ≤ -log (s - p)).trans (neg_le_abs _)
  have hprod : |log (1 - s)| * |log (1 - p / s)| ≤
      |log c| * (|log (1 - s)| + |log (s - p)|) := by
    rcases le_or_gt s (p + c) with h | h
    · have hcs : c ≤ 1 - s := by unfold c at *; linarith
      have eh : |log (1 - s)| ≤ |log c| := by
        rw [abs_of_nonpos (log_nonpos hs1.le (sub_le_self 1 hs0.le))]
        exact (neg_le_neg (log_le_log hc hcs)).trans (neg_le_abs _)
      calc
        _ ≤ |log c| * |log (s - p)| := mul_le_mul eh hle (abs_nonneg _) (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
    · have hcs : c ≤ s - p := by linarith
      have hh : |log (s - p)| ≤ |log c| := by
        rw [abs_of_nonpos (log_nonpos hsp.le (by linarith [hp.1, hs.2]))]
        exact (neg_le_neg (log_le_log hc hcs)).trans (neg_le_abs _)
      calc
        _ ≤ |log (1 - s)| * |log c| := mul_le_mul_of_nonneg_left (hle.trans hh) (abs_nonneg _)
        _ = |log c| * |log (1 - s)| := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0, abs_mul]
  calc
    _ ≤ (|log (1 - s)| * |log (1 - p / s)|) / p :=
      div_le_div_of_nonneg_left (by positivity) hp.1 hs.1.le
    _ ≤ _ := (div_le_div_of_nonneg_right hprod hp.1.le).trans (by
      change _ ≤ (|log c| / p) * (|log (1 - s)| + |log (s - p)|)
      rw [mul_div_right_comm])

private theorem i2P2UUCross_parts_zero {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun s => -log (1 - p / s) * (Li₂ s - Li₂ p)) (𝓝[>] p) (𝓝 0) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] p) (𝓝 p) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun s : ℝ => s - p) (𝓝[>] p) (𝓝 0) := by
    simpa only [sub_self] using hid.sub_const p
  have hd := hasDerivAt_Li₂ (by rw [abs_of_pos hp.1]; exact hp.2) hp.1.ne'
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono _ (show Ioi p ⊆ {p}ᶜ from fun _ h => ne_of_gt h))
  have hl := hslope.mul (tendsto_mul_log_comp hsub)
  rw [mul_zero] at hl
  have hl' : Tendsto (fun s => log (s - p) * (Li₂ s - Li₂ p)) (𝓝[>] p) (𝓝 0) := by
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : p < s)
    simp only [slope_def_field]
    field_simp [(sub_pos.mpr hs).ne']
  have hLs := (continuousAt_log hp.1.ne').tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi p))
  have hdiff := (hd.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi p))).sub_const (Li₂ p)
  have h := (hLs.mul hdiff).sub hl'
  rw [sub_self, mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : p < s)
  have hs0 := hp.1.trans hs
  have hsp := sub_pos.mpr hs
  have e : 1 - p / s = (s - p) / s := by field_simp
  rw [e, log_div hsp.ne' hs0.ne']
  ring

/-- The product of the two reflected logarithms integrates to the convolution value. -/
theorem integral_i2P2UU_reflected_logs {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s => log (1 - s) * log (1 - p / s) / s) (Ioo p 1) ∧
      (∫ s in Ioo p 1, log (1 - s) * log (1 - p / s) / s) = i2P2UUCrossValue p := by
  let j (s : ℝ) := log (1 - s) * log (1 - p / s) / s
  let a (s : ℝ) := (Li₂ s - Li₂ p) * p / (s * (s - p))
  let F (s : ℝ) := -log (1 - p / s) * (Li₂ s - Li₂ p)
  have hj : IntegrableOn j (Ioo p 1) := i2P2UU_reflected_logs_integrable hp
  obtain ⟨ha, he⟩ := i2P2UUCrossAux_subst hp
  have ha' : IntegrableOn a (Ioo p 1) := ha
  have hd : ∀ s ∈ Ioo p 1, HasDerivAt F (j s - a s) s := by
    intro s hs
    have hs0 := hp.1.trans hs.1
    have hsp := sub_pos.mpr hs.1
    have hr := sub_pos.mpr ((div_lt_one hs0).2 hs.1)
    have hq := ((hasDerivAt_const s p).div (hasDerivAt_id' s) hs0.ne').const_sub 1
    have hl := hq.log hr.ne'
    have hLi := (hasDerivAt_Li₂ (by rw [abs_of_pos hs0]; exact hs.2) hs0.ne').sub_const (Li₂ p)
    unfold F j a
    refine (hl.neg.mul hLi).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.div_apply, zero_mul, mul_one, zero_sub, neg_div, neg_neg]
    have e : 1 - p / s = (s - p) / s := by field_simp
    rw [e]
    field_simp [hs0.ne', hsp.ne']
    ring
  have hbase : ContinuousAt (fun s : ℝ => 1 - p / s) 1 :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)
  have hlog : ContinuousAt (fun s : ℝ => log (1 - p / s)) 1 :=
    hbase.log (by simpa only [div_one] using (sub_pos.mpr hp.2).ne')
  have hright : Tendsto F (𝓝[<] 1) (𝓝 (-log (1 - p) * (π ^ 2 / 6 - Li₂ p))) := by
    have h := ((hlog.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).neg).mul
      (tendsto_Li₂_one_left.sub_const (Li₂ p))
    simpa only [F, div_one] using h
  have hI : IntervalIntegrable (fun s => j s - a s) volume p 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hp.2.le).2 (hj.sub ha')
  have hw := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hp.2 hd hI
    (i2P2UUCross_parts_zero hp) hright
  rw [intervalIntegral.integral_of_le hp.2.le, integral_Ioc_eq_integral_Ioo, integral_sub hj ha',
    he, i2P2UUCrossAux_eq hp] at hw
  refine ⟨hj, ?_⟩
  change (∫ s in Ioo p 1, j s) = i2P2UUCrossValue p
  linarith

end QED.ThreeLoopD
