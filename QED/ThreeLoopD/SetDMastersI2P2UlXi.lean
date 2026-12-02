/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QED.Polylog.LiN
import QED.ThreeLoopD.SetDMastersI2P1FXi
import QED.ThreeLoopD.SetDMastersI2P2UlXiAux
import QED.Polylog.Deriv
import QED.Polylog.Reflection
import QED.Polylog.ParamHPL

/-!
# Logarithmically weighted simplex integral for the mixed moment

The parameter derivative is a dilogarithm and a squared logarithm.
The reflection formula puts its antiderivative in terms of the
dilogarithm and trilogarithm of the rationalizing variable.
-/

public section

open Set Real MeasureTheory Filter Topology QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

/-- The extra factor `log (ξ (1 - ξ))` in the mixed moment's simplex integral. -/
@[expose] noncomputable def i2P2Ul_xiF (μ ξ : ℝ) : ℝ :=
  log (ξ * (1 - ξ)) * log (1 + μ * (ξ * (1 - ξ))) / (ξ * (1 - ξ))

private noncomputable def i2P2Ul_xiG (μ : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, i2P2Ul_xiF μ ξ

private noncomputable def i2P2Ul_xiF' (μ ξ : ℝ) : ℝ :=
  log (ξ * (1 - ξ)) / (1 + μ * (ξ * (1 - ξ)))

private theorem i2P2Ul_xi_log_lint :
    IntervalIntegrable (fun ξ : ℝ => log (ξ * (1 - ξ))) volume 0 1 := by
  have hl := intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)
  have hr : IntervalIntegrable (fun ξ : ℝ => log (1 - ξ)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using (hl.comp_sub_left 1).symm
  have hb := hl.add hr
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hb ⊢
  exact hb.congr_fun (fun ξ hξ => (log_mul hξ.1.ne' (sub_pos.mpr hξ.2).ne').symm)
    measurableSet_Ioo

/-- Parameter integrability for the logarithmically weighted ξ-integrand. -/
theorem intervalIntegrable_i2P2Ul_xiF {μ : ℝ} (hμ : 0 ≤ μ) :
    IntervalIntegrable (i2P2Ul_xiF μ) volume 0 1 := by
  have hm : Measurable (i2P2Ul_xiF μ) := by unfold i2P2Ul_xiF; fun_prop
  refine (i2P2Ul_xi_log_lint.abs.const_mul μ).mono_fun hm.aestronglyMeasurable ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun ξ hξ => ?_
  rcases i2P1FXi_k_mem hξ with hk | hk
  · have h1 : 1 ≤ 1 + μ * (ξ * (1 - ξ)) := le_add_of_nonneg_right (mul_nonneg hμ hk.le)
    have hl := log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
    have hlog : |log (1 + μ * (ξ * (1 - ξ)))| ≤ μ * (ξ * (1 - ξ)) := by
      rw [abs_of_nonneg (log_nonneg h1)]
      linarith
    simp only [i2P2Ul_xiF, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk]
    rw [abs_of_nonneg hμ, abs_abs, div_le_iff₀ hk]
    calc
      _ ≤ |log (ξ * (1 - ξ))| * (μ * (ξ * (1 - ξ))) :=
        mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      _ = _ := by ring
  · simp [i2P2Ul_xiF, hk]

private theorem i2P2Ul_xi_hasDerivAt {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) :
    HasDerivAt i2P2Ul_xiG (∫ ξ in (0 : ℝ)..1, i2P2Ul_xiF' μ₀ ξ) μ₀ := by
  have hk : ∀ ξ ∈ Ι (0 : ℝ) 1, 0 ≤ ξ * (1 - ξ) := fun ξ hξ =>
    (i2P1FXi_k_mem hξ).elim le_of_lt ge_of_eq
  have hm μ : Measurable (i2P2Ul_xiF μ) := by unfold i2P2Ul_xiF; fun_prop
  have hd : Measurable (i2P2Ul_xiF' μ₀) := by unfold i2P2Ul_xiF'; fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := i2P2Ul_xiF) (F' := i2P2Ul_xiF') (bound := fun ξ => 2 * |log (ξ * (1 - ξ))|)
    (Ioi_mem_nhds (by linarith : (-2 : ℝ) < μ₀))
    (Eventually.of_forall fun μ => (hm μ).aestronglyMeasurable)
    (intervalIntegrable_i2P2Ul_xiF hμ₀) hd.aestronglyMeasurable ?_
    (i2P2Ul_xi_log_lint.abs.const_mul _) ?_).2
  · refine Eventually.of_forall fun ξ hξ μ (hμ : -2 < μ) => ?_
    have h1 := i2P1FXi_one_add_pos hμ (hk ξ hξ)
    have h2 : 0 < 1 + μ * (ξ * (1 - ξ)) := by linarith
    rw [i2P2Ul_xiF', Real.norm_eq_abs, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    nlinarith [mul_nonneg (abs_nonneg (log (ξ * (1 - ξ))))
      (show 0 ≤ 2 * (1 + μ * (ξ * (1 - ξ))) - 1 by linarith)]
  · refine Eventually.of_forall fun ξ hξ μ (hμ : -2 < μ) => ?_
    rcases i2P1FXi_k_mem hξ with hk' | hk'
    · have h1 := i2P1FXi_one_add_pos hμ (hk ξ hξ)
      have hd' := (((hasDerivAt_id' μ).mul_const (ξ * (1 - ξ))).const_add 1).log
        (by linarith)
      refine ((hd'.const_mul (log (ξ * (1 - ξ)))).div_const (ξ * (1 - ξ))).congr_deriv ?_
      unfold i2P2Ul_xiF'
      simp only [one_mul]
      rw [← mul_div_assoc, div_right_comm,
        mul_div_cancel_right₀ _ hk'.ne']
    · simpa only [i2P2Ul_xiF, i2P2Ul_xiF', hk', log_zero, zero_mul, zero_div] using
        hasDerivAt_const μ (0 : ℝ)

private theorem i2P2Ul_xiG_comp_deriv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => i2P2Ul_xiG ((1 - t)^2 / t))
      ((4 * Li₂ (1 - t) + log t^2) / t) t := by
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hp : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨ht1, by linarith⟩
  have dparam := (((hasDerivAt_id' t).const_sub 1).pow 2).div (hasDerivAt_id' t) ht0.ne'
  have hμ : 0 ≤ (1 - t)^2 / t := by positivity
  have h := (i2P2Ul_xi_hasDerivAt hμ).comp t (h := fun t => (1 - t)^2 / t) dparam
  have hv := integral_i2P2Ul_xi_derivative hp
  rw [show 1 - (1 - t) = t by ring, show 2 - (1 - t) = 1 + t by ring] at hv
  refine h.congr_deriv ?_
  unfold i2P2Ul_xiF'
  rw [hv]
  simp only [Pi.pow_apply, Nat.cast_ofNat, mul_one]
  have h2 : 0 < 1 + t := by positivity
  field_simp [ht0.ne', ht1.ne', h2.ne']
  ring

private noncomputable def i2P2Ul_xiClosed (t : ℝ) : ℝ :=
  2 * π^2 / 3 * log t - 8 * Li₃ t + 4 * log t * Li₂ t + log t^3 / 3 + 8 * zeta3

private theorem i2P2Ul_xiClosed_deriv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i2P2Ul_xiClosed ((4 * Li₂ (1 - t) + log t^2) / t) t := by
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have ha : |t| < 1 := by simpa only [abs_of_pos ht0] using ht.2
  have dL := hasDerivAt_log ht0.ne'
  have d2 := hasDerivAt_Li₂ ha ht0.ne'
  have d3 := hasDerivAt_Li₃ ha ht0.ne'
  have h := ((((dL.const_mul (2 * π^2 / 3)).sub (d3.const_mul 8)).add
    ((dL.mul d2).const_mul 4)).add ((dL.pow 3).div_const 3)).add_const (8 * zeta3)
  convert h using 1
  · funext x
    unfold i2P2Ul_xiClosed
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · have he := Li₂_add_Li₂_one_sub ht0.le ht.2.le
    have he' : Li₂ (1 - t) = π^2 / 6 - log t * log (1 - t) - Li₂ t := by linarith
    rw [he']
    simp only [Nat.cast_ofNat]
    field_simp
    ring

/-- The weighted simplex integral in terms of a trilogarithm. -/
theorem integral_i2P2Ul_xi {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    (∫ ξ in (0 : ℝ)..1, i2P2Ul_xiF ((1 - t)^2 / t) ξ) =
      2 * π^2 / 3 * log t - 8 * Li₃ t + 4 * log t * Li₂ t + log t^3 / 3 + 8 * zeta3 := by
  change i2P2Ul_xiG ((1 - t)^2 / t) = i2P2Ul_xiClosed t
  have hG1 : i2P2Ul_xiG ((1 - (1 : ℝ))^2 / 1) = 0 := by
    simp [i2P2Ul_xiG, i2P2Ul_xiF]
  have hC1 : i2P2Ul_xiClosed 1 = 0 := by simp [i2P2Ul_xiClosed, Li₃_one]
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [hG1, hC1]
  have hparam : ContinuousAt (fun t : ℝ => (1 - t)^2 / t) 1 :=
    (continuousAt_const.sub continuousAt_id).pow 2 |>.div continuousAt_id one_ne_zero
  have hμ : 0 ≤ (1 - (1 : ℝ)) ^ 2 / 1 := by positivity
  have hG := (i2P2Ul_xi_hasDerivAt hμ).continuousAt.comp
    (f := fun t : ℝ => (1 - t)^2 / t) hparam
  have hC2 : ContinuousOn Li₂ (Icc 0 1) :=
    continuousOn_Li₂.mono (Icc_subset_Icc_left (by norm_num))
  have hC3 : ContinuousOn Li₃ (Icc 0 1) :=
    continuousOn_Li₃.mono (Icc_subset_Icc_left (by norm_num))
  have hL : ContinuousWithinAt log (Icc 0 1) 1 :=
    (continuousAt_log one_ne_zero).continuousWithinAt
  have hC : ContinuousWithinAt i2P2Ul_xiClosed (Icc 0 1) 1 := by
    have h2 := hC2 1 (right_mem_Icc.mpr zero_le_one)
    have h3 := hC3 1 (right_mem_Icc.mpr zero_le_one)
    unfold i2P2Ul_xiClosed
    simpa only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← mul_assoc] using
      ((((hL.const_mul (2 * π^2 / 3)).sub (h3.const_mul 8)).add
        ((hL.mul h2).const_mul 4)).add ((hL.pow 3).div_const 3)).add_const (8 * zeta3)
  have hi : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hs : Tendsto (fun t : ℝ => t) (𝓝[<] (1 : ℝ)) (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nhdsWithin_le_nhds
      (hi.mono fun _ hz => Ioo_subset_Icc_self hz)
  have hl : Tendsto (fun t => i2P2Ul_xiG ((1 - t)^2 / t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    rw [← hG1]
    exact hG.continuousWithinAt.tendsto
  have hc := hC.tendsto.comp hs
  rw [hC1] at hc
  exact ParamHPL.eqOn_of_hasDerivAt_of_tendsto_right zero_lt_one
    (fun _ => i2P2Ul_xiG_comp_deriv) (fun _ => i2P2Ul_xiClosed_deriv) hl hc ⟨ht.1, ht1⟩

end QED.ThreeLoopD
