/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3ElectronPrimitive
public import QED.ThreeLoopE.SetEMastersI3Wire

/-!
# The improper electron integration as endpoint differences

Exhaust the two components at the removable coincidence. Absolute
integrability lets the two explicit primitive differences be taken
together, and Fubini leaves only the first electron and bubble variables.
-/

public section

open Real Set Filter Topology MeasureTheory QED.ThreeLoopD QED.Polylog

namespace QED.ThreeLoopE

/-- Two truncated electron integrals evaluated at the primitive endpoints. -/
@[expose] noncomputable def i3eElectronCutoff (x e t : ℝ) : ℝ :=
  let p := x * (1 - x) / e
  let d := p / (t + 3)
  i3eElectronPrimitive x e (p - d) - i3eElectronPrimitive x e d +
    (i3eElectronPrimitive x e (p * (t + 3)) - i3eElectronPrimitive x e (p + d))

/-- The endpoint differences converge to the full electron slice. -/
theorem tendsto_i3eElectronCutoff {x e : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hi : IntegrableOn (i3eElectronPartialFractions (x * (1 - x)) e) (Ioi 0)) :
    Tendsto (i3eElectronCutoff x e) atTop
      (𝓝 (∫ f in Ioi (0 : ℝ), i3eElectronPartialFractions (x * (1 - x)) e f)) := by
  let c := x * (1 - x)
  let p := c / e
  let d := fun t : ℝ => p / (t + 3)
  let b := fun t : ℝ => p * (t + 3)
  let U := fun t => Ioc (d t) (p - d t) ∪ Ioc (p + d t) (b t)
  let F := i3eElectronPartialFractions c e
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hp : 0 < p := div_pos hc he
  have hep : e * p = c := by unfold p; rw [mul_div_cancel₀ _ he.ne']
  have ht : Tendsto (fun t : ℝ => t + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hsmall : Tendsto d atTop (𝓝 0) := by
    simpa only [d, Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp ht).const_mul p
  have hlarge : Tendsto b atTop atTop := (tendsto_id.const_mul_atTop hp).comp ht
  have hmem : ∀ᵐ f ∂(volume : Measure ℝ), f ≠ p := by
    rw [ae_iff]
    simp
  have hcover : AECover (volume.restrict (Ioi (0 : ℝ))) atTop U := by
    refine ⟨?_, fun _ => measurableSet_Ioc.union measurableSet_Ioc⟩
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, ae_restrict_of_ae hmem]
      with f hf hfp
    have hf₀ : 0 < f := hf
    rcases lt_or_gt_of_ne hfp with h | h
    · filter_upwards [hsmall.eventually (gt_mem_nhds hf₀),
        hsmall.eventually (gt_mem_nhds (sub_pos.mpr h))] with t hd₁ hd₂
      exact Or.inl ⟨hd₁, by linarith⟩
    · filter_upwards [hsmall.eventually (gt_mem_nhds (sub_pos.mpr h)),
        hlarge.eventually (eventually_ge_atTop f)] with t hd₁ hb₁
      exact Or.inr ⟨by linarith, hb₁⟩
  have hlim := hcover.integral_tendsto_of_countably_generated (f := F) hi
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht₀
  have ht₃ : 0 < t + 3 := by linarith
  have hd : 0 < d t := div_pos hp ht₃
  have hd₃ : d t ≤ p / 3 :=
    div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
  have hLower : d t ≤ p - d t := by linarith
  have hUpper : p + d t ≤ b t := by
    have hlarge₀ : 3 * p ≤ b t := by
      unfold b
      nlinarith [mul_nonneg hp.le ht₀]
    linarith
  have hs₁ : Ioc (d t) (p - d t) ⊆ Ioi (0 : ℝ) := fun _ h => hd.trans h.1
  have hs₂ : Ioc (p + d t) (b t) ⊆ Ioi (0 : ℝ) := fun _ h => (add_pos hp hd).trans h.1
  have hdis : Disjoint (Ioc (d t) (p - d t)) (Ioc (p + d t) (b t)) := by
    rw [disjoint_left]
    intro f h₁ h₂
    exact (not_lt_of_ge h₁.2) ((by linarith : p - d t < p + d t).trans h₂.1)
  have h₁ (f : ℝ) (hf : f ∈ Icc (d t) (p - d t)) : c ≠ e * f := by
    have hfp : f < p := hf.2.trans_lt (sub_lt_self _ hd)
    exact ne_of_gt (hep ▸ mul_lt_mul_of_pos_left hfp he)
  have h₂ (f : ℝ) (hf : f ∈ Icc (p + d t) (b t)) : c ≠ e * f := by
    have hpf : p < f := (lt_add_of_pos_right _ hd).trans_le hf.1
    exact ne_of_lt (hep ▸ mul_lt_mul_of_pos_left hpf he)
  have hm : MeasurableSet (U t) := hcover.measurableSet t
  change (∫ f in U t, F f ∂volume.restrict (Ioi 0)) = _
  rw [Measure.restrict_restrict hm, inter_eq_left.mpr (union_subset hs₁ hs₂)]
  change (∫ f in Ioc (d t) (p - d t) ∪ Ioc (p + d t) (b t), F f) = _
  rw [setIntegral_union hdis measurableSet_Ioc (hi.mono_set hs₁) (hi.mono_set hs₂),
    ← intervalIntegral.integral_of_le hLower, ← intervalIntegral.integral_of_le hUpper,
    intervalIntegral_i3eElectronPartialFractions hx he hd hLower h₁,
    intervalIntegral_i3eElectronPartialFractions hx he (add_pos hp hd) hUpper h₂]
  rfl

/-- The original real period after the electron primitive evaluation. -/
theorem i3eElectron_period_eq_cutoff :
    (∫ z in i3eElectronDom,
      i3eElectronPartialFractions (z.1 * (1 - z.1)) z.2.1 z.2.2) =
    ∫ x in Ioo (0 : ℝ) 1, ∫ e in Ioi (0 : ℝ), limUnder atTop (i3eElectronCutoff x e) := by
  let F := fun z : ℝ × ℝ × ℝ =>
    i3eElectronPartialFractions (z.1 * (1 - z.1)) z.2.1 z.2.2
  have hi := integrableOn_i3eElectronPartialFractions
  have hμ : volume.restrict i3eElectronDom =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    unfold i3eElectronDom
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
  change Integrable F (volume.restrict i3eElectronDom) at hi
  change (∫ z, F z ∂volume.restrict i3eElectronDom) = _
  rw [hμ] at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae, ae_restrict_mem (μ := volume) measurableSet_Ioo]
    with x hxi hx
  rw [integral_prod _ hxi]
  apply integral_congr_ae
  filter_upwards [hxi.prod_right_ae, ae_restrict_mem (μ := volume) measurableSet_Ioi]
    with e hei he
  exact (tendsto_i3eElectronCutoff hx he hei).limUnder_eq.symm

/-- The asserted derivative is equivalent to the two-variable endpoint evaluation. -/
theorem deriv_setDI3F_zero_iff_cutoff_period :
    deriv setDI3F 0 = setEI3F1 ↔
      (∫ x in Ioo (0 : ℝ) 1, ∫ e in Ioi (0 : ℝ), limUnder atTop (i3eElectronCutoff x e)) =
        78 * zeta5 - 28 / 3 * π ^ 2 * zeta3 := by
  rw [deriv_setDI3F_zero_eq_partialFractions, i3eElectron_period_eq_cutoff, setEI3F1]
  constructor
  · intro h
    apply Complex.ofReal_injective
    push_cast
    linear_combination 2 * h
  · intro h
    have hc := congrArg Complex.ofReal h
    push_cast at hc
    linear_combination hc / 2

end QED.ThreeLoopE
