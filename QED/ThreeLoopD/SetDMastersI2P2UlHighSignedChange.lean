/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighChange
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signed rationalization of the high branch

Apply the lower-integral change of variables to the absolute value
and the two signed parts. Finiteness of the first gives the
integrability required to subtract the other two.
-/

public section

open Set Real MeasureTheory Function
open scoped ENNReal

namespace QED.ThreeLoopD

/-- Jacobian for the logarithmic measure in the rationalized variable. -/
@[expose] noncomputable def i2P2Ul_highJac (t : ℝ) : ℝ := (1+t)/(t*(1-t))

private theorem i2P2Ul_highJac_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < i2P2Ul_highJac t :=
  div_pos (by linarith [ht.1]) (mul_pos ht.1 (sub_pos.mpr ht.2))

/-- The transformed signed kernel, extended by zero to the square. -/
@[expose] noncomputable def i2P2Ul_transformed (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < p.2 then
    i2P2Ul_highJac p.1*H (i2P2Ul_lambda p.1/i2P2Ul_lambda p.2,p.2) else 0

private theorem i2P2Ul_transformed_meas {H : ℝ × ℝ → ℝ} (hm : Measurable H) :
    Measurable (i2P2Ul_transformed H) := by
  have ha : Measurable fun p : ℝ × ℝ => i2P2Ul_highJac p.1 := by
    unfold i2P2Ul_highJac
    fun_prop
  have hb : Measurable fun p : ℝ × ℝ => (i2P2Ul_lambda p.1/i2P2Ul_lambda p.2,p.2) := by
    unfold i2P2Ul_lambda
    fun_prop
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (ha.mul (hm.comp hb)) measurable_const

private noncomputable def rhoZ : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi 1)).prod (volume.restrict (Ioo 0 1))

private noncomputable def tZ : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))

private theorem i2P2Ul_change_ofReal {H : ℝ × ℝ → ℝ} (hm : Measurable H) :
    ∫⁻ p, ENNReal.ofReal (H p/p.1) ∂rhoZ =
      ∫⁻ p, ENNReal.ofReal (i2P2Ul_transformed H p) ∂tZ := by
  have hs : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (H p/p.1) :=
    ENNReal.measurable_ofReal.comp (hm.div measurable_fst)
  have ht : Measurable (fun p => ENNReal.ofReal (i2P2Ul_transformed H p)) :=
    ENNReal.measurable_ofReal.comp (i2P2Ul_transformed_meas hm)
  unfold rhoZ tZ
  rw [lintegral_prod _ hs.aemeasurable, lintegral_prod _ ht.aemeasurable]
  let G (ρ z : ℝ) := ENNReal.ofReal (H (ρ,z))
  calc
    _ = ∫⁻ ρ in Ioi (1:ℝ), ENNReal.ofReal (1/ρ) * ∫⁻ z in Ioo (0:ℝ) 1, G ρ z := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      have h₀ := one_pos.trans hρ.out
      have hm' : Measurable (G ρ) := ENNReal.measurable_ofReal.comp
        (hm.comp (measurable_const.prodMk measurable_id))
      rw [← lintegral_const_mul _ hm']
      refine setLIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
      rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr h₀.le)]
      congr 1
      ring
    _ = ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (i2P2Ul_highJac t)*
          ∫⁻ z in Ioo t 1, G (i2P2Ul_lambda t/i2P2Ul_lambda z) z :=
      i2P2Ul_high_change (ENNReal.measurable_ofReal.comp hm)
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht' => ?_
      let f (z : ℝ) := ENNReal.ofReal (i2P2Ul_highJac t)*
        G (i2P2Ul_lambda t/i2P2Ul_lambda z) z
      have hz : Measurable (fun z => G (i2P2Ul_lambda t/i2P2Ul_lambda z) z) := by
        apply ENNReal.measurable_ofReal.comp
        apply hm.comp
        unfold i2P2Ul_lambda
        fun_prop
      rw [← lintegral_const_mul _ hz]
      change (∫⁻ z in Ioo t 1, f z) = _
      have h : Ioi t ∩ Ioo (0:ℝ) 1 = Ioo t 1 := by
        ext z
        exact ⟨fun hz => ⟨hz.1,hz.2.2⟩,fun hz => ⟨hz.1,ht'.1.trans hz.1,hz.2⟩⟩
      rw [← h, ← setLIntegral_indicator measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
      by_cases hz' : t < z
      · rw [indicator_of_mem (show z ∈ Ioi t from hz'), i2P2Ul_transformed, ite_eq_left hz']
        exact (ENNReal.ofReal_mul (i2P2Ul_highJac_pos ht').le).symm
      · rw [indicator_of_notMem (show z ∉ Ioi t from hz'), i2P2Ul_transformed, ite_eq_right hz']
        exact ENNReal.ofReal_zero.symm

private theorem i2P2Ul_change_abs {H : ℝ × ℝ → ℝ} (hm : Measurable H) :
    ∫⁻ p, ENNReal.ofReal ‖H p/p.1‖ ∂rhoZ =
      ∫⁻ p, ENNReal.ofReal ‖i2P2Ul_transformed H p‖ ∂tZ := by
  have e := i2P2Ul_change_ofReal hm.norm
  have hpos : ∀ᵐ p ∂rhoZ, p.1 ∈ Ioi (1:ℝ) := by
    unfold rhoZ
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    exact hp.1
  have hpos' : ∀ᵐ p ∂tZ, p.1 ∈ Ioo (0:ℝ) 1 := by
    unfold tZ
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact hp.1
  refine (lintegral_congr_ae (hpos.mono fun p hp => ?_)).trans
    (e.trans (lintegral_congr_ae (hpos'.mono fun p hp => ?_)))
  · rw [norm_div, Real.norm_eq_abs p.1, abs_of_pos (one_pos.trans hp.out)]
  · dsimp only [i2P2Ul_transformed]
    split
    · rw [norm_mul, Real.norm_eq_abs (i2P2Ul_highJac p.1),
        abs_of_pos (i2P2Ul_highJac_pos hp)]
    · rw [norm_zero]

/-- Rationalization of signed kernels with finite absolute integral. -/
theorem i2P2Ul_high_signed_change {H : ℝ × ℝ → ℝ} (hm : Measurable H)
    (hi : Integrable (fun p => H p/p.1)
      ((volume.restrict (Ioi 1)).prod (volume.restrict (Ioo 0 1)))) :
    Integrable (i2P2Ul_transformed H)
        ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) ∧
      (∫ p, H p/p.1 ∂((volume.restrict (Ioi 1)).prod (volume.restrict (Ioo 0 1)))) =
        ∫ p, i2P2Ul_transformed H p ∂
          ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) := by
  change Integrable (fun p => H p/p.1) rhoZ at hi
  change Integrable (i2P2Ul_transformed H) tZ ∧
    (∫ p, H p/p.1 ∂rhoZ) = ∫ p, i2P2Ul_transformed H p ∂tZ
  have hf : Integrable (i2P2Ul_transformed H) tZ := by
    refine ⟨(i2P2Ul_transformed_meas hm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, ← i2P2Ul_change_abs hm]
    exact (hasFiniteIntegral_iff_norm _).1 hi.hasFiniteIntegral
  refine ⟨hf,?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, i2P2Ul_change_ofReal hm]
  congr 2
  have h := i2P2Ul_change_ofReal hm.neg
  simp only [Pi.neg_apply, neg_div] at h
  rw [h]
  congr 1
  funext p
  unfold i2P2Ul_transformed
  split
  · rw [Pi.neg_apply, mul_neg]
  · rw [neg_zero]

end QED.ThreeLoopD
