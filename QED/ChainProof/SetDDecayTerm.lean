/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDecayChoice
import all QED.ChainProof.SetDPhotonLimChoiceIntegral
import QED.ChainProof.SetDWardParamEuclidean

/-! # Heavy-mass decay of one even term of the soft kernel -/

public section

open Complex Matrix MeasureTheory
open QED.ChainProof.SetDNest (sdSlots)
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDDecay

open QED.ChainProof.SetDWard

private theorem measurable_choiceNumerator (w : SdSoftWord) (T : Finset (Fin 7)) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) => choiceNumerator w T q.1 q.2) :=
  (Finset.measurable_prod _ fun i _ =>
    (sd_softWordLinear_continuous w i).measurable.comp measurable_snd).mul
      (Finset.measurable_prod _ fun i _ =>
        (sd_softWordConst_measurable (withMass w 1) i).comp measurable_fst)

private theorem measurable_choiceBase (w : SdSoftWord) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) => choiceBase w q.1 q.2) := by
  have hQ : Continuous (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix (sdSoftAlpha w.o) q.1) q.2) := by
    simp_rw [sd_euclQuad_eq_weighted_lineSquares]
    fun_prop
  have hV : Measurable (sdSoftRadialV w.o w.m) := by
    unfold sdSoftRadialV
    simp_rw [sd_softU_eval]
    exact measurable_const.mul
      ((sd_softEval_continuous _).measurable.div (sd_softEval_continuous _).measurable)
  exact hQ.measurable.add ((hV.sub
    (continuous_closedWeight.measurable.const_mul _)).comp measurable_fst)

/-- Each even term has a decaying integral, with decaying scaled mass derivative. -/
theorem heavyDecay_choiceIntegral {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c) (w : SdSoftWord)
    (hm : 0 < w.m) (hslot : (sdSlots w.g w.j).2 = true)
    (hden : List.ofFn c = sdMomentDenom w.g w.j w.bump)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (T : Finset (Fin 7)) (hEven : Even T.card) :
    HeavyDecay (fun M => ∫ q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ),
      sdSoftChoiceKernel (withMass w M) T (n + 1) (mergeWeights c (simplexPoint q.1)) q.2
        ∂((volume.restrict (simplexSet n)).prod volume)) := by
  by_cases he : (Fin.last 6 ∈ T ↔ w.bump = true)
  swap
  · simp_rw [fun M => sd_softChoiceKernel_extra_zero (withMass w M) T he, integral_zero]
    exact heavyDecay_zero
  by_cases hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T →
      w.isNumDeriv i = false ∧ w.flip i = true
  swap
  · push Not at hT
    obtain ⟨i, hi, hbad⟩ := hT
    simp_rw [fun M => sd_softChoiceKernel_bad_center_zero (withMass w M) T i hi
      (fun hh => hbad hh.1 hh.2), integral_zero]
    exact heavyDecay_zero
  by_cases hd : w.bump = false → w.flip w.j = true
  swap
  · push Not at hd
    simp_rw [fun M => sd_softChoiceKernel_bad_diff_zero (withMass w M) T hd.1 hd.2, integral_zero]
    exact heavyDecay_zero
  let μ := (volume.restrict (simplexSet n)).prod (volume : Measure (Fin 3 → Fin 4 → ℝ))
  let Z (x : Fin n → ℝ) := mergeWeights c (simplexPoint x)
  let κ := momentMass w.j w.bump (sdSoftChoiceState w T) / 2
  have ha := sd_softChoice_admissible w T hslot hT he hEven hFlip hd
  have hκ : momentMass w.j w.bump (sdSoftChoiceState w T) = 2 * κ := by
    have hh := (decayRayCheck_sound _ (certifiedRay_decay false 0) _ _ _ _ _ _ ha).1
    omega
  have hlen : (sdMomentDenom w.g w.j w.bump).length = n + 1 := by rw [← hden, List.length_ofFn]
  have hk := sd_softChoice_center_length w T hT he
  have hdeg := (decay_degrees _ _ _ _ _ _ ha).2.2
  rw [List.length_drop, hlen, hk] at hdeg
  change 0 < n + 1 - κ - 6 - T.card / 2 at hdeg
  have hpa : ∀ᵐ q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) ∂μ,
      (∀ i, 0 < Z q.1 i) ∧ (symanzikMatrix (sdSoftAlpha w.o) (Z q.1)).PosDef :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (sd_softMerged_pos_ae hn c hc w.o)
  have hZm : Measurable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) => (Z q.1, q.2)) :=
    ((continuous_mergeWeights_simplexPoint c).measurable.comp measurable_fst).prodMk measurable_snd
  have hAm := (measurable_choiceNumerator w T).comp hZm
  have hbm := (measurable_choiceBase w).comp hZm
  have hcm : Measurable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) => closedWeight (Z q.1)) :=
    (continuous_closedWeight.comp (continuous_mergeWeights_simplexPoint c)).measurable.comp
      measurable_fst
  have hG : Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      (closedWeight (Z q.1) ^ κ)⁻¹ *
        ((choiceBase w (Z q.1) q.2 + w.m ^ 2 * closedWeight (Z q.1)) ^ (n + 1 - κ))⁻¹ *
          ‖choiceNumerator w T (Z q.1) q.2‖) μ := by
    obtain ⟨C, hC, hbounds⟩ := sd_softWord_factor_bounds (withMass w w.m)
    have hi := integrable_decayEnvelope hn c hc w.o hm w.g w.j w.bump
      (sdSoftChoiceState w T) (decide (0 ∈ T)) (decide (1 ∈ T)) ha hden
    refine (hi.const_mul ((w.m ^ (2 * κ))⁻¹ * C ^ 7)).mono'
      ((((hcm.pow_const κ).inv).mul (((hbm.add (hcm.const_mul _)).pow_const _).inv)).mul
        hAm.norm).aestronglyMeasurable ?_
    filter_upwards [hpa] with q hq
    have hw := closedWeight_pos hq.1
    have hb := choiceBase_nonneg w hq.2 q.2
    rw [Real.norm_of_nonneg (by positivity)]
    obtain ⟨hconst, hlinear⟩ := hbounds (Z q.1) (fun i => (hq.1 i).le) hq.2 q.2
    exact choice_majorant_le w hm T (n + 1) κ hEven (by omega) (by omega) hT he hκ
      (Z q.1) hq.1 hq.2 q.2 (zero_le_one.trans hC) hconst hlinear hlen
  refine (heavyDecay_integral (μ := μ) κ (n + 1) (by omega) hm hAm.aestronglyMeasurable
    hbm.aemeasurable hcm.aemeasurable
    (hpa.mono fun q hq => choiceBase_nonneg w hq.2 q.2)
    (hpa.mono fun q hq => closedWeight_pos hq.1) hG).congr (R := 0) fun M _ => ?_
  exact integral_congr_ae (hpa.mono fun q hq =>
    choiceKernel_withMass w M T (n + 1) κ hT hκ hq.2 q.2)

end QED.ChainProof.SetDDecay

end
