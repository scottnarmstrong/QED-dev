/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
import QED.DimReg.OrthantFTC
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Two electron lines with the same momentum

`integral_split2`: a function of the sum of two parameters, with the weight `g h`, is integrated over
the sum, with the weight `s³/6`. `integral_split3` is the case of three electron parameters: a
function of the first times such a function of the two others.
-/

public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.FixFubini

theorem integral_beta (s c : ℝ) : ∫ g, (Ioo 0 s).indicator (fun g => g * (s - g) * c) g =
    (Ioi 0).indicator (fun s => s ^ 3 / 6) s * c := by
  rw [integral_indicator measurableSet_Ioo, integral_mul_const]
  congr 1
  by_cases hs : 0 < s
  swap
  · simp [hs]
  rw [indicator_of_mem (mem_Ioi.2 hs)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
  simp only [mul_sub, ← pow_two]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_mul_const, integral_id, integral_pow]
  ring

/-- **A function of the sum of two parameters.** -/
theorem integral_split2 {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioi 0))
    (hφ : IntegrableOn (fun s => s ^ 3 * φ s) (Ioi 0)) :
    IntegrableOn (fun z : ℝ × ℝ => z.1 * z.2 * φ (z.1 + z.2)) (Ioi 0 ×ˢ Ioi 0) ∧
      ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), z.1 * z.2 * φ (z.1 + z.2) =
        (∫ s in Ioi 0, s ^ 3 * φ s) / 6 := by
  set S : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < z.2}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_snd)
  set f : ℝ × ℝ → ℝ := fun z => z.1 * (z.2 - z.1) * φ z.2
  have hT : MeasurePreserving (MeasurableEquiv.shearAddRight ℝ) (volume : Measure (ℝ × ℝ))
    volume := measurePreserving_prod_add volume volume
  have eT (z : ℝ × ℝ) : MeasurableEquiv.shearAddRight ℝ z = (z.1, z.1 + z.2) := rfl
  have hp : (Ioi 0 ×ˢ Ioi 0 : Set (ℝ × ℝ)) = MeasurableEquiv.shearAddRight ℝ ⁻¹' S := by
    ext z; simp [S, eT]
  have hf (z : ℝ × ℝ) : z.1 * z.2 * φ (z.1 + z.2) = f (MeasurableEquiv.shearAddRight ℝ z) := by
    simp [f, eT]
  have hm : AEStronglyMeasurable (S.indicator f) (volume.prod volume) := by
    refine (aestronglyMeasurable_indicator_iff hS).2 (ContinuousOn.aestronglyMeasurable ?_ hS)
    exact ContinuousOn.mul (by fun_prop)
      (hc.comp continuousOn_snd fun z hz => hz.1.trans hz.2)
  have h1 (s : ℝ) : (fun g => S.indicator f (g, s)) =
      (Ioo 0 s).indicator fun g => g * (s - g) * φ s := by
    funext g; simp [S, f, indicator]
  have h2 (g s : ℝ) : ‖S.indicator f (g, s)‖ =
      (Ioo 0 s).indicator (fun g => g * (s - g) * |φ s|) g := by
    rw [congrFun (h1 s) g, norm_indicator_eq_indicator_norm]
    refine congrFun (indicator_congr fun g hg => ?_) g
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hg.1 (sub_pos.2 hg.2))]
  have h3 : Integrable ((Ioi 0).indicator fun s => s ^ 3 * φ s / 6) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (hφ.div_const 6)
  have hi : Integrable (S.indicator f) (volume.prod volume) := by
    refine (integrable_prod_iff' hm).2 ⟨.of_forall fun s => ?_, ?_⟩
    · rw [h1, integrable_indicator_iff measurableSet_Ioo]
      exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    · simp only [h2, integral_beta]
      refine h3.abs.congr (.of_forall fun s => ?_)
      by_cases hs : 0 < s
      · simp [hs, abs_mul, abs_div, abs_of_pos hs]; ring
      · simp [hs]
  simp only [hf, hp]
  refine ⟨(hT.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2
    ((integrable_indicator_iff hS).1 hi), ?_⟩
  rw [hT.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _), ← integral_indicator hS,
    Measure.volume_eq_prod, integral_prod_symm _ hi, ← integral_div,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [h1, integral_beta]
  by_cases hs : 0 < s
  · simp [hs]; ring
  · simp [hs]

/-- **Three electron parameters**, the last two in one block. -/
theorem integral_split3 {F φ : ℝ → ℝ} (hF : IntegrableOn F (Ioi 0)) (hc : ContinuousOn φ (Ioi 0))
    (hφ : IntegrableOn (fun s => s ^ 3 * φ s) (Ioi 0)) {G : (Fin 3 → ℝ) → ℂ}
    (hG : ∀ y ∈ orth (Fin 3), G y = (F (y 0) * (y 1 * y 2 * φ (y 1 + y 2)) : ℝ)) :
    IntegrableOn G (orth (Fin 3)) ∧ ∫ y in orth (Fin 3), G y =
      ((∫ f in Ioi 0, F f) * ((∫ s in Ioi 0, s ^ 3 * φ s) / 6) : ℝ) := by
  obtain ⟨i2, e2⟩ := integral_split2 hc hφ
  set e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
  have he : MeasurePreserving e :=
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have e1 (y : Fin 3 → ℝ) : e y = (y 0, (y 1, y 2)) := rfl
  have hp : orth (Fin 3) = e ⁻¹' (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)) := by
    ext y; simp [mem_orth, e1, Fin.forall_fin_succ]
  set H : ℝ × (ℝ × ℝ) → ℝ := fun z => F z.1 * (z.2.1 * z.2.2 * φ (z.2.1 + z.2.2))
  have hi : IntegrableOn H (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hF i2
  have h1 : IntegrableOn (H ∘ e) (orth (Fin 3)) := by
    rw [hp]; exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 hi
  refine ⟨IntegrableOn.congr_fun (f := fun y => ((H (e y) : ℝ) : ℂ)) h1.ofReal
    (fun y hy => (hG y hy).symm) measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth hG, integral_complex_ofReal, ← e2,
    ← setIntegral_prod_mul, ← Measure.volume_eq_prod, hp,
    ← he.setIntegral_preimage_emb e.measurableEmbedding]
  rfl

end QED.ThreeLoopE.FixFubini
