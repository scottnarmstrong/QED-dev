/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Final
import Mathlib.MeasureTheory.Integral.Prod
import QED.Polylog.FinitePartLog
import QED.TwoLoop.UnitXGraphReduceChengWu

/-!
# The chart and Fubini's theorem for the density J₃ (`I1H1`)

The chart `(p, q, t, u) ↦ (y₀, y₁, y₃, y₄) = (u t, p (1 + t), t, q (1 + t))` is, for fixed `t`, a
scaling in each of the other variables. So it preserves the product of four measures `dx / x`, and
the factor in the densities is the product `y₀ y₁ y₃ y₄`.
-/

public section

open MeasureTheory Set Real QED.Polylog
open QED.TwoLoop.UnitXGraph (splitInner measurePreserving_splitInner splitInner_symm_apply)

namespace QED.ThreeLoopE

/-- Scaling preserves `dx / x`. -/
theorem i1c_measurePreserving_mul {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun x => x * c) dlogMeasure dlogMeasure := by
  refine ⟨by fun_prop, ?_⟩
  have h : MeasurePreserving (fun s : ℝ => exp (s + log c)) volume dlogMeasure :=
    measurePreserving_exp_dlog.comp (measurePreserving_add_right volume (log c))
  rw [← measurePreserving_exp_dlog.map_eq, Measure.map_map (by fun_prop) measurable_exp,
    measurePreserving_exp_dlog.map_eq, ← h.map_eq]
  congr 1
  funext s
  simp [exp_add, exp_log hc]

/-- Exchange of the two inner factors of a product of two products. -/
private theorem i1c_comm :
    MeasurePreserving (fun x : (ℝ × ℝ) × (ℝ × ℝ) => ((x.2.1, x.1.1), (x.1.2, x.2.2)))
      (i1fDlog2.prod i1fDlog2) (i1fDlog2.prod i1fDlog2) := by
  have a := measurePreserving_prodAssoc dlogMeasure dlogMeasure i1fDlog2
  have b := (measurePreserving_prodAssoc dlogMeasure dlogMeasure dlogMeasure).symm
  have s : MeasurePreserving Prod.swap i1fDlog2 i1fDlog2 := Measure.measurePreserving_swap
  have b' := measurePreserving_prodAssoc dlogMeasure dlogMeasure dlogMeasure
  have i := MeasurePreserving.id dlogMeasure
  have a' := (measurePreserving_prodAssoc dlogMeasure dlogMeasure i1fDlog2).symm
  exact (s.prod (MeasurePreserving.id i1fDlog2)).comp <| a'.comp <|
    (i.prod (b'.comp ((s.prod i).comp b))).comp a

/-- The chart in the coordinates `((y₁, y₃), (y₀, y₄))` of the splitting of `ℝ⁴`. -/
private def i1cMap (x : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((x.1.1 * (1 + x.2.1), x.2.1), (x.2.2 * x.2.1, x.1.2 * (1 + x.2.1)))

private theorem i1c_map : MeasurePreserving i1cMap
    (i1fDlog2.prod i1fDlog2) (i1fDlog2.prod i1fDlog2) := by
  have h1 : MeasurePreserving
      (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1, (x.2.1 * (1 + x.1.1), x.2.2 * (1 + x.1.1))))
      (i1fDlog2.prod i1fDlog2) (i1fDlog2.prod i1fDlog2) := by
    refine (MeasurePreserving.id i1fDlog2).skew_product
      
      (g := fun (y z : ℝ × ℝ) => (z.1 * (1 + y.1), z.2 * (1 + y.1))) (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_dlog_pos] with y hy
    have h := i1c_measurePreserving_mul (add_pos one_pos hy)
    exact (h.prod h).map_eq
  have h2 : MeasurePreserving (fun y : ℝ × ℝ => (y.1, y.2 * y.1)) i1fDlog2 i1fDlog2 := by
    refine (MeasurePreserving.id dlogMeasure).skew_product (g := fun t u => u * t)
      (by fun_prop) ?_
    filter_upwards [ae_dlog_pos] with t ht using (i1c_measurePreserving_mul ht).map_eq
  exact i1c_comm.comp <| (h2.prod (MeasurePreserving.id i1fDlog2)).comp <|
    h1.comp Measure.measurePreserving_swap

private noncomputable def i1cHalf : Measure ℝ := volume.restrict (Ioi 0)

private instance : SigmaFinite i1cHalf := by unfold i1cHalf; infer_instance

private noncomputable def i1cWeight (x : (ℝ × ℝ) × (ℝ × ℝ)) : ENNReal :=
  (ENNReal.ofReal x.1.1⁻¹ * ENNReal.ofReal x.1.2⁻¹) *
    (ENNReal.ofReal x.2.1⁻¹ * ENNReal.ofReal x.2.2⁻¹)

private theorem i1c_dlog4 : i1fDlog2.prod i1fDlog2 =
    ((i1cHalf.prod i1cHalf).prod (i1cHalf.prod i1cHalf)).withDensity i1cWeight := by
  have h : i1fDlog2 = (i1cHalf.prod i1cHalf).withDensity
      fun x => ENNReal.ofReal x.1⁻¹ * ENNReal.ofReal x.2⁻¹ :=
    prod_withDensity (by fun_prop) (by fun_prop)
  rw [h, prod_withDensity (by fun_prop) (by fun_prop)]
  rfl

/-- The product coordinates of the orthant. -/
private theorem i1c_orthant : MeasurePreserving splitInner.symm
    ((i1cHalf.prod i1cHalf).prod (i1cHalf.prod i1cHalf))
    (volume.restrict (i1PositiveOrthant 4)) := by
  have h := measurePreserving_splitInner.symm.restrict_preimage
    (measurableSet_i1PositiveOrthant 4)
  have e : splitInner.symm ⁻¹' i1PositiveOrthant 4 =
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext x
    simp only [mem_preimage, splitInner_symm_apply, i1PositiveOrthant, mem_ofPred_eq,
      Fin.forall_fin_succ, mem_prod, mem_Ioi]
    simp
    tauto
  rw [e] at h
  simpa only [i1cHalf, Measure.prod_restrict, Measure.volume_eq_prod] using h

private theorem i1c_half_pos : ∀ᵐ x ∂(i1cHalf.prod i1cHalf).prod (i1cHalf.prod i1cHalf),
    (0 < x.1.1 ∧ 0 < x.1.2) ∧ (0 < x.2.1 ∧ 0 < x.2.2) := by
  have h : ∀ᵐ x ∂i1cHalf, 0 < x := ae_restrict_mem measurableSet_Ioi
  have h2 : ∀ᵐ x ∂i1cHalf.prod i1cHalf, 0 < x.1 ∧ 0 < x.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  exact (Measure.quasiMeasurePreserving_fst.ae h2).and (Measure.quasiMeasurePreserving_snd.ae h2)

/-- Lebesgue measure on the orthant against the product of the measures `dx / x`. -/
private theorem i1c_dlog_iff (f : (Fin 4 → ℝ) → ℝ) (hf : IntegrableOn f (i1PositiveOrthant 4)) :
    Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => f (splitInner.symm x) *
      (x.1.1 * x.1.2 * (x.2.1 * x.2.2))) (i1fDlog2.prod i1fDlog2) ∧
    ∫ x : (ℝ × ℝ) × (ℝ × ℝ), f (splitInner.symm x) *
      (x.1.1 * x.1.2 * (x.2.1 * x.2.2)) ∂i1fDlog2.prod i1fDlog2 =
        ∫ z in i1PositiveOrthant 4, f z := by
  have hm : Measurable i1cWeight := by unfold i1cWeight; fun_prop
  have hfin : ∀ x, i1cWeight x < ⊤ := fun x => by
    simp [i1cWeight, ENNReal.mul_lt_top]
  have e : (fun x : (ℝ × ℝ) × (ℝ × ℝ) => (i1cWeight x).toReal • (f (splitInner.symm x) *
      (x.1.1 * x.1.2 * (x.2.1 * x.2.2)))) =ᵐ[(i1cHalf.prod i1cHalf).prod (i1cHalf.prod i1cHalf)]
      fun x => f (splitInner.symm x) := by
    filter_upwards [i1c_half_pos] with x ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [i1cWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 h1).le,
      ENNReal.toReal_ofReal (inv_pos.2 h2).le, ENNReal.toReal_ofReal (inv_pos.2 h3).le,
      ENNReal.toReal_ofReal (inv_pos.2 h4).le, smul_eq_mul]
    field_simp
  rw [i1c_dlog4]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hm (.of_forall hfin), integrable_congr e]
    exact (i1c_orthant.integrable_comp_emb splitInner.symm.measurableEmbedding).2 hf
  · rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall hfin), integral_congr_ae e]
    exact i1c_orthant.integral_comp splitInner.symm.measurableEmbedding f

private theorem i1c_density (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    i1UDensity x.1.1 x.1.2 x.2.1 x.2.2 + i1BDensity x.1.1 x.1.2 x.2.1 x.2.2 =
      i1J3 (i1UnitElectronSection (splitInner.symm (i1cMap x))) *
        ((i1cMap x).1.1 * (i1cMap x).1.2 * ((i1cMap x).2.1 * (i1cMap x).2.2)) := by
  have h : i1UnitElectronSection (splitInner.symm (i1cMap x)) =
      i1UChart x.1.1 x.1.2 x.2.1 x.2.2 := by
    rw [splitInner_symm_apply]
    rfl
  rw [h, i1J3_eq_groupZero_add_groupRest, i1UDensity, i1BDensity]
  simp only [i1cMap]
  ring

/-- The density in the chart is integrable for the product of the four measures `dx / x`, and its
integral is that of `J₃`. -/
theorem i1c_total :
    Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => i1UDensity x.1.1 x.1.2 x.2.1 x.2.2 +
      i1BDensity x.1.1 x.1.2 x.2.1 x.2.2) (i1fDlog2.prod i1fDlog2) ∧
    ∫ x : (ℝ × ℝ) × (ℝ × ℝ), (i1UDensity x.1.1 x.1.2 x.2.1 x.2.2 +
      i1BDensity x.1.1 x.1.2 x.2.1 x.2.2) ∂i1fDlog2.prod i1fDlog2 =
        ∫ z in i1PositiveOrthant 4, i1J3 (i1UnitElectronSection z) := by
  obtain ⟨h1, h2⟩ := i1c_dlog_iff _ integrableOn_i1J3
  simp only [i1c_density]
  refine ⟨i1c_map.integrable_comp_of_integrable h1, ?_⟩
  rw [← h2]
  conv_rhs => rw [← i1c_map.map_eq]
  exact (integral_map i1c_map.aemeasurable
    (by rw [i1c_map.map_eq]; exact h1.aestronglyMeasurable)).symm

/-- **H1**, the chart and Fubini's theorem. -/
theorem i1H1 : I1H1 := by
  obtain ⟨h1, h2⟩ := i1c_total
  exact ⟨h1.integral_prod_left, h2.symm.trans (integral_prod _ h1), h1.prod_right_ae⟩

end QED.ThreeLoopE
