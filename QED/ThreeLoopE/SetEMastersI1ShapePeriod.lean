/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1SquareRadial
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Radial slices of the rationalized electron chart

Absolute integrability permits taking the integral over the total scale
before the three shape coordinates.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE

/-- The density of the rationalized radial chart, including both Jacobian factors. -/
@[expose] noncomputable def i1SquareRadialDensity (z : Fin 4 → ℝ) : ℝ :=
  i1SquareFractionJacobian z *
    (i1PairRadialJacobian (i1SquareFractionMap z) *
      i1LastPhotonGrouped (i1UnitElectronSection (i1PairRadialMap (i1SquareFractionMap z))))

/-- The three shape coordinates w, u, v at any positive scale. -/
@[expose] def i1RadialShapeBox : Set (Fin 3 → ℝ) :=
  {z | (Fin.cons (1 : ℝ) z : Fin 4 → ℝ) ∈ i1SquareRadialBox}

private def i1RadialSplit : ((Fin 3 → ℝ) × ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

private theorem i1RadialSplit_apply (z : (Fin 3 → ℝ) × ℝ) :
    i1RadialSplit z = Fin.cons z.2 z.1 := by
  obtain ⟨w,t⟩ := z
  funext i
  fin_cases i <;> rfl

private theorem i1SquareRadialBox_cons (w : Fin 3 → ℝ) (s : ℝ) :
    (Fin.cons s w : Fin 4 → ℝ) ∈ i1SquareRadialBox ↔ w ∈ i1RadialShapeBox ∧ 0 < s := by
  have H (t : ℝ) : (Fin.cons t w : Fin 4 → ℝ) ∈ i1SquareRadialBox ↔
      0 < w 0 ∧ w 1^2 ≠ w 2^2 ∧ 0 < t ∧
      (w 0^2-w 2^2)/(w 1^2-w 2^2) ∈ Ioo (0 : ℝ) 1 ∧
      w 1 ∈ Ioo (-1 : ℝ) 1 ∧ w 2 ∈ Ioo (-1 : ℝ) 1 := Iff.rfl
  change _ ↔ (Fin.cons (1 : ℝ) w : Fin 4 → ℝ) ∈ i1SquareRadialBox ∧ _
  rw [H, H]
  simp only [zero_lt_one, true_and]
  tauto

private theorem preimage_i1RadialSplit :
    i1RadialSplit ⁻¹' i1SquareRadialBox = i1RadialShapeBox ×ˢ Ioi (0 : ℝ) := by
  ext z
  rw [mem_preimage, i1RadialSplit_apply, i1SquareRadialBox_cons]
  rfl

private theorem i1SquareRadialDensity_fubini :
    (∀ᵐ w ∂volume.restrict i1RadialShapeBox,
      IntegrableOn (fun s => i1SquareRadialDensity (Fin.cons s w)) (Ioi (0 : ℝ))) ∧
    IntegrableOn (fun w => ∫ s in Ioi (0 : ℝ), i1SquareRadialDensity (Fin.cons s w))
      i1RadialShapeBox ∧
    (∫ z in i1SquareRadialBox, i1SquareRadialDensity z) =
      ∫ w in i1RadialShapeBox, ∫ s in Ioi (0 : ℝ), i1SquareRadialDensity (Fin.cons s w) := by
  have hp : MeasurePreserving i1RadialSplit :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm _).comp
      Measure.measurePreserving_swap
  have hI : IntegrableOn i1SquareRadialDensity i1SquareRadialBox :=
    (i1SquareRadial_change _ (i1PairRadial_change _ integrableOn_i1UnitElectronPeriod).1).1
  have hprod := (hp.integrableOn_comp_preimage i1RadialSplit.measurableEmbedding).mpr hI
  have hchange := hp.setIntegral_preimage_emb i1RadialSplit.measurableEmbedding
    i1SquareRadialDensity i1SquareRadialBox
  rw [preimage_i1RadialSplit, Measure.volume_eq_prod] at hprod hchange
  have H := hprod
  rw [IntegrableOn, ← Measure.prod_restrict] at H
  refine ⟨?_, ?_, hchange.symm.trans ((setIntegral_prod _ hprod).trans ?_)⟩
  · simpa only [i1RadialSplit_apply, Function.comp_apply, IntegrableOn] using H.prod_right_ae
  · simpa only [i1RadialSplit_apply, Function.comp_apply, IntegrableOn]
      using H.integral_prod_left
  · simp only [i1RadialSplit_apply, Function.comp_apply]

/-- Almost every fixed shape has an absolutely integrable radial density. -/
theorem ae_integrableOn_i1RadialSlice :
    ∀ᵐ w ∂volume.restrict i1RadialShapeBox,
      IntegrableOn (fun s => i1SquareRadialDensity (Fin.cons s w)) (Ioi (0 : ℝ)) :=
  i1SquareRadialDensity_fubini.1

/-- The zero-regulator integral with the radial integration inside the shape integral. -/
theorem i1PInt_zero_eq_shapePeriod :
    i1PInt 0 =
      -((∫ w in i1RadialShapeBox, ∫ s in Ioi (0 : ℝ),
        i1SquareRadialDensity (Fin.cons s w) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_squareRadialPeriod]
  change -((∫ z in i1SquareRadialBox, i1SquareRadialDensity z : ℝ) : ℂ) = _
  rw [i1SquareRadialDensity_fubini.2.2]

end QED.ThreeLoopE
