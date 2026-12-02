/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI12Convergent
public import QED.ThreeLoopD.SetDMastersI3IdentifyI12Faces
import QED.ThreeLoopD.SetDMastersI3IdentifyI12SectorChange
import QED.ThreeLoopD.SetDMastersI12RestAnalytic

/-!
# The local agreement of the two I₁₂ representations

For small positive real part, the two sectors can be integrated after
the product subtraction in the source definition. Integrating their
faces gives exactly the corresponding part of the closed expression.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

private noncomputable def i12OverlapBody (G : ℝ → ℝ → ℝ → ℂ) (H : ℝ → ℝ → ℂ)
    (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε z.1 z.2.1 * (G z.1 z.2.1 z.2.2 - G 0 z.2.1 z.2.2 -
    H z.1 z.2.2 + H 0 z.2.2)

private noncomputable def i12OverlapEdge (G : ℝ → ℝ → ℝ → ℂ) (H : ℝ → ℝ → ℂ)
    (ε : ℂ) (z : ℝ × ℝ) : ℂ :=
  (z.1 : ℂ) ^ (2 * ε - 1) * (G 0 z.1 z.2 - H 0 z.2)

private abbrev i12OverlapSquare : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1

private theorem i12Overlap_cube_measurable : MeasurableSet i12CompareCube :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem i12Overlap_square_measurable : MeasurableSet i12OverlapSquare :=
  measurableSet_Ioo.prod measurableSet_Ioo

private theorem i12Overlap_integrable {ε : ℂ} (h : ‖ε‖ < 1 / 100) :
    IntegrableOn (i12OverlapBody (i12GA ε) (i12GA0 ε) ε) i12CompareCube ∧
    IntegrableOn (i12OverlapEdge (i12GA ε) (i12GA0 ε) ε) i12OverlapSquare ∧
    IntegrableOn (i12OverlapBody (i12GB ε) (i12GB0 ε) ε) i12CompareCube ∧
    IntegrableOn (i12OverlapEdge (i12GB ε) (i12GB0 ε) ε) i12OverlapSquare := by
  have I₃ (f : (ℝ × ℝ × ℝ) → ℂ) (m : Measurable f) {K : ℝ}
      (hK : ∀ z ∈ i12CompareCube, ‖f z‖ ≤ K * i12Maj3 z) : IntegrableOn f i12CompareCube :=
    (integrable_i12Maj3.const_mul K).mono' m.aestronglyMeasurable
      (ae_restrict_of_forall_mem i12Overlap_cube_measurable hK)
  have I₂ (f : (ℝ × ℝ) → ℂ) (m : Measurable f) {K : ℝ}
      (hK : ∀ z ∈ i12OverlapSquare, ‖f z‖ ≤ K * i12Maj2 z) : IntegrableOn f i12OverlapSquare :=
    (integrable_i12Maj2.const_mul K).mono' m.aestronglyMeasurable
      (ae_restrict_of_forall_mem i12Overlap_square_measurable hK)
  refine ⟨I₃ _ ?_ (fun _ hz => norm_i12RA3_integrand_le h hz),
    I₂ _ ?_ (fun _ hz => norm_i12TA_integrand_le h hz),
    I₃ _ ?_ (fun _ hz => norm_i12RB3_integrand_le h hz),
    I₂ _ ?_ (fun _ hz => norm_i12TB_integrand_le h hz)⟩
  · unfold i12OverlapBody i12SecWt i12GA i12GA0 i12Phi0 i12H
    fun_prop
  · unfold i12OverlapEdge i12GA i12GA0 i12Phi0 i12H
    fun_prop
  · unfold i12OverlapBody i12SecWt i12GB i12GB0 i12Phi0 i12H
    fun_prop
  · unfold i12OverlapEdge i12GB i12GB0 i12Phi0 i12H
    fun_prop

private theorem integral_i12OverlapProduct {ε : ℂ} (he : 0 < ε.re)
    {f : ℝ × ℝ → ℂ} (hf : IntegrableOn f i12OverlapSquare) :
    IntegrableOn (fun z : ℝ × ℝ × ℝ => (z.1 : ℂ) ^ (ε - 1) * f z.2) i12CompareCube ∧
      (∫ z in i12CompareCube, (z.1 : ℂ) ^ (ε - 1) * f z.2) =
        (1 / ε) * ∫ z in i12OverlapSquare, f z := by
  obtain ⟨hi,hE⟩ := integral_i12UnitCpow he
  have hm : (volume : Measure (ℝ × ℝ × ℝ)).restrict i12CompareCube =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((volume : Measure (ℝ × ℝ)).restrict i12OverlapSquare) := by
    change ((volume : Measure ℝ).prod (volume.prod volume)).restrict i12CompareCube = _
    rw [i12CompareCube, ← Measure.prod_restrict]
    rfl
  rw [IntegrableOn, hm]
  exact ⟨hi.smul_prod hf, (integral_prod_mul (fun x : ℝ => (x : ℂ) ^ (ε - 1)) f).trans
    (by rw [hE])⟩

private theorem integral_i12OverlapSector {ε : ℂ} (he : 0 < ε.re)
    {G : ℝ → ℝ → ℝ → ℂ} {H : ℝ → ℝ → ℂ}
    (hR : IntegrableOn (i12OverlapBody G H ε) i12CompareCube)
    (hT : IntegrableOn (i12OverlapEdge G H ε) i12OverlapSquare)
    (hF : IntegrableOn (fun z => i12SecWt ε z.1 z.2.1 * H z.1 z.2.2) i12CompareCube) :
    (∫ z in i12CompareCube, i12SecWt ε z.1 z.2.1 * G z.1 z.2.1 z.2.2) =
      (∫ z in i12CompareCube, i12OverlapBody G H ε z) +
        (1 / ε) * (∫ z in i12OverlapSquare, i12OverlapEdge G H ε z) +
        ∫ z in i12CompareCube, i12SecWt ε z.1 z.2.1 * H z.1 z.2.2 := by
  obtain ⟨hU,hV⟩ := integral_i12OverlapProduct he hT
  let g (z : ℝ × ℝ × ℝ) := i12OverlapBody G H ε z +
    (z.1 : ℂ) ^ (ε - 1) * i12OverlapEdge G H ε z.2
  have hg : IntegrableOn g i12CompareCube := hR.add hU
  have h1 := integral_add hg hF
  have h2 := integral_add hR hU
  have heq : (∫ z in i12CompareCube, i12SecWt ε z.1 z.2.1 * G z.1 z.2.1 z.2.2) =
      ∫ z in i12CompareCube, g z + i12SecWt ε z.1 z.2.1 * H z.1 z.2.2 := by
    refine setIntegral_congr_fun i12Overlap_cube_measurable fun z _ => ?_
    unfold g i12OverlapBody i12OverlapEdge i12SecWt
    ring
  rw [heq, h1]
  unfold g
  rw [h2, hV]

theorem i12Closed_eq_faces {ε : ℂ} (h : ε ≠ 0) :
    i12Closed ε = i12Closed4 ε + (i12FaceAValue ε + i12FaceBValue ε) := by
  unfold i12Closed i12Closed4 i12FaceAValue i12FaceBValue
  rw [cpow_add _ _ two_ne_zero, cpow_one]
  field_simp [h]
  ring

/-- On the small positive overlap, the wider parameter representation agrees
with the subtracted source definition. -/
theorem i12WideBracket_eq_i12Bracket {ε : ℂ} (he : 0 < ε.re) (hε : ‖ε‖ < 1 / 200) :
    i12WideBracket ε = i12Bracket ε := by
  have hε' : ‖ε‖ < 1 / 100 := by linarith
  have hr := le_trans (le_abs_self ε.re) (abs_re_le_norm ε)
  have h0 : ε ≠ 0 := by
    intro hz
    simp [hz] at he
  obtain ⟨hA,hTA,hB,hTB⟩ := i12Overlap_integrable hε'
  obtain ⟨hFA,hFAv⟩ := integral_i12FaceA he (by linarith)
  obtain ⟨hFB,hFBv⟩ := integral_i12FaceB he (by linarith)
  have eA := integral_i12OverlapSector he hA hTA hFA
  have eB := integral_i12OverlapSector he hB hTB hFB
  change (∫ z in i12CompareCube, i12SectorADensity ε z) =
    i12RA3 ε + (1 / ε) * i12TA ε + (∫ z in i12CompareCube, i12FaceA ε z) at eA
  change (∫ z in i12CompareCube, i12SectorBDensity ε z) =
    i12RB3 ε + (1 / ε) * i12TB ε + (∫ z in i12CompareCube, i12FaceB ε z) at eB
  rw [hFAv] at eA
  rw [hFBv] at eB
  rw [i12WideBracket, i12R0_eq_sector_integrals ⟨he,by linarith⟩, eA, eB,
    i12Bracket, i12Closed_eq_faces h0, i12Rest]
  field_simp [h0]
  ring

end QED.ThreeLoopD
