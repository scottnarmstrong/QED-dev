/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1ScaleValue
public import QED.ThreeLoopE.SetEMastersI4P2RadialIntegrable
import QED.ThreeLoopE.SetEMastersI4P1Dominate

/-!
# Set (e), master I₄: the linear coefficient as a closed double integral

The quadratic radial kernel dominates the absolute linear kernel. Fubini
therefore puts the scale innermost. The two coincident-scale points at fixed
ray have zero measure, so the endpoint formula applies almost everywhere.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

theorem i4P1_radial_abs_le {z s p : ℝ} (hz : z ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    |i4P1RadialClosed z s p| ≤ i4P2RadialClosed z s p := by
  obtain ⟨hK, hX, hY, ⟨hr, hr1⟩, hlo, h, hhi⟩ := i4_radial_domain hz hs hp
  unfold i4P1RadialClosed i4P2RadialClosed i4RadialSection
  dsimp only
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (mul_nonneg hK.le hX.le) hY.le))]
  exact mul_le_mul_of_nonneg_left (i4_section_linear_abs_le_quadratic _ hlo h hhi hr hr1)
    (inv_nonneg.mpr (mul_nonneg (mul_nonneg hK.le hX.le) hY.le))

theorem i4P1_radial_integrable :
    Integrable (fun q : (ℝ × ℝ) × ℝ => i4P1RadialClosed q.1.1 q.1.2 q.2)
      ((i4UnitVolume.prod i4UnitVolume).prod i4UnitVolume) := by
  refine i4P2_radial_integrable.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold i4P1RadialClosed i4RadialSection i4P1SectionValue i4P1SectionPrim i4P2LogPrim
    fun_prop
  · have hc : ∀ᵐ q ∂((i4UnitVolume.prod i4UnitVolume).prod i4UnitVolume),
        q ∈ ((Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1) ×ˢ Ioo 0 1) := by
      rw [i4UnitVolume, Measure.prod_restrict, Measure.prod_restrict]
      exact ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo)
    filter_upwards [hc] with q hq
    rw [Real.norm_eq_abs]
    exact i4P1_radial_abs_le hq.1.1 hq.1.2 hq.2

private theorem i4_scale_coincidence {z p : ℝ} (hp : 0 < p) (e : p = 1 - z * (1 - z) / p) :
    p = z ∨ p = 1 - z := by
  have h : p * p = p - z * (1 - z) := by
    calc
      p * p = (1 - z * (1 - z) / p) * p := congrArg (· * p) e
      _ = p - z * (1 - z) := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  have hv : (p - z) * (p - (1 - z)) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hv).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem i4P1_ae_scale_value {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (fun p => ∫ s in Ioo (0 : ℝ) 1, i4P1RadialClosed z s p) =ᵐ[i4UnitVolume]
      i4P1ScaleValue z := by
  change _ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] _
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (volume.restrict (Ioo (0 : ℝ) 1)).ae_ne z,
    (volume.restrict (Ioo (0 : ℝ) 1)).ae_ne (1 - z)] with p hp h₁ h₂
  exact i4P1_integral_scale hz hp (fun e => (i4_scale_coincidence hp.1 e).elim h₁ h₂)

/-- The first derivative evaluated through the scale integral. -/
theorem i4P1_ScaleClosed :
    iteratedDeriv 1 i4PInt 0 =
      ((∫ z in Ioo (0 : ℝ) 1, ∫ p in Ioo (0 : ℝ) 1, i4P1ScaleValue z p : ℝ) : ℂ) := by
  rw [i4P1_RadialClosed, i4_integral_radial_swap i4P1_radial_integrable]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  exact integral_congr_ae (i4P1_ae_scale_value hz)

end QED.ThreeLoopE

end
