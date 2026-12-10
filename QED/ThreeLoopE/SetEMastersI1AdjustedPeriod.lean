/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionImproper
public import QED.ThreeLoopE.SetEMastersI1FractionMeasure

/-!
# The physical period in terms of adjusted fraction slices

The fraction cutoff limit can be used in the full ratio integral
because physical fraction fibers are integrable almost everywhere.
-/

public section

open Set Filter Topology MeasureTheory

namespace QED.ThreeLoopE

/-- Limit of the adjusted fraction integrals at fixed ratio and shape. -/
@[expose] noncomputable def i1AdjustedFractionSlice (v : Fin 2 → ℝ) (z : ℝ) : ℝ :=
  if i1RatioDenominator (v 0) (v 1) z = 0 then 0 else
    let a := i1FractionLowerEndpoint (v 0) (v 1) z
    let b := i1FractionUpperEndpoint (v 0) (v 1) z
    limUnder (𝓝[>] (0 : ℝ)) (fun t => ∫ A in (a+t)..(b-t), i1AdjustedFractionDensity v z A)

private theorem i1Fraction_empty_of_zero {p q z : ℝ} (hp : p < 1)
    (h : i1RatioDenominator p q z = 0) :
    i1AdjacentFractionInterval p q z = ∅ := by
  have E : z = i1AdjacentRatioInfinity p q := by
    unfold i1RatioDenominator at h
    exact (eq_div_iff (sub_pos.mpr hp).ne').2 (sub_eq_zero.mp h)
  simp [i1AdjacentFractionInterval, ← E]

/-- The adjusted slice equals the full original fiber integral. -/
theorem i1AdjustedFractionSlice_eq {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1)
    (hf : IntegrableOn (fun A => i1FourRatioDensity (Fin.cons A v) z)
      (i1AdjacentFractionInterval (v 0) (v 1) z)) :
    i1AdjustedFractionSlice v z = ∫ A in i1AdjacentFractionInterval (v 0) (v 1) z,
      i1FourRatioDensity (Fin.cons A v) z := by
  by_cases h : i1RatioDenominator (v 0) (v 1) z = 0
  · rw [i1Fraction_empty_of_zero (hv 0).2 h]
    simp [i1AdjustedFractionSlice,h]
  · unfold i1AdjustedFractionSlice
    rw [ite_eq_right h]
    exact (tendsto_i1AdjustedFraction_physical hv hz hz₁ h hf).limUnder_eq

/-- The zero-regulator period equals the iterated integral of the adjusted slice. -/
theorem i1PInt_zero_eq_adjustedFractionPeriod :
    i1PInt 0 = -((∫ z in Ioi (0 : ℝ), ∫ v in i1AdjacentPQBox,
      i1AdjustedFractionSlice v z : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_fourRatioPeriod]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_integrableOn_i1FourRatioFraction, ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 1)] with z hZ hz hz₁
  apply integral_congr_ae
  have hPQ : MeasurableSet i1AdjacentPQBox := by
    rw [show i1AdjacentPQBox = Set.pi univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) by
      ext w
      simp [i1AdjacentPQBox, Set.mem_pi]]
    exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)
  filter_upwards [hZ,ae_restrict_mem hPQ] with v hf hv
  exact (i1AdjustedFractionSlice_eq hv hz hz₁ hf).symm

end QED.ThreeLoopE
