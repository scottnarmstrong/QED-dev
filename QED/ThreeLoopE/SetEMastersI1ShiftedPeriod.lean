/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionShift

/-!
# Period with a fiber-dependent shift in the fraction primitive

The improper fraction integrals are unchanged by shifts that
depend on the other coordinates. The physical density supplies
fiber integrability almost everywhere.
-/

public section

open Set Filter Topology MeasureTheory

namespace QED.ThreeLoopE

/-- Limit of the shifted fraction cutoff with a fiberwise constant. -/
@[expose] noncomputable def i1ShiftedFractionSlice
    (v : Fin 2 → ℝ) (z h : ℝ) : ℝ :=
  if i1RatioDenominator (v 0) (v 1) z = 0 then 0 else
    let a := i1FractionLowerEndpoint (v 0) (v 1) z
    let b := i1FractionUpperEndpoint (v 0) (v 1) z
    limUnder (𝓝[>] (0 : ℝ)) (fun t => ∫ A in (a+t)..(b-t), i1ShiftedFractionDensity v z h A)

/-- On each integrable physical fiber the shifted and anchored limits coincide. -/
theorem i1ShiftedFractionSlice_eq {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1) (h : ℝ)
    (hf : IntegrableOn (fun A => i1FourRatioDensity (Fin.cons A v) z)
      (i1AdjacentFractionInterval (v 0) (v 1) z)) :
    i1ShiftedFractionSlice v z h = i1AdjustedFractionSlice v z := by
  by_cases hQ : i1RatioDenominator (v 0) (v 1) z = 0
  · simp [i1ShiftedFractionSlice,i1AdjustedFractionSlice,hQ]
  · unfold i1ShiftedFractionSlice
    rw [ite_eq_right hQ, i1AdjustedFractionSlice_eq hv hz hz₁ hf]
    exact (tendsto_i1ShiftedFraction_physical hv hz hz₁ hQ hf h).limUnder_eq

/-- The regulator-zero period is invariant under arbitrary fiberwise shifts. -/
theorem i1PInt_zero_eq_shiftedFractionPeriod (h : (Fin 2 → ℝ) → ℝ → ℝ) :
    i1PInt 0 = -((∫ z in Ioi (0 : ℝ), ∫ v in i1AdjacentPQBox,
      i1ShiftedFractionSlice v z (h v z) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_adjustedFractionPeriod]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_integrableOn_i1FourRatioFraction, ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 1)] with z hZ hz hz₁
  apply integral_congr_ae
  have hPQ : MeasurableSet i1AdjacentPQBox := by
    rw [show i1AdjacentPQBox = Set.pi univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) by
      ext w
      simp [i1AdjacentPQBox,Set.mem_pi]]
    exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)
  filter_upwards [hZ,ae_restrict_mem hPQ] with v hf hv
  exact (i1ShiftedFractionSlice_eq hv hz hz₁ (h v z) hf).symm

end QED.ThreeLoopE
