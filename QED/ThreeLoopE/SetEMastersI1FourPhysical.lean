/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AdjacentChart
public import QED.ThreeLoopE.SetEMastersI1FourShape

/-!
# The four-term endpoint on the physical electron chart

Almost every slice is absolutely integrable and its roots are distinct.
The two endpoint formulas therefore represent the same function almost
everywhere. The chart substitution preserves the vanishing integral of
their absolute difference.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE

/-- The four-term photon endpoint and the grouped endpoint agree on almost every slice. -/
theorem ae_i1UnitFourPhoton_eq_grouped :
    (fun z => i1FourPhotonClosed (i1UnitElectronSection z)) =ᵐ[
      volume.restrict (i1PositiveOrthant 4)] fun z =>
      i1LastPhotonGrouped (i1UnitElectronSection z) := by
  filter_upwards [ae_i1UnitPhotonSlice, ae_restrict_mem (measurableSet_i1PositiveOrthant 4)]
    with z h hz
  obtain ⟨hint,hA,hB⟩ := h
  have h0 : 0 < (i1UnitElectronSection z) 0 := hz 0
  have h1 : 0 < (i1UnitElectronSection z) 1 := hz 1
  have h2 : 0 < (i1UnitElectronSection z) 2 := zero_lt_one
  have h3 : 0 < (i1UnitElectronSection z) 3 := hz 2
  have h4 : 0 < (i1UnitElectronSection z) 4 := hz 3
  have hi := i1LastRoot_injective h0 h1 h2 h3 h4 hA hB
  exact (integral_Ioi_i1FourPhoton h0 h1 h2 h3 h4 hi hint).symm.trans
    ((integral_Ioi_i1LastPhoton h0 h1 h2 h3 h4 hA hB hint).trans
      (i1LastPhotonClosed_eq_grouped h0 h1 h2 h3 h4 hi))

/-- The period is the integral of the four-term photon endpoint. -/
theorem i1PInt_zero_eq_unitFourPhotonPeriod :
    i1PInt 0 =
      -((∫ z in i1PositiveOrthant 4, i1FourPhotonClosed (i1UnitElectronSection z) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_unitElectronPeriod, integral_congr_ae ae_i1UnitFourPhoton_eq_grouped]

/-- The almost-everywhere equality of the endpoints on the adjacent-pair chart. -/
theorem ae_i1AdjacentFourPhoton_eq_grouped :
    (fun z => i1FourPhotonClosed (i1UnitElectronSection (i1AdjacentPairMap z))) =ᵐ[
      volume.restrict i1AdjacentPairBox] fun z =>
        i1LastPhotonGrouped (i1UnitElectronSection (i1AdjacentPairMap z)) := by
  let f (z : Fin 4 → ℝ) := |i1FourPhotonClosed (i1UnitElectronSection z) -
    i1LastPhotonGrouped (i1UnitElectronSection z)|
  have hf : f =ᵐ[volume.restrict (i1PositiveOrthant 4)] (0 : (Fin 4 → ℝ) → ℝ) := by
    filter_upwards [ae_i1UnitFourPhoton_eq_grouped] with z h
    change |_ - _| = 0
    rw [h, sub_self, abs_zero]
  have hi : IntegrableOn f (i1PositiveOrthant 4) :=
    (integrable_zero _ _ _).congr hf.symm
  obtain ⟨hI,hE⟩ := i1AdjacentPair_change f hi
  have hj {z : Fin 4 → ℝ} (hz : z ∈ i1AdjacentPairBox) :
      0 < i1AdjacentPairJacobian z := by
    obtain ⟨h0,h1,_,_⟩ := hz
    unfold i1AdjacentPairJacobian
    exact mul_pos (mul_pos (pow_pos h0 3) h1.1) (sub_pos.mpr h1.2)
  have hn : 0 ≤ᵐ[volume.restrict i1AdjacentPairBox]
      (fun z => i1AdjacentPairJacobian z*f (i1AdjacentPairMap z)) := by
    filter_upwards [ae_restrict_mem measurableSet_i1AdjacentPairBox] with z hz
    exact mul_nonneg (hj hz).le (abs_nonneg _)
  have hzero :
    (∫ z in i1AdjacentPairBox, i1AdjacentPairJacobian z*f (i1AdjacentPairMap z)) = 0 := by
    rw [← hE, integral_congr_ae hf]
    simp
  have H := (integral_eq_zero_iff_of_nonneg_ae hn hI).mp hzero
  filter_upwards [H, ae_restrict_mem measurableSet_i1AdjacentPairBox] with z h hz
  have h' : f (i1AdjacentPairMap z) = 0 := (mul_eq_zero.mp h).resolve_left (hj hz).ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp h')

end QED.ThreeLoopE
