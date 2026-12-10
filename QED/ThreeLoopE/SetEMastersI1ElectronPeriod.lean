/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1ElectronLoci
public import QED.ThreeLoopE.SetEMastersI1ThirdAlphabet

/-!
# Four-dimensional electron period of the first set (e) master

After integrating all three photon parameters, the remaining density
is the explicit dilogarithmic endpoint on the projective electron chart.
-/

public section

open MeasureTheory Set
open QED.Integration.ChengWu (chengWuSet mem_chengWuSet measurableSet_chengWuSet)

namespace QED.ThreeLoopE

private theorem i1LastPhotonSlice_ae :
    (fun z => ∫ t in Ioi (0 : ℝ),
      i1TwoPhotonKernel (Function.update (i1ElectronSection z) 7 t)) =ᵐ[
        volume.restrict (chengWuSet (0 : Fin 4))]
      fun z => i1LastPhotonClosed (i1ElectronSection z) := by
  filter_upwards [ae_i1ElectronCollision_nonzero, ae_integrableOn_i1LastPhotonSlice,
    ae_restrict_mem (measurableSet_chengWuSet (0 : Fin 4))] with z hne hint hz
  obtain ⟨hp, hlt⟩ := mem_chengWuSet.mp hz
  exact integral_Ioi_i1LastPhoton (hp 0) (hp 1) (hp 2) (hp 3) (sub_pos.mpr hlt) hne.1 hne.2 hint

/-- The projective density after all three photon integrations is integrable. -/
theorem integrableOn_i1ElectronPeriod :
    IntegrableOn (fun z => i1LastPhotonClosed (i1ElectronSection z))
      (chengWuSet (0 : Fin 4)) :=
  integrableOn_i1LastPhotonIntegral.congr i1LastPhotonSlice_ae

/-- The original parametric integral at zero equals the negative electron period. -/
theorem i1PInt_zero_eq_electronPeriod :
    i1PInt 0 =
      -((∫ z in chengWuSet (0 : Fin 4), i1LastPhotonClosed (i1ElectronSection z) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_lastPhotonIntegral, integral_congr_ae i1LastPhotonSlice_ae]

private theorem i1ElectronPeriod_eq_grouped_ae :
    (fun z => i1LastPhotonClosed (i1ElectronSection z)) =ᵐ[
        volume.restrict (chengWuSet (0 : Fin 4))]
      fun z => i1LastPhotonGrouped (i1ElectronSection z) := by
  filter_upwards [ae_i1ElectronCollision_nonzero,
    ae_restrict_mem (measurableSet_chengWuSet (0 : Fin 4))] with z hne hz
  obtain ⟨hp, ht⟩ := mem_chengWuSet.mp hz
  have hi := i1LastRoot_injective (hp 0) (hp 1) (hp 2) (hp 3) (sub_pos.mpr ht) hne.1 hne.2
  exact i1LastPhotonClosed_eq_grouped (hp 0) (hp 1) (hp 2) (hp 3) (sub_pos.mpr ht) hi

/-- The regrouped endpoint remains integrable on the electron chart. -/
theorem integrableOn_i1GroupedElectronPeriod :
    IntegrableOn (fun z => i1LastPhotonGrouped (i1ElectronSection z))
      (chengWuSet (0 : Fin 4)) :=
  integrableOn_i1ElectronPeriod.congr i1ElectronPeriod_eq_grouped_ae

/-- The parametric integral at zero after regrouping all three photon integrations. -/
theorem i1PInt_zero_eq_groupedElectronPeriod :
    i1PInt 0 =
      -((∫ z in chengWuSet (0 : Fin 4), i1LastPhotonGrouped (i1ElectronSection z) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_electronPeriod, integral_congr_ae i1ElectronPeriod_eq_grouped_ae]

end QED.ThreeLoopE
