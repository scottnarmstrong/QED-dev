/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8Combination
public import QED.ThreeLoopD.SetDMastersI3Final
import QED.ThreeLoopD.SetDMastersD8Labels
import QED.ThreeLoopD.SetDMastersD8I2
import QED.ThreeLoopD.SetDMastersD8I5
import QED.ThreeLoopD.SetDMastersD8I8
import QED.ThreeLoopD.SetDMastersD8I9
import QED.ThreeLoopD.SetDMastersD8I15
import QED.ThreeLoopD.SetDMastersD8I16
import QED.ThreeLoopD.SetDMastersI3IdentifyI3
import QED.ThreeLoopD.SetDMastersI3IdentifyI12
import QED.ThreeLoopD.SetDMastersI3IdentifyI13
import QED.ThreeLoopD.SetDMastersI3IdentifyI14
import QED.ThreeLoopD.SetDMastersI3IdentifyI18

/-!
# The physical master side of the set (d) reduction

After converting the certificate coefficients and the normalization,
the master side uses exactly the physical combination in
`QED/ThreeLoopD/SetDMasters.lean`.
-/

public section

open Complex Filter Metric Set Topology QED.Algebra.IBPCert
open QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

open SetDCertFull (sdMasters sdDen)

/-- The master side of the val8 reduction in terms of the eleven physical masters. -/
theorem d8MasterSum_eq_physicalCombination :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      let d := 4 - 2 * ε
      (sdMasters.map fun m =>
        Poly.eval d m.2 / Poly.eval d sdDen * val8 (toVec SetDCert.lbl.nProp m.1) d).sum =
        (Gamma (1 + ε) ^ 3 * (-512 * (d - 1) * (d - 2))) *
          setDCombination setDPhysicalMasters ε := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 40)),
    setDMasterI2_eq_val8Normalized_of_nonreal, setDMasterI5_eq_val8Normalized_of_nonreal,
    setDMasterI8_eq_val8Normalized_of_nonreal, setDMasterI9_eq_val8Normalized_of_nonreal,
    setDMasterI12_eq_val8Normalized_of_nonreal, setDMasterI13_eq_val8Normalized_of_nonreal,
    setDMasterI15_eq_val8Normalized_of_nonreal, setDMasterI16_eq_val8Normalized_of_nonreal]
    with ε him hB h2 h5 h8 h9 h12 h13 h15 h16
  have hn : ‖ε‖ < 1 / 40 := by simpa only [mem_ball, dist_zero_right] using hB
  have h3 := setDMasterI3_eq_val8Normalized_of_nonreal ((abs_re_le_norm ε).trans_lt hn) him
  have h14 := setDMasterI14_eq_val8Normalized_of_nonreal him
  have h18 := setDMasterI18_eq_val8Normalized_of_nonreal him
  rw [d8LabelI3_eq] at h3
  rw [d8LabelI12_eq] at h12
  rw [d8LabelI13_eq] at h13
  rw [d8LabelI14_eq] at h14
  rw [d8LabelI18_eq] at h18
  dsimp only
  rw [d8MasterSum_eq_val8Combination him]
  congr 1
  simp only [setDCombination, d8Val8Masters, setDPhysicalMasters]
  rw [h2, h3, h5, h8, h9, h12, h13, h14, h15, h16, h18]

end QED.ThreeLoopD
