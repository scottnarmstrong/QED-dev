/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Wire
public import QED.ThreeLoopD.SetDMastersLaurent
import QED.ThreeLoopD.SetDCertFullMatch
import QED.DimReg.ThreeLoopFace8CertData

/-!
# Normalization of the master side of the full reduction

The Euclidean signs are the signs in `setDCombination`. The polynomial
certificate coefficients contribute the remaining factor
`-512 (d - 1) (d - 2)`.
-/

public section

open Complex QED.Algebra.IBPCert QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

open SetDCertFull (sdMasters sdDen sdM2 sdM3 sdM5 sdM8 sdM9 sdM12 sdM13 sdM14 sdM15 sdM16 sdM18)

/-- The normalized continued functions in the order of the Laurent assembly. -/
@[expose]
noncomputable def d8Val8Masters : SetDMasters where
  I2 := setDVal8Normalized sdM2.1
  I3 := setDVal8Normalized sdM3.1
  I5 := setDVal8Normalized sdM5.1
  I8 := setDVal8Normalized sdM8.1
  I9 := setDVal8Normalized sdM9.1
  I12 := setDVal8Normalized sdM12.1
  I13 := setDVal8Normalized sdM13.1
  I14 := setDVal8Normalized sdM14.1
  I15 := setDVal8Normalized sdM15.1
  I16 := setDVal8Normalized sdM16.1
  I18 := setDVal8Normalized sdM18.1

/-- The master sum expressed with the Laurent assembly's coefficients and the normalized
val8 values. -/
theorem d8MasterSum_eq_val8Combination {ε : ℂ} (him : ε.im ≠ 0) :
    let d := 4 - 2 * ε
    (sdMasters.map fun m =>
      Poly.eval d m.2 / Poly.eval d sdDen * val8 (toVec SetDCert.lbl.nProp m.1) d).sum =
        (Gamma (1 + ε) ^ 3 * (-512 * (d - 1) * (d - 2))) *
          setDCombination d8Val8Masters ε := by
  let d : ℂ := 4 - 2 * ε
  have hd : d.im ≠ 0 := by simp [d, sub_im, mul_im, him]
  have hq : Poly.eval d sdDen ≠ 0 := SetDCertFull.sdDen_ne_of_irr (fun q hq => by
    have H := congrArg Complex.im hq
    simp at H
    exact hd H)
  have hg : Gamma (1 + ε) ≠ 0 := Gamma_ne_zero (fun k hk => by
    have H := congrArg Complex.im hk
    simp [him] at H)
  have hc2 := SetDCertFull.coeff_eq_I2 ε hq (by
    change setDDenI2 d ≠ 0
    norm_num [setDDenI2, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc3 := SetDCertFull.coeff_eq_I3 ε hq (by
    change setDDenI3 d ≠ 0
    norm_num [setDDenI3, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc5 := SetDCertFull.coeff_eq_I5 ε hq (by
    change setDDenI5 d ≠ 0
    norm_num [setDDenI5, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc8 := SetDCertFull.coeff_eq_I8 ε hq (by
    change setDDenI8 d ≠ 0
    norm_num [setDDenI8, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc9 := SetDCertFull.coeff_eq_I9 ε hq (by
    change setDDenI9 d ≠ 0
    norm_num [setDDenI9, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc12 := SetDCertFull.coeff_eq_I12 ε hq (by
    change setDDenI12 d ≠ 0
    norm_num [setDDenI12, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc13 := SetDCertFull.coeff_eq_I13 ε hq (by
    change setDDenI13 d ≠ 0
    norm_num [setDDenI13, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc14 := SetDCertFull.coeff_eq_I14 ε hq (by
    change setDDenI14 d ≠ 0
    norm_num [setDDenI14, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc15 := SetDCertFull.coeff_eq_I15 ε hq (by
    change setDDenI15 d ≠ 0
    norm_num [setDDenI15, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc16 := SetDCertFull.coeff_eq_I16 ε hq (by
    change setDDenI16 d ≠ 0
    norm_num [setDDenI16, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  have hc18 := SetDCertFull.coeff_eq_I18 ε hq (by
    change setDDenI18 d ≠ 0
    norm_num [setDDenI18, mul_ne_zero, pow_ne_zero]
    repeat' constructor
    all_goals intro he; have H := congrArg Complex.im he; simp [sub_im, mul_im, hd] at H)
  change (sdMasters.map fun m => Poly.eval (4 - 2 * ε) m.2 / Poly.eval (4 - 2 * ε) sdDen *
    val8 (toVec 9 m.1) (4 - 2 * ε)).sum = _
  simp only [sdMasters, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hc2, hc3, hc5, hc8, hc9, hc12, hc13, hc14, hc15, hc16, hc18]
  simp only [setDCombination, d8Val8Masters, setDVal8Normalized]
  field_simp [hg]
  ring

end QED.ThreeLoopD
