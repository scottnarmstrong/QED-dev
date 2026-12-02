/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceScale
public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplAlgebra

/-!
# Set (d), master I₁₂: exact rational HPL expansion of the face density

The shuffle product converts the pointwise Taylor formula into a
finite list of rational HPL terms.
-/

public section

open Set Real QED.Polylog.HPL

namespace QED.ThreeLoopD

open Letter

/-- Rational HPL terms of the logarithm of the ratio. -/
@[expose] def i12HSBadFaceLogRTerms : List I12HSBadHplTerm :=
  [⟨1, 1, 0, 0, 0, 0, 0, []⟩, ⟨1, 0, 0, 0, 0, 0, 0, [zero]⟩, ⟨1, 0, 0, 0, 0, 0, 0, [one]⟩]

/-- Rational HPL terms of the logarithm of one plus the ratio. -/
@[expose] def i12HSBadFaceLogSTerms : List I12HSBadHplTerm :=
  [⟨1, 0, 0, 0, 0, 0, 0, [negOne]⟩, ⟨1, 0, 0, 0, 0, 0, 0, [one]⟩]

/-- The linear HPL for the logarithm of one plus half the ratio. -/
@[expose] def i12HSBadFaceLogHTerms : List I12HSBadHplTerm :=
  [⟨1, 0, 0, 0, 0, 0, 0, [one]⟩]

private theorem i12HSBadFaceLogRTerms_eval (x : ℝ) :
    i12HSBadHplEval i12HSBadFaceLogRTerms x = i12HSBadFaceLogR x := by
  simp [i12HSBadHplEval, i12HSBadFaceLogRTerms, I12HSBadHplTerm.eval,
    I12HSBadHplTerm.constant, i12HSBadFaceLogR]
  ring

private theorem i12HSBadFaceLogSTerms_eval (x : ℝ) :
    i12HSBadHplEval i12HSBadFaceLogSTerms x = i12HSBadFaceLogS x := by
  simp [i12HSBadHplEval, i12HSBadFaceLogSTerms, I12HSBadHplTerm.eval,
    I12HSBadHplTerm.constant, i12HSBadFaceLogS]

private theorem i12HSBadFaceLogHTerms_eval (x : ℝ) :
    i12HSBadHplEval i12HSBadFaceLogHTerms x = hpl [one] x := by
  simp [i12HSBadHplEval, i12HSBadFaceLogHTerms, I12HSBadHplTerm.eval,
    I12HSBadHplTerm.constant]

/-- A Taylor coefficient of the subtracted power, in rational HPL form. -/
@[expose] def i12HSBadFacePhiTerms (j : ℕ) : List I12HSBadHplTerm :=
  if j = 0 then [] else
    i12HSBadHplProduct [⟨(-3 : ℚ) ^ j / (2 * j.factorial), 0, 0, 0, -1, -1, 2, []⟩]
        (i12HSBadHplPower i12HSBadFaceLogSTerms j) ++
      i12HSBadHplProduct [⟨-2 * (-3 : ℚ) ^ j / j.factorial, 0, 0, 0, 0, -1, 0, []⟩]
        (i12HSBadHplPower i12HSBadFaceLogRTerms j) ++
      i12HSBadHplProduct [i12HSBadHplRational (3 * (-3 : ℚ) ^ (j - 1) / (j - 1).factorial)]
        (i12HSBadHplPower i12HSBadFaceLogRTerms (j - 1))

/-- The exponential divided-difference moment, in rational HPL form. -/
@[expose] def i12HSBadFaceMomentTerms (j : ℕ) : List I12HSBadHplTerm :=
  i12HSBadHplSumTerms (j + 1) fun i =>
    i12HSBadHplProduct
      (i12HSBadHplSumTerms (i + 1) fun k =>
        i12HSBadHplProduct [i12HSBadHplRational (1 / (k.factorial : ℚ))]
          (i12HSBadHplPower i12HSBadFaceLogRTerms k))
      (i12HSBadHplProduct [i12HSBadHplRational (1 / ((j - i + 1).factorial : ℚ))]
        (i12HSBadHplPower i12HSBadFaceLogHTerms (j - i + 1)))

/-- The face coefficient after applying the shuffle product and the Jacobian. -/
@[expose] def i12HSBadFaceDensityTerms (j : ℕ) : List I12HSBadHplTerm :=
  i12HSBadHplProduct [⟨2, 0, 0, 0, -1, -1, 0, []⟩]
    (i12HSBadHplSumTerms (j + 1) fun i =>
      i12HSBadHplProduct (i12HSBadFacePhiTerms i) (i12HSBadFaceMomentTerms (j - i)))

private theorem i12HSBadFacePhiTerms_eval (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadFacePhiTerms j) x = i12HSBadFaceScalePhiC j x := by
  by_cases hj : j = 0
  · simp [i12HSBadFacePhiTerms, i12HSBadFaceScalePhiC, hj, i12HSBadHplEval]
  have hn := (sub_pos.mpr hx.2).ne'
  simp only [i12HSBadFacePhiTerms, i12HSBadFaceScalePhiC, hj, ite_false, i12HSBadHplEval_append,
    i12HSBadHplEval_product _ _ hx, i12HSBadHplEval_power _ _ hx, i12HSBadFaceLogRTerms_eval,
    i12HSBadFaceLogSTerms_eval, i12HSBadHplEval_single, i12HSBadHplRational,
    I12HSBadHplTerm.eval, I12HSBadHplTerm.constant, hpl_nil, pow_zero, zpow_zero,
    zpow_neg, zpow_one, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_ofNat, Rat.cast_natCast, mul_one, mul_pow]
  have hfac (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hr : i12Rk x + 2 = 2 / (1 - x) := by
    unfold i12Rk
    field_simp [hn]
    ring
  rw [hr]
  field_simp [hn, hx.1.ne', hfac]
  ring

private theorem i12HSBadFaceMomentTerms_eval (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadFaceMomentTerms j) x = i12HSBadFaceScaleMomentC j x := by
  simp only [i12HSBadFaceMomentTerms, i12HSBadFaceScaleMomentC, i12HSBadHplEval_sumTerms,
    i12HSBadHplEval_product _ _ hx, i12HSBadHplEval_power _ _ hx, i12HSBadFaceLogRTerms_eval,
    i12HSBadFaceLogHTerms_eval, i12HSBadHplEval_single, i12HSBadHplRational_eval,
    Rat.cast_inv, Rat.cast_natCast, one_mul,
    mul_comm (_⁻¹ : ℝ), div_eq_mul_inv, mul_assoc]

theorem i12HSBadFaceDensityTerms_eval (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadFaceDensityTerms j) x = i12HSBadFaceScaleDensity j x := by
  simp only [i12HSBadFaceDensityTerms, i12HSBadFaceScaleDensity, i12HSBadHplEval_product _ _ hx,
    i12HSBadHplEval_sumTerms, i12HSBadFacePhiTerms_eval _ hx, i12HSBadFaceMomentTerms_eval _ hx,
    i12HSBadHplEval_single, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant,
    Rat.cast_ofNat, pow_zero, mul_one, hpl_nil, zpow_zero, zpow_neg, zpow_one,
    div_eq_mul_inv, mul_inv]

end QED.ThreeLoopD
