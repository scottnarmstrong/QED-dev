/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkHplCore
import QED.ThreeLoopD.SetDMastersI12RHighSBadUMappedHPL

/-!
# Set (d), master I₁₂: exact HPL data for the real bulk density

The final convolution incorporates the three transported hypergeometric
coefficients and the elementary Jacobian.
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopD

open Letter

private theorem i12HSBad_UScale_ratio {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - i12HSBadUArg x) / i12HSBadUArg x = 4 * x / (1 - x) ^ 2 := by
  unfold i12HSBadUArg
  have hp : (1 + x) ≠ 0 := by linarith [hx.1]
  field_simp [hp, (sub_pos.mpr hx.2).ne']
  ring

/-- Linear HPL in the hypergeometric expansion. -/
@[expose] def i12HSBadBulkULogTerms : List I12HSBadHplTerm :=
  [⟨2, 1, 0, 0, 0, 0, 0, []⟩, ⟨1, 0, 0, 0, 0, 0, 0, [zero]⟩,
    ⟨-2, 0, 0, 0, 0, 0, 0, [negOne]⟩]

/-- Quadratic HPL in the hypergeometric expansion. -/
@[expose] def i12HSBadBulkULiTerms : List I12HSBadHplTerm :=
  [⟨1 / 6, 0, 1, 0, 0, 0, 0, []⟩, ⟨4, 1, 0, 0, 0, 0, 0, [one]⟩,
    ⟨4, 1, 0, 0, 0, 0, 0, [negOne]⟩,
    ⟨2, 0, 0, 0, 0, 0, 0, [one, zero]⟩, ⟨2, 0, 0, 0, 0, 0, 0, [negOne, zero]⟩,
    ⟨-4, 0, 0, 0, 0, 0, 0, [one, negOne]⟩, ⟨-4, 0, 0, 0, 0, 0, 0, [negOne, negOne]⟩]

private theorem i12HSBadBulkULogTerms_eval (x : ℝ) :
    i12HSBadHplEval i12HSBadBulkULogTerms x = i12HSBadULogHPL x := by
  simp [i12HSBadBulkULogTerms, i12HSBadHplEval, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant,
    i12HSBadULogHPL]
  ring

private theorem i12HSBadBulkULiTerms_eval (x : ℝ) :
    i12HSBadHplEval i12HSBadBulkULiTerms x = i12HSBadULiHPL x := by
  simp [i12HSBadBulkULiTerms, i12HSBadHplEval, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant,
    i12HSBadULiHPL]
  ring

/-- Rational HPL forms of the bulk hypergeometric coefficients. -/
@[expose] def i12HSBadBulkUTerms : ℕ → List I12HSBadHplTerm
  | 0 => [⟨4, 0, 0, 0, 2, 0, -2, []⟩, i12HSBadHplRational (-1)]
  | 1 => [⟨8, 0, 0, 0, 2, 0, -2, []⟩, i12HSBadHplRational (-1)] ++
    i12HSBadHplProduct [⟨16, 0, 0, 0, 3, -2, -2, []⟩] i12HSBadBulkULogTerms
  | 2 => [⟨16, 0, 0, 0, 2, 0, -2, []⟩, i12HSBadHplRational (-1)] ++
    i12HSBadHplProduct [⟨16, 0, 0, 0, 3, -2, -2, []⟩]
      (i12HSBadHplScale 2 i12HSBadBulkULogTerms ++
        i12HSBadHplScale (-1) (i12HSBadHplPower i12HSBadBulkULogTerms 2) ++
        i12HSBadHplScale (-1) i12HSBadBulkULiTerms)
  | _ => []

theorem i12HSBadBulkUTerms_eval (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkUTerms n) x = i12HSBadBulkUCoeff x n := by
  match n with
  | 0 =>
    simp [i12HSBadBulkUTerms, i12HSBadBulkUCoeff, i12HSBadUScaleC0, i12HSBadHplEval,
      i12HSBadHplRational, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant, div_eq_mul_inv]
    ring
  | 1 =>
    simp only [i12HSBadBulkUTerms, i12HSBadHplEval_append, i12HSBadHplEval_product _ _ hx,
      i12HSBadHplEval_single, i12HSBadBulkULogTerms_eval, i12HSBadBulkUCoeff,
      i12HSBadUScaleC1, i12HSBad_UScale_ratio hx]
    simp [i12HSBadHplEval, i12HSBadHplRational, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant,
      div_eq_mul_inv]
    ring
  | 2 =>
    simp only [i12HSBadBulkUTerms, i12HSBadHplEval_append, i12HSBadHplEval_product _ _ hx,
      i12HSBadHplEval_single, i12HSBadHplEval_scale, i12HSBadHplEval_power _ _ hx,
      i12HSBadBulkULogTerms_eval, i12HSBadBulkULiTerms_eval, i12HSBadBulkUCoeff,
      i12HSBadUScaleC2, i12HSBad_UScale_ratio hx]
    simp [i12HSBadHplEval, i12HSBadHplRational, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant,
      div_eq_mul_inv]
    ring
  | j + 3 => rfl

/-- Rational HPL terms of the bulk density through order three. -/
@[expose] def i12HSBadBulkDensityTerms (n : ℕ) : List I12HSBadHplTerm :=
  i12HSBadHplProduct [⟨8, 0, 0, 0, -3, -2, -2, []⟩]
    (i12HSBadHplSumTerms n fun i =>
      i12HSBadHplProduct (i12HSBadBulkUTerms i)
        (i12HSBadHplSumTerms (n - i + 1) fun j =>
          i12HSBadHplScale (2 ^ j) (i12HSBadBulkCoreTerms (n - i - j))))

theorem i12HSBadBulkDensityTerms_eval {n : ℕ} (hn : n < 4) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkDensityTerms n) x = i12HSBadBulkScaleDensity n x := by
  have hq : i12HSBadKUnit x = (1 - x) * (1 + x) := by unfold i12HSBadKUnit; ring
  have hR : (⟨8, 0, 0, 0, -3, -2, -2, []⟩ : I12HSBadHplTerm).eval x =
      i12HSBadBulkRational x := by
    simp [I12HSBadHplTerm.eval, I12HSBadHplTerm.constant, i12HSBadBulkRational,
      hq, mul_pow, div_eq_mul_inv]
    ring
  rw [i12HSBadBulkDensityTerms, i12HSBadHplEval_product _ _ hx, i12HSBadHplEval_single, hR,
    i12HSBadHplEval_sumTerms, i12HSBadBulkScaleDensity]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [i12HSBadHplEval_product _ _ hx, i12HSBadBulkUTerms_eval i hx, i12HSBadHplEval_sumTerms]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [i12HSBadHplEval_scale, Rat.cast_pow, Rat.cast_ofNat,
    i12HSBadBulkCoreTerms_eval (show n - i - j < 4 by omega) hx]

end QED.ThreeLoopD
