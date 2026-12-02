/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkDensity
public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplAlgebra
import QED.Polylog.HPLLowWeight

/-!
# Set (d), master I₁₂: elementary HPL data for the bulk Taylor density

The logarithmic slopes, the hypergeometric coefficients, and the two
central HPL recursions are expressed as lists of rational HPL monomials.
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL QED.Polylog.ParamHPL

namespace QED.ThreeLoopD

open Letter

/-- Scalar multiplication of an HPL sum by a rational constant. -/
@[expose] def i12HSBadHplScale (a : ℚ) (ts : List I12HSBadHplTerm) : List I12HSBadHplTerm :=
  ts.map fun m => {m with coeff := a * m.coeff}

theorem i12HSBadHplEval_scale (a : ℚ) (ts : List I12HSBadHplTerm) (x : ℝ) :
    i12HSBadHplEval (i12HSBadHplScale a ts) x = (a : ℝ) * i12HSBadHplEval ts x := by
  induction ts with
  | nil => simp [i12HSBadHplScale, i12HSBadHplEval]
  | cons m ts ih =>
    simp only [i12HSBadHplEval, i12HSBadHplScale, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [I12HSBadHplTerm.eval, I12HSBadHplTerm.constant, Rat.cast_mul]
    ring

private theorem i12HSBadBulk_log_unit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    log (i12HSBadKUnit x) = hpl [negOne] x - hpl [one] x := by
  have he : i12HSBadKUnit x = (1 + x) * (1 - x) := by unfold i12HSBadKUnit; ring
  rw [he, log_mul (by linarith [hx.1]) (sub_pos.mpr hx.2).ne', hpl_negOne hx, hpl_one hx]
  ring

/-- HPL list of the logarithmic slope of the unit factor. -/
@[expose] def i12HSBadBulkUnitSlopeTerms : List I12HSBadHplTerm :=
  [⟨-3, 0, 0, 0, 0, 0, 0, [negOne]⟩, ⟨3, 0, 0, 0, 0, 0, 0, [one]⟩]

/-- HPL list of the logarithmic slope of the central contribution. -/
@[expose] def i12HSBadBulkPlusSlopeTerms : List I12HSBadHplTerm :=
  [⟨2, 1, 0, 0, 0, 0, 0, []⟩, ⟨2, 0, 0, 0, 0, 0, 0, [negOne]⟩,
    ⟨-2, 0, 0, 0, 0, 0, 0, [one]⟩, ⟨2, 0, 0, 0, 0, 0, 0, [zero]⟩]

/-- HPL list of the logarithmic slope of the noncentral contribution. -/
@[expose] def i12HSBadBulkMinusSlopeTerms : List I12HSBadHplTerm :=
  [⟨-4, 1, 0, 0, 0, 0, 0, []⟩, ⟨2, 0, 0, 0, 0, 0, 0, [negOne]⟩,
    ⟨-2, 0, 0, 0, 0, 0, 0, [one]⟩, ⟨-4, 0, 0, 0, 0, 0, 0, [zero]⟩]

theorem i12HSBadBulkUnitSlopeTerms_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval i12HSBadBulkUnitSlopeTerms x = i12HSBadBulkUnitSlope x := by
  simp [i12HSBadHplEval, i12HSBadBulkUnitSlopeTerms, I12HSBadHplTerm.eval,
    I12HSBadHplTerm.constant, i12HSBadBulkUnitSlope, i12HSBadBulk_log_unit hx]
  ring

theorem i12HSBadBulkPlusSlopeTerms_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval i12HSBadBulkPlusSlopeTerms x = i12HSBadBulkPlusSlope x := by
  simp [i12HSBadHplEval, i12HSBadBulkPlusSlopeTerms, I12HSBadHplTerm.eval,
    I12HSBadHplTerm.constant, i12HSBadBulkPlusSlope, i12HSBadBulkSlope,
    i12HSBadBulk_log_unit hx, hpl_zero]
  ring

theorem i12HSBadBulkMinusSlopeTerms_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval i12HSBadBulkMinusSlopeTerms x = i12HSBadBulkMinusSlope x := by
  simp [i12HSBadHplEval, i12HSBadBulkMinusSlopeTerms, I12HSBadHplTerm.eval,
    I12HSBadHplTerm.constant, i12HSBadBulkMinusSlope, i12HSBadBulkSlope,
    i12HSBadBulk_log_unit hx, hpl_zero]
  ring

/-- Scalar polynomials of the bulk numerator as rational HPL monomials. -/
@[expose] def i12HSBadBulkPTerms : ℕ → List I12HSBadHplTerm
  | 0 => [⟨1 / 2, 0, 0, 0, 0, 1, 1, []⟩, ⟨3 / 2, 0, 0, 0, 2, 1, 1, []⟩]
  | 1 => [⟨-2, 0, 0, 0, 0, 1, 1, []⟩, ⟨-2, 0, 0, 0, 2, 1, 1, []⟩]
  | 2 => [⟨3 / 2, 0, 0, 0, 3, 0, 0, []⟩, ⟨-1 / 2, 0, 0, 0, 1, 0, 0, []⟩]
  | 3 => [⟨7, 0, 0, 0, 4, 0, 0, []⟩, ⟨-3, 0, 0, 0, 2, 0, 0, []⟩]
  | 4 => [⟨3, 0, 0, 0, 2, 1, 1, []⟩]
  | 5 => [⟨-6, 0, 0, 0, 2, 1, 1, []⟩]
  | _ => []

theorem i12HSBadBulkPTerms_eval (j : ℕ) (x : ℝ) :
    i12HSBadHplEval (i12HSBadBulkPTerms j) x = i12HSBadBulkP x j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp [i12HSBadBulkPTerms, i12HSBadHplEval, I12HSBadHplTerm.eval,
      I12HSBadHplTerm.constant, i12HSBadBulkP, i12HSBadKUnit]
    ring
  | j + 6 => rfl

private abbrev I12HSBadRationalWords := List (ℚ × List Letter)

private def i12HSBad_bulkWordScale (r : ℚ) (ts : I12HSBadRationalWords) :
    I12HSBadRationalWords :=
  ts.map fun p => (r * p.1, p.2)

private def i12HSBad_bulkPrepend (a : Letter) (ts : I12HSBadRationalWords) :
    I12HSBadRationalWords :=
  ts.map fun p => (p.1, a :: p.2)

/-- Rational coefficient lists for the two central HPL recursions. -/
@[expose] def i12HSBadBulkWordsQ : ℕ → List (ℚ × List Letter) × List (ℚ × List Letter)
  | 0 => ([(1, [])], [])
  | n + 1 =>
    let F := (i12HSBadBulkWordsQ n).1
    let S := (i12HSBadBulkWordsQ n).2
    let sm := fun (r : ℚ) (ts : List (ℚ × List Letter)) => ts.map fun p => (r * p.1, p.2)
    let pr := fun (a : Letter) (ts : List (ℚ × List Letter)) =>
      ts.map fun p => (p.1, a :: p.2)
    (pr one (sm 3 F ++ sm (1 / 2) S) ++ pr negOne (sm (-3) F ++ sm (1 / 2) S),
      pr one (sm (-12) F ++ sm (-2) S) ++ pr negOne (sm (-12) F ++ sm 2 S) ++ pr zero (sm (-4) S))

private def i12HSBad_bulkWordCast (ts : I12HSBadRationalWords) : List (ℝ × List Letter) :=
  ts.map fun p => ((p.1 : ℝ), p.2)

private theorem i12HSBad_bulkWordCast_append (ts us : I12HSBadRationalWords) :
    i12HSBad_bulkWordCast (ts ++ us) = i12HSBad_bulkWordCast ts ++ i12HSBad_bulkWordCast us :=
  List.map_append

private theorem i12HSBad_bulkWordCast_scale (r : ℚ) (ts : I12HSBadRationalWords) :
    i12HSBad_bulkWordCast (i12HSBad_bulkWordScale r ts) =
      i12HSBadKScaleWords (r : ℝ) (i12HSBad_bulkWordCast ts) := by
  simp [i12HSBad_bulkWordCast, i12HSBad_bulkWordScale, i12HSBadKScaleWords, List.map_map,
    Function.comp_def, Rat.cast_mul]

private theorem i12HSBad_bulkWordCast_prepend (a : Letter) (ts : I12HSBadRationalWords) :
    i12HSBad_bulkWordCast (i12HSBad_bulkPrepend a ts) =
      prepend a (i12HSBad_bulkWordCast ts) := by
  simp [i12HSBad_bulkWordCast, i12HSBad_bulkPrepend, prepend, List.map_map, Function.comp_def]

private theorem i12HSBad_bulkWordsQ_cast (n : ℕ) :
    (i12HSBad_bulkWordCast (i12HSBadBulkWordsQ n).1,
      i12HSBad_bulkWordCast (i12HSBadBulkWordsQ n).2) = i12HSBadKWords n := by
  induction n with
  | zero => simp [i12HSBadBulkWordsQ, i12HSBadKWords, i12HSBad_bulkWordCast]
  | succ n ih =>
    rw [i12HSBadBulkWordsQ, i12HSBadKWords]
    change (i12HSBad_bulkWordCast (i12HSBad_bulkPrepend one
      (i12HSBad_bulkWordScale 3 _ ++ i12HSBad_bulkWordScale (1 / 2) _) ++
      i12HSBad_bulkPrepend negOne
        (i12HSBad_bulkWordScale (-3) _ ++ i12HSBad_bulkWordScale (1 / 2) _)),
      i12HSBad_bulkWordCast (i12HSBad_bulkPrepend one
        (i12HSBad_bulkWordScale (-12) _ ++ i12HSBad_bulkWordScale (-2) _) ++
        i12HSBad_bulkPrepend negOne
          (i12HSBad_bulkWordScale (-12) _ ++ i12HSBad_bulkWordScale 2 _) ++
        i12HSBad_bulkPrepend zero (i12HSBad_bulkWordScale (-4) _))) = _
    have hF := congrArg Prod.fst ih
    have hS := congrArg Prod.snd ih
    simp only at hF hS
    simp only [i12HSBad_bulkWordCast_append, i12HSBad_bulkWordCast_scale,
      i12HSBad_bulkWordCast_prepend, hF, hS, Rat.cast_ofNat, Rat.cast_div,
      Rat.cast_one, Rat.cast_neg]

/-- Convert a list of words with rational coefficients to HPL monomials. -/
@[expose] def i12HSBadBulkWordTerms (ts : List (ℚ × List Letter)) : List I12HSBadHplTerm :=
  ts.map fun p => ⟨p.1, 0, 0, 0, 0, 0, 0, p.2⟩

private theorem i12HSBadBulkWordTerms_eval (ts : I12HSBadRationalWords) (x : ℝ) :
    i12HSBadHplEval (i12HSBadBulkWordTerms ts) x = hplSum (i12HSBad_bulkWordCast ts) x := by
  simp [i12HSBadHplEval, i12HSBadBulkWordTerms, i12HSBad_bulkWordCast, hplSum, List.map_map,
    Function.comp_def, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant]

theorem i12HSBadBulkFWords_eval (n : ℕ) (x : ℝ) :
    i12HSBadHplEval (i12HSBadBulkWordTerms (i12HSBadBulkWordsQ n).1) x = i12HSBadKFCoeff n x := by
  rw [i12HSBadBulkWordTerms_eval, i12HSBadKFCoeff]
  exact congrArg (fun p : List (ℝ × List Letter) × List (ℝ × List Letter) => hplSum p.1 x)
    (i12HSBad_bulkWordsQ_cast n)

theorem i12HSBadBulkSWords_eval (n : ℕ) (x : ℝ) :
    i12HSBadHplEval (i12HSBadBulkWordTerms (i12HSBadBulkWordsQ n).2) x = i12HSBadKSCoeff n x := by
  rw [i12HSBadBulkWordTerms_eval, i12HSBadKSCoeff]
  exact congrArg (fun p : List (ℝ × List Letter) × List (ℝ × List Letter) => hplSum p.2 x)
    (i12HSBad_bulkWordsQ_cast n)

end QED.ThreeLoopD
