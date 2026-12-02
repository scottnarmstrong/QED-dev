/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterEndpointWords
public import QED.ThreeLoopD.SetDMastersI5C2TensorCertificate

/-!
# Arithmetic certificate composition

Each finite certificate compares two rational word sums through a
normalized difference. Evaluations add under concatenation, so
the input may be split into bounded chunks.
-/

public section

namespace QED.ThreeLoopD

/-- Reverse every rational weight in a finite word sum. -/
@[expose] def i5C2NegTerms {α : Type} (L : List (ℚ × α)) : List (ℚ × α) :=
  L.map (fun p => (-p.1, p.2))

theorem i5C2_evalSum_negTerms {α : Type} (F : α → ℂ) (L : List (ℚ × α)) :
    i5C2EvalSum F (i5C2NegTerms L) = -i5C2EvalSum F L := by
  induction L with
  | nil => simp [i5C2EvalSum, i5C2NegTerms]
  | cons p L ih =>
    simp only [i5C2EvalSum, i5C2NegTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Rat.cast_neg, neg_mul, neg_add]

theorem i5C2_evalOuterAt_append (s : ℝ) (G : List I5C2Pole → ℂ) (L M : List I5C2OuterTerm) :
    i5C2EvalOuterAt s G (L ++ M) = i5C2EvalOuterAt s G L + i5C2EvalOuterAt s G M :=
  i5C2_evalSum_append _ L M

theorem i5C2_evalOuterAt_eq_of_norm_diff (L M : List I5C2OuterTerm)
    (h : i5C2NormalizeOuter (L ++ i5C2NegTerms M) = []) (s : ℝ) (G : List I5C2Pole → ℂ) :
    i5C2EvalOuterAt s G L = i5C2EvalOuterAt s G M := by
  have he := i5C2_evalOuterAt_normalize s G (L ++ i5C2NegTerms M)
  rw [h] at he
  unfold i5C2EvalOuterAt at *
  rw [i5C2_evalSum_append, i5C2_evalSum_negTerms, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he.symm

theorem i5C2_evalOuterAt_eq_of_split (L A B : List I5C2OuterTerm) (k : ℕ)
    (s : ℝ) (G : List I5C2Pole → ℂ)
    (hA : i5C2EvalOuterAt s G (L.take k) = i5C2EvalOuterAt s G A)
    (hB : i5C2EvalOuterAt s G (L.drop k) = i5C2EvalOuterAt s G B) :
    i5C2EvalOuterAt s G L = i5C2EvalOuterAt s G (A ++ B) := by
  calc
    _ = i5C2EvalOuterAt s G (L.take k ++ L.drop k) :=
      congrArg (i5C2EvalOuterAt s G) (List.take_append_drop k L).symm
    _ = _ := by rw [i5C2_evalOuterAt_append, i5C2_evalOuterAt_append, hA, hB]

/-- Expand only one of the five outer primitive groups. -/
@[expose] def i5C2OuterRawGroup (i : ℕ) : List I5C2OuterTerm :=
  let p := i5C2OuterGroups[i]?.getD ([], [])
  I5C2OuterTerm.prepend p.1 p.2

theorem i5C2OuterPrimitiveWords_eq_groups :
    i5C2OuterPrimitiveWords = i5C2OuterRawGroup 0 ++ i5C2OuterRawGroup 1 ++
      i5C2OuterRawGroup 2 ++ i5C2OuterRawGroup 3 ++ i5C2OuterRawGroup 4 := by
  simp only [i5C2OuterRawGroup, i5C2OuterPrimitiveWords, i5C2OuterGroups,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.append_assoc]

/-- Decode the nonzero digits of a bounded word code. -/
@[expose] def i5C2DecodeWord {α : Type} (base : ℕ) (digit : ℕ → α) :
    ℕ → ℕ → List α
  | 0, _ | _, 0 => []
  | k + 1, n + 1 => digit ((n + 1) % base - 1) :: i5C2DecodeWord base digit k ((n + 1) / base)

/-- Decode the scalar labels in a rational coefficient. -/
@[expose] def i5C2DecodeScalars (code : ℕ) : List I5C2OuterScalar :=
  let labels : List I5C2OuterScalar :=
    [.logP, .logY, .logOneAddP, .negLi2P, .logTwo, .zetaTwo, .zetaThree, .residueRatio]
  i5C2DecodeWord 9 (fun i => labels[i]?.getD .logP) 5 code

/-- Decode an outer pole word. -/
@[expose] def i5C2DecodePoles (code : ℕ) : List I5C2Pole :=
  let letters : List I5C2Pole := [.zero, .one, .aboveOne, .negInv, .negSubInv, .posImag, .negImag]
  i5C2DecodeWord 8 (fun i => letters[i]?.getD .zero) 5 code

/-- Decode a radial kernel word. -/
@[expose] def i5C2DecodeScale (code : ℕ) : List I5C2ScaleLetter :=
  let letters := I5C2TensorTerm.scaleAlphabet
  i5C2DecodeWord 8 (fun i => letters[i]?.getD .zero) 5 code

/-- Read the compact rational data for an outer word sum. -/
@[expose] def i5C2DecodeOuterTable (L : List (ℚ × ℕ × ℕ)) : List I5C2OuterTerm :=
  L.map fun p => (p.1, i5C2DecodeScalars p.2.1, i5C2DecodePoles p.2.2)

/-- Read the compact rational data for a tensor word sum. -/
@[expose] def i5C2DecodeTensorTable (L : List (ℚ × ℕ × ℕ × ℕ)) : List I5C2TensorTerm :=
  L.map fun p => (p.1, i5C2DecodeScalars p.2.1, i5C2DecodeScale p.2.2.1,
    i5C2DecodePoles p.2.2.2)

namespace I5C2TensorTerm

private theorem eval_neg (ρ : ℂ) (s : ℝ) (L : List I5C2TensorTerm) :
    eval ρ s (i5C2NegTerms L) = -eval ρ s L := by
  induction L with
  | nil => simp [eval, i5C2NegTerms]
  | cons p L ih =>
    simp only [eval, i5C2NegTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [termValue, coefficient, Rat.cast_neg, neg_mul, neg_add]

theorem eval_eq_of_norm_diff (L M : List I5C2TensorTerm)
    (h : normalize (L ++ i5C2NegTerms M) = []) (ρ : ℂ) (s : ℝ) :
    eval ρ s L = eval ρ s M := by
  have he := eval_normalize ρ s (L ++ i5C2NegTerms M)
  rw [h, eval_append, eval_neg, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he.symm

end I5C2TensorTerm

end QED.ThreeLoopD
