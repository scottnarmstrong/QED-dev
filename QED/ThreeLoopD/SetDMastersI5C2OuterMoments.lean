/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterInverse
public import QED.ThreeLoopD.SetDMastersI5C2OuterAlg
import QED.ThreeLoopD.SetDMastersI5C2TriPrim

/-!
# Outer word expansions of the triangle moments

Substitute the two endpoints into the closed primitives of the
triangle log moments. The factored arguments and inversion rules
turn the resulting expressions into computable rational word sums.
-/

public section

open Set Real QED.Polylog

namespace QED.ThreeLoopD

open I5C2OuterArgument I5C2OuterFactor I5C2OuterTerm

/-- Shuffle square of an outer word sum. -/
@[expose] def i5C2WordSquare (L : List I5C2OuterTerm) : List I5C2OuterTerm := mul L L

/-- Shuffle cube of an outer word sum. -/
@[expose] def i5C2WordCube (L : List I5C2OuterTerm) : List I5C2OuterTerm := mul (mul L L) L

/-- The constant shift of the inner logarithm after the outer substitution. -/
@[expose] def i5C2OuterShiftWords : List I5C2OuterTerm :=
  exactLog [(.y, 2), (.p, -1)] ++ scale (-4) (complementLog .r) ++ scale 3 (argLog .r)

/-- Rational words for the square-log primitive. -/
@[expose] def i5C2OuterSquareFWords (a : I5C2OuterArgument) : List I5C2OuterTerm :=
  mul (i5C2WordSquare (argLog a)) (complementLog a) ++
    scale 2 (mul (argLog a) (words2 a)) ++ scale (-2) (words3 a)

/-- Rational words for the square-log reciprocal primitive. -/
@[expose] def i5C2OuterSquarePWords (a : I5C2OuterArgument) : List I5C2OuterTerm :=
  i5C2OuterSquareFWords a ++ scale (-1 / 3) (i5C2WordCube (argLog a))

/-- Rational words for the square-log ratio primitive. -/
@[expose] def i5C2OuterSquareRWords : List I5C2OuterTerm :=
  i5C2OuterSquareFWords .w ++
    scale (-1) (mul (i5C2WordSquare (argLog .w)) (exactLog [(.d, 1), (.p, -1), (.v, -2)])) ++
    scale (-2) (mul (argLog .w) (inverseWords2 .invWRatio)) ++
    scale 2 (inverseWords3 .invWRatio)

/-- The unshifted first primitive at the upper endpoint. -/
@[expose] def i5C2OuterWeightTopWords : List I5C2OuterTerm :=
  const (-1) [.zetaTwo] ++ scale (-3) (inverseWords2 .r)

/-- The unshifted first primitive at the lower endpoint. -/
@[expose] def i5C2OuterWeightCutWords : List I5C2OuterTerm :=
  scale (-1) (words2 .cut) ++ scale (-3) (words2 .cutRatio) ++
    scale (-1) (i5C2WordSquare (argLog .cut))

/-- The first log moment as a rational outer word sum. -/
@[expose] def outerMoment1Words : List I5C2OuterTerm :=
  i5C2OuterWeightTopWords ++
    scale (-1) (mul i5C2OuterShiftWords (argLog .cut) ++ i5C2OuterWeightCutWords)

/-- The second triangle primitive at the upper endpoint. -/
@[expose] def i5C2OuterSquareTopWords : List I5C2OuterTerm :=
  scale 2 (mul i5C2OuterShiftWords i5C2OuterWeightTopWords) ++
    scale 12 (i5C2OuterSquarePWords .zTop) ++ const (-4) [.zetaThree] ++
    scale (-12) (inverseWords3 .r)

/-- The second triangle primitive at the lower endpoint. -/
@[expose] def i5C2OuterSquareCutWords : List I5C2OuterTerm :=
  mul (i5C2WordSquare i5C2OuterShiftWords) (argLog .cut) ++
    scale 2 (mul i5C2OuterShiftWords i5C2OuterWeightCutWords) ++
    scale 4 (i5C2OuterSquareFWords .oneSubCut) ++ scale 12 (i5C2OuterSquarePWords .z) ++
    scale (-3) i5C2OuterSquareRWords ++ scale (4 / 3) (i5C2WordCube (argLog .cut)) ++
    scale 4 (mul (argLog .cut) (words2 .cut)) ++ scale (-4) (words3 .cut) ++
    scale 12 (mul (argLog .cut) (words2 .cutRatio)) ++ scale (-12) (words3 .cutRatio)

/-- The second log moment as a rational outer word sum. -/
@[expose] def outerMoment2Words : List I5C2OuterTerm :=
  i5C2OuterSquareTopWords ++ scale (-1) i5C2OuterSquareCutWords

private theorem eval_outerShiftWords {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    eval s v i5C2OuterShiftWords =
      ((log ((1 - s ^ 2) ^ 2 / s ^ 2) - 4 * log (1 + s ^ 2 * v ^ 2) +
        3 * log (s ^ 2 * v ^ 2) : ℝ) : ℂ) := by
  simp only [i5C2OuterShiftWords, eval_append, eval_scale, eval_complementLog hs hv,
    eval_argLog hs hv, exactLog_eq hs hv, negative, ite_true, arg]
  have he : factorProduct s v [(.y, 2), (.p, -1)] = (1 - s ^ 2) ^ 2 / s ^ 2 := by
    norm_num [factorProduct, value, div_eq_mul_inv]
  rw [he]
  push_cast
  norm_num
  ring

private theorem eval_outerSquareFWords {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    {a : I5C2OuterArgument} (ha : negative a = false) :
    eval s v (i5C2OuterSquareFWords a) = (i5C2TriSquareF (arg s v a) : ℂ) := by
  simp only [i5C2OuterSquareFWords, i5C2WordSquare, eval_append, eval_mul hs hv, eval_scale,
    eval_argLog hs hv, eval_complementLog hs hv, ha, Bool.false_eq_true, ite_false,
    ← polylog2_eq_words2 hs hv a, ← polylog3_eq_words3 hs hv a, polylog2, polylog3,
    i5C2TriSquareF]
  push_cast
  norm_num
  ring

private theorem eval_outerSquarePWords {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    {a : I5C2OuterArgument} (ha : negative a = false) :
    eval s v (i5C2OuterSquarePWords a) = (i5C2TriSquareP (arg s v a) : ℂ) := by
  simp only [i5C2OuterSquarePWords, eval_append, eval_outerSquareFWords hs hv ha, eval_scale,
    i5C2WordCube, eval_mul hs hv, eval_argLog hs hv, i5C2TriSquareP]
  push_cast
  norm_num
  ring

private theorem eval_logOneAddWRatio {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    eval s v (exactLog [(.d, 1), (.p, -1), (.v, -2)]) =
      (log (1 + (1 / (s ^ 2 * v ^ 2)) * arg s v .w) : ℂ) := by
  rw [exactLog_eq hs hv]
  congr 2
  have hr : s ^ 2 * v ^ 2 ≠ 0 := (arg_pos hs hv .r).ne'
  have hs0 := hs.1
  have hv0 := hv.1
  norm_num [factorProduct, value, arg, zpow_neg, div_eq_mul_inv]
  field_simp [hr]
  ring

private theorem inverse_invWRatio_eq (s v : ℝ) :
    (arg s v .invWRatio)⁻¹ = (1 / (s ^ 2 * v ^ 2)) * arg s v .w := by
  change (s ^ 2 * v ^ 2 / ((1 - v) * (1 + s ^ 2 * v)))⁻¹ =
    (1 / (s ^ 2 * v ^ 2)) * ((1 - v) * (1 + s ^ 2 * v))
  rw [inv_div, one_div, div_eq_mul_inv, mul_comm]

private theorem eval_outerSquareRWords {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    eval s v i5C2OuterSquareRWords =
      (i5C2TriSquareR (1 / (s ^ 2 * v ^ 2)) (arg s v .w) : ℂ) := by
  simp only [i5C2OuterSquareRWords, eval_append, eval_outerSquareFWords hs hv
    (rfl : negative .w = false), eval_scale, eval_mul hs hv, i5C2WordSquare, eval_argLog hs hv,
    eval_logOneAddWRatio hs hv, eval_inverseWords2 hs hv (rfl : negative .invWRatio = true),
    eval_inverseWords3 hs hv (rfl : negative .invWRatio = true), inverse_invWRatio_eq s v,
    i5C2TriSquareR]
  push_cast
  norm_num
  ring

private theorem ratio_eq {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    arg s v .cutRatio = 1 / (s ^ 2 * v ^ 2) * i5C2OuterCut s v := by
  have hs0 := hs.1
  have hv0 := hv.1
  have hd : 1 - v + s ^ 2 * v ≠ 0 := (value_pos hs hv .d).ne'
  simp only [arg, i5C2OuterCut]
  field_simp [hd]

private theorem z_eq {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    1 / (1 + (1 / (s ^ 2 * v ^ 2)) * i5C2OuterCut s v) = arg s v .z := by
  rw [← ratio_eq hs hv]
  have hd : 1 - v + s ^ 2 * v ≠ 0 := (value_pos hs hv .d).ne'
  have he : 1 + arg s v .cutRatio = (1 + s ^ 2 * v ^ 2) / (1 - v + s ^ 2 * v) := by
    have hc := complement_eq_factorProduct hs hv .cutRatio
    simpa [negative, complementFactors, factorProduct, value, div_eq_mul_inv] using hc
  rw [he, one_div_div]
  rfl

private theorem zTop_eq {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    1 / (1 + 1 / (s ^ 2 * v ^ 2)) = arg s v .zTop := by
  have hr : s ^ 2 * v ^ 2 ≠ 0 := (arg_pos hs hv .r).ne'
  have he : 1 + 1 / (s ^ 2 * v ^ 2) = (1 + s ^ 2 * v ^ 2) / (s ^ 2 * v ^ 2) := by
    rw [add_div, div_self hr, add_comm]
  rw [arg, he, one_div_div]

private theorem w_eq {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    (1 - i5C2OuterCut s v) / (1 + (1 / (s ^ 2 * v ^ 2)) * i5C2OuterCut s v) =
      arg s v .w := by
  rw [div_eq_mul_one_div, z_eq hs hv]
  have hd : 1 - v + s ^ 2 * v ≠ 0 := (value_pos hs hv .d).ne'
  have hL : 1 + s ^ 2 * v ^ 2 ≠ 0 := (value_pos hs hv .ell).ne'
  simp only [arg, i5C2OuterCut]
  field_simp [hd, hL]
  ring

private theorem eval_outerWeightTopWords {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    eval s v i5C2OuterWeightTopWords = (i5C2WeightPrim1 (1 / (s ^ 2 * v ^ 2)) 1 : ℂ) := by
  simp only [i5C2OuterWeightTopWords, eval_append, eval_scale, eval_const,
    eval_inverseWords2 hs hv (rfl : negative .r = true), arg,
    I5C2OuterScalar.value, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, i5C2WeightPrim1, Li₂_one, log_one, zero_pow two_ne_zero, sub_zero, one_div]
  push_cast
  norm_num
  ring

private theorem eval_outerWeightCutWords {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    eval s v i5C2OuterWeightCutWords =
      (i5C2WeightPrim1 (1 / (s ^ 2 * v ^ 2)) (i5C2OuterCut s v) : ℂ) := by
  simp only [i5C2OuterWeightCutWords, eval_append, eval_scale, i5C2WordSquare, eval_mul hs hv,
    eval_argLog hs hv, ← polylog2_eq_words2 hs hv .cut, ← polylog2_eq_words2 hs hv .cutRatio,
    polylog2, negative, Bool.false_eq_true,
    ratio_eq hs hv, show arg s v .cut = i5C2OuterCut s v from rfl, i5C2WeightPrim1]
  push_cast
  norm_num
  ring

theorem eval_outerMoment1Words {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    eval s v outerMoment1Words = (i5C2OuterMoment s v 1 : ℂ) := by
  simp only [outerMoment1Words, eval_append, eval_scale, eval_mul hs hv,
    eval_outerWeightTopWords hs hv, eval_outerWeightCutWords hs hv, eval_outerShiftWords hs hv,
    eval_argLog hs hv, show arg s v .cut = i5C2OuterCut s v from rfl,
    i5C2OuterMoment, ite_true, i5C2TriMom1Prim, log_one, mul_zero, zero_add]
  push_cast
  norm_num
  ring

private theorem eval_outerSquareTopWords {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    let r := s ^ 2 * v ^ 2
    let C := log ((1 - s ^ 2) ^ 2 / s ^ 2) - 4 * log (1 + r) + 3 * log r
    eval s v i5C2OuterSquareTopWords = (i5C2TriMom2Prim (1 / r) C 1 : ℂ) := by
  dsimp only
  simp only [i5C2OuterSquareTopWords, eval_append, eval_scale, eval_mul hs hv,
    eval_outerShiftWords hs hv, eval_outerWeightTopWords hs hv, eval_outerSquarePWords hs hv
      (rfl : negative .zTop = false), eval_const, I5C2OuterScalar.value,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    eval_inverseWords3 hs hv (rfl : negative .r = true),
    show arg s v .r = s ^ 2 * v ^ 2 from rfl, i5C2TriMom2Prim]
  rw [zTop_eq hs hv]
  have hz : i5C2TriSquareF 0 = 0 := by simp [i5C2TriSquareF]
  have hR : i5C2TriSquareR (1 / (s ^ 2 * v ^ 2)) 0 = 0 := by
    simp [i5C2TriSquareR, hz, i5C2NegLi3_zero]
  simp only [sub_self, zero_div, hz, log_one, zero_pow (by decide : (3 : ℕ) ≠ 0),
    zero_mul, mul_zero, zero_add, add_zero, neg_zero, Li₃_one]
  rw [hR]
  simp only [one_div]
  push_cast
  norm_num
  ring

private theorem eval_outerSquareCutWords {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    let r := s ^ 2 * v ^ 2
    let C := log ((1 - s ^ 2) ^ 2 / s ^ 2) - 4 * log (1 + r) + 3 * log r
    eval s v i5C2OuterSquareCutWords = (i5C2TriMom2Prim (1 / r) C (i5C2OuterCut s v) : ℂ) := by
  dsimp only
  simp only [i5C2OuterSquareCutWords, eval_append, eval_scale, eval_mul hs hv,
    i5C2WordSquare, i5C2WordCube,
    eval_outerShiftWords hs hv, eval_outerWeightCutWords hs hv, eval_argLog hs hv,
    eval_outerSquareFWords hs hv (rfl : negative .oneSubCut = false),
    eval_outerSquarePWords hs hv (rfl : negative .z = false), eval_outerSquareRWords hs hv,
    ← polylog2_eq_words2 hs hv .cut, ← polylog3_eq_words3 hs hv .cut,
    ← polylog2_eq_words2 hs hv .cutRatio, ← polylog3_eq_words3 hs hv .cutRatio,
    polylog2, polylog3, negative, Bool.false_eq_true, ratio_eq hs hv,
    show arg s v .cut = i5C2OuterCut s v from rfl,
    show arg s v .oneSubCut = 1 - i5C2OuterCut s v from rfl,
    i5C2TriMom2Prim, z_eq hs hv, w_eq hs hv]
  push_cast
  norm_num
  ring

theorem eval_outerMoment2Words {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    eval s v outerMoment2Words = (i5C2OuterMoment s v 2 : ℂ) := by
  simp only [outerMoment2Words, eval_append, eval_scale, eval_outerSquareTopWords hs hv,
    eval_outerSquareCutWords hs hv, i5C2OuterMoment, show (2 : ℕ) ≠ 1 by decide, ite_false]
  push_cast
  norm_num
  ring

end QED.ThreeLoopD
