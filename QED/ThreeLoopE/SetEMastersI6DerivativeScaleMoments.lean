/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeScaleLogs

/-!
# Word expressions for the bounded logarithmic moments

The stored pair represents the constant and linear terms in the scale.
Keeping the linear factor separate allows the two rational scale
differentials to be applied directly.
-/

public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

open I6MovingLetter (zero one negShare negInvShare)
open I6PeriodExpr

/-- Two word expressions for a function affine in the explicit scale factor. -/
abbrev I6AffineExpr := I6PeriodExpr × I6PeriodExpr

namespace I6AffineExpr

/-- Evaluate the coefficients and multiply the linear coefficient by the scale. -/
@[expose] noncomputable def atScale (s t : ℝ) (P : I6AffineExpr) : ℝ :=
  value (i6ShareOfOdds s) s t P.1 + i6ScaleOfUnit t * value (i6ShareOfOdds s) s t P.2

/-- Add two affine expressions. -/
@[expose] def plus (P Q : I6AffineExpr) : I6AffineExpr :=
  (P.1 ++ Q.1, P.2 ++ Q.2)

/-- Scale an affine expression by a rational constant. -/
@[expose] def smul (c : ℚ) (P : I6AffineExpr) : I6AffineExpr :=
  (scale c P.1, scale c P.2)

/-- Multiply the affine expression by a word expression. -/
@[expose] def weight (R : I6PeriodExpr) (P : I6AffineExpr) : I6AffineExpr :=
  (multiply R P.1, multiply R P.2)

theorem atScale_plus (s t : ℝ) (P Q : I6AffineExpr) :
    atScale s t (plus P Q) = atScale s t P + atScale s t Q := by
  simp only [atScale, plus, value_append]
  ring

theorem atScale_smul (s t : ℝ) (c : ℚ) (P : I6AffineExpr) :
    atScale s t (smul c P) = (c : ℝ) * atScale s t P := by
  simp only [atScale, smul, value_scale]
  ring

theorem atScale_weight {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (R : I6PeriodExpr) (P : I6AffineExpr) :
    atScale s t (weight R P) = value (i6ShareOfOdds s) s t R * atScale s t P := by
  simp only [atScale, weight, value_multiply hs ht]
  ring

end I6AffineExpr

open I6AffineExpr

/-- The constant term 1 in the period algebra. -/
@[expose] def i6PeriodOne : I6PeriodExpr := [⟨1, 0, [], [], []⟩]

theorem i6_value_periodOne (r s t : ℝ) : value r s t i6PeriodOne = 1 := by
  simp [i6PeriodOne, value, I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient, i6MovingHPL]

/-- Multiplication by one of the four physical shifts. -/
@[expose] def i6WeightShift (a : I6MovingLetter) (P : I6PeriodExpr) : I6PeriodExpr :=
  match a with
  | zero => []
  | one => P
  | negShare => timesShare P
  | negInvShare => P ++ scale (-1) (timesShare P)

theorem i6_value_weightShift (r s t : ℝ) (a : I6MovingLetter) (P : I6PeriodExpr) :
    value r s t (i6WeightShift a P) = i6ScaleShift r a * value r s t P := by
  cases a with
  | zero => simp [i6WeightShift, i6ScaleShift, value]
  | one => simp [i6WeightShift, i6ScaleShift]
  | negShare => exact value_timesShare r s t P
  | negInvShare =>
    simp only [i6WeightShift, i6ScaleShift, value_append, value_scale, value_timesShare,
      Rat.cast_neg, Rat.cast_one]
    ring

/-- Multiply by the scale plus one shift. -/
@[expose] def i6AffineShift (a : I6MovingLetter) (P : I6PeriodExpr) : I6AffineExpr :=
  (i6WeightShift a P, P)

theorem i6_atScale_affineShift (s t : ℝ) (a : I6MovingLetter) (P : I6PeriodExpr) :
    atScale s t (i6AffineShift a P) =
      (i6ScaleOfUnit t + i6ScaleShift (i6ShareOfOdds s) a) * value (i6ShareOfOdds s) s t P := by
  simp only [atScale, i6AffineShift, i6_value_weightShift]
  ring

/-- The elementary logarithm primitive as two word expressions. -/
@[expose] def i6ScaleLogPrim (a : I6MovingLetter) : I6AffineExpr :=
  i6AffineShift a (i6ScaleLog a ++ scale (-1) i6PeriodOne)

/-- The elementary logarithm primitive at scale zero. -/
@[expose] def i6ScaleLogPrim0 (a : I6MovingLetter) : I6PeriodExpr :=
  i6WeightShift a (i6ScaleLog0 a ++ scale (-1) i6PeriodOne)

theorem i6_atScale_logPrim {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a : I6MovingLetter) :
    atScale s t (i6ScaleLogPrim a) =
      i6LinearLogPrim (i6ScaleOfUnit t + i6ScaleShift (i6ShareOfOdds s) a) := by
  simp [i6ScaleLogPrim, i6_atScale_affineShift, value_append, value_scale, i6_value_periodOne,
    i6_value_scaleLog hs ht, i6LinearLogPrim, sub_eq_add_neg]

theorem i6_value_logPrim0 {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (a : I6MovingLetter) :
    value (i6ShareOfOdds s) s t (i6ScaleLogPrim0 a) =
      i6LinearLogPrim (i6ScaleShift (i6ShareOfOdds s) a) := by
  simp [i6ScaleLogPrim0, i6_value_weightShift, value_append, value_scale, i6_value_periodOne,
    i6_value_scaleLog0 hs, i6LinearLogPrim, sub_eq_add_neg]

/-- The equal-shift log-square moment. -/
@[expose] def i6ScaleSquare (a : I6MovingLetter) : I6AffineExpr :=
  let poly (L : I6PeriodExpr) := multiply L L ++ scale (-2) L ++ scale 2 i6PeriodOne
  plus (i6AffineShift a (poly (i6ScaleLog a)))
    (scale (-1) (i6WeightShift a (poly (i6ScaleLog0 a))), [])

private theorem i6_affine_zeroSecond (s t : ℝ) (P : I6PeriodExpr) :
    atScale s t (P, []) = value (i6ShareOfOdds s) s t P := by simp [atScale, value]

theorem i6_atScale_square {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a : I6MovingLetter) :
    atScale s t (i6ScaleSquare a) =
      i6ZLogPairMoment (i6ScaleShift (i6ShareOfOdds s) a)
        (i6ScaleShift (i6ShareOfOdds s) a) (i6ScaleOfUnit t) := by
  simp only [i6ScaleSquare, atScale_plus, i6_atScale_affineShift, i6_affine_zeroSecond,
    i6_value_weightShift, value_append, value_scale, value_multiply hs ht, i6_value_periodOne,
    i6_value_scaleLog hs ht, i6_value_scaleLog0 hs, i6ZLogPairMoment, ite_true, i6LinearLogSqPrim]
  push_cast
  ring

/-- The different-shift moment with the larger shift first. -/
@[expose] def i6ScaleCross (a b : I6MovingLetter) : I6AffineExpr :=
  let D := i6ScalePrefix a (i6ScaleLog b)
  let C := i6AffineShift b (multiply (i6ScaleLog b) (i6ScaleLog a))
  let C0 := i6WeightShift b (multiply (i6ScaleLog0 b) (i6ScaleLog0 a))
  plus (plus (plus C (smul (-1) (i6ScaleLogPrim a))) (smul (-1) (i6ScaleLogPrim b)))
    (scale (-1) C0 ++ i6ScaleLogPrim0 a ++ i6ScaleLogPrim0 b ++
      i6WeightShift a D ++ scale (-1) (i6WeightShift b D), [])

theorem i6_atScale_cross {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    {a b : I6MovingLetter}
    (hba : i6ScaleShift (i6ShareOfOdds s) b < i6ScaleShift (i6ShareOfOdds s) a) :
    atScale s t (i6ScaleCross a b) =
      i6ZLogPairMoment (i6ScaleShift (i6ShareOfOdds s) a)
        (i6ScaleShift (i6ShareOfOdds s) b) (i6ScaleOfUnit t) := by
  have hb := i6_scaleShift_nonneg (i6_shareOfOdds_mem hs) b
  have ha : a ≠ zero := by
    rintro rfl
    exact (not_lt_of_ge hb) hba
  rw [i6_integral_affineCross hb hba (i6_scaleOfUnit_pos ht)]
  simp only [i6ScaleCross, atScale_plus, atScale_smul, i6_atScale_affineShift,
    i6_affine_zeroSecond, i6_atScale_logPrim hs ht, i6_value_logPrim0 hs,
    value_scale, value_append, value_multiply hs ht, i6_value_weightShift,
    i6_value_scaleLog hs ht, i6_value_scaleLog0 hs, i6_value_scaleLogDiv hs ht _ ha,
    i6AffineCross, zero_add]
  push_cast
  ring

end QED.ThreeLoopE
