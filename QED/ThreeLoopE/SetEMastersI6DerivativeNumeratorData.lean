/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeScaleIntegral
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificateTools

/-!
# Collected coefficients of the compact scale numerator

The two affine coefficients are collected in rational arithmetic.
The small subexpressions are evaluated separately so each finite
equality can be checked by the kernel.
-/

public section

open Set

namespace QED.ThreeLoopE

open I6MovingLetter (zero one negShare negInvShare)
open I6PeriodExpr I6AffineExpr

private def i6NumeratorA : I6PeriodExpr := [
  ⟨8, 0, [zero], [zero], []⟩,
  ⟨-6, 0, [zero], [negInvShare], []⟩,
  ⟨12, 0, [negShare, zero], [], []⟩,
  ⟨16, 0, [zero, negShare], [], []⟩,
  ⟨-6, 0, [zero], [negShare], []⟩,
  ⟨-16, 0, [zero, zero], [], []⟩,
  ⟨2, 0, [], [zero, negInvShare], []⟩,
  ⟨-2, 0, [], [zero, negShare], []⟩,
  ⟨4, 0, [zero, one], [], []⟩,
  ⟨-2, 0, [], [], [[zero, one]]⟩]

private theorem i6_numerator_A :
    normalize (i6ScaleQ ++ multiply i6ScaleJ i6ScalePH) = i6NumeratorA := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6NumeratorB0 : I6PeriodExpr := [
  ⟨-1, 1, [], [negInvShare], []⟩,
  ⟨1, 0, [], [negInvShare], []⟩,
  ⟨1, 1, [], [negShare], []⟩]

private theorem i6_numerator_B0 :
    normalize i6ScaleLMoment.1 = i6NumeratorB0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6NumeratorB1 : I6PeriodExpr := [
  ⟨-1, 0, [], [zero], []⟩,
  ⟨1, 0, [], [negInvShare], []⟩,
  ⟨-2, 0, [negShare], [], []⟩,
  ⟨1, 0, [], [negShare], []⟩,
  ⟨1, 0, [zero], [], []⟩]

private theorem i6_numerator_B1 :
    normalize i6ScaleLMoment.2 = i6NumeratorB1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6NumeratorC0 : I6PeriodExpr := [
  ⟨-1, 1, [], [negInvShare, zero], []⟩,
  ⟨1, 0, [], [one, zero], []⟩,
  ⟨1, 0, [], [negInvShare, zero], []⟩,
  ⟨1, 1, [], [negShare, zero], []⟩,
  ⟨2, 1, [], [negInvShare, negInvShare], []⟩,
  ⟨-4, 1, [negShare], [negInvShare], []⟩,
  ⟨-1, 0, [], [one, negInvShare], []⟩,
  ⟨-2, 0, [], [negInvShare, negInvShare], []⟩,
  ⟨4, 0, [negShare], [negInvShare], []⟩,
  ⟨2, 1, [], [negInvShare, negShare], []⟩,
  ⟨2, 1, [zero], [negInvShare], []⟩,
  ⟨-2, 0, [], [negInvShare, negShare], []⟩,
  ⟨-2, 0, [zero], [negInvShare], []⟩,
  ⟨-2, 1, [], [negShare, negInvShare], []⟩,
  ⟨4, 1, [negShare], [negShare], []⟩,
  ⟨-1, 0, [], [one, negShare], []⟩,
  ⟨-1, 0, [zero], [one], []⟩,
  ⟨-2, 1, [], [negShare, negShare], []⟩,
  ⟨-2, 1, [zero], [negShare], []⟩,
  ⟨2, 0, [negShare], [one], []⟩]

private theorem i6_numerator_C0 :
    normalize i6ScalePMoment.1 = i6NumeratorC0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6NumeratorC1 : I6PeriodExpr := [
  ⟨1, 0, [], [negInvShare, zero], []⟩,
  ⟨1, 0, [], [zero, negInvShare], []⟩,
  ⟨-2, 0, [negShare], [zero], []⟩,
  ⟨1, 0, [], [negShare, zero], []⟩,
  ⟨1, 0, [], [zero, negShare], []⟩,
  ⟨1, 0, [zero], [zero], []⟩,
  ⟨-2, 0, [], [negInvShare, negInvShare], []⟩,
  ⟨4, 0, [negShare], [negInvShare], []⟩,
  ⟨-8, 0, [negShare, negShare], [], []⟩,
  ⟨-2, 0, [], [negInvShare, negShare], []⟩,
  ⟨-2, 0, [], [negShare, negInvShare], []⟩,
  ⟨4, 0, [negShare], [negShare], []⟩,
  ⟨-2, 0, [zero], [negInvShare], []⟩,
  ⟨4, 0, [negShare, zero], [], []⟩,
  ⟨4, 0, [zero, negShare], [], []⟩,
  ⟨-2, 0, [], [negShare, negShare], []⟩,
  ⟨-2, 0, [zero], [negShare], []⟩,
  ⟨-2, 0, [zero, zero], [], []⟩]

private theorem i6_numerator_C1 :
    normalize i6ScalePMoment.2 = i6NumeratorC1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6NumeratorF0 : I6PeriodExpr := [
  ⟨-1, 1, [], [negInvShare, zero], []⟩,
  ⟨1, 1, [], [negInvShare, negInvShare], []⟩,
  ⟨-2, 1, [negShare], [negInvShare], []⟩,
  ⟨1, 1, [], [negInvShare, negShare], []⟩,
  ⟨1, 1, [zero], [negInvShare], []⟩,
  ⟨-1, 0, [], [one, zero], []⟩,
  ⟨1, 0, [], [negInvShare, zero], []⟩,
  ⟨1, 0, [], [one, negInvShare], []⟩,
  ⟨-2, 0, [negShare], [one], []⟩,
  ⟨-1, 0, [], [negInvShare, negInvShare], []⟩,
  ⟨2, 0, [negShare], [negInvShare], []⟩,
  ⟨1, 0, [], [one, negShare], []⟩,
  ⟨1, 0, [zero], [one], []⟩,
  ⟨-1, 0, [], [negInvShare, negShare], []⟩,
  ⟨-1, 0, [zero], [negInvShare], []⟩,
  ⟨1, 1, [], [negShare, zero], []⟩,
  ⟨-1, 1, [], [negShare, negInvShare], []⟩,
  ⟨2, 1, [negShare], [negShare], []⟩,
  ⟨-1, 1, [], [negShare, negShare], []⟩,
  ⟨-1, 1, [zero], [negShare], []⟩,
  ⟨-2, 1, [], [negInvShare], []⟩,
  ⟨2, 0, [], [negInvShare], []⟩,
  ⟨2, 1, [], [negShare], []⟩]

private theorem i6_numerator_F0 :
    normalize i6ScaleDMoment.1 = i6NumeratorF0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6NumeratorF1 : I6PeriodExpr := [
  ⟨-2, 0, [], [one, zero], []⟩,
  ⟨1, 0, [], [negInvShare, zero], []⟩,
  ⟨2, 0, [], [one, negInvShare], []⟩,
  ⟨-4, 0, [negShare], [one], []⟩,
  ⟨-1, 0, [], [negInvShare, negInvShare], []⟩,
  ⟨2, 0, [negShare], [negInvShare], []⟩,
  ⟨2, 0, [], [one, negShare], []⟩,
  ⟨2, 0, [zero], [one], []⟩,
  ⟨-1, 0, [], [negInvShare, negShare], []⟩,
  ⟨-1, 0, [zero], [negInvShare], []⟩,
  ⟨1, 0, [], [negShare, zero], []⟩,
  ⟨-1, 0, [], [negShare, negInvShare], []⟩,
  ⟨2, 0, [negShare], [negShare], []⟩,
  ⟨-1, 0, [], [negShare, negShare], []⟩,
  ⟨-1, 0, [zero], [negShare], []⟩,
  ⟨-1, 0, [], [], [[zero, one]]⟩,
  ⟨-2, 0, [], [zero], []⟩,
  ⟨2, 0, [], [negInvShare], []⟩,
  ⟨-4, 0, [negShare], [], []⟩,
  ⟨2, 0, [], [negShare], []⟩,
  ⟨2, 0, [zero], [], []⟩]

private theorem i6_numerator_F1 :
    normalize i6ScaleDMoment.2 = i6NumeratorF1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Collected constant coefficient of the scale numerator. -/
@[expose] def i6NumeratorG0 : I6PeriodExpr := [
  ⟨-4, 1, [zero], [negInvShare, zero], []⟩,
  ⟨6, 1, [zero], [negInvShare, negInvShare], []⟩,
  ⟨-4, 1, [zero, negShare], [negInvShare], []⟩,
  ⟨-6, 1, [zero], [negInvShare, negShare], []⟩,
  ⟨4, 1, [zero, zero], [negInvShare], []⟩,
  ⟨4, 0, [zero], [negInvShare, zero], []⟩,
  ⟨-6, 0, [zero], [negInvShare, negInvShare], []⟩,
  ⟨4, 0, [zero, negShare], [negInvShare], []⟩,
  ⟨-4, 0, [zero, zero], [negInvShare], []⟩,
  ⟨4, 1, [zero], [negShare, zero], []⟩,
  ⟨6, 1, [zero], [negShare, negInvShare], []⟩,
  ⟨4, 1, [zero, negShare], [negShare], []⟩,
  ⟨-6, 1, [zero], [negShare, negShare], []⟩,
  ⟨-4, 1, [zero, zero], [negShare], []⟩,
  ⟨4, 1, [zero], [negInvShare], []⟩,
  ⟨-4, 0, [zero], [negInvShare], []⟩,
  ⟨-4, 1, [zero], [negShare], []⟩,
  ⟨-8, 1, [zero], [zero, negInvShare], []⟩,
  ⟨8, 0, [zero], [zero, negInvShare], []⟩,
  ⟨8, 1, [zero], [zero, negShare], []⟩,
  ⟨-6, 0, [zero], [negShare, negInvShare], []⟩,
  ⟨-4, 1, [], [zero, negInvShare, negInvShare], []⟩,
  ⟨-2, 1, [], [negInvShare, zero, negInvShare], []⟩,
  ⟨4, 0, [], [zero, negInvShare, negInvShare], []⟩,
  ⟨2, 0, [], [negInvShare, zero, negInvShare], []⟩,
  ⟨2, 1, [], [negShare, zero, negInvShare], []⟩,
  ⟨4, 1, [], [zero, negShare, negInvShare], []⟩,
  ⟨4, 1, [], [zero, negInvShare, negShare], []⟩,
  ⟨2, 1, [], [negInvShare, zero, negShare], []⟩,
  ⟨-2, 0, [], [zero, negShare, negInvShare], []⟩,
  ⟨-2, 0, [], [zero, negInvShare, negShare], []⟩,
  ⟨-2, 0, [], [negInvShare, zero, negShare], []⟩,
  ⟨-4, 1, [], [zero, negShare, negShare], []⟩,
  ⟨-2, 1, [], [negShare, zero, negShare], []⟩,
  ⟨-4, 1, [zero, one], [negInvShare], []⟩,
  ⟨4, 0, [zero, one], [negInvShare], []⟩,
  ⟨4, 1, [zero, one], [negShare], []⟩,
  ⟨2, 1, [], [negInvShare], [[zero, one]]⟩,
  ⟨-2, 0, [], [negInvShare], [[zero, one]]⟩,
  ⟨-2, 1, [], [negShare], [[zero, one]]⟩]

private theorem i6_numerator_G0 :
    normalize (normalize (multiply i6NumeratorA i6NumeratorB0) ++
      normalize (multiply i6ScaleJ i6NumeratorC0) ++
      normalize (multiply i6ScaleJ i6NumeratorF0)) = i6NumeratorG0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Collected linear coefficient of the scale numerator. -/
@[expose] def i6NumeratorG1 : I6PeriodExpr := [
  ⟨4, 0, [zero], [one, zero], []⟩,
  ⟨10, 0, [zero], [negInvShare, zero], []⟩,
  ⟨-4, 0, [zero], [one, negInvShare], []⟩,
  ⟨8, 0, [zero, negShare], [one], []⟩,
  ⟨8, 0, [negShare, zero], [one], []⟩,
  ⟨-6, 0, [zero], [negInvShare, negInvShare], []⟩,
  ⟨16, 0, [zero, negShare], [negInvShare], []⟩,
  ⟨12, 0, [negShare, zero], [negInvShare], []⟩,
  ⟨-4, 0, [zero], [one, negShare], []⟩,
  ⟨-8, 0, [zero, zero], [one], []⟩,
  ⟨-6, 0, [zero], [negInvShare, negShare], []⟩,
  ⟨-16, 0, [zero, zero], [negInvShare], []⟩,
  ⟨10, 0, [zero], [negShare, zero], []⟩,
  ⟨-6, 0, [zero], [negShare, negInvShare], []⟩,
  ⟨16, 0, [zero, negShare], [negShare], []⟩,
  ⟨12, 0, [negShare, zero], [negShare], []⟩,
  ⟨-6, 0, [zero], [negShare, negShare], []⟩,
  ⟨-16, 0, [zero, zero], [negShare], []⟩,
  ⟨4, 0, [zero], [zero], []⟩,
  ⟨-4, 0, [zero], [negInvShare], []⟩,
  ⟨8, 0, [zero, negShare], [], []⟩,
  ⟨8, 0, [negShare, zero], [], []⟩,
  ⟨-4, 0, [zero], [negShare], []⟩,
  ⟨-8, 0, [zero, zero], [], []⟩,
  ⟨14, 0, [zero], [zero, negInvShare], []⟩,
  ⟨-28, 0, [zero, negShare], [zero], []⟩,
  ⟨-24, 0, [negShare, zero], [zero], []⟩,
  ⟨10, 0, [zero], [zero, negShare], []⟩,
  ⟨28, 0, [zero, zero], [zero], []⟩,
  ⟨-48, 0, [zero, negShare, negShare], [], []⟩,
  ⟨-40, 0, [negShare, zero, negShare], [], []⟩,
  ⟨-32, 0, [negShare, negShare, zero], [], []⟩,
  ⟨40, 0, [negShare, zero, zero], [], []⟩,
  ⟨48, 0, [zero, zero, negShare], [], []⟩,
  ⟨44, 0, [zero, negShare, zero], [], []⟩,
  ⟨-36, 0, [zero, zero, zero], [], []⟩,
  ⟨-16, 0, [zero], [zero, zero], []⟩,
  ⟨-2, 0, [], [zero, negInvShare, zero], []⟩,
  ⟨-4, 0, [], [zero, zero, negInvShare], []⟩,
  ⟨4, 0, [], [zero, negInvShare, negInvShare], []⟩,
  ⟨2, 0, [], [negInvShare, zero, negInvShare], []⟩,
  ⟨-4, 0, [negShare], [zero, negInvShare], []⟩,
  ⟨2, 0, [], [negShare, zero, negInvShare], []⟩,
  ⟨2, 0, [], [zero, negShare, zero], []⟩,
  ⟨4, 0, [], [zero, zero, negShare], []⟩,
  ⟨-2, 0, [], [negInvShare, zero, negShare], []⟩,
  ⟨4, 0, [negShare], [zero, negShare], []⟩,
  ⟨-4, 0, [], [zero, negShare, negShare], []⟩,
  ⟨-2, 0, [], [negShare, zero, negShare], []⟩,
  ⟨-4, 0, [zero, one], [zero], []⟩,
  ⟨4, 0, [zero, one], [negInvShare], []⟩,
  ⟨-8, 0, [zero, one, negShare], [], []⟩,
  ⟨-8, 0, [zero, negShare, one], [], []⟩,
  ⟨-8, 0, [negShare, zero, one], [], []⟩,
  ⟨4, 0, [zero, one], [negShare], []⟩,
  ⟨4, 0, [zero, one, zero], [], []⟩,
  ⟨8, 0, [zero, zero, one], [], []⟩,
  ⟨2, 0, [], [zero], [[zero, one]]⟩,
  ⟨-2, 0, [], [negInvShare], [[zero, one]]⟩,
  ⟨4, 0, [negShare], [], [[zero, one]]⟩,
  ⟨-2, 0, [], [negShare], [[zero, one]]⟩]

private theorem i6_numerator_G1 :
    normalize (normalize (multiply i6NumeratorA i6NumeratorB1) ++
      normalize (multiply i6ScaleJ i6NumeratorC1) ++
      normalize (multiply i6ScaleJ i6NumeratorF1)) = i6NumeratorG1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel


/-- The two collected coefficients give the original analytic numerator. -/
theorem i6_atScale_numeratorData {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    atScale s t (i6NumeratorG0, i6NumeratorG1) = atScale s t i6ScaleNumerator := by
  have E (P Q R : I6PeriodExpr) :
      value (i6ShareOfOdds s) s t
        (normalize (normalize (multiply i6NumeratorA P) ++
          normalize (multiply i6ScaleJ Q) ++ normalize (multiply i6ScaleJ R))) =
      value (i6ShareOfOdds s) s t (i6ScaleQ ++ multiply i6ScaleJ i6ScalePH) *
          value (i6ShareOfOdds s) s t P +
        value (i6ShareOfOdds s) s t i6ScaleJ *
          (value (i6ShareOfOdds s) s t Q + value (i6ShareOfOdds s) s t R) := by
    rw [← i6_numerator_A]
    simp only [value_normalize, value_append, value_multiply hs ht]
    ring
  have E0 := E i6NumeratorB0 i6NumeratorC0 i6NumeratorF0
  have E1 := E i6NumeratorB1 i6NumeratorC1 i6NumeratorF1
  rw [i6_numerator_G0, ← i6_numerator_B0, ← i6_numerator_C0, ← i6_numerator_F0] at E0
  rw [i6_numerator_G1, ← i6_numerator_B1, ← i6_numerator_C1, ← i6_numerator_F1] at E1
  simp only [value_normalize] at E0 E1
  simp only [atScale, E0, E1, i6ScaleNumerator, plus, weight, value_append, value_multiply hs ht]

end QED.ThreeLoopE
