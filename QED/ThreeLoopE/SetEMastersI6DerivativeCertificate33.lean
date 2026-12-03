/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeScaleTable

/-!
# Finite coefficient certificates for the scale-word groups

Each certificate gives the normalized fixed endpoint polynomial for
a short list of scale words. Its equality is checked arithmetically
from the triangular transport and the shuffle expansions.
-/

public section

namespace QED.ThreeLoopE

open I6PeriodExpr I6MovingLetter

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords33B0 : List (List I6MovingLetter) :=
  [[negInvShare, zero, negInvShare],
   [negInvShare, one, zero],
   [negInvShare, one, one],
   [negInvShare, one, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData33B0 : I6PeriodExpr :=
[
  ⟨8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨32, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-18, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨10, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨10, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨6, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-40, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-58, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, one, one]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩]

theorem i6_batch_eq_33B0 :
    normalize (i6BatchWords33B0.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData33B0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords33B1 : List (List I6MovingLetter) :=
  [[negInvShare, one, negInvShare],
   [negInvShare, negShare, zero],
   [negInvShare, negShare, one],
   [negInvShare, negShare, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData33B1 : I6PeriodExpr :=
[
  ⟨22, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨36, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨6, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, zero, one, one]]⟩,
  ⟨-6, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-82, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨30, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-54, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨64, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨-64, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨-48, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨24, 0, [], [], [[zero, zero, negShare, one, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, one, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨-20, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-128, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-48, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨50, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨64, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨50, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨36, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨50, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-60, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨28, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨14, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨14, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨-42, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩]

theorem i6_batch_eq_33B1 :
    normalize (i6BatchWords33B1.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData33B1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords33B2 : List (List I6MovingLetter) :=
  [[negInvShare, negShare, negInvShare],
   [negInvShare, negInvShare, zero],
   [negInvShare, negInvShare, one],
   [negInvShare, negInvShare, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData33B2 : I6PeriodExpr :=
[
  ⟨12, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨18, 0, [], [], [[zero, zero, zero, one, one]]⟩,
  ⟨6, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-36, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, negShare, one, one]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare, zero, one, one]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨24, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨30, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨6, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩]

theorem i6_batch_eq_33B2 :
    normalize (i6BatchWords33B2.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData33B2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords33B3 : List (List I6MovingLetter) :=
  [[negInvShare, negInvShare, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData33B3 : I6PeriodExpr :=
[]

theorem i6_batch_eq_33B3 :
    normalize (i6BatchWords33B3.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData33B3 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
