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
@[expose] def i6BatchWords2B0 : List (List I6MovingLetter) :=
  [[zero, one],
   [negShare, zero],
   [negShare, one],
   [negShare, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData2B0 : I6PeriodExpr :=
[
  ⟨132, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨204, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨200, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨176, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, one, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [negShare, zero, one]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-10, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, one], [negShare, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, one, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨4, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨46, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨38, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, zero, one]]⟩]

theorem i6_batch_eq_2B0 :
    normalize (i6BatchWords2B0.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData2B0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords2B1 : List (List I6MovingLetter) :=
  [[negShare, negInvShare],
   [negInvShare, zero],
   [negInvShare, one],
   [negInvShare, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData2B1 : I6PeriodExpr :=
[
  ⟨-16, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-48, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, one, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨168, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨-72, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨14, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨68, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-40, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨12, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, one, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, negShare, one, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, negShare, negShare, one]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare, zero, one, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare, zero, negShare, one]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare, negShare, zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [negShare, zero, one]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, one], [negShare, one]]⟩,
  ⟨-24, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨64, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-40, 0, [], [], [[zero, zero, zero, one, negShare]]⟩]

theorem i6_batch_eq_2B1 :
    normalize (i6BatchWords2B1.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData2B1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords2B2 : List (List I6MovingLetter) :=
  [[negInvShare, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData2B2 : I6PeriodExpr :=
[
  ⟨-12, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨36, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩]

theorem i6_batch_eq_2B2 :
    normalize (i6BatchWords2B2.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData2B2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
