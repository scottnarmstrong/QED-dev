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
@[expose] def i6BatchWords31B0 : List (List I6MovingLetter) :=
  [[zero, zero, one],
   [zero, one, zero],
   [zero, one, one],
   [zero, one, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData31B0 : I6PeriodExpr :=
[
  ⟨-20, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨36, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨60, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨48, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨44, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-56, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-58, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-84, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-34, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨-32, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩]

theorem i6_batch_eq_31B0 :
    normalize (i6BatchWords31B0.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData31B0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords31B1 : List (List I6MovingLetter) :=
  [[zero, one, negInvShare],
   [zero, negShare, one],
   [zero, negInvShare, one],
   [negShare, zero, zero]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData31B1 : I6PeriodExpr :=
[
  ⟨-132, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-64, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-70, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨48, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨34, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨56, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨64, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-48, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨10, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩]

theorem i6_batch_eq_31B1 :
    normalize (i6BatchWords31B1.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData31B1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords31B2 : List (List I6MovingLetter) :=
  [[negShare, zero, one],
   [negShare, zero, negShare],
   [negShare, zero, negInvShare],
   [negShare, one, zero]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData31B2 : I6PeriodExpr :=
[
  ⟨44, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-100, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨48, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-96, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨130, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨114, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨66, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-44, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨64, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨88, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-118, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-88, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-88, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨72, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨40, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩]

theorem i6_batch_eq_31B2 :
    normalize (i6BatchWords31B2.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData31B2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords31B3 : List (List I6MovingLetter) :=
  [[negShare, one, one]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData31B3 : I6PeriodExpr :=
[
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, one, one]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩]

theorem i6_batch_eq_31B3 :
    normalize (i6BatchWords31B3.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData31B3 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
