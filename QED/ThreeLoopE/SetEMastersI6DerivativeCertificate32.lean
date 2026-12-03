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
@[expose] def i6BatchWords32B0 : List (List I6MovingLetter) :=
  [[negShare, one, negShare],
   [negShare, one, negInvShare],
   [negShare, negShare, zero],
   [negShare, negShare, one]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData32B0 : I6PeriodExpr :=
[
  ⟨44, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨52, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-34, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-44, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨-70, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-38, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-34, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨-6, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-26, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨32, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨20, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩]

theorem i6_batch_eq_32B0 :
    normalize (i6BatchWords32B0.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData32B0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords32B1 : List (List I6MovingLetter) :=
  [[negShare, negShare, negShare],
   [negShare, negShare, negInvShare],
   [negShare, negInvShare, zero],
   [negShare, negInvShare, one]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData32B1 : I6PeriodExpr :=
[
  ⟨12, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-40, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨24, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨-36, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-50, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-10, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨34, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-70, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨54, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨-62, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨34, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-72, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨60, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨74, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨78, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-76, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨6, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, zero, one, one]]⟩,
  ⟨-6, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨-12, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨24, 0, [], [], [[zero, zero, negShare, one, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, one, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, one, zero, one]]⟩]

theorem i6_batch_eq_32B1 :
    normalize (i6BatchWords32B1.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData32B1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords32B2 : List (List I6MovingLetter) :=
  [[negShare, negInvShare, negShare],
   [negShare, negInvShare, negInvShare],
   [negInvShare, zero, zero],
   [negInvShare, zero, one]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData32B2 : I6PeriodExpr :=
[
  ⟨32, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨68, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-40, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-44, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨34, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨6, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-6, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨18, 0, [], [], [[zero, zero, zero, one, one]]⟩,
  ⟨6, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-6, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨12, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨12, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, negShare, one, one]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare, zero, one, one]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨24, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩]

theorem i6_batch_eq_32B2 :
    normalize (i6BatchWords32B2.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData32B2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords32B3 : List (List I6MovingLetter) :=
  [[negInvShare, zero, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData32B3 : I6PeriodExpr :=
[
  ⟨80, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-100, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨-44, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨44, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨88, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨130, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨70, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-80, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨30, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-96, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-88, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨110, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-30, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-60, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨80, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩]

theorem i6_batch_eq_32B3 :
    normalize (i6BatchWords32B3.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData32B3 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
