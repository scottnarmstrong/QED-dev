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
@[expose] def i6BatchWords1B0 : List (List I6MovingLetter) :=
  [[negShare],
   [negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData1B0 : I6PeriodExpr :=
[
  ⟨16, 0, [], [], [[zero, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-108, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, one, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare, negShare, negShare]]⟩,
  ⟨96, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-192, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨64, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-176, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-120, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, one, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, negShare, one, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, negShare, negShare, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare, zero, one, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare, zero, negShare, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩]

theorem i6_batch_eq_1B0 :
    normalize (i6BatchWords1B0.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData1B0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
