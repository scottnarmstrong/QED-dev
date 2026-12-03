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

private def i6ScaleInputs44B3W0 : I6PeriodExpr :=
[
  ⟨-2, 1, [], [negInvShare, negShare, zero, negInvShare], []⟩,
  ⟨2, 0, [], [negInvShare, negShare, zero, negInvShare], []⟩,
  ⟨-2, 1, [], [negInvShare, negShare, zero, negInvShare], []⟩]

private theorem i6_scale_inputs_44B3W0 :
    i6ScaleGroup [negInvShare, negShare, zero, negInvShare] i6ScaleTable =
      i6ScaleInputs44B3W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs44B3W1 : I6PeriodExpr :=
[
  ⟨-2, 1, [], [negInvShare, negInvShare, zero, negShare], []⟩,
  ⟨2, 0, [], [negInvShare, negInvShare, zero, negShare], []⟩,
  ⟨-2, 0, [], [negInvShare, negInvShare, zero, negShare], []⟩,
  ⟨2, 1, [], [negInvShare, negInvShare, zero, negShare], []⟩]

private theorem i6_scale_inputs_44B3W1 :
    i6ScaleGroup [negInvShare, negInvShare, zero, negShare] i6ScaleTable =
      i6ScaleInputs44B3W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs44B3W2 : I6PeriodExpr :=
[
  ⟨2, 1, [], [negInvShare, negInvShare, zero, negInvShare], []⟩,
  ⟨-2, 0, [], [negInvShare, negInvShare, zero, negInvShare], []⟩,
  ⟨2, 0, [], [negInvShare, negInvShare, zero, negInvShare], []⟩,
  ⟨-2, 1, [], [negInvShare, negInvShare, zero, negInvShare], []⟩]

private theorem i6_scale_inputs_44B3W2 :
    i6ScaleGroup [negInvShare, negInvShare, zero, negInvShare] i6ScaleTable =
      i6ScaleInputs44B3W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords44B3 : List (List I6MovingLetter) :=
  [[negInvShare, negShare, zero, negInvShare],
   [negInvShare, negInvShare, zero, negShare],
   [negInvShare, negInvShare, zero, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData44B3 : I6PeriodExpr :=
[
  ⟨2, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨4, 0, [], [], [[zero, one, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one, zero, zero, one]]⟩,
  ⟨10, 0, [], [], [[zero, one, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, zero, one, one]]⟩,
  ⟨-16, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨24, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-14, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, zero, one, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, one, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, one, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare, one, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, negShare, zero, one, one]]⟩,
  ⟨32, 0, [], [], [[negShare, zero, zero, one, one]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, one, zero, one]]⟩,
  ⟨-40, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩]

theorem i6_batch_eq_44B3 :
    normalize (i6BatchWords44B3.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData44B3 := by
  simp only [i6BatchWords44B3, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_44B3W0,
    i6_scale_inputs_44B3W1,
    i6_scale_inputs_44B3W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
