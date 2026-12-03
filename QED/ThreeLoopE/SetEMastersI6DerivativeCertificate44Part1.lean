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

private def i6ScaleInputs44B1W0 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negInvShare, zero, negInvShare, one], []⟩,
  ⟨2, 0, [], [negInvShare, zero, negInvShare, one], []⟩]

private theorem i6_scale_inputs_44B1W0 :
    i6ScaleGroup [negInvShare, zero, negInvShare, one] i6ScaleTable =
      i6ScaleInputs44B1W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs44B1W1 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negInvShare, zero, negInvShare, negShare], []⟩,
  ⟨2, 0, [], [negInvShare, zero, negInvShare, negShare], []⟩]

private theorem i6_scale_inputs_44B1W1 :
    i6ScaleGroup [negInvShare, zero, negInvShare, negShare] i6ScaleTable =
      i6ScaleInputs44B1W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs44B1W2 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negInvShare, zero, negInvShare, negInvShare], []⟩,
  ⟨-4, 0, [], [negInvShare, zero, negInvShare, negInvShare], []⟩,
  ⟨4, 0, [], [negInvShare, zero, negInvShare, negInvShare], []⟩,
  ⟨-4, 1, [], [negInvShare, zero, negInvShare, negInvShare], []⟩]

private theorem i6_scale_inputs_44B1W2 :
    i6ScaleGroup [negInvShare, zero, negInvShare, negInvShare] i6ScaleTable =
      i6ScaleInputs44B1W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords44B1 : List (List I6MovingLetter) :=
  [[negInvShare, zero, negInvShare, one],
   [negInvShare, zero, negInvShare, negShare],
   [negInvShare, zero, negInvShare, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData44B1 : I6PeriodExpr :=
[
  ⟨-12, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨-20, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, zero, one, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨52, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-28, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-52, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [negShare, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, one, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, one, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨-18, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨-14, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, one, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, one, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, one, zero, zero, one]]⟩,
  ⟨-20, 0, [], [], [[negShare, one, zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-44, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-28, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨52, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one, negShare, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨6, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨6, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one, zero, zero, one]]⟩,
  ⟨10, 0, [], [], [[zero, one, zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨22, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-14, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨18, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨14, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-26, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one, negShare, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare], [negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩]

theorem i6_batch_eq_44B1 :
    normalize (i6BatchWords44B1.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData44B1 := by
  simp only [i6BatchWords44B1, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_44B1W0,
    i6_scale_inputs_44B1W1,
    i6_scale_inputs_44B1W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
