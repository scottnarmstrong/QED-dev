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

private def i6ScaleInputs44B2W0 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negInvShare, one, zero, negShare], []⟩,
  ⟨-2, 0, [], [negInvShare, one, zero, negShare], []⟩]

private theorem i6_scale_inputs_44B2W0 :
    i6ScaleGroup [negInvShare, one, zero, negShare] i6ScaleTable =
      i6ScaleInputs44B2W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs44B2W1 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negInvShare, one, zero, negInvShare], []⟩,
  ⟨2, 0, [], [negInvShare, one, zero, negInvShare], []⟩]

private theorem i6_scale_inputs_44B2W1 :
    i6ScaleGroup [negInvShare, one, zero, negInvShare] i6ScaleTable =
      i6ScaleInputs44B2W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs44B2W2 : I6PeriodExpr :=
[
  ⟨2, 1, [], [negInvShare, negShare, zero, negShare], []⟩,
  ⟨-2, 0, [], [negInvShare, negShare, zero, negShare], []⟩,
  ⟨2, 1, [], [negInvShare, negShare, zero, negShare], []⟩]

private theorem i6_scale_inputs_44B2W2 :
    i6ScaleGroup [negInvShare, negShare, zero, negShare] i6ScaleTable =
      i6ScaleInputs44B2W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords44B2 : List (List I6MovingLetter) :=
  [[negInvShare, one, zero, negShare],
   [negInvShare, one, zero, negInvShare],
   [negInvShare, negShare, zero, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData44B2 : I6PeriodExpr :=
[
  ⟨-12, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-18, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one, zero, zero, one]]⟩,
  ⟨6, 0, [], [], [[zero, one, zero, zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-64, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨66, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-88, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, zero, one, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, zero, one]]⟩,
  ⟨-12, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨-12, 0, [], [], [[negShare], [zero, zero, one, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨40, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨96, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨14, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨20, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨4, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, one, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, one, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, one, zero, zero, one]]⟩,
  ⟨-12, 0, [], [], [[negShare, one, zero, zero, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨40, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨48, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨48, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-44, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨40, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨48, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨88, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨-96, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩]

theorem i6_batch_eq_44B2 :
    normalize (i6BatchWords44B2.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData44B2 := by
  simp only [i6BatchWords44B2, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_44B2W0,
    i6_scale_inputs_44B2W1,
    i6_scale_inputs_44B2W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
