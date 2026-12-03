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

private def i6ScaleInputs42B0W0 : I6PeriodExpr :=
[
  ⟨4, 1, [], [zero, negInvShare, zero, one], []⟩,
  ⟨-2, 0, [], [zero, negInvShare, zero, one], []⟩]

private theorem i6_scale_inputs_42B0W0 :
    i6ScaleGroup [zero, negInvShare, zero, one] i6ScaleTable = i6ScaleInputs42B0W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B0W1 : I6PeriodExpr :=
[
  ⟨4, 1, [], [zero, negInvShare, one, zero], []⟩,
  ⟨-2, 0, [], [zero, negInvShare, one, zero], []⟩]

private theorem i6_scale_inputs_42B0W1 :
    i6ScaleGroup [zero, negInvShare, one, zero] i6ScaleTable = i6ScaleInputs42B0W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B0W2 : I6PeriodExpr :=
[
  ⟨-8, 1, [], [zero, negInvShare, one, negInvShare], []⟩,
  ⟨4, 0, [], [zero, negInvShare, one, negInvShare], []⟩]

private theorem i6_scale_inputs_42B0W2 :
    i6ScaleGroup [zero, negInvShare, one, negInvShare] i6ScaleTable = i6ScaleInputs42B0W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords42B0 : List (List I6MovingLetter) :=
  [[zero, negInvShare, zero, one],
   [zero, negInvShare, one, zero],
   [zero, negInvShare, one, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData42B0 : I6PeriodExpr :=
[
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩]

theorem i6_batch_eq_42B0 :
    normalize (i6BatchWords42B0.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData42B0 := by
  simp only [i6BatchWords42B0, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_42B0W0,
    i6_scale_inputs_42B0W1,
    i6_scale_inputs_42B0W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B1W0 : I6PeriodExpr :=
[
  ⟨-8, 1, [], [zero, negInvShare, negInvShare, one], []⟩,
  ⟨4, 0, [], [zero, negInvShare, negInvShare, one], []⟩]

private theorem i6_scale_inputs_42B1W0 :
    i6ScaleGroup [zero, negInvShare, negInvShare, one] i6ScaleTable = i6ScaleInputs42B1W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B1W1 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negShare, zero, zero, negShare], []⟩]

private theorem i6_scale_inputs_42B1W1 :
    i6ScaleGroup [negShare, zero, zero, negShare] i6ScaleTable = i6ScaleInputs42B1W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B1W2 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negShare, zero, zero, negInvShare], []⟩]

private theorem i6_scale_inputs_42B1W2 :
    i6ScaleGroup [negShare, zero, zero, negInvShare] i6ScaleTable = i6ScaleInputs42B1W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords42B1 : List (List I6MovingLetter) :=
  [[zero, negInvShare, negInvShare, one],
   [negShare, zero, zero, negShare],
   [negShare, zero, zero, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData42B1 : I6PeriodExpr :=
[
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-52, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨48, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-48, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨20, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨52, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩]

theorem i6_batch_eq_42B1 :
    normalize (i6BatchWords42B1.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData42B1 := by
  simp only [i6BatchWords42B1, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_42B1W0,
    i6_scale_inputs_42B1W1,
    i6_scale_inputs_42B1W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B2W0 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negShare, zero, one, negShare], []⟩,
  ⟨-2, 0, [], [negShare, zero, one, negShare], []⟩]

private theorem i6_scale_inputs_42B2W0 :
    i6ScaleGroup [negShare, zero, one, negShare] i6ScaleTable = i6ScaleInputs42B2W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B2W1 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negShare, zero, one, negInvShare], []⟩,
  ⟨2, 0, [], [negShare, zero, one, negInvShare], []⟩]

private theorem i6_scale_inputs_42B2W1 :
    i6ScaleGroup [negShare, zero, one, negInvShare] i6ScaleTable = i6ScaleInputs42B2W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B2W2 : I6PeriodExpr :=
[
  ⟨-2, 1, [], [negShare, zero, negShare, zero], []⟩]

private theorem i6_scale_inputs_42B2W2 :
    i6ScaleGroup [negShare, zero, negShare, zero] i6ScaleTable = i6ScaleInputs42B2W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords42B2 : List (List I6MovingLetter) :=
  [[negShare, zero, one, negShare],
   [negShare, zero, one, negInvShare],
   [negShare, zero, negShare, zero]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData42B2 : I6PeriodExpr :=
[
  ⟨64, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨22, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-10, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-10, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-64, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨44, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨-36, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨-10, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨36, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨20, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-12, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-18, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩]

theorem i6_batch_eq_42B2 :
    normalize (i6BatchWords42B2.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData42B2 := by
  simp only [i6BatchWords42B2, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_42B2W0,
    i6_scale_inputs_42B2W1,
    i6_scale_inputs_42B2W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B3W0 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negShare, zero, negShare, one], []⟩,
  ⟨-2, 0, [], [negShare, zero, negShare, one], []⟩]

private theorem i6_scale_inputs_42B3W0 :
    i6ScaleGroup [negShare, zero, negShare, one] i6ScaleTable = i6ScaleInputs42B3W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B3W1 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negShare, zero, negShare, negShare], []⟩,
  ⟨4, 1, [], [negShare, zero, negShare, negShare], []⟩]

private theorem i6_scale_inputs_42B3W1 :
    i6ScaleGroup [negShare, zero, negShare, negShare] i6ScaleTable = i6ScaleInputs42B3W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B3W2 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negShare, zero, negShare, negInvShare], []⟩,
  ⟨-2, 0, [], [negShare, zero, negShare, negInvShare], []⟩]

private theorem i6_scale_inputs_42B3W2 :
    i6ScaleGroup [negShare, zero, negShare, negInvShare] i6ScaleTable = i6ScaleInputs42B3W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords42B3 : List (List I6MovingLetter) :=
  [[negShare, zero, negShare, one],
   [negShare, zero, negShare, negShare],
   [negShare, zero, negShare, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData42B3 : I6PeriodExpr :=
[
  ⟨-4, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨52, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-72, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, zero, one, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, one, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨-44, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, one, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, one, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, one, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, one, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, one, zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-20, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨20, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one, negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, one, zero, zero, negShare]]⟩,
  ⟨14, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨18, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨-52, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨-56, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨44, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨72, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨20, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, one, zero, zero, one]]⟩,
  ⟨18, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨26, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-26, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-36, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one, negShare, zero, negShare]]⟩,
  ⟨6, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, one, zero, zero, negShare]]⟩,
  ⟨-38, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨36, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-34, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-30, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨28, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-50, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare], [negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩]

theorem i6_batch_eq_42B3 :
    normalize (i6BatchWords42B3.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData42B3 := by
  simp only [i6BatchWords42B3, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_42B3W0,
    i6_scale_inputs_42B3W1,
    i6_scale_inputs_42B3W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B4W0 : I6PeriodExpr :=
[
  ⟨2, 1, [], [negShare, zero, negInvShare, zero], []⟩]

private theorem i6_scale_inputs_42B4W0 :
    i6ScaleGroup [negShare, zero, negInvShare, zero] i6ScaleTable = i6ScaleInputs42B4W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs42B4W1 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negShare, zero, negInvShare, one], []⟩,
  ⟨2, 0, [], [negShare, zero, negInvShare, one], []⟩]

private theorem i6_scale_inputs_42B4W1 :
    i6ScaleGroup [negShare, zero, negInvShare, one] i6ScaleTable = i6ScaleInputs42B4W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords42B4 : List (List I6MovingLetter) :=
  [[negShare, zero, negInvShare, zero],
   [negShare, zero, negInvShare, one]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData42B4 : I6PeriodExpr :=
[
  ⟨-4, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare], [negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-18, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨-10, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨18, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare, zero, negShare, one]]⟩,
  ⟨-6, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨6, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨6, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-38, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩]

theorem i6_batch_eq_42B4 :
    normalize (i6BatchWords42B4.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData42B4 := by
  simp only [i6BatchWords42B4, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_42B4W0, i6_scale_inputs_42B4W1]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
