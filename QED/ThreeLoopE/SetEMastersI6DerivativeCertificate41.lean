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

private def i6ScaleInputs41B0W0 : I6PeriodExpr :=
[
  ⟨-8, 1, [], [zero, zero, one, negShare], []⟩,
  ⟨4, 0, [], [zero, zero, one, negShare], []⟩]

private theorem i6_scale_inputs_41B0W0 :
    i6ScaleGroup [zero, zero, one, negShare] i6ScaleTable = i6ScaleInputs41B0W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B0W1 : I6PeriodExpr :=
[
  ⟨8, 1, [], [zero, zero, one, negInvShare], []⟩,
  ⟨-4, 0, [], [zero, zero, one, negInvShare], []⟩]

private theorem i6_scale_inputs_41B0W1 :
    i6ScaleGroup [zero, zero, one, negInvShare] i6ScaleTable = i6ScaleInputs41B0W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B0W2 : I6PeriodExpr :=
[
  ⟨-8, 1, [], [zero, zero, negShare, one], []⟩,
  ⟨4, 0, [], [zero, zero, negShare, one], []⟩]

private theorem i6_scale_inputs_41B0W2 :
    i6ScaleGroup [zero, zero, negShare, one] i6ScaleTable = i6ScaleInputs41B0W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords41B0 : List (List I6MovingLetter) :=
  [[zero, zero, one, negShare],
   [zero, zero, one, negInvShare],
   [zero, zero, negShare, one]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData41B0 : I6PeriodExpr :=
[
  ⟨8, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩]

theorem i6_batch_eq_41B0 :
    normalize (i6BatchWords41B0.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData41B0 := by
  simp only [i6BatchWords41B0, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_41B0W0,
    i6_scale_inputs_41B0W1,
    i6_scale_inputs_41B0W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B1W0 : I6PeriodExpr :=
[
  ⟨8, 1, [], [zero, zero, negInvShare, one], []⟩,
  ⟨-4, 0, [], [zero, zero, negInvShare, one], []⟩]

private theorem i6_scale_inputs_41B1W0 :
    i6ScaleGroup [zero, zero, negInvShare, one] i6ScaleTable = i6ScaleInputs41B1W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B1W1 : I6PeriodExpr :=
[
  ⟨-8, 1, [], [zero, one, zero, negShare], []⟩,
  ⟨4, 0, [], [zero, one, zero, negShare], []⟩]

private theorem i6_scale_inputs_41B1W1 :
    i6ScaleGroup [zero, one, zero, negShare] i6ScaleTable = i6ScaleInputs41B1W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B1W2 : I6PeriodExpr :=
[
  ⟨8, 1, [], [zero, one, zero, negInvShare], []⟩,
  ⟨-4, 0, [], [zero, one, zero, negInvShare], []⟩]

private theorem i6_scale_inputs_41B1W2 :
    i6ScaleGroup [zero, one, zero, negInvShare] i6ScaleTable = i6ScaleInputs41B1W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords41B1 : List (List I6MovingLetter) :=
  [[zero, zero, negInvShare, one],
   [zero, one, zero, negShare],
   [zero, one, zero, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData41B1 : I6PeriodExpr :=
[
  ⟨40, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩]

theorem i6_batch_eq_41B1 :
    normalize (i6BatchWords41B1.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData41B1 := by
  simp only [i6BatchWords41B1, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_41B1W0,
    i6_scale_inputs_41B1W1,
    i6_scale_inputs_41B1W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B2W0 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [zero, one, negShare, zero], []⟩,
  ⟨2, 0, [], [zero, one, negShare, zero], []⟩]

private theorem i6_scale_inputs_41B2W0 :
    i6ScaleGroup [zero, one, negShare, zero] i6ScaleTable = i6ScaleInputs41B2W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B2W1 : I6PeriodExpr :=
[
  ⟨8, 1, [], [zero, one, negShare, negShare], []⟩,
  ⟨-4, 0, [], [zero, one, negShare, negShare], []⟩]

private theorem i6_scale_inputs_41B2W1 :
    i6ScaleGroup [zero, one, negShare, negShare] i6ScaleTable = i6ScaleInputs41B2W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B2W2 : I6PeriodExpr :=
[
  ⟨4, 1, [], [zero, one, negInvShare, zero], []⟩,
  ⟨-2, 0, [], [zero, one, negInvShare, zero], []⟩]

private theorem i6_scale_inputs_41B2W2 :
    i6ScaleGroup [zero, one, negInvShare, zero] i6ScaleTable = i6ScaleInputs41B2W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords41B2 : List (List I6MovingLetter) :=
  [[zero, one, negShare, zero],
   [zero, one, negShare, negShare],
   [zero, one, negInvShare, zero]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData41B2 : I6PeriodExpr :=
[
  ⟨8, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨2, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩]

theorem i6_batch_eq_41B2 :
    normalize (i6BatchWords41B2.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData41B2 := by
  simp only [i6BatchWords41B2, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_41B2W0,
    i6_scale_inputs_41B2W1,
    i6_scale_inputs_41B2W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B3W0 : I6PeriodExpr :=
[
  ⟨-8, 1, [], [zero, one, negInvShare, negInvShare], []⟩,
  ⟨4, 0, [], [zero, one, negInvShare, negInvShare], []⟩]

private theorem i6_scale_inputs_41B3W0 :
    i6ScaleGroup [zero, one, negInvShare, negInvShare] i6ScaleTable = i6ScaleInputs41B3W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B3W1 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [zero, negShare, zero, one], []⟩,
  ⟨2, 0, [], [zero, negShare, zero, one], []⟩]

private theorem i6_scale_inputs_41B3W1 :
    i6ScaleGroup [zero, negShare, zero, one] i6ScaleTable = i6ScaleInputs41B3W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B3W2 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [zero, negShare, one, zero], []⟩,
  ⟨2, 0, [], [zero, negShare, one, zero], []⟩]

private theorem i6_scale_inputs_41B3W2 :
    i6ScaleGroup [zero, negShare, one, zero] i6ScaleTable = i6ScaleInputs41B3W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords41B3 : List (List I6MovingLetter) :=
  [[zero, one, negInvShare, negInvShare],
   [zero, negShare, zero, one],
   [zero, negShare, one, zero]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData41B3 : I6PeriodExpr :=
[
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩]

theorem i6_batch_eq_41B3 :
    normalize (i6BatchWords41B3.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData41B3 := by
  simp only [i6BatchWords41B3, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_41B3W0,
    i6_scale_inputs_41B3W1,
    i6_scale_inputs_41B3W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B4W0 : I6PeriodExpr :=
[
  ⟨8, 1, [], [zero, negShare, one, negShare], []⟩,
  ⟨-4, 0, [], [zero, negShare, one, negShare], []⟩]

private theorem i6_scale_inputs_41B4W0 :
    i6ScaleGroup [zero, negShare, one, negShare] i6ScaleTable = i6ScaleInputs41B4W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs41B4W1 : I6PeriodExpr :=
[
  ⟨8, 1, [], [zero, negShare, negShare, one], []⟩,
  ⟨-4, 0, [], [zero, negShare, negShare, one], []⟩]

private theorem i6_scale_inputs_41B4W1 :
    i6ScaleGroup [zero, negShare, negShare, one] i6ScaleTable = i6ScaleInputs41B4W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords41B4 : List (List I6MovingLetter) :=
  [[zero, negShare, one, negShare],
   [zero, negShare, negShare, one]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData41B4 : I6PeriodExpr :=
[
  ⟨16, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩]

theorem i6_batch_eq_41B4 :
    normalize (i6BatchWords41B4.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData41B4 := by
  simp only [i6BatchWords41B4, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_41B4W0, i6_scale_inputs_41B4W1]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
