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

private def i6ScaleInputs43B0W0 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negShare, zero, negInvShare, negShare], []⟩,
  ⟨-2, 0, [], [negShare, zero, negInvShare, negShare], []⟩]

private theorem i6_scale_inputs_43B0W0 :
    i6ScaleGroup [negShare, zero, negInvShare, negShare] i6ScaleTable = i6ScaleInputs43B0W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B0W1 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negShare, zero, negInvShare, negInvShare], []⟩,
  ⟨4, 0, [], [negShare, zero, negInvShare, negInvShare], []⟩,
  ⟨-4, 1, [], [negShare, zero, negInvShare, negInvShare], []⟩]

private theorem i6_scale_inputs_43B0W1 :
    i6ScaleGroup [negShare, zero, negInvShare, negInvShare] i6ScaleTable = i6ScaleInputs43B0W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B0W2 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negShare, one, zero, negShare], []⟩,
  ⟨-2, 0, [], [negShare, one, zero, negShare], []⟩]

private theorem i6_scale_inputs_43B0W2 :
    i6ScaleGroup [negShare, one, zero, negShare] i6ScaleTable = i6ScaleInputs43B0W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords43B0 : List (List I6MovingLetter) :=
  [[negShare, zero, negInvShare, negShare],
   [negShare, zero, negInvShare, negInvShare],
   [negShare, one, zero, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData43B0 : I6PeriodExpr :=
[
  ⟨-8, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨96, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨40, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨18, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨-96, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare, one, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-2, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-6, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-30, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨6, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨56, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨78, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨-34, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-14, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨60, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, zero, one, one]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, zero, one, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨24, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, one, zero, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨20, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-18, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-60, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, one, negShare]]⟩,
  ⟨-100, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, one, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, one, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, one, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, one, zero, zero, one]]⟩,
  ⟨-12, 0, [], [], [[negShare, one, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨100, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, one, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, one, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one, zero, zero, one]]⟩,
  ⟨6, 0, [], [], [[zero, one, zero, zero, negShare]]⟩,
  ⟨34, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-68, 0, [], [], [[zero, zero, zero, zero, one]]⟩]

theorem i6_batch_eq_43B0 :
    normalize (i6BatchWords43B0.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData43B0 := by
  simp only [i6BatchWords43B0, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_43B0W0,
    i6_scale_inputs_43B0W1,
    i6_scale_inputs_43B0W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B1W0 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negShare, one, zero, negInvShare], []⟩,
  ⟨2, 0, [], [negShare, one, zero, negInvShare], []⟩]

private theorem i6_scale_inputs_43B1W0 :
    i6ScaleGroup [negShare, one, zero, negInvShare] i6ScaleTable = i6ScaleInputs43B1W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B1W1 : I6PeriodExpr :=
[
  ⟨-2, 1, [], [negShare, negShare, zero, negShare], []⟩,
  ⟨2, 1, [], [negShare, negShare, zero, negShare], []⟩]

private theorem i6_scale_inputs_43B1W1 :
    i6ScaleGroup [negShare, negShare, zero, negShare] i6ScaleTable = i6ScaleInputs43B1W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B1W2 : I6PeriodExpr :=
[
  ⟨2, 1, [], [negShare, negShare, zero, negInvShare], []⟩,
  ⟨-2, 1, [], [negShare, negShare, zero, negInvShare], []⟩]

private theorem i6_scale_inputs_43B1W2 :
    i6ScaleGroup [negShare, negShare, zero, negInvShare] i6ScaleTable = i6ScaleInputs43B1W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords43B1 : List (List I6MovingLetter) :=
  [[negShare, one, zero, negInvShare],
   [negShare, negShare, zero, negShare],
   [negShare, negShare, zero, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData43B1 : I6PeriodExpr :=
[
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨-20, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare, one, zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-6, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨6, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨10, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨10, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨18, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-2, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩]

theorem i6_batch_eq_43B1 :
    normalize (i6BatchWords43B1.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData43B1 := by
  simp only [i6BatchWords43B1, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_43B1W0,
    i6_scale_inputs_43B1W1,
    i6_scale_inputs_43B1W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B2W0 : I6PeriodExpr :=
[
  ⟨2, 1, [], [negShare, negInvShare, zero, negShare], []⟩,
  ⟨-2, 0, [], [negShare, negInvShare, zero, negShare], []⟩,
  ⟨2, 1, [], [negShare, negInvShare, zero, negShare], []⟩]

private theorem i6_scale_inputs_43B2W0 :
    i6ScaleGroup [negShare, negInvShare, zero, negShare] i6ScaleTable = i6ScaleInputs43B2W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B2W1 : I6PeriodExpr :=
[
  ⟨-2, 1, [], [negShare, negInvShare, zero, negInvShare], []⟩,
  ⟨2, 0, [], [negShare, negInvShare, zero, negInvShare], []⟩,
  ⟨-2, 1, [], [negShare, negInvShare, zero, negInvShare], []⟩]

private theorem i6_scale_inputs_43B2W1 :
    i6ScaleGroup [negShare, negInvShare, zero, negInvShare] i6ScaleTable = i6ScaleInputs43B2W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B2W2 : I6PeriodExpr :=
[
  ⟨4, 0, [], [negInvShare, zero, zero, negShare], []⟩,
  ⟨-4, 1, [], [negInvShare, zero, zero, negShare], []⟩]

private theorem i6_scale_inputs_43B2W2 :
    i6ScaleGroup [negInvShare, zero, zero, negShare] i6ScaleTable = i6ScaleInputs43B2W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords43B2 : List (List I6MovingLetter) :=
  [[negShare, negInvShare, zero, negShare],
   [negShare, negInvShare, zero, negInvShare],
   [negInvShare, zero, zero, negShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData43B2 : I6PeriodExpr :=
[
  ⟨18, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨136, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-140, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨36, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨-164, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨148, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨-20, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨22, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-48, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-96, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-36, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨36, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨50, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨60, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-60, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-148, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨164, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, one, zero, zero, one]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, one, zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, zero, one, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, one, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, one, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨40, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, one, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨24, 0, [], [], [[zero, zero, zero, one, one]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, zero, one, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, zero, one, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩]

theorem i6_batch_eq_43B2 :
    normalize (i6BatchWords43B2.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData43B2 := by
  simp only [i6BatchWords43B2, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_43B2W0,
    i6_scale_inputs_43B2W1,
    i6_scale_inputs_43B2W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B3W0 : I6PeriodExpr :=
[
  ⟨-4, 0, [], [negInvShare, zero, zero, negInvShare], []⟩,
  ⟨4, 1, [], [negInvShare, zero, zero, negInvShare], []⟩]

private theorem i6_scale_inputs_43B3W0 :
    i6ScaleGroup [negInvShare, zero, zero, negInvShare] i6ScaleTable = i6ScaleInputs43B3W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B3W1 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negInvShare, zero, one, negShare], []⟩,
  ⟨-2, 0, [], [negInvShare, zero, one, negShare], []⟩]

private theorem i6_scale_inputs_43B3W1 :
    i6ScaleGroup [negInvShare, zero, one, negShare] i6ScaleTable = i6ScaleInputs43B3W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B3W2 : I6PeriodExpr :=
[
  ⟨-4, 1, [], [negInvShare, zero, one, negInvShare], []⟩,
  ⟨2, 0, [], [negInvShare, zero, one, negInvShare], []⟩]

private theorem i6_scale_inputs_43B3W2 :
    i6ScaleGroup [negInvShare, zero, one, negInvShare] i6ScaleTable = i6ScaleInputs43B3W2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords43B3 : List (List I6MovingLetter) :=
  [[negInvShare, zero, zero, negInvShare],
   [negInvShare, zero, one, negShare],
   [negInvShare, zero, one, negInvShare]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData43B3 : I6PeriodExpr :=
[
  ⟨16, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-28, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨10, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨10, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨-12, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨6, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-10, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩]

theorem i6_batch_eq_43B3 :
    normalize (i6BatchWords43B3.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData43B3 := by
  simp only [i6BatchWords43B3, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_43B3W0,
    i6_scale_inputs_43B3W1,
    i6_scale_inputs_43B3W2]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B4W0 : I6PeriodExpr :=
[
  ⟨2, 0, [], [negInvShare, zero, negShare, zero], []⟩,
  ⟨-2, 1, [], [negInvShare, zero, negShare, zero], []⟩]

private theorem i6_scale_inputs_43B4W0 :
    i6ScaleGroup [negInvShare, zero, negShare, zero] i6ScaleTable = i6ScaleInputs43B4W0 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private def i6ScaleInputs43B4W1 : I6PeriodExpr :=
[
  ⟨4, 1, [], [negInvShare, zero, negShare, one], []⟩,
  ⟨-2, 0, [], [negInvShare, zero, negShare, one], []⟩]

private theorem i6_scale_inputs_43B4W1 :
    i6ScaleGroup [negInvShare, zero, negShare, one] i6ScaleTable = i6ScaleInputs43B4W1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

/-- Scale words for this certificate. -/
@[expose] def i6BatchWords43B4 : List (List I6MovingLetter) :=
  [[negInvShare, zero, negShare, zero],
   [negInvShare, zero, negShare, one]]

/-- Collected endpoint polynomial for the batch. -/
@[expose] def i6BatchData43B4 : I6PeriodExpr :=
[
  ⟨-16, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩,
  ⟨-20, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨14, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare], [negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨-12, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-14, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨18, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare, zero, negShare, one]]⟩,
  ⟨2, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨6, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨10, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-10, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-12, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, zero, zero, zero, one]]⟩]

theorem i6_batch_eq_43B4 :
    normalize (i6BatchWords43B4.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BatchData43B4 := by
  simp only [i6BatchWords43B4, List.flatMap_cons, List.flatMap_nil, i6ClosedScaleGroup,
    i6_scale_inputs_43B4W0, i6_scale_inputs_43B4W1]
  apply i6_periodExpr_eq_of_compare
  decide +kernel

end QED.ThreeLoopE
