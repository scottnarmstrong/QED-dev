/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate1
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate2
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate31
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate32
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate33
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate41
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate42
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate43
public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate44
public import QED.ThreeLoopE.SetEMastersI6DerivativeEndpoint

/-!
# The fully evaluated endpoint polynomial

The group certificates are assembled using addition of their rational
coefficients. The resulting 58 terms agree with the independently
evaluated HPL expression.
-/

public section

open Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open I6PeriodExpr I6MovingLetter

private def i6CertifiedWordsK1 : List (List I6MovingLetter) :=
  i6BatchWords1B0

private def i6CertifiedDataK1 : I6PeriodExpr :=
[
  ⟨16, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare, negShare, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare, zero, negShare, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare, zero, one, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, negShare, negShare, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, negShare, one, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, one, negShare, negShare]]⟩,
  ⟨-120, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-176, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨64, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-192, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨96, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, one, negShare, negShare]]⟩,
  ⟨-108, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, negShare]]⟩]

private theorem i6_certified_collect_K1 :
    normalize (
      i6BatchData1B0) =
      i6CertifiedDataK1 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel


private theorem i6_batchValue_eq {W : List (List I6MovingLetter)} {P : I6PeriodExpr}
    (h : normalize (W.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) = P) :
    i6BlockValue (W.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) = i6BlockValue P := by
  rw [← h, i6_blockValue_normalize]

private theorem i6_certified_value_K1 :
    i6BlockValue (i6CertifiedWordsK1.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedDataK1 := by
  have e1B0 := i6_batchValue_eq i6_batch_eq_1B0
  rw [← i6_certified_collect_K1, i6_blockValue_normalize]
  simp only [i6CertifiedWordsK1, e1B0]

private def i6CertifiedWordsK2 : List (List I6MovingLetter) :=
  i6BatchWords2B0 ++ i6BatchWords2B1 ++ i6BatchWords2B2

private def i6CertifiedDataK2 : I6PeriodExpr :=
[
  ⟨248, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨336, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨252, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-52, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-56, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-56, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one], [negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, one], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, negShare]]⟩,
  ⟨-64, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨-64, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, negShare, negShare, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare, negShare, zero, negShare, one]]⟩,
  ⟨32, 0, [], [], [[negShare, negShare, zero, one, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, zero, negShare, negShare, one]]⟩,
  ⟨32, 0, [], [], [[negShare, zero, negShare, one, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, zero, one, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨-32, 0, [], [], [[zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-52, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨52, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-64, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-96, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨48, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨48, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, zero, one, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, zero, negShare, negShare]]⟩,
  ⟨184, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-48, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-20, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩]

private theorem i6_certified_collect_K2 :
    normalize (
      i6BatchData2B0 ++ i6BatchData2B1 ++ i6BatchData2B2) =
      i6CertifiedDataK2 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private theorem i6_certified_value_K2 :
    i6BlockValue (i6CertifiedWordsK2.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedDataK2 := by
  have e2B0 := i6_batchValue_eq i6_batch_eq_2B0
  have e2B1 := i6_batchValue_eq i6_batch_eq_2B1
  have e2B2 := i6_batchValue_eq i6_batch_eq_2B2
  rw [← i6_certified_collect_K2, i6_blockValue_normalize]
  simp only [i6CertifiedWordsK2, List.flatMap_append, i6_blockValue_append,
    e2B0, e2B1, e2B2]

private def i6CertifiedWordsK31 : List (List I6MovingLetter) :=
  i6BatchWords31B0 ++ i6BatchWords31B1 ++ i6BatchWords31B2 ++ i6BatchWords31B3

private def i6CertifiedDataK31 : I6PeriodExpr :=
[
  ⟨52, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨14, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-128, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨30, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, one, one]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨64, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨96, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-20, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨-116, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨52, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨40, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨72, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨40, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-88, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-88, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-118, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨56, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨64, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-54, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨42, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-48, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, one, one]]⟩]

private theorem i6_certified_collect_K31 :
    normalize (
      i6BatchData31B0 ++ i6BatchData31B1 ++ i6BatchData31B2 ++ i6BatchData31B3) =
      i6CertifiedDataK31 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private theorem i6_certified_value_K31 :
    i6BlockValue (i6CertifiedWordsK31.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedDataK31 := by
  have e31B0 := i6_batchValue_eq i6_batch_eq_31B0
  have e31B1 := i6_batchValue_eq i6_batch_eq_31B1
  have e31B2 := i6_batchValue_eq i6_batch_eq_31B2
  have e31B3 := i6_batchValue_eq i6_batch_eq_31B3
  rw [← i6_certified_collect_K31, i6_blockValue_normalize]
  simp only [i6CertifiedWordsK31, List.flatMap_append, i6_blockValue_append,
    e31B0, e31B1, e31B2, e31B3]

private def i6CertifiedWordsK32 : List (List I6MovingLetter) :=
  i6BatchWords32B0 ++ i6BatchWords32B1 ++ i6BatchWords32B2 ++ i6BatchWords32B3

private def i6CertifiedDataK32 : I6PeriodExpr :=
[
  ⟨-40, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨32, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨32, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨232, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-36, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-192, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨-156, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-90, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨40, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨10, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-2, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨38, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-2, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨132, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨6, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨84, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-84, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-60, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨18, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-22, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨48, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨48, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨-80, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-44, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨-44, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨44, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨32, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩]

private theorem i6_certified_collect_K32 :
    normalize (
      i6BatchData32B0 ++ i6BatchData32B1 ++ i6BatchData32B2 ++ i6BatchData32B3) =
      i6CertifiedDataK32 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private theorem i6_certified_value_K32 :
    i6BlockValue (i6CertifiedWordsK32.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedDataK32 := by
  have e32B0 := i6_batchValue_eq i6_batch_eq_32B0
  have e32B1 := i6_batchValue_eq i6_batch_eq_32B1
  have e32B2 := i6_batchValue_eq i6_batch_eq_32B2
  have e32B3 := i6_batchValue_eq i6_batch_eq_32B3
  rw [← i6_certified_collect_K32, i6_blockValue_normalize]
  simp only [i6CertifiedWordsK32, List.flatMap_append, i6_blockValue_append,
    e32B0, e32B1, e32B2, e32B3]

private def i6CertifiedWordsK33 : List (List I6MovingLetter) :=
  i6BatchWords33B0 ++ i6BatchWords33B1 ++ i6BatchWords33B2 ++ i6BatchWords33B3

private def i6CertifiedDataK33 : I6PeriodExpr :=
[
  ⟨26, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨48, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨96, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨-72, 0, [], [], [[zero, negShare, negShare, negShare, negShare]]⟩,
  ⟨-196, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨28, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-56, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-74, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨40, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨-42, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨24, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-76, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨82, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨68, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨96, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨-48, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨24, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨48, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-48, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨-48, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨48, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨72, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨42, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-140, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨36, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, one, one]]⟩]

private theorem i6_certified_collect_K33 :
    normalize (
      i6BatchData33B0 ++ i6BatchData33B1 ++ i6BatchData33B2 ++ i6BatchData33B3) =
      i6CertifiedDataK33 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private theorem i6_certified_value_K33 :
    i6BlockValue (i6CertifiedWordsK33.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedDataK33 := by
  have e33B0 := i6_batchValue_eq i6_batch_eq_33B0
  have e33B1 := i6_batchValue_eq i6_batch_eq_33B1
  have e33B2 := i6_batchValue_eq i6_batch_eq_33B2
  have e33B3 := i6_batchValue_eq i6_batch_eq_33B3
  rw [← i6_certified_collect_K33, i6_blockValue_normalize]
  simp only [i6CertifiedWordsK33, List.flatMap_append, i6_blockValue_append,
    e33B0, e33B1, e33B2, e33B3]

private def i6CertifiedWordsK41 : List (List I6MovingLetter) :=
  i6BatchWords41B0 ++ i6BatchWords41B1 ++ i6BatchWords41B2 ++ i6BatchWords41B3 ++
  i6BatchWords41B4

private def i6CertifiedDataK41 : I6PeriodExpr :=
[
  ⟨30, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, one, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-12, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨-24, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-20, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩]

private theorem i6_certified_collect_K41 :
    normalize (
      i6BatchData41B0 ++ i6BatchData41B1 ++ i6BatchData41B2 ++ i6BatchData41B3 ++ i6BatchData41B4) =
      i6CertifiedDataK41 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private theorem i6_certified_value_K41 :
    i6BlockValue (i6CertifiedWordsK41.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedDataK41 := by
  have e41B0 := i6_batchValue_eq i6_batch_eq_41B0
  have e41B1 := i6_batchValue_eq i6_batch_eq_41B1
  have e41B2 := i6_batchValue_eq i6_batch_eq_41B2
  have e41B3 := i6_batchValue_eq i6_batch_eq_41B3
  have e41B4 := i6_batchValue_eq i6_batch_eq_41B4
  rw [← i6_certified_collect_K41, i6_blockValue_normalize]
  simp only [i6CertifiedWordsK41, List.flatMap_append, i6_blockValue_append,
    e41B0, e41B1, e41B2, e41B3, e41B4]

private def i6CertifiedWordsK42 : List (List I6MovingLetter) :=
  i6BatchWords42B0 ++ i6BatchWords42B1 ++ i6BatchWords42B2 ++ i6BatchWords42B3 ++
  i6BatchWords42B4

private def i6CertifiedDataK42 : I6PeriodExpr :=
[
  ⟨-60, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨44, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-10, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨2, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-30, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨14, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨34, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨18, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-46, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨20, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-10, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨-36, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, negShare, one]]⟩,
  ⟨102, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨-76, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨28, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-28, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨12, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨76, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨-102, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨-28, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, one, zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, one, negShare, zero, negShare]]⟩,
  ⟨-28, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, one, zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare, one, zero, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one, negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one, zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, zero, one, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, one, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-4, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, one, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare], [zero, zero, one, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨4, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, zero, negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩]

private theorem i6_certified_collect_K42 :
    normalize (
      i6BatchData42B0 ++ i6BatchData42B1 ++ i6BatchData42B2 ++ i6BatchData42B3 ++ i6BatchData42B4) =
      i6CertifiedDataK42 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private theorem i6_certified_value_K42 :
    i6BlockValue (i6CertifiedWordsK42.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedDataK42 := by
  have e42B0 := i6_batchValue_eq i6_batch_eq_42B0
  have e42B1 := i6_batchValue_eq i6_batch_eq_42B1
  have e42B2 := i6_batchValue_eq i6_batch_eq_42B2
  have e42B3 := i6_batchValue_eq i6_batch_eq_42B3
  have e42B4 := i6_batchValue_eq i6_batch_eq_42B4
  rw [← i6_certified_collect_K42, i6_blockValue_normalize]
  simp only [i6CertifiedWordsK42, List.flatMap_append, i6_blockValue_append,
    e42B0, e42B1, e42B2, e42B3, e42B4]

private def i6CertifiedWordsK43 : List (List I6MovingLetter) :=
  i6BatchWords43B0 ++ i6BatchWords43B1 ++ i6BatchWords43B2 ++ i6BatchWords43B3 ++
  i6BatchWords43B4

private def i6CertifiedDataK43 : I6PeriodExpr :=
[
  ⟨-12, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨-80, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨44, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-26, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-2, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨66, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨58, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨18, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨-22, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-10, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨-60, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨-12, 0, [], [], [[negShare], [negShare, zero, negShare, one]]⟩,
  ⟨-44, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-74, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-76, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨36, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨22, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-12, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨48, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨-22, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨76, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩,
  ⟨76, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨-10, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, zero, one, one]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, zero, one, one]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, zero, zero, one, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨28, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-12, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨-28, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, one, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one, zero, zero, one]]⟩,
  ⟨-24, 0, [], [], [[negShare, zero, one, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨16, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨-28, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨28, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨-10, 0, [], [], [[zero, one, zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one, zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨36, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, one, zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, one, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one, zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, one, negShare, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare, one, zero, negShare]]⟩,
  ⟨4, 0, [], [], [[zero, zero, negShare, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, negShare], [zero, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, one, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, negShare, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare], [zero, one, negShare]]⟩,
  ⟨-18, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨20, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨12, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨-18, 0, [], [], [[zero, zero, zero, one, negShare]]⟩]

private theorem i6_certified_collect_K43 :
    normalize (
      i6BatchData43B0 ++ i6BatchData43B1 ++ i6BatchData43B2 ++ i6BatchData43B3 ++ i6BatchData43B4) =
      i6CertifiedDataK43 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private theorem i6_certified_value_K43 :
    i6BlockValue (i6CertifiedWordsK43.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedDataK43 := by
  have e43B0 := i6_batchValue_eq i6_batch_eq_43B0
  have e43B1 := i6_batchValue_eq i6_batch_eq_43B1
  have e43B2 := i6_batchValue_eq i6_batch_eq_43B2
  have e43B3 := i6_batchValue_eq i6_batch_eq_43B3
  have e43B4 := i6_batchValue_eq i6_batch_eq_43B4
  rw [← i6_certified_collect_K43, i6_blockValue_normalize]
  simp only [i6CertifiedWordsK43, List.flatMap_append, i6_blockValue_append,
    e43B0, e43B1, e43B2, e43B3, e43B4]

private def i6CertifiedWordsK44 : List (List I6MovingLetter) :=
  i6BatchWords44B0 ++ i6BatchWords44B1 ++ i6BatchWords44B2 ++ i6BatchWords44B3

private def i6CertifiedDataK44 : I6PeriodExpr :=
[
  ⟨70, 0, [], [], [[negShare, zero, negShare, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[negShare, zero, negShare, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, zero, negShare, one]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[negShare, zero, one, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, zero, one, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare, zero, zero, one, one]]⟩,
  ⟨16, 0, [], [], [[zero, negShare, zero, one, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, zero, zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare, zero, one, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, zero, negShare, negShare, negShare]]⟩,
  ⟨12, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, one, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, one, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, one, zero, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, negShare, one, zero, one]]⟩,
  ⟨16, 0, [], [], [[zero, one], [zero, negShare, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, one], [zero, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare, negShare, negShare, zero, negShare]]⟩,
  ⟨-72, 0, [], [], [[negShare], [zero, negShare, zero, negShare]]⟩,
  ⟨40, 0, [], [], [[negShare], [zero, negShare, zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one, zero, negShare]]⟩,
  ⟨-40, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨28, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨-60, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, one, zero, one]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, zero, one, one]]⟩,
  ⟨24, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨20, 0, [], [], [[zero, zero, negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, one, zero, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, one, zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨-20, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare, negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨-152, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨136, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨56, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨72, 0, [], [], [[negShare, zero, zero, negShare, negShare]]⟩,
  ⟨-44, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨88, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨96, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨60, 0, [], [], [[negShare, negShare, zero, zero, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare, negShare, zero, zero, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, negShare, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare, negShare, zero, negShare, negShare]]⟩,
  ⟨46, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨48, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨24, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-64, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[zero, negShare, zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨20, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨-24, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨152, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨48, 0, [], [], [[negShare], [negShare, zero, zero, one]]⟩,
  ⟨32, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare], [negShare], [zero, zero, one]]⟩,
  ⟨-32, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨64, 0, [], [], [[negShare], [negShare], [zero, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [zero, zero, one, one]]⟩,
  ⟨-136, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨-72, 0, [], [], [[negShare], [zero, zero, negShare, negShare]]⟩,
  ⟨-64, 0, [], [], [[negShare], [negShare, zero, zero, negShare]]⟩,
  ⟨24, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨-20, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨82, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨-80, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨-36, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-4, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare], [negShare, zero, one]]⟩,
  ⟨-8, 0, [], [], [[negShare], [negShare], [negShare], [zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨-6, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨-10, 0, [], [], [[zero, negShare], [zero, negShare, one]]⟩,
  ⟨-8, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨4, 0, [], [], [[negShare, negShare], [zero, negShare, one]]⟩,
  ⟨4, 0, [], [], [[negShare], [negShare, zero, negShare, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [negShare], [zero, negShare, one]]⟩]

private theorem i6_certified_collect_K44 :
    normalize (
      i6BatchData44B0 ++ i6BatchData44B1 ++ i6BatchData44B2 ++ i6BatchData44B3) =
      i6CertifiedDataK44 := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private theorem i6_certified_value_K44 :
    i6BlockValue (i6CertifiedWordsK44.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedDataK44 := by
  have e44B0 := i6_batchValue_eq i6_batch_eq_44B0
  have e44B1 := i6_batchValue_eq i6_batch_eq_44B1
  have e44B2 := i6_batchValue_eq i6_batch_eq_44B2
  have e44B3 := i6_batchValue_eq i6_batch_eq_44B3
  rw [← i6_certified_collect_K44, i6_blockValue_normalize]
  simp only [i6CertifiedWordsK44, List.flatMap_append, i6_blockValue_append,
    e44B0, e44B1, e44B2, e44B3]

private def i6CertifiedWords : List (List I6MovingLetter) :=
  i6CertifiedWordsK1 ++ i6CertifiedWordsK2 ++ i6CertifiedWordsK31 ++ i6CertifiedWordsK32 ++
  i6CertifiedWordsK33 ++ i6CertifiedWordsK41 ++ i6CertifiedWordsK42 ++ i6CertifiedWordsK43 ++
  i6CertifiedWordsK44

private def i6CertifiedLast : I6PeriodExpr :=
[
  ⟨-56, 0, [], [], [[zero, negShare], [zero, zero, negShare]]⟩,
  ⟨112, 0, [], [], [[zero, zero, zero, negShare, negShare]]⟩,
  ⟨-28, 0, [], [], [[zero, zero, zero, zero, one]]⟩,
  ⟨34, 0, [], [], [[zero, zero, zero, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [negShare], [negShare], [zero, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [negShare], [negShare, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare], [negShare, negShare, zero, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare], [zero, zero, zero, one]]⟩,
  ⟨-64, 0, [], [], [[negShare], [negShare], [zero, negShare, negShare]]⟩,
  ⟨64, 0, [], [], [[negShare], [negShare, zero, negShare, negShare]]⟩,
  ⟨60, 0, [], [], [[negShare], [zero, zero, zero, negShare]]⟩,
  ⟨-80, 0, [], [], [[negShare], [zero, negShare], [negShare, negShare]]⟩,
  ⟨48, 0, [], [], [[negShare, negShare], [negShare, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[zero, negShare], [negShare, negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, negShare], [zero, negShare, negShare]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare], [zero, negShare, negShare]]⟩,
  ⟨44, 0, [], [], [[zero, negShare], [zero, zero, one]]⟩,
  ⟨48, 0, [], [], [[negShare, zero, zero, zero, one]]⟩,
  ⟨-60, 0, [], [], [[negShare, zero, zero, zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [zero, zero, negShare]]⟩,
  ⟨-56, 0, [], [], [[zero, zero, negShare, zero, one]]⟩,
  ⟨96, 0, [], [], [[negShare], [zero, negShare, negShare, negShare]]⟩,
  ⟨-40, 0, [], [], [[zero, negShare], [zero, one, negShare]]⟩,
  ⟨-16, 0, [], [], [[zero, one], [negShare, zero, negShare]]⟩,
  ⟨32, 0, [], [], [[negShare, one], [negShare, zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [zero, negShare, negShare]]⟩,
  ⟨-32, 0, [], [], [[negShare], [negShare, one], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, negShare, one]]⟩,
  ⟨-24, 0, [], [], [[zero, zero, one, zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, one, one]]⟩,
  ⟨-72, 0, [], [], [[zero, zero, zero, one, negShare]]⟩,
  ⟨36, 0, [], [], [[negShare], [zero, one], [zero, negShare]]⟩,
  ⟨40, 0, [], [], [[negShare], [zero, negShare], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, zero, one]]⟩,
  ⟨4, 0, [], [], [[zero, one], [zero, negShare, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare, zero, zero, one]]⟩,
  ⟨-24, 0, [], [], [[zero, negShare, zero, zero, negShare]]⟩,
  ⟨-72, 0, [], [], [[zero, zero, zero, negShare, one]]⟩,
  ⟨32, 0, [], [], [[zero, negShare], [negShare, one, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare, one], [zero, zero, negShare]]⟩,
  ⟨36, 0, [], [], [[zero, zero, negShare, zero, negShare]]⟩,
  ⟨-48, 0, [], [], [[negShare, negShare], [zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, one, one]]⟩,
  ⟨-8, 0, [], [], [[zero, one], [zero, negShare]]⟩,
  ⟨8, 0, [], [], [[zero, one], [negShare, zero, one]]⟩,
  ⟨-4, 0, [], [], [[negShare], [zero, one], [zero, one]]⟩,
  ⟨-4, 0, [], [], [[zero, one], [zero, zero, one]]⟩,
  ⟨24, 0, [], [], [[zero, zero, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [negShare, zero, negShare]]⟩,
  ⟨-8, 0, [], [], [[zero, negShare], [zero, negShare]]⟩,
  ⟨16, 0, [], [], [[zero, negShare], [negShare, negShare]]⟩,
  ⟨16, 0, [], [], [[negShare, one], [zero, negShare]]⟩,
  ⟨-16, 0, [], [], [[negShare, negShare], [negShare, zero, one]]⟩,
  ⟨-16, 0, [], [], [[negShare, one], [negShare, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one], [negShare, negShare]]⟩,
  ⟨8, 0, [], [], [[negShare], [zero, one], [negShare, one]]⟩,
  ⟨8, 0, [], [], [[negShare, negShare], [zero, zero, one]]⟩,
  ⟨8, 0, [], [], [[negShare, one], [zero, zero, one]]⟩]

private theorem i6_certified_collect :
    normalize (
      i6CertifiedDataK1 ++ i6CertifiedDataK2 ++ i6CertifiedDataK31 ++ i6CertifiedDataK32 ++
      i6CertifiedDataK33 ++ i6CertifiedDataK41 ++ i6CertifiedDataK42 ++ i6CertifiedDataK43 ++
      i6CertifiedDataK44) =
      i6CertifiedLast := by
  apply i6_periodExpr_eq_of_compare
  decide +kernel

private theorem i6_certified_cover :
    ∀ p ∈ i6ScaleTable, p.scaleWord ∈ i6CertifiedWords := by
  have h : i6ScaleTable.all (fun p => decide (p.scaleWord ∈ i6CertifiedWords)) = true := by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem i6_certified_distinct : i6CertifiedWords.Nodup := by decide +kernel

private theorem i6_certified_value :
    i6BlockValue (i6CertifiedWords.flatMap fun w => i6ClosedScaleGroup w i6ScaleTable) =
      i6BlockValue i6CertifiedLast := by
  rw [← i6_certified_collect, i6_blockValue_normalize]
  simp only [i6CertifiedWords, List.flatMap_append, i6_blockValue_append,
    i6_certified_value_K1, i6_certified_value_K2, i6_certified_value_K31,
    i6_certified_value_K32, i6_certified_value_K33, i6_certified_value_K41,
    i6_certified_value_K42, i6_certified_value_K43, i6_certified_value_K44]

private theorem i6_certified_last_eval :
    i6BlockValue i6CertifiedLast = i6DerivativeEndpoint := by
  simp only [i6BlockValue, i6CertifiedLast, evaluate, I6PeriodTerm.evaluate, i6FixedValue,
    I6MovingLetter.fixed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, one_pow, one_mul, mul_one, Rat.cast_ofNat, Rat.cast_neg,
    i6DerivativeEndpoint]
  ring

/-- The derivative equals the evaluated fixed HPL endpoint. -/
theorem i6_deriv_eq_endpoint : deriv setEI6F 0 = (i6DerivativeEndpoint : ℂ) := by
  have h := i6_regularScale_words i6ScalePrimitiveData
  change ∀ p ∈ i6RegularScaleData, p.scaleWord.head? ≠ some one at h
  rw [i6_scaleTable_eq] at h
  have he := i6_closeScaleGroups_eval i6CertifiedWords i6ScaleTable
    i6_certified_distinct i6_certified_cover h
  rw [i6_deriv_eq_blockPolynomial]
  change ((i6BlockValue (i6FixedExpand (i6SharePrimitive
    (i6TransportScale i6RegularScaleData)))) : ℂ) = _
  rw [i6_scaleTable_eq, ← he, i6_certified_value, i6_certified_last_eval]

end QED.ThreeLoopE
