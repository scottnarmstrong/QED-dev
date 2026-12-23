/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCertTabZ
public import QED.Polylog.HPLCertTabM
import QED.Polylog.HPLValues
import QED.Polylog.HPLValues3
import QED.Polylog.HPLValues4
import QED.Polylog.HPLAlt4Rel
import QED.Polylog.HPLValuesAlt4
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.LiHalf

/-!
# Reflective HPL integrals: the table of values at `1`

Generated from the theorems `hpl_*_at_one`; each entry is checked against its theorem.
-/

@[expose] public section

open Real

namespace QED.Polylog.HPL

open Letter

/-- A table entry. -/
def hplCertT_0000 : HplCertTab [zero, zero, zero, zero] :=
  .node []
    (by hpl_cert_val hpl_zero_zero_zero_zero_at_one)
    hplCertT_00000 hplCertT_00001 hplCertT_0000m

/-- A table entry. -/
def hplCertT_0001 : HplCertTab [zero, zero, zero, one] :=
  .node [(9, ⟨1, 89⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_one_at_one)
    hplCertT_00010 hplCertT_00011 hplCertT_0001m

/-- A table entry. -/
def hplCertT_000m : HplCertTab [zero, zero, zero, negOne] :=
  .node [(9, ⟨7, 719⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_negOne_at_one)
    hplCertT_000m0 hplCertT_000m1 hplCertT_000mm

/-- A table entry. -/
def hplCertT_0010 : HplCertTab [zero, zero, one, zero] :=
  .node [(9, ⟨-1, 29⟩)]
    (by hpl_cert_val hpl_zero_zero_one_zero_at_one)
    hplCertT_00100 hplCertT_00101 hplCertT_0010m

/-- A table entry. -/
def hplCertT_0011 : HplCertTab [zero, zero, one, one] :=
  .node [(9, ⟨1, 359⟩)]
    (by hpl_cert_val hpl_zero_zero_one_one_at_one)
    hplCertT_00110 hplCertT_00111 hplCertT_0011m

/-- A table entry. -/
def hplCertT_001m : HplCertTab [zero, zero, one, negOne] :=
  .node [(9, ⟨-19, 1439⟩), (10, ⟨7, 3⟩)]
    (by hpl_cert_val hpl_zero_zero_one_negOne_at_one)
    hplCertT_001m0 hplCertT_001m1 hplCertT_001mm

/-- A table entry. -/
def hplCertT_00m0 : HplCertTab [zero, zero, negOne, zero] :=
  .node [(9, ⟨-7, 239⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_zero_at_one)
    hplCertT_00m00 hplCertT_00m01 hplCertT_00m0m

/-- A table entry. -/
def hplCertT_00m1 : HplCertTab [zero, zero, negOne, one] :=
  .node [(9, ⟨-1, 179⟩), (11, ⟨2, 0⟩), (12, ⟨-1, 11⟩), (16, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_one_at_one)
    hplCertT_00m10 hplCertT_00m11 hplCertT_00m1m

/-- A table entry. -/
def hplCertT_00mm : HplCertTab [zero, zero, negOne, negOne] :=
  .node [(9, ⟨-1, 47⟩), (10, ⟨7, 3⟩), (11, ⟨2, 0⟩), (12, ⟨-1, 11⟩), (16, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_negOne_at_one)
    hplCertT_00mm0 hplCertT_00mm1 hplCertT_00mmm

/-- A table entry. -/
def hplCertT_0100 : HplCertTab [zero, one, zero, zero] :=
  .node [(9, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_zero_one_zero_zero_at_one)
    hplCertT_01000 hplCertT_01001 hplCertT_0100m

/-- A table entry. -/
def hplCertT_0101 : HplCertTab [zero, one, zero, one] :=
  .node [(9, ⟨1, 119⟩)]
    (by hpl_cert_val hpl_zero_one_zero_one_at_one)
    hplCertT_01010 hplCertT_01011 hplCertT_0101m

/-- A table entry. -/
def hplCertT_010m : HplCertTab [zero, one, zero, negOne] :=
  .node [(9, ⟨71, 1439⟩), (10, ⟨-7, 1⟩), (11, ⟨-4, 0⟩), (12, ⟨1, 5⟩), (16, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_zero_one_zero_negOne_at_one)
    hplCertT_010m0 hplCertT_010m1 hplCertT_010mm

/-- A table entry. -/
def hplCertT_0110 : HplCertTab [zero, one, one, zero] :=
  .node [(9, ⟨-1, 71⟩)]
    (by hpl_cert_val hpl_zero_one_one_zero_at_one)
    hplCertT_01100 hplCertT_01101 hplCertT_0110m

/-- A table entry. -/
def hplCertT_0111 : HplCertTab [zero, one, one, one] :=
  .node [(9, ⟨1, 89⟩)]
    (by hpl_cert_val hpl_zero_one_one_one_at_one)
    hplCertT_01110 hplCertT_01111 hplCertT_0111m

/-- A table entry. -/
def hplCertT_011m : HplCertTab [zero, one, one, negOne] :=
  .node [(9, ⟨-1, 79⟩), (10, ⟨7, 7⟩), (11, ⟨1, 0⟩), (12, ⟨1, 11⟩), (16, ⟨1, 23⟩)]
    (by hpl_cert_val hpl_zero_one_one_negOne_at_one)
    hplCertT_011m0 hplCertT_011m1 hplCertT_011mm

/-- A table entry. -/
def hplCertT_01m0 : HplCertTab [zero, one, negOne, zero] :=
  .node [(9, ⟨-11, 479⟩), (11, ⟨4, 0⟩), (12, ⟨-1, 5⟩), (16, ⟨1, 5⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_zero_at_one)
    hplCertT_01m00 hplCertT_01m01 hplCertT_01m0m

/-- A table entry. -/
def hplCertT_01m1 : HplCertTab [zero, one, negOne, one] :=
  .node [(9, ⟨7, 287⟩), (11, ⟨-3, 0⟩), (12, ⟨-1, 7⟩), (16, ⟨-1, 7⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_one_at_one)
    hplCertT_01m10 hplCertT_01m11 hplCertT_01m1m

/-- A table entry. -/
def hplCertT_01mm : HplCertTab [zero, one, negOne, negOne] :=
  .node [(9, ⟨7, 287⟩), (10, ⟨-21, 7⟩), (11, ⟨-2, 0⟩), (12, ⟨5, 23⟩), (16, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_negOne_at_one)
    hplCertT_01mm0 hplCertT_01mm1 hplCertT_01mmm

/-- A table entry. -/
def hplCertT_0m00 : HplCertTab [zero, negOne, zero, zero] :=
  .node [(9, ⟨7, 239⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_zero_at_one)
    hplCertT_0m000 hplCertT_0m001 hplCertT_0m00m

/-- A table entry. -/
def hplCertT_0m01 : HplCertTab [zero, negOne, zero, one] :=
  .node [(9, ⟨1, 479⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_one_at_one)
    hplCertT_0m010 hplCertT_0m011 hplCertT_0m01m

/-- A table entry. -/
def hplCertT_0m0m : HplCertTab [zero, negOne, zero, negOne] :=
  .node [(9, ⟨13, 287⟩), (10, ⟨-7, 1⟩), (11, ⟨-4, 0⟩), (12, ⟨1, 5⟩), (16, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_negOne_at_one)
    hplCertT_0m0m0 hplCertT_0m0m1 hplCertT_0m0mm

/-- A table entry. -/
def hplCertT_0m10 : HplCertTab [zero, negOne, one, zero] :=
  .node [(9, ⟨13, 1439⟩), (11, ⟨-4, 0⟩), (12, ⟨1, 5⟩), (16, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_zero_at_one)
    hplCertT_0m100 hplCertT_0m101 hplCertT_0m10m

/-- A table entry. -/
def hplCertT_0m11 : HplCertTab [zero, negOne, one, one] :=
  .node [(9, ⟨-11, 719⟩), (11, ⟨3, 0⟩), (16, ⟨1, 7⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_one_at_one)
    hplCertT_0m110 hplCertT_0m111 hplCertT_0m11m

/-- A table entry. -/
def hplCertT_0m1m : HplCertTab [zero, negOne, one, negOne] :=
  .node [(9, ⟨-7, 719⟩), (10, ⟨21, 7⟩), (12, ⟨-1, 3⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_negOne_at_one)
    hplCertT_0m1m0 hplCertT_0m1m1 hplCertT_0m1mm

/-- A table entry. -/
def hplCertT_0mm0 : HplCertTab [zero, negOne, negOne, zero] :=
  .node [(9, ⟨-1, 287⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_zero_at_one)
    hplCertT_0mm00 hplCertT_0mm01 hplCertT_0mm0m

/-- A table entry. -/
def hplCertT_0mm1 : HplCertTab [zero, negOne, negOne, one] :=
  .node [(9, ⟨-1, 79⟩), (11, ⟨2, 0⟩), (12, ⟨1, 23⟩), (16, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_one_at_one)
    hplCertT_0mm10 hplCertT_0mm11 hplCertT_0mm1m

/-- A table entry. -/
def hplCertT_0mmm : HplCertTab [zero, negOne, negOne, negOne] :=
  .node [(9, ⟨1, 89⟩), (10, ⟨-7, 7⟩), (11, ⟨-1, 0⟩), (12, ⟨1, 23⟩), (16, ⟨-1, 23⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_negOne_at_one)
    hplCertT_0mmm0 hplCertT_0mmm1 hplCertT_0mmmm

/-- A table entry. -/
def hplCertT_m000 : HplCertTab [negOne, zero, zero, zero] :=
  .node [(9, ⟨-7, 719⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_zero_at_one)
    hplCertT_m0000 hplCertT_m0001 hplCertT_m000m

/-- A table entry. -/
def hplCertT_m001 : HplCertTab [negOne, zero, zero, one] :=
  .node [(9, ⟨1, 59⟩), (10, ⟨-3, 3⟩), (11, ⟨-2, 0⟩), (12, ⟨1, 11⟩), (16, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_one_at_one)
    hplCertT_m0010 hplCertT_m0011 hplCertT_m001m

/-- A table entry. -/
def hplCertT_m00m : HplCertTab [negOne, zero, zero, negOne] :=
  .node [(9, ⟨-1, 287⟩), (10, ⟨3, 3⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_negOne_at_one)
    hplCertT_m00m0 hplCertT_m00m1 hplCertT_m00mm

/-- A table entry. -/
def hplCertT_m010 : HplCertTab [negOne, zero, one, zero] :=
  .node [(9, ⟨-17, 479⟩), (10, ⟨3, 1⟩), (11, ⟨4, 0⟩), (12, ⟨-1, 5⟩), (16, ⟨1, 5⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_zero_at_one)
    hplCertT_m0100 hplCertT_m0101 hplCertT_m010m

/-- A table entry. -/
def hplCertT_m011 : HplCertTab [negOne, zero, one, one] :=
  .node [(9, ⟨1, 287⟩), (10, ⟨1, 7⟩), (11, ⟨-1, 0⟩), (12, ⟨1, 23⟩), (16, ⟨-1, 23⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_one_at_one)
    hplCertT_m0110 hplCertT_m0111 hplCertT_m011m

/-- A table entry. -/
def hplCertT_m01m : HplCertTab [negOne, zero, one, negOne] :=
  .node [(9, ⟨-7, 179⟩), (10, ⟨13, 7⟩), (11, ⟨4, 0⟩), (12, ⟨1, 11⟩), (16, ⟨1, 5⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_negOne_at_one)
    hplCertT_m01m0 hplCertT_m01m1 hplCertT_m01mm

/-- A table entry. -/
def hplCertT_m0m0 : HplCertTab [negOne, zero, negOne, zero] :=
  .node [(9, ⟨-11, 287⟩), (10, ⟨2, 0⟩), (11, ⟨4, 0⟩), (12, ⟨-1, 5⟩), (16, ⟨1, 5⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_zero_at_one)
    hplCertT_m0m00 hplCertT_m0m01 hplCertT_m0m0m

/-- A table entry. -/
def hplCertT_m0m1 : HplCertTab [negOne, zero, negOne, one] :=
  .node [(9, ⟨5, 143⟩), (10, ⟨-1, 0⟩), (11, ⟨-4, 0⟩), (12, ⟨-1, 11⟩), (16, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_one_at_one)
    hplCertT_m0m10 hplCertT_m0m11 hplCertT_m0m1m

/-- A table entry. -/
def hplCertT_m0mm : HplCertTab [negOne, zero, negOne, negOne] :=
  .node [(9, ⟨-1, 29⟩), (10, ⟨11, 3⟩), (11, ⟨3, 0⟩), (12, ⟨-1, 7⟩), (16, ⟨1, 7⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_negOne_at_one)
    hplCertT_m0mm0 hplCertT_m0mm1 hplCertT_m0mmm

/-- A table entry. -/
def hplCertT_m100 : HplCertTab [negOne, one, zero, zero] :=
  .node [(9, ⟨19, 1439⟩), (10, ⟨-3, 3⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_zero_at_one)
    hplCertT_m1000 hplCertT_m1001 hplCertT_m100m

/-- A table entry. -/
def hplCertT_m101 : HplCertTab [negOne, one, zero, one] :=
  .node [(9, ⟨19, 1439⟩), (10, ⟨-1, 3⟩), (11, ⟨-1, 0⟩), (12, ⟨-1, 23⟩), (16, ⟨-1, 23⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_one_at_one)
    hplCertT_m1010 hplCertT_m1011 hplCertT_m101m

/-- A table entry. -/
def hplCertT_m10m : HplCertTab [negOne, one, zero, negOne] :=
  .node [(9, ⟨11, 239⟩), (10, ⟨-13, 3⟩), (11, ⟨-4, 0⟩), (12, ⟨1, 7⟩), (16, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_negOne_at_one)
    hplCertT_m10m0 hplCertT_m10m1 hplCertT_m10mm

/-- A table entry. -/
def hplCertT_m110 : HplCertTab [negOne, one, one, zero] :=
  .node [(9, ⟨-1, 719⟩), (10, ⟨1, 7⟩), (11, ⟨-1, 0⟩), (16, ⟨-1, 23⟩)]
    (by hpl_cert_val hpl_negOne_one_one_zero_at_one)
    hplCertT_m1100 hplCertT_m1101 hplCertT_m110m

/-- A table entry. -/
def hplCertT_m111 : HplCertTab [negOne, one, one, one] :=
  .node [(11, ⟨1, 0⟩)]
    (by hpl_cert_val hpl_negOne_one_one_one_at_one)
    hplCertT_m1110 hplCertT_m1111 hplCertT_m111m

/-- A table entry. -/
def hplCertT_m11m : HplCertTab [negOne, one, one, negOne] :=
  .node [(9, ⟨-1, 287⟩), (10, ⟨7, 7⟩), (12, ⟨-1, 23⟩), (16, ⟨1, 23⟩)]
    (by hpl_cert_val hpl_negOne_one_one_negOne_at_one)
    hplCertT_m11m0 hplCertT_m11m1 hplCertT_m11mm

/-- A table entry. -/
def hplCertT_m1m0 : HplCertTab [negOne, one, negOne, zero] :=
  .node [(9, ⟨1, 359⟩), (10, ⟨-1, 0⟩), (12, ⟨1, 23⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_zero_at_one)
    hplCertT_m1m00 hplCertT_m1m01 hplCertT_m1m0m

/-- A table entry. -/
def hplCertT_m1m1 : HplCertTab [negOne, one, negOne, one] :=
  .node [(9, ⟨1, 1439⟩), (10, ⟨1, 3⟩), (12, ⟨-1, 23⟩), (16, ⟨1, 23⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_one_at_one)
    hplCertT_m1m10 hplCertT_m1m11 hplCertT_m1m1m

/-- A table entry. -/
def hplCertT_m1mm : HplCertTab [negOne, one, negOne, negOne] :=
  .node [(9, ⟨1, 29⟩), (10, ⟨-23, 7⟩), (11, ⟨-3, 0⟩), (12, ⟨1, 5⟩), (16, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_negOne_at_one)
    hplCertT_m1mm0 hplCertT_m1mm1 hplCertT_m1mmm

/-- A table entry. -/
def hplCertT_mm00 : HplCertTab [negOne, negOne, zero, zero] :=
  .node [(9, ⟨1, 47⟩), (10, ⟨-1, 0⟩), (11, ⟨-2, 0⟩), (12, ⟨1, 11⟩), (16, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_zero_at_one)
    hplCertT_mm000 hplCertT_mm001 hplCertT_mm00m

/-- A table entry. -/
def hplCertT_mm01 : HplCertTab [negOne, negOne, zero, one] :=
  .node [(9, ⟨1, 479⟩), (10, ⟨-5, 7⟩), (12, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_one_at_one)
    hplCertT_mm010 hplCertT_mm011 hplCertT_mm01m

/-- A table entry. -/
def hplCertT_mm0m : HplCertTab [negOne, negOne, zero, negOne] :=
  .node [(9, ⟨1, 29⟩), (10, ⟨-23, 7⟩), (11, ⟨-3, 0⟩), (12, ⟨1, 5⟩), (16, ⟨-1, 7⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_negOne_at_one)
    hplCertT_mm0m0 hplCertT_mm0m1 hplCertT_mm0mm

/-- A table entry. -/
def hplCertT_mm10 : HplCertTab [negOne, negOne, one, zero] :=
  .node [(9, ⟨-7, 287⟩), (10, ⟨13, 7⟩), (11, ⟨2, 0⟩), (12, ⟨-1, 23⟩), (16, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_zero_at_one)
    hplCertT_mm100 hplCertT_mm101 hplCertT_mm10m

/-- A table entry. -/
def hplCertT_mm11 : HplCertTab [negOne, negOne, one, one] :=
  .node [(9, ⟨1, 719⟩), (10, ⟨-1, 7⟩), (16, ⟨1, 23⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_one_at_one)
    hplCertT_mm110 hplCertT_mm111 hplCertT_mm11m

/-- A table entry. -/
def hplCertT_mm1m : HplCertTab [negOne, negOne, one, negOne] :=
  .node [(9, ⟨-1, 29⟩), (10, ⟨11, 3⟩), (11, ⟨3, 0⟩), (12, ⟨-1, 7⟩), (16, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_negOne_at_one)
    hplCertT_mm1m0 hplCertT_mm1m1 hplCertT_mm1mm

/-- A table entry. -/
def hplCertT_mmm0 : HplCertTab [negOne, negOne, negOne, zero] :=
  .node [(9, ⟨-1, 89⟩), (10, ⟨1, 0⟩), (11, ⟨1, 0⟩), (12, ⟨-1, 11⟩), (16, ⟨1, 23⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_zero_at_one)
    hplCertT_mmm00 hplCertT_mmm01 hplCertT_mmm0m

/-- A table entry. -/
def hplCertT_mmm1 : HplCertTab [negOne, negOne, negOne, one] :=
  .node [(9, ⟨1, 89⟩), (10, ⟨-7, 7⟩), (11, ⟨-1, 0⟩), (12, ⟨1, 23⟩), (16, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_one_at_one)
    hplCertT_mmm10 hplCertT_mmm11 hplCertT_mmm1m

/-- A table entry. -/
def hplCertT_mmmm : HplCertTab [negOne, negOne, negOne, negOne] :=
  .node [(16, ⟨1, 23⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_negOne_at_one)
    hplCertT_mmmm0 hplCertT_mmmm1 hplCertT_mmmmm

/-- A table entry. -/
def hplCertT_000 : HplCertTab [zero, zero, zero] :=
  .node []
    (by hpl_cert_val hpl_zero_zero_zero_at_one) hplCertT_0000 hplCertT_0001 hplCertT_000m

/-- A table entry. -/
def hplCertT_001 : HplCertTab [zero, zero, one] :=
  .node [(5, ⟨1, 0⟩)]
    (by hpl_cert_val hpl_zero_zero_one_at_one) hplCertT_0010 hplCertT_0011 hplCertT_001m

/-- A table entry. -/
def hplCertT_00m : HplCertTab [zero, zero, negOne] :=
  .node [(5, ⟨3, 3⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_at_one) hplCertT_00m0 hplCertT_00m1 hplCertT_00mm

/-- A table entry. -/
def hplCertT_010 : HplCertTab [zero, one, zero] :=
  .node [(5, ⟨-2, 0⟩)]
    (by hpl_cert_val hpl_zero_one_zero_at_one) hplCertT_0100 hplCertT_0101 hplCertT_010m

/-- A table entry. -/
def hplCertT_011 : HplCertTab [zero, one, one] :=
  .node [(5, ⟨1, 0⟩)]
    (by hpl_cert_val hpl_zero_one_one_at_one) hplCertT_0110 hplCertT_0111 hplCertT_011m

/-- A table entry. -/
def hplCertT_01m : HplCertTab [zero, one, negOne] :=
  .node [(5, ⟨-1, 0⟩), (6, ⟨1, 3⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_at_one) hplCertT_01m0 hplCertT_01m1 hplCertT_01mm

/-- A table entry. -/
def hplCertT_0m0 : HplCertTab [zero, negOne, zero] :=
  .node [(5, ⟨-3, 1⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_at_one) hplCertT_0m00 hplCertT_0m01 hplCertT_0m0m

/-- A table entry. -/
def hplCertT_0m1 : HplCertTab [zero, negOne, one] :=
  .node [(5, ⟨13, 7⟩), (6, ⟨-1, 3⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_at_one) hplCertT_0m10 hplCertT_0m11 hplCertT_0m1m

/-- A table entry. -/
def hplCertT_0mm : HplCertTab [zero, negOne, negOne] :=
  .node [(5, ⟨1, 7⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_at_one) hplCertT_0mm0 hplCertT_0mm1 hplCertT_0mmm

/-- A table entry. -/
def hplCertT_m00 : HplCertTab [negOne, zero, zero] :=
  .node [(5, ⟨3, 3⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_at_one) hplCertT_m000 hplCertT_m001 hplCertT_m00m

/-- A table entry. -/
def hplCertT_m01 : HplCertTab [negOne, zero, one] :=
  .node [(5, ⟨-5, 7⟩), (6, ⟨1, 5⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_at_one) hplCertT_m010 hplCertT_m011 hplCertT_m01m

/-- A table entry. -/
def hplCertT_m0m : HplCertTab [negOne, zero, negOne] :=
  .node [(5, ⟨-1, 3⟩), (6, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_at_one) hplCertT_m0m0 hplCertT_m0m1 hplCertT_m0mm

/-- A table entry. -/
def hplCertT_m10 : HplCertTab [negOne, one, zero] :=
  .node [(5, ⟨-1, 0⟩), (6, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_at_one) hplCertT_m100 hplCertT_m101 hplCertT_m10m

/-- A table entry. -/
def hplCertT_m11 : HplCertTab [negOne, one, one] :=
  .node [(5, ⟨7, 7⟩), (6, ⟨-1, 11⟩), (8, ⟨1, 5⟩)]
    (by hpl_cert_val (hpl_negOne_one_one_at_one.trans Li_three_one_half))
    hplCertT_m110 hplCertT_m111 hplCertT_m11m

/-- A table entry. -/
def hplCertT_m1m : HplCertTab [negOne, one, negOne] :=
  .node [(5, ⟨-1, 3⟩), (6, ⟨1, 11⟩), (8, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_at_one) hplCertT_m1m0 hplCertT_m1m1 hplCertT_m1mm

/-- A table entry. -/
def hplCertT_mm0 : HplCertTab [negOne, negOne, zero] :=
  .node [(5, ⟨1, 7⟩), (6, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_at_one) hplCertT_mm00 hplCertT_mm01 hplCertT_mm0m

/-- A table entry. -/
def hplCertT_mm1 : HplCertTab [negOne, negOne, one] :=
  .node [(5, ⟨1, 7⟩), (8, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_at_one) hplCertT_mm10 hplCertT_mm11 hplCertT_mm1m

/-- A table entry. -/
def hplCertT_mmm : HplCertTab [negOne, negOne, negOne] :=
  .node [(8, ⟨1, 5⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_at_one) hplCertT_mmm0 hplCertT_mmm1 hplCertT_mmmm

/-- A table entry. -/
def hplCertT_00 : HplCertTab [zero, zero] :=
  .node []
    (by hpl_cert_val hpl_zero_zero_at_one) hplCertT_000 hplCertT_001 hplCertT_00m

/-- A table entry. -/
def hplCertT_01 : HplCertTab [zero, one] :=
  .node [(3, ⟨1, 5⟩)]
    (by hpl_cert_val hpl_zero_one_at_one) hplCertT_010 hplCertT_011 hplCertT_01m

/-- A table entry. -/
def hplCertT_0m : HplCertTab [zero, negOne] :=
  .node [(3, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_zero_negOne_at_one) hplCertT_0m0 hplCertT_0m1 hplCertT_0mm

/-- A table entry. -/
def hplCertT_m0 : HplCertTab [negOne, zero] :=
  .node [(3, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_negOne_zero_at_one) hplCertT_m00 hplCertT_m01 hplCertT_m0m

/-- A table entry. -/
def hplCertT_m1 : HplCertTab [negOne, one] :=
  .node [(3, ⟨1, 11⟩), (4, ⟨-1, 1⟩)]
    (by hpl_cert_val hpl_negOne_one_at_one) hplCertT_m10 hplCertT_m11 hplCertT_m1m

/-- A table entry. -/
def hplCertT_mm : HplCertTab [negOne, negOne] :=
  .node [(4, ⟨1, 1⟩)]
    (by hpl_cert_val hpl_negOne_negOne_at_one) hplCertT_mm0 hplCertT_mm1 hplCertT_mmm

/-- A table entry. -/
def hplCertT_0 : HplCertTab [zero] :=
  .node []
    (by hpl_cert_val hpl_zero_at_one) hplCertT_00 hplCertT_01 hplCertT_0m

/-- A table entry. -/
def hplCertT_m : HplCertTab [negOne] :=
  .node [(2, ⟨1, 0⟩)]
    (by hpl_cert_val hpl_negOne_at_one) hplCertT_m0 hplCertT_m1 hplCertT_mm

/-- The table of the values at `1` of all words of weight at most five not starting with `1`. -/
def hplCertTable : HplCertTab [] :=
  .node [(1, ⟨1, 0⟩)] (by hpl_cert_val hpl_nil) hplCertT_0 .empty hplCertT_m

theorem hplCertTable_sound {w : List Letter} {v : HplCertK} (h : hplCertTable.get w = some v) :
    hpl w 1 = v.val := hplCertTable.sound h

end QED.Polylog.HPL
