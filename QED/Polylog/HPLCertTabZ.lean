/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCertTab
import QED.Polylog.HPLValues5
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.HPLValuesAlt5A
import QED.Polylog.HPLValuesAlt5B
import QED.Polylog.HPLValuesAlt5C
import QED.Polylog.HPLValuesAlt5D

/-!
# Reflective HPL integrals: values of weight five, first letter `0`

Generated from the theorems `hpl_*_at_one`; each entry is checked against its theorem.
-/

@[expose] public section

open Real

namespace QED.Polylog.HPL

open Letter

theorem hplCert_zero5 : hpl [zero, zero, zero, zero, zero] 1 = 0 := by
  rw [hpl_of_allZero (by decide)]; simp

/-- A table entry. -/
def hplCertT_00000 : HplCertTab [zero, zero, zero, zero, zero] :=
  .node []
    (by hpl_cert_val hplCert_zero5) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00001 : HplCertTab [zero, zero, zero, zero, one] :=
  .node [(7, ⟨1, 0⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0000m : HplCertTab [zero, zero, zero, zero, negOne] :=
  .node [(7, ⟨15, 15⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00010 : HplCertTab [zero, zero, zero, one, zero] :=
  .node [(7, ⟨-4, 0⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00011 : HplCertTab [zero, zero, zero, one, one] :=
  .node [(7, ⟨2, 0⟩), (15, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0001m : HplCertTab [zero, zero, zero, one, negOne] :=
  .node [(7, ⟨-2, 0⟩), (15, ⟨1, 15⟩), (18, ⟨1, 47⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_000m0 : HplCertTab [zero, zero, zero, negOne, zero] :=
  .node [(7, ⟨-15, 3⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_000m1 : HplCertTab [zero, zero, zero, negOne, one] :=
  .node [(7, ⟨91, 31⟩), (15, ⟨-1, 7⟩), (18, ⟨-1, 47⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_000mm : HplCertTab [zero, zero, zero, negOne, negOne] :=
  .node [(7, ⟨-29, 31⟩), (15, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_zero_zero_zero_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00100 : HplCertTab [zero, zero, one, zero, zero] :=
  .node [(7, ⟨6, 0⟩)]
    (by hpl_cert_val hpl_zero_zero_one_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00101 : HplCertTab [zero, zero, one, zero, one] :=
  .node [(7, ⟨-11, 1⟩), (15, ⟨1, 1⟩)]
    (by hpl_cert_val hpl_zero_zero_one_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0010m : HplCertTab [zero, zero, one, zero, negOne] :=
  .node [(7, ⟨21, 31⟩), (15, ⟨-1, 23⟩)]
    (by hpl_cert_val hpl_zero_zero_one_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00110 : HplCertTab [zero, zero, one, one, zero] :=
  .node [(7, ⟨-1, 1⟩)]
    (by hpl_cert_val hpl_zero_zero_one_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00111 : HplCertTab [zero, zero, one, one, one] :=
  .node [(7, ⟨2, 0⟩), (15, ⟨-1, 5⟩)]
    (by hpl_cert_val hpl_zero_zero_one_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0011m : HplCertTab [zero, zero, one, one, negOne] :=
  .node [(7, ⟨151, 63⟩), (13, ⟨-2, 0⟩), (15, ⟨-1, 95⟩), (18, ⟨-1, 95⟩), (22, ⟨-2, 0⟩),
    (24, ⟨1, 17⟩), (32, ⟨-1, 14⟩)]
    (by hpl_cert_val hpl_zero_zero_one_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_001m0 : HplCertTab [zero, zero, one, negOne, zero] :=
  .node [(7, ⟨171, 31⟩), (15, ⟨-7, 47⟩), (18, ⟨-1, 15⟩)]
    (by hpl_cert_val hpl_zero_zero_one_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_001m1 : HplCertTab [zero, zero, one, negOne, one] :=
  .node [(7, ⟨-159, 63⟩), (13, ⟨-2, 0⟩), (15, ⟨5, 15⟩), (18, ⟨11, 1439⟩), (20, ⟨-7, 7⟩),
    (24, ⟨-1, 35⟩), (32, ⟨1, 59⟩)]
    (by hpl_cert_val hpl_zero_zero_one_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_001mm : HplCertTab [zero, zero, one, negOne, negOne] :=
  .node [(7, ⟨47, 7⟩), (13, ⟨-4, 0⟩), (15, ⟨-13, 95⟩), (18, ⟨-49, 1439⟩), (20, ⟨7, 7⟩),
    (22, ⟨-2, 0⟩), (24, ⟨1, 35⟩), (32, ⟨-1, 19⟩)]
    (by hpl_cert_val hpl_zero_zero_one_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00m00 : HplCertTab [zero, zero, negOne, zero, zero] :=
  .node [(7, ⟨45, 7⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00m01 : HplCertTab [zero, zero, negOne, zero, one] :=
  .node [(7, ⟨-67, 15⟩), (15, ⟨3, 7⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00m0m : HplCertTab [zero, zero, negOne, zero, negOne] :=
  .node [(7, ⟨41, 31⟩), (15, ⟨-5, 47⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00m10 : HplCertTab [zero, zero, negOne, one, zero] :=
  .node [(7, ⟨-139, 31⟩), (18, ⟨1, 15⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00m11 : HplCertTab [zero, zero, negOne, one, one] :=
  .node [(7, ⟨15, 7⟩), (13, ⟨2, 0⟩), (15, ⟨-13, 47⟩), (18, ⟨1, 359⟩), (24, ⟨1, 35⟩), (32, ⟨-1, 59⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00m1m : HplCertTab [zero, zero, negOne, one, negOne] :=
  .node [(7, ⟨-15, 7⟩), (15, ⟨1, 11⟩), (18, ⟨11, 1439⟩), (22, ⟨2, 0⟩), (24, ⟨-1, 11⟩),
    (32, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00mm0 : HplCertTab [zero, zero, negOne, negOne, zero] :=
  .node [(7, ⟨23, 15⟩), (15, ⟨-7, 47⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00mm1 : HplCertTab [zero, zero, negOne, negOne, one] :=
  .node [(7, ⟨-153, 31⟩), (13, ⟨4, 0⟩), (15, ⟨1, 7⟩), (18, ⟨19, 719⟩), (20, ⟨-7, 7⟩),
    (24, ⟨1, 17⟩), (32, ⟨-1, 29⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_00mmm : HplCertTab [zero, zero, negOne, negOne, negOne] :=
  .node [(7, ⟨-33, 31⟩), (13, ⟨2, 0⟩), (15, ⟨-1, 11⟩), (20, ⟨7, 7⟩), (22, ⟨2, 0⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 14⟩)]
    (by hpl_cert_val hpl_zero_zero_negOne_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01000 : HplCertTab [zero, one, zero, zero, zero] :=
  .node [(7, ⟨-4, 0⟩)]
    (by hpl_cert_val hpl_zero_one_zero_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01001 : HplCertTab [zero, one, zero, zero, one] :=
  .node [(7, ⟨9, 1⟩), (15, ⟨-1, 2⟩)]
    (by hpl_cert_val hpl_zero_one_zero_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0100m : HplCertTab [zero, one, zero, zero, negOne] :=
  .node [(7, ⟨11, 31⟩), (15, ⟨1, 47⟩)]
    (by hpl_cert_val hpl_zero_one_zero_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01010 : HplCertTab [zero, one, zero, one, zero] :=
  .node [(7, ⟨2, 0⟩), (15, ⟨-1, 2⟩)]
    (by hpl_cert_val hpl_zero_one_zero_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01011 : HplCertTab [zero, one, zero, one, one] :=
  .node [(7, ⟨-11, 1⟩), (15, ⟨1, 1⟩)]
    (by hpl_cert_val hpl_zero_one_zero_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0101m : HplCertTab [zero, one, zero, one, negOne] :=
  .node [(7, ⟨-227, 31⟩), (13, ⟨8, 0⟩), (15, ⟨-7, 47⟩), (18, ⟨83, 1439⟩), (22, ⟨4, 0⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 9⟩)]
    (by hpl_cert_val hpl_zero_one_zero_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_010m0 : HplCertTab [zero, one, zero, negOne, zero] :=
  .node [(7, ⟨-2, 0⟩), (15, ⟨1, 23⟩)]
    (by hpl_cert_val hpl_zero_one_zero_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_010m1 : HplCertTab [zero, one, zero, negOne, one] :=
  .node [(7, ⟨259, 63⟩), (13, ⟨-4, 0⟩), (15, ⟨1, 11⟩), (18, ⟨-83, 1439⟩), (20, ⟨7, 3⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_zero_one_zero_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_010mm : HplCertTab [zero, one, zero, negOne, negOne] :=
  .node [(7, ⟨103, 31⟩), (13, ⟨-4, 0⟩), (15, ⟨7, 95⟩), (20, ⟨-7, 3⟩), (22, ⟨-4, 0⟩),
    (24, ⟨1, 8⟩), (32, ⟨-2, 14⟩)]
    (by hpl_cert_val hpl_zero_one_zero_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01100 : HplCertTab [zero, one, one, zero, zero] :=
  .node [(7, ⟨-1, 1⟩), (15, ⟨1, 5⟩)]
    (by hpl_cert_val hpl_zero_one_one_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01101 : HplCertTab [zero, one, one, zero, one] :=
  .node [(7, ⟨9, 1⟩), (15, ⟨-1, 2⟩)]
    (by hpl_cert_val hpl_zero_one_one_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0110m : HplCertTab [zero, one, one, zero, negOne] :=
  .node [(7, ⟨53, 63⟩), (15, ⟨-1, 31⟩)]
    (by hpl_cert_val hpl_zero_one_one_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01110 : HplCertTab [zero, one, one, one, zero] :=
  .node [(7, ⟨-3, 0⟩), (15, ⟨1, 5⟩)]
    (by hpl_cert_val hpl_zero_one_one_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01111 : HplCertTab [zero, one, one, one, one] :=
  .node [(7, ⟨1, 0⟩)]
    (by hpl_cert_val hpl_zero_one_one_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0111m : HplCertTab [zero, one, one, one, negOne] :=
  .node [(7, ⟨-1, 31⟩), (13, ⟨-2, 0⟩), (15, ⟨7, 47⟩), (18, ⟨-1, 719⟩), (22, ⟨-1, 0⟩),
    (24, ⟨1, 17⟩), (32, ⟨-1, 39⟩)]
    (by hpl_cert_val hpl_zero_one_one_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_011m0 : HplCertTab [zero, one, one, negOne, zero] :=
  .node [(7, ⟨99, 63⟩), (13, ⟨-4, 0⟩), (15, ⟨19, 95⟩), (18, ⟨-53, 1439⟩), (24, ⟨-1, 17⟩),
    (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_zero_one_one_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_011m1 : HplCertTab [zero, one, one, negOne, one] :=
  .node [(7, ⟨29, 63⟩), (13, ⟨4, 0⟩), (15, ⟨-35, 95⟩), (18, ⟨53, 1439⟩), (20, ⟨-7, 15⟩),
    (24, ⟨-5, 71⟩), (32, ⟨-1, 29⟩)]
    (by hpl_cert_val hpl_zero_one_one_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_011mm : HplCertTab [zero, one, one, negOne, negOne] :=
  .node [(7, ⟨-277, 63⟩), (13, ⟨4, 0⟩), (15, ⟨1, 31⟩), (18, ⟨17, 1439⟩), (20, ⟨7, 15⟩),
    (22, ⟨3, 0⟩), (24, ⟨1, 71⟩), (32, ⟨11, 119⟩)]
    (by hpl_cert_val hpl_zero_one_one_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01m00 : HplCertTab [zero, one, negOne, zero, zero] :=
  .node [(7, ⟨-139, 31⟩), (15, ⟨1, 7⟩), (18, ⟨1, 15⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01m01 : HplCertTab [zero, one, negOne, zero, one] :=
  .node [(7, ⟨363, 63⟩), (15, ⟨-13, 23⟩), (18, ⟨1, 95⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01m0m : HplCertTab [zero, one, negOne, zero, negOne] :=
  .node [(7, ⟨-507, 31⟩), (13, ⟨16, 0⟩), (15, ⟨-1, 23⟩), (18, ⟨17, 179⟩), (22, ⟨8, 0⟩),
    (24, ⟨-1, 8⟩), (32, ⟨1, 4⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01m10 : HplCertTab [zero, one, negOne, one, zero] :=
  .node [(7, ⟨-19, 3⟩), (13, ⟨8, 0⟩), (15, ⟨-1, 5⟩), (18, ⟨23, 719⟩), (24, ⟨1, 8⟩), (32, ⟨-1, 14⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01m11 : HplCertTab [zero, one, negOne, one, one] :=
  .node [(7, ⟨29, 63⟩), (13, ⟨-6, 0⟩), (15, ⟨7, 15⟩), (18, ⟨-19, 479⟩), (24, ⟨1, 23⟩),
    (32, ⟨1, 19⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01m1m : HplCertTab [zero, one, negOne, one, negOne] :=
  .node [(7, ⟨1, 0⟩), (15, ⟨-1, 15⟩), (18, ⟨7, 479⟩), (22, ⟨-3, 0⟩), (24, ⟨-1, 23⟩), (32, ⟨-1, 7⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01mm0 : HplCertTab [zero, one, negOne, negOne, zero] :=
  .node [(7, ⟨7, 7⟩), (13, ⟨-4, 0⟩), (15, ⟨23, 95⟩), (18, ⟨-19, 719⟩), (24, ⟨-1, 17⟩),
    (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01mm1 : HplCertTab [zero, one, negOne, negOne, one] :=
  .node [(7, ⟨405, 63⟩), (13, ⟨-4, 0⟩), (15, ⟨-7, 31⟩), (18, ⟨-53, 1439⟩), (20, ⟨21, 15⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_01mmm : HplCertTab [zero, one, negOne, negOne, negOne] :=
  .node [(7, ⟨-39, 7⟩), (13, ⟨4, 0⟩), (15, ⟨7, 95⟩), (18, ⟨17, 479⟩), (20, ⟨-21, 15⟩),
    (22, ⟨1, 0⟩), (24, ⟨1, 17⟩), (32, ⟨1, 119⟩)]
    (by hpl_cert_val hpl_zero_one_negOne_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m000 : HplCertTab [zero, negOne, zero, zero, zero] :=
  .node [(7, ⟨-15, 3⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m001 : HplCertTab [zero, negOne, zero, zero, one] :=
  .node [(7, ⟨83, 15⟩), (15, ⟨-7, 15⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m00m : HplCertTab [zero, negOne, zero, zero, negOne] :=
  .node [(7, ⟨51, 31⟩), (15, ⟨-1, 7⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m010 : HplCertTab [zero, negOne, zero, one, zero] :=
  .node [(7, ⟨-2, 0⟩), (15, ⟨1, 7⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m011 : HplCertTab [zero, negOne, zero, one, one] :=
  .node [(7, ⟨-41, 31⟩), (15, ⟨11, 95⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m01m : HplCertTab [zero, negOne, zero, one, negOne] :=
  .node [(7, ⟨-331, 31⟩), (13, ⟨8, 0⟩), (15, ⟨3, 15⟩), (18, ⟨17, 359⟩), (22, ⟨4, 0⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 9⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m0m0 : HplCertTab [zero, negOne, zero, negOne, zero] :=
  .node [(7, ⟨-23, 3⟩), (15, ⟨11, 23⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m0m1 : HplCertTab [zero, negOne, zero, negOne, one] :=
  .node [(7, ⟨129, 15⟩), (13, ⟨-4, 0⟩), (15, ⟨-1, 2⟩), (18, ⟨-17, 359⟩), (20, ⟨7, 3⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m0mm : HplCertTab [zero, negOne, zero, negOne, negOne] :=
  .node [(7, ⟨73, 63⟩), (13, ⟨-4, 0⟩), (15, ⟨1, 3⟩), (20, ⟨-7, 3⟩), (22, ⟨-4, 0⟩),
    (24, ⟨1, 8⟩), (32, ⟨-2, 14⟩)]
    (by hpl_cert_val hpl_zero_negOne_zero_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m100 : HplCertTab [zero, negOne, one, zero, zero] :=
  .node [(7, ⟨171, 31⟩), (15, ⟨-1, 15⟩), (18, ⟨-1, 15⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m101 : HplCertTab [zero, negOne, one, zero, one] :=
  .node [(7, ⟨-257, 63⟩), (15, ⟨5, 11⟩), (18, ⟨-1, 95⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m10m : HplCertTab [zero, negOne, one, zero, negOne] :=
  .node [(7, ⟨547, 31⟩), (13, ⟨-16, 0⟩), (15, ⟨-5, 95⟩), (18, ⟨-17, 179⟩), (22, ⟨-8, 0⟩),
    (24, ⟨1, 8⟩), (32, ⟨-1, 4⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m110 : HplCertTab [zero, negOne, one, one, zero] :=
  .node [(7, ⟨99, 63⟩), (13, ⟨-4, 0⟩), (15, ⟨1, 95⟩), (18, ⟨7, 1439⟩), (24, ⟨-1, 17⟩),
    (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m111 : HplCertTab [zero, negOne, one, one, one] :=
  .node [(7, ⟨-1, 31⟩), (13, ⟨3, 0⟩), (15, ⟨-7, 47⟩), (18, ⟨1, 239⟩), (32, ⟨-1, 39⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m11m : HplCertTab [zero, negOne, one, one, negOne] :=
  .node [(7, ⟨33, 63⟩), (13, ⟨-1, 0⟩), (18, ⟨-1, 359⟩), (22, ⟨1, 0⟩), (24, ⟨-1, 17⟩), (32, ⟨1, 19⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m1m0 : HplCertTab [zero, negOne, one, negOne, zero] :=
  .node [(7, ⟨-3, 0⟩), (13, ⟨8, 0⟩), (15, ⟨-29, 95⟩), (18, ⟨23, 719⟩), (24, ⟨1, 8⟩), (32, ⟨-1, 14⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m1m1 : HplCertTab [zero, negOne, one, negOne, one] :=
  .node [(7, ⟨-29, 63⟩), (13, ⟨-3, 0⟩), (15, ⟨9, 31⟩), (18, ⟨-7, 479⟩), (20, ⟨-21, 15⟩),
    (24, ⟨1, 7⟩), (32, ⟨1, 39⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0m1mm : HplCertTab [zero, negOne, one, negOne, negOne] :=
  .node [(7, ⟨247, 31⟩), (13, ⟨-5, 0⟩), (15, ⟨-7, 31⟩), (18, ⟨-49, 1439⟩), (20, ⟨21, 15⟩),
    (22, ⟨-3, 0⟩), (24, ⟨-5, 71⟩), (32, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_zero_negOne_one_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0mm00 : HplCertTab [zero, negOne, negOne, zero, zero] :=
  .node [(7, ⟨23, 15⟩), (15, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0mm01 : HplCertTab [zero, negOne, negOne, zero, one] :=
  .node [(7, ⟨5, 7⟩), (15, ⟨-5, 95⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0mm0m : HplCertTab [zero, negOne, negOne, zero, negOne] :=
  .node [(7, ⟨177, 63⟩), (15, ⟨-23, 95⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0mm10 : HplCertTab [zero, negOne, negOne, one, zero] :=
  .node [(7, ⟨7, 7⟩), (13, ⟨-4, 0⟩), (15, ⟨13, 95⟩), (18, ⟨-1, 179⟩), (24, ⟨-1, 17⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0mm11 : HplCertTab [zero, negOne, negOne, one, one] :=
  .node [(7, ⟨-123, 31⟩), (13, ⟨5, 0⟩), (15, ⟨-1, 31⟩), (18, ⟨1, 35⟩), (24, ⟨-1, 71⟩),
    (32, ⟨-1, 23⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0mm1m : HplCertTab [zero, negOne, negOne, one, negOne] :=
  .node [(7, ⟨-125, 31⟩), (13, ⟨1, 0⟩), (15, ⟨7, 31⟩), (18, ⟨-1, 359⟩), (22, ⟨3, 0⟩),
    (24, ⟨1, 71⟩), (32, ⟨7, 59⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0mmm0 : HplCertTab [zero, negOne, negOne, negOne, zero] :=
  .node [(7, ⟨-59, 31⟩), (15, ⟨5, 31⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0mmm1 : HplCertTab [zero, negOne, negOne, negOne, one] :=
  .node [(7, ⟨15, 15⟩), (13, ⟨1, 0⟩), (15, ⟨-7, 47⟩), (18, ⟨1, 719⟩), (20, ⟨7, 15⟩),
    (24, ⟨-1, 35⟩), (32, ⟨-1, 119⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_0mmmm : HplCertTab [zero, negOne, negOne, negOne, negOne] :=
  .node [(7, ⟨1, 0⟩), (13, ⟨-1, 0⟩), (20, ⟨-7, 15⟩), (22, ⟨-1, 0⟩), (24, ⟨1, 35⟩), (32, ⟨-1, 29⟩)]
    (by hpl_cert_val hpl_zero_negOne_negOne_negOne_negOne_at_one) .empty .empty .empty

end QED.Polylog.HPL
