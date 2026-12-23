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
# Reflective HPL integrals: values of weight five, first letter `-1`

Generated from the theorems `hpl_*_at_one`; each entry is checked against its theorem.
-/

@[expose] public section

open Real

namespace QED.Polylog.HPL

open Letter

/-- A table entry. -/
def hplCertT_m0000 : HplCertTab [negOne, zero, zero, zero, zero] :=
  .node [(7, ⟨15, 15⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0001 : HplCertTab [negOne, zero, zero, zero, one] :=
  .node [(7, ⟨-59, 31⟩), (15, ⟨1, 7⟩), (18, ⟨1, 89⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m000m : HplCertTab [negOne, zero, zero, zero, negOne] :=
  .node [(7, ⟨-17, 15⟩), (15, ⟨1, 15⟩), (18, ⟨7, 719⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0010 : HplCertTab [negOne, zero, zero, one, zero] :=
  .node [(7, ⟨11, 31⟩), (15, ⟨1, 15⟩), (18, ⟨-1, 29⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0011 : HplCertTab [negOne, zero, zero, one, one] :=
  .node [(7, ⟨-15, 31⟩), (13, ⟨2, 0⟩), (15, ⟨-7, 47⟩), (18, ⟨1, 359⟩), (20, ⟨7, 7⟩),
    (22, ⟨2, 0⟩), (24, ⟨-1, 17⟩), (32, ⟨1, 14⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m001m : HplCertTab [negOne, zero, zero, one, negOne] :=
  .node [(7, ⟨15, 31⟩), (22, ⟨-2, 0⟩), (24, ⟨1, 11⟩), (32, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m00m0 : HplCertTab [negOne, zero, zero, negOne, zero] :=
  .node [(7, ⟨51, 31⟩), (15, ⟨-1, 15⟩), (18, ⟨-7, 239⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m00m1 : HplCertTab [negOne, zero, zero, negOne, one] :=
  .node [(7, ⟨27, 7⟩), (13, ⟨-4, 0⟩), (18, ⟨-3, 159⟩), (24, ⟨-1, 17⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m00mm : HplCertTab [negOne, zero, zero, negOne, negOne] :=
  .node [(7, ⟨125, 63⟩), (13, ⟨-2, 0⟩), (18, ⟨-1, 47⟩), (20, ⟨7, 7⟩), (24, ⟨-1, 35⟩), (32, ⟨1, 59⟩)]
    (by hpl_cert_val hpl_negOne_zero_zero_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0100 : HplCertTab [negOne, zero, one, zero, zero] :=
  .node [(7, ⟨21, 31⟩), (15, ⟨-1, 7⟩), (18, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0101 : HplCertTab [negOne, zero, one, zero, one] :=
  .node [(7, ⟨89, 63⟩), (13, ⟨-4, 0⟩), (15, ⟨3, 15⟩), (18, ⟨1, 119⟩), (20, ⟨-7, 3⟩),
    (22, ⟨-4, 0⟩), (24, ⟨1, 8⟩), (32, ⟨-2, 14⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m010m : HplCertTab [negOne, zero, one, zero, negOne] :=
  .node [(7, ⟨-123, 15⟩), (13, ⟨8, 0⟩), (15, ⟨-5, 95⟩), (18, ⟨71, 1439⟩), (22, ⟨4, 0⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 9⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0110 : HplCertTab [negOne, zero, one, one, zero] :=
  .node [(7, ⟨53, 63⟩), (15, ⟨-1, 95⟩), (18, ⟨-1, 71⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0111 : HplCertTab [negOne, zero, one, one, one] :=
  .node [(7, ⟨-27, 31⟩), (13, ⟨1, 0⟩), (15, ⟨-7, 95⟩), (18, ⟨1, 89⟩), (20, ⟨7, 15⟩),
    (22, ⟨1, 0⟩), (24, ⟨-1, 35⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m011m : HplCertTab [negOne, zero, one, one, negOne] :=
  .node [(7, ⟨457, 63⟩), (13, ⟨-7, 0⟩), (18, ⟨-23, 479⟩), (22, ⟨-3, 0⟩), (24, ⟨11, 71⟩),
    (32, ⟨-1, 14⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m01m0 : HplCertTab [negOne, zero, one, negOne, zero] :=
  .node [(7, ⟨547, 31⟩), (13, ⟨-16, 0⟩), (15, ⟨-13, 95⟩), (18, ⟨-139, 1439⟩), (22, ⟨-4, 0⟩),
    (24, ⟨-1, 17⟩), (32, ⟨-1, 29⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m01m1 : HplCertTab [negOne, zero, one, negOne, one] :=
  .node [(7, ⟨-845, 63⟩), (13, ⟨11, 0⟩), (15, ⟨7, 31⟩), (18, ⟨47, 479⟩), (20, ⟨-21, 15⟩),
    (24, ⟨-7, 71⟩), (32, ⟨-11, 119⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m01mm : HplCertTab [negOne, zero, one, negOne, negOne] :=
  .node [(7, ⟨221, 31⟩), (13, ⟨-7, 0⟩), (18, ⟨-23, 479⟩), (22, ⟨-2, 0⟩), (24, ⟨1, 8⟩),
    (32, ⟨-1, 39⟩)]
    (by hpl_cert_val hpl_negOne_zero_one_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0m00 : HplCertTab [negOne, zero, negOne, zero, zero] :=
  .node [(7, ⟨41, 31⟩), (15, ⟨-1, 5⟩), (18, ⟨7, 239⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0m01 : HplCertTab [negOne, zero, negOne, zero, one] :=
  .node [(7, ⟨33, 31⟩), (13, ⟨-4, 0⟩), (15, ⟨1, 3⟩), (18, ⟨1, 479⟩), (20, ⟨-7, 3⟩),
    (22, ⟨-4, 0⟩), (24, ⟨1, 8⟩), (32, ⟨-2, 14⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0m0m : HplCertTab [negOne, zero, negOne, zero, negOne] :=
  .node [(7, ⟨-125, 15⟩), (13, ⟨8, 0⟩), (15, ⟨-1, 47⟩), (18, ⟨13, 287⟩), (22, ⟨4, 0⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 9⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0m10 : HplCertTab [negOne, zero, negOne, one, zero] :=
  .node [(7, ⟨-507, 31⟩), (13, ⟨16, 0⟩), (15, ⟨1, 11⟩), (18, ⟨119, 1439⟩), (22, ⟨4, 0⟩),
    (24, ⟨1, 17⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0m11 : HplCertTab [negOne, zero, negOne, one, one] :=
  .node [(7, ⟨61, 7⟩), (13, ⟨-6, 0⟩), (15, ⟨-7, 31⟩), (18, ⟨-77, 1439⟩), (20, ⟨21, 15⟩),
    (22, ⟨2, 0⟩), (24, ⟨-1, 23⟩), (32, ⟨2, 14⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0m1m : HplCertTab [negOne, zero, negOne, one, negOne] :=
  .node [(7, ⟨-61, 7⟩), (13, ⟨8, 0⟩), (18, ⟨23, 359⟩), (24, ⟨-5, 35⟩), (32, ⟨-1, 14⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0mm0 : HplCertTab [negOne, zero, negOne, negOne, zero] :=
  .node [(7, ⟨177, 63⟩), (15, ⟨-11, 47⟩), (18, ⟨-1, 287⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0mm1 : HplCertTab [negOne, zero, negOne, negOne, one] :=
  .node [(7, ⟨35, 31⟩), (13, ⟨-4, 0⟩), (15, ⟨7, 31⟩), (18, ⟨-1, 71⟩), (20, ⟨-21, 15⟩),
    (22, ⟨-1, 0⟩), (24, ⟨1, 8⟩), (32, ⟨-1, 119⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m0mmm : HplCertTab [negOne, zero, negOne, negOne, negOne] :=
  .node [(7, ⟨-4, 0⟩), (13, ⟨4, 0⟩), (18, ⟨1, 89⟩), (20, ⟨7, 7⟩), (22, ⟨3, 0⟩), (24, ⟨-5, 71⟩),
    (32, ⟨11, 119⟩)]
    (by hpl_cert_val hpl_negOne_zero_negOne_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1000 : HplCertTab [negOne, one, zero, zero, zero] :=
  .node [(7, ⟨-2, 0⟩), (15, ⟨1, 15⟩), (18, ⟨7, 719⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1001 : HplCertTab [negOne, one, zero, zero, one] :=
  .node [(7, ⟨311, 63⟩), (13, ⟨-2, 0⟩), (15, ⟨-11, 47⟩), (18, ⟨-1, 59⟩), (20, ⟨3, 7⟩),
    (24, ⟨-1, 35⟩), (32, ⟨1, 59⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m100m : HplCertTab [negOne, one, zero, zero, negOne] :=
  .node [(7, ⟨15, 31⟩), (15, ⟨-1, 47⟩), (18, ⟨1, 287⟩), (20, ⟨-3, 7⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1010 : HplCertTab [negOne, one, zero, one, zero] :=
  .node [(7, ⟨-227, 31⟩), (13, ⟨8, 0⟩), (15, ⟨-7, 47⟩), (18, ⟨17, 479⟩), (20, ⟨1, 0⟩),
    (22, ⟨4, 0⟩), (24, ⟨-1, 17⟩), (32, ⟨1, 9⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1011 : HplCertTab [negOne, one, zero, one, one] :=
  .node [(7, ⟨81, 63⟩), (13, ⟨-4, 0⟩), (15, ⟨11, 47⟩), (18, ⟨-1, 287⟩), (20, ⟨-11, 7⟩),
    (22, ⟨-3, 0⟩), (24, ⟨5, 71⟩), (32, ⟨-11, 119⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m101m : HplCertTab [negOne, one, zero, one, negOne] :=
  .node [(7, ⟨-245, 15⟩), (13, ⟨16, 0⟩), (15, ⟨-1, 11⟩), (18, ⟨47, 479⟩), (20, ⟨1, 1⟩),
    (22, ⟨7, 0⟩), (24, ⟨-7, 35⟩), (32, ⟨19, 119⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m10m0 : HplCertTab [negOne, one, zero, negOne, zero] :=
  .node [(7, ⟨-331, 31⟩), (13, ⟨8, 0⟩), (15, ⟨7, 47⟩), (18, ⟨11, 287⟩), (20, ⟨3, 3⟩),
    (22, ⟨4, 0⟩), (24, ⟨-1, 17⟩), (32, ⟨1, 9⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m10m1 : HplCertTab [negOne, one, zero, negOne, one] :=
  .node [(7, ⟨911, 63⟩), (13, ⟨-13, 0⟩), (15, ⟨-1, 11⟩), (18, ⟨-3, 31⟩), (20, ⟨1, 1⟩),
    (22, ⟨-4, 0⟩), (24, ⟨1, 8⟩), (32, ⟨-7, 119⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m10mm : HplCertTab [negOne, one, zero, negOne, negOne] :=
  .node [(7, ⟨-99, 31⟩), (13, ⟨3, 0⟩), (15, ⟨1, 95⟩), (18, ⟨1, 29⟩), (20, ⟨-11, 7⟩),
    (24, ⟨1, 23⟩), (32, ⟨-1, 39⟩)]
    (by hpl_cert_val hpl_negOne_one_zero_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1100 : HplCertTab [negOne, one, one, zero, zero] :=
  .node [(7, ⟨151, 63⟩), (13, ⟨-2, 0⟩), (15, ⟨7, 95⟩), (18, ⟨-19, 1439⟩), (20, ⟨-1, 1⟩),
    (22, ⟨-2, 0⟩), (24, ⟨1, 17⟩), (32, ⟨-1, 14⟩)]
    (by hpl_cert_val hpl_negOne_one_one_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1101 : HplCertTab [negOne, one, one, zero, one] :=
  .node [(7, ⟨-23, 63⟩), (13, ⟨2, 0⟩), (15, ⟨-3, 31⟩), (18, ⟨-19, 1439⟩), (20, ⟨23, 15⟩),
    (22, ⟨3, 0⟩), (24, ⟨-5, 71⟩), (32, ⟨13, 119⟩)]
    (by hpl_cert_val hpl_negOne_one_one_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m110m : HplCertTab [negOne, one, one, zero, negOne] :=
  .node [(7, ⟨457, 63⟩), (13, ⟨-7, 0⟩), (15, ⟨1, 47⟩), (18, ⟨-11, 239⟩), (20, ⟨5, 15⟩),
    (22, ⟨-3, 0⟩), (24, ⟨1, 23⟩), (32, ⟨-1, 14⟩)]
    (by hpl_cert_val hpl_negOne_one_one_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1110 : HplCertTab [negOne, one, one, one, zero] :=
  .node [(7, ⟨-1, 31⟩), (13, ⟨-2, 0⟩), (15, ⟨1, 11⟩), (18, ⟨1, 719⟩), (20, ⟨-1, 1⟩),
    (22, ⟨-1, 0⟩), (24, ⟨1, 35⟩), (32, ⟨-1, 39⟩)]
    (by hpl_cert_val hpl_negOne_one_one_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1111 : HplCertTab [negOne, one, one, one, one] :=
  .node [(13, ⟨1, 0⟩)]
    (by hpl_cert_val hpl_negOne_one_one_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m111m : HplCertTab [negOne, one, one, one, negOne] :=
  .node [(7, ⟨27, 31⟩), (13, ⟨-2, 0⟩), (15, ⟨7, 95⟩), (20, ⟨-7, 15⟩), (22, ⟨-1, 0⟩),
    (24, ⟨1, 35⟩), (32, ⟨-1, 29⟩)]
    (by hpl_cert_val hpl_negOne_one_one_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m11m0 : HplCertTab [negOne, one, one, negOne, zero] :=
  .node [(7, ⟨33, 63⟩), (13, ⟨-1, 0⟩), (15, ⟨1, 15⟩), (18, ⟨-1, 719⟩), (20, ⟨-13, 15⟩),
    (22, ⟨-2, 0⟩), (24, ⟨1, 17⟩), (32, ⟨-3, 39⟩)]
    (by hpl_cert_val hpl_negOne_one_one_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m11m1 : HplCertTab [negOne, one, one, negOne, one] :=
  .node [(7, ⟨-81, 63⟩), (13, ⟨3, 0⟩), (15, ⟨-7, 47⟩), (18, ⟨1, 287⟩), (20, ⟨7, 7⟩),
    (22, ⟨3, 0⟩), (24, ⟨-5, 71⟩), (32, ⟨11, 119⟩)]
    (by hpl_cert_val hpl_negOne_one_one_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m11mm : HplCertTab [negOne, one, one, negOne, negOne] :=
  .node [(7, ⟨-3, 63⟩), (15, ⟨1, 95⟩), (18, ⟨-1, 287⟩), (20, ⟨7, 15⟩), (24, ⟨-1, 71⟩),
    (32, ⟨1, 119⟩)]
    (by hpl_cert_val hpl_negOne_one_one_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1m00 : HplCertTab [negOne, one, negOne, zero, zero] :=
  .node [(7, ⟨-15, 7⟩), (15, ⟨7, 47⟩), (18, ⟨19, 1439⟩), (20, ⟨-3, 7⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1m01 : HplCertTab [negOne, one, negOne, zero, one] :=
  .node [(7, ⟨-101, 63⟩), (13, ⟨5, 0⟩), (15, ⟨-5, 15⟩), (18, ⟨19, 1439⟩), (20, ⟨13, 7⟩),
    (22, ⟨4, 0⟩), (24, ⟨-1, 7⟩), (32, ⟨1, 7⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1m0m : HplCertTab [negOne, one, negOne, zero, negOne] :=
  .node [(7, ⟨-61, 7⟩), (13, ⟨8, 0⟩), (15, ⟨-1, 23⟩), (18, ⟨11, 239⟩), (20, ⟨1, 7⟩),
    (22, ⟨4, 0⟩), (24, ⟨-5, 71⟩), (32, ⟨1, 9⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1m10 : HplCertTab [negOne, one, negOne, one, zero] :=
  .node [(7, ⟨1, 0⟩), (15, ⟨-5, 47⟩), (18, ⟨-1, 359⟩), (20, ⟨1, 1⟩), (24, ⟨-1, 71⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1m11 : HplCertTab [negOne, one, negOne, one, one] :=
  .node [(7, ⟨23, 63⟩), (13, ⟨-3, 0⟩), (15, ⟨23, 95⟩), (18, ⟨-1, 1439⟩), (20, ⟨-23, 15⟩),
    (22, ⟨-3, 0⟩), (24, ⟨7, 71⟩), (32, ⟨-13, 119⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1m1m : HplCertTab [negOne, one, negOne, one, negOne] :=
  .node [(7, ⟨3, 15⟩), (15, ⟨-1, 47⟩), (18, ⟨1, 1439⟩), (20, ⟨1, 7⟩), (24, ⟨-1, 71⟩),
    (32, ⟨1, 119⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1mm0 : HplCertTab [negOne, one, negOne, negOne, zero] :=
  .node [(7, ⟨-125, 31⟩), (13, ⟨1, 0⟩), (15, ⟨1, 3⟩), (18, ⟨1, 359⟩), (20, ⟨-1, 15⟩),
    (22, ⟨1, 0⟩), (24, ⟨-1, 71⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1mm1 : HplCertTab [negOne, one, negOne, negOne, one] :=
  .node [(7, ⟨369, 63⟩), (13, ⟨-3, 0⟩), (15, ⟨-23, 95⟩), (18, ⟨-1, 29⟩), (20, ⟨23, 15⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_m1mmm : HplCertTab [negOne, one, negOne, negOne, negOne] :=
  .node [(7, ⟨-4, 0⟩), (13, ⟨4, 0⟩), (18, ⟨1, 29⟩), (20, ⟨-1, 0⟩), (22, ⟨1, 0⟩), (24, ⟨1, 35⟩)]
    (by hpl_cert_val hpl_negOne_one_negOne_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm000 : HplCertTab [negOne, negOne, zero, zero, zero] :=
  .node [(7, ⟨-29, 31⟩), (15, ⟨1, 11⟩), (18, ⟨-7, 719⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm001 : HplCertTab [negOne, negOne, zero, zero, one] :=
  .node [(7, ⟨-39, 15⟩), (13, ⟨4, 0⟩), (15, ⟨-1, 7⟩), (18, ⟨1, 59⟩), (20, ⟨1, 1⟩),
    (22, ⟨2, 0⟩), (24, ⟨-1, 35⟩), (32, ⟨1, 19⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm00m : HplCertTab [negOne, negOne, zero, zero, negOne] :=
  .node [(7, ⟨125, 63⟩), (13, ⟨-2, 0⟩), (15, ⟨1, 95⟩), (18, ⟨-1, 287⟩), (20, ⟨-1, 1⟩),
    (22, ⟨-2, 0⟩), (24, ⟨1, 17⟩), (32, ⟨-1, 14⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm010 : HplCertTab [negOne, negOne, zero, one, zero] :=
  .node [(7, ⟨103, 31⟩), (13, ⟨-4, 0⟩), (15, ⟨5, 95⟩), (18, ⟨-17, 479⟩), (20, ⟨3, 3⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm011 : HplCertTab [negOne, negOne, zero, one, one] :=
  .node [(7, ⟨-25, 31⟩), (13, ⟨1, 0⟩), (18, ⟨1, 287⟩), (20, ⟨1, 15⟩), (24, ⟨1, 71⟩),
    (32, ⟨-1, 119⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm01m : HplCertTab [negOne, negOne, zero, one, negOne] :=
  .node [(7, ⟨-99, 31⟩), (13, ⟨3, 0⟩), (18, ⟨-1, 287⟩), (20, ⟨13, 15⟩), (22, ⟨4, 0⟩),
    (32, ⟨17, 119⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm0m0 : HplCertTab [negOne, negOne, zero, negOne, zero] :=
  .node [(7, ⟨73, 63⟩), (13, ⟨-4, 0⟩), (15, ⟨23, 95⟩), (18, ⟨-11, 287⟩), (20, ⟨1, 0⟩),
    (24, ⟨-1, 17⟩), (32, ⟨1, 29⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm0m1 : HplCertTab [negOne, negOne, zero, negOne, one] :=
  .node [(7, ⟨87, 31⟩), (15, ⟨-7, 31⟩), (18, ⟨-1, 1439⟩), (20, ⟨13, 15⟩), (22, ⟨-1, 0⟩),
    (24, ⟨-1, 11⟩), (32, ⟨-1, 23⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm0mm : HplCertTab [negOne, negOne, zero, negOne, negOne] :=
  .node [(7, ⟨6, 0⟩), (13, ⟨-6, 0⟩), (18, ⟨-1, 29⟩), (20, ⟨1, 15⟩), (22, ⟨-3, 0⟩),
    (24, ⟨1, 23⟩), (32, ⟨-3, 39⟩)]
    (by hpl_cert_val hpl_negOne_negOne_zero_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm100 : HplCertTab [negOne, negOne, one, zero, zero] :=
  .node [(7, ⟨47, 7⟩), (13, ⟨-4, 0⟩), (15, ⟨-13, 95⟩), (18, ⟨-1, 47⟩), (20, ⟨-3, 7⟩),
    (22, ⟨-2, 0⟩), (24, ⟨1, 35⟩), (32, ⟨-1, 19⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm101 : HplCertTab [negOne, negOne, one, zero, one] :=
  .node [(7, ⟨85, 63⟩), (13, ⟨-4, 0⟩), (15, ⟨23, 95⟩), (18, ⟨-1, 479⟩), (20, ⟨-23, 15⟩),
    (22, ⟨-4, 0⟩), (24, ⟨1, 11⟩), (32, ⟨-2, 14⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm10m : HplCertTab [negOne, negOne, one, zero, negOne] :=
  .node [(7, ⟨221, 31⟩), (13, ⟨-7, 0⟩), (15, ⟨1, 95⟩), (18, ⟨-1, 29⟩), (20, ⟨-5, 15⟩),
    (22, ⟨-4, 0⟩), (24, ⟨1, 17⟩), (32, ⟨-13, 119⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm110 : HplCertTab [negOne, negOne, one, one, zero] :=
  .node [(7, ⟨-277, 63⟩), (13, ⟨4, 0⟩), (15, ⟨1, 95⟩), (18, ⟨7, 287⟩), (20, ⟨1, 15⟩),
    (22, ⟨2, 0⟩), (24, ⟨-1, 23⟩), (32, ⟨1, 19⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm111 : HplCertTab [negOne, negOne, one, one, one] :=
  .node [(7, ⟨1, 31⟩), (13, ⟨1, 0⟩), (15, ⟨-1, 11⟩), (18, ⟨-1, 719⟩), (20, ⟨1, 1⟩),
    (22, ⟨1, 0⟩), (24, ⟨-1, 35⟩), (32, ⟨1, 39⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm11m : HplCertTab [negOne, negOne, one, one, negOne] :=
  .node [(7, ⟨-3, 63⟩), (18, ⟨1, 719⟩), (20, ⟨-1, 15⟩), (32, ⟨1, 119⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm1m0 : HplCertTab [negOne, negOne, one, negOne, zero] :=
  .node [(7, ⟨247, 31⟩), (13, ⟨-5, 0⟩), (15, ⟨-11, 47⟩), (18, ⟨-7, 287⟩), (20, ⟨-1, 1⟩),
    (22, ⟨-3, 0⟩), (24, ⟨5, 71⟩), (32, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm1m1 : HplCertTab [negOne, negOne, one, negOne, one] :=
  .node [(7, ⟨-375, 63⟩), (13, ⟨3, 0⟩), (15, ⟨1, 3⟩), (18, ⟨1, 29⟩), (20, ⟨-11, 7⟩),
    (24, ⟨1, 23⟩), (32, ⟨-1, 59⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mm1mm : HplCertTab [negOne, negOne, one, negOne, negOne] :=
  .node [(7, ⟨6, 0⟩), (13, ⟨-6, 0⟩), (18, ⟨-1, 29⟩), (20, ⟨1, 15⟩), (22, ⟨-3, 0⟩),
    (24, ⟨1, 23⟩), (32, ⟨-1, 11⟩)]
    (by hpl_cert_val hpl_negOne_negOne_one_negOne_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mmm00 : HplCertTab [negOne, negOne, negOne, zero, zero] :=
  .node [(7, ⟨-33, 31⟩), (13, ⟨2, 0⟩), (15, ⟨-1, 11⟩), (18, ⟨1, 47⟩), (20, ⟨-1, 1⟩),
    (24, ⟨1, 35⟩), (32, ⟨-1, 59⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_zero_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mmm01 : HplCertTab [negOne, negOne, negOne, zero, one] :=
  .node [(7, ⟨1, 7⟩), (13, ⟨-1, 0⟩), (15, ⟨7, 95⟩), (18, ⟨1, 479⟩), (20, ⟨-3, 3⟩),
    (22, ⟨-1, 0⟩), (24, ⟨1, 17⟩), (32, ⟨-1, 29⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_zero_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mmm0m : HplCertTab [negOne, negOne, negOne, zero, negOne] :=
  .node [(7, ⟨-4, 0⟩), (13, ⟨4, 0⟩), (18, ⟨1, 29⟩), (20, ⟨-1, 0⟩), (22, ⟨1, 0⟩), (24, ⟨1, 35⟩),
    (32, ⟨1, 119⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_zero_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mmm10 : HplCertTab [negOne, negOne, negOne, one, zero] :=
  .node [(7, ⟨-39, 7⟩), (13, ⟨4, 0⟩), (15, ⟨7, 95⟩), (18, ⟨1, 89⟩), (20, ⟨13, 15⟩),
    (22, ⟨3, 0⟩), (24, ⟨-1, 17⟩), (32, ⟨11, 119⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_one_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mmm11 : HplCertTab [negOne, negOne, negOne, one, one] :=
  .node [(7, ⟨63, 31⟩), (13, ⟨-1, 0⟩), (15, ⟨-1, 11⟩), (18, ⟨-1, 89⟩), (20, ⟨7, 15⟩),
    (24, ⟨-1, 71⟩), (32, ⟨1, 59⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_one_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mmm1m : HplCertTab [negOne, negOne, negOne, one, negOne] :=
  .node [(7, ⟨-4, 0⟩), (13, ⟨4, 0⟩), (18, ⟨1, 89⟩), (20, ⟨7, 7⟩), (22, ⟨3, 0⟩), (24, ⟨-5, 71⟩),
    (32, ⟨1, 11⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_one_negOne_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mmmm0 : HplCertTab [negOne, negOne, negOne, negOne, zero] :=
  .node [(7, ⟨1, 0⟩), (13, ⟨-1, 0⟩), (18, ⟨-1, 89⟩), (20, ⟨1, 1⟩), (24, ⟨-1, 35⟩), (32, ⟨1, 119⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_negOne_zero_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mmmm1 : HplCertTab [negOne, negOne, negOne, negOne, one] :=
  .node [(7, ⟨1, 0⟩), (13, ⟨-1, 0⟩), (20, ⟨-7, 15⟩), (22, ⟨-1, 0⟩), (24, ⟨1, 35⟩), (32, ⟨-1, 23⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_negOne_one_at_one) .empty .empty .empty

/-- A table entry. -/
def hplCertT_mmmmm : HplCertTab [negOne, negOne, negOne, negOne, negOne] :=
  .node [(32, ⟨1, 119⟩)]
    (by hpl_cert_val hpl_negOne_negOne_negOne_negOne_negOne_at_one) .empty .empty .empty

end QED.Polylog.HPL
