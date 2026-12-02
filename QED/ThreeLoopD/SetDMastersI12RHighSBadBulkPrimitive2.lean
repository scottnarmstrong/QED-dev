/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplNorm
import Mathlib.Tactic.IntervalCases

/-!
# Set (d), master I₁₂: order-2 bulk primitive

The rational HPL coefficients come from partial fractions and
integration by parts. The exact derivative is checked by rational
coefficient comparison.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

open Letter

/-- Rational HPL terms of the bulk density. -/
@[expose] def i12HSBadBulkDensity2Terms : List I12HSBadHplTerm := [
  ⟨60, 2, 0, 0, 0, 0, -1, []⟩,
  ⟨-48, 1, 0, 0, 0, 0, -1, []⟩,
  ⟨1, 0, 1, 0, 0, 0, -1, []⟩,
  ⟨-42, 0, 0, 0, 0, 0, -1, []⟩,
  ⟨60, 2, 0, 0, 0, -1, 0, []⟩,
  ⟨-24, 1, 0, 0, 0, -1, 0, []⟩,
  ⟨1, 0, 1, 0, 0, -1, 0, []⟩,
  ⟨-6, 0, 0, 0, 0, -1, 0, []⟩,
  ⟨-288, 2, 0, 0, 0, 0, -3, []⟩,
  ⟨384, 1, 0, 0, 0, 0, -3, []⟩,
  ⟨-8, 0, 1, 0, 0, 0, -3, []⟩,
  ⟨96, 0, 0, 0, 0, 0, -3, []⟩,
  ⟨72, 2, 0, 0, 0, 0, -2, []⟩,
  ⟨-108, 1, 0, 0, 0, 0, -2, []⟩,
  ⟨2, 0, 1, 0, 0, 0, -2, []⟩,
  ⟨-48, 0, 0, 0, 0, 0, -2, []⟩,
  ⟨144, 2, 0, 0, 0, 0, -4, []⟩,
  ⟨-192, 1, 0, 0, 0, 0, -4, []⟩,
  ⟨4, 0, 1, 0, 0, 0, -4, []⟩,
  ⟨24, 1, 0, 0, -1, 0, 0, []⟩,
  ⟨36, 0, 0, 0, -1, 0, 0, []⟩,
  ⟨96, 2, 0, 0, 0, -4, 0, []⟩,
  ⟨48, 2, 0, 0, 0, -2, 0, []⟩,
  ⟨36, 1, 0, 0, 0, -2, 0, []⟩,
  ⟨-192, 2, 0, 0, 0, -3, 0, []⟩,
  ⟨-48, 1, 0, 0, 0, -3, 0, []⟩,
  ⟨-12, 0, 0, 0, -1, 0, 0, [negOne]⟩,
  ⟨-192, 1, 0, 0, 0, 0, -4, [negOne]⟩,
  ⟨-192, 1, 0, 0, 0, -4, 0, [negOne]⟩,
  ⟨384, 1, 0, 0, 0, -3, 0, [negOne]⟩,
  ⟨48, 0, 0, 0, 0, -3, 0, [negOne]⟩,
  ⟨-72, 1, 0, 0, 0, 0, -1, [negOne]⟩,
  ⟨36, 0, 0, 0, 0, 0, -1, [negOne]⟩,
  ⟨-24, 1, 0, 0, -2, 0, 0, [negOne]⟩,
  ⟨-36, 0, 0, 0, -2, 0, 0, [negOne]⟩,
  ⟨-96, 1, 0, 0, 0, 0, -2, [negOne]⟩,
  ⟨132, 0, 0, 0, 0, 0, -2, [negOne]⟩,
  ⟨-24, 1, 0, 0, 0, -2, 0, [negOne]⟩,
  ⟨-36, 0, 0, 0, 0, -2, 0, [negOne]⟩,
  ⟨384, 1, 0, 0, 0, 0, -3, [negOne]⟩,
  ⟨24, 0, 0, 0, 0, 0, -3, [negOne]⟩,
  ⟨-72, 1, 0, 0, 0, -1, 0, [negOne]⟩,
  ⟨24, 0, 0, 0, 0, -1, 0, [negOne]⟩,
  ⟨72, 0, 0, 0, 0, -1, 0, [negOne, negOne]⟩,
  ⟨-48, 0, 0, 0, 0, -2, 0, [negOne, negOne]⟩,
  ⟨-36, 0, 0, 0, -2, 0, 0, [negOne, negOne]⟩,
  ⟨-12, 0, 0, 0, -1, 0, 0, [negOne, negOne]⟩,
  ⟨24, 0, 0, 0, 0, 0, -3, [negOne, negOne]⟩,
  ⟨84, 0, 0, 0, 0, 0, -1, [negOne, negOne]⟩,
  ⟨192, 0, 0, 0, 0, -4, 0, [negOne, negOne]⟩,
  ⟨240, 0, 0, 0, 0, 0, -2, [negOne, negOne]⟩,
  ⟨12, 1, 0, 0, -3, 0, 0, [negOne, negOne]⟩,
  ⟨-6, 0, 0, 0, -3, 0, 0, [negOne, negOne]⟩,
  ⟨-96, 1, 0, 0, 0, -3, 0, [negOne, negOne]⟩,
  ⟨-384, 0, 0, 0, 0, -3, 0, [negOne, negOne]⟩,
  ⟨288, 0, 0, 0, 0, -3, 0, [negOne, negOne, negOne]⟩,
  ⟨12, 0, 0, 0, -3, 0, 0, [negOne, negOne, negOne]⟩,
  ⟨384, 0, 0, 0, 0, 0, -3, [negOne, negOne, negOne]⟩,
  ⟨12, 0, 0, 0, -3, 0, 0, [negOne, negOne, zero]⟩,
  ⟨48, 0, 0, 0, 0, 0, -3, [negOne, negOne, zero]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [negOne, negOne, zero]⟩,
  ⟨192, 0, 0, 0, 0, -3, 0, [negOne, negOne, one]⟩,
  ⟨24, 0, 0, 0, -3, 0, 0, [negOne, negOne, one]⟩,
  ⟨384, 0, 0, 0, 0, 0, -3, [negOne, negOne, one]⟩,
  ⟨288, 0, 0, 0, 0, -3, 0, [negOne, zero]⟩,
  ⟨-192, 0, 0, 0, 0, 0, -4, [negOne, zero]⟩,
  ⟨-144, 0, 0, 0, 0, -4, 0, [negOne, zero]⟩,
  ⟨-60, 0, 0, 0, 0, 0, -1, [negOne, zero]⟩,
  ⟨-60, 0, 0, 0, 0, 0, -2, [negOne, zero]⟩,
  ⟨-36, 0, 0, 0, 0, -2, 0, [negOne, zero]⟩,
  ⟨-24, 0, 0, 0, -2, 0, 0, [negOne, zero]⟩,
  ⟨-60, 0, 0, 0, 0, -1, 0, [negOne, zero]⟩,
  ⟨384, 0, 0, 0, 0, 0, -3, [negOne, zero]⟩,
  ⟨-144, 0, 0, 0, 0, 0, -3, [negOne, zero, negOne]⟩,
  ⟨-12, 0, 0, 0, -3, 0, 0, [negOne, zero, negOne]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [negOne, zero, negOne]⟩,
  ⟨-144, 0, 0, 0, 0, 0, -3, [negOne, zero, one]⟩,
  ⟨-12, 0, 0, 0, -3, 0, 0, [negOne, zero, one]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [negOne, zero, one]⟩,
  ⟨-192, 0, 0, 0, 0, 0, -4, [negOne, one]⟩,
  ⟨-72, 0, 0, 0, 0, -2, 0, [negOne, one]⟩,
  ⟨-60, 0, 0, 0, -2, 0, 0, [negOne, one]⟩,
  ⟨-12, 0, 0, 0, -1, 0, 0, [negOne, one]⟩,
  ⟨12, 0, 0, 0, 0, 0, -1, [negOne, one]⟩,
  ⟨144, 0, 0, 0, 0, 0, -2, [negOne, one]⟩,
  ⟨408, 0, 0, 0, 0, 0, -3, [negOne, one]⟩,
  ⟨12, 1, 0, 0, -3, 0, 0, [negOne, one]⟩,
  ⟨-6, 0, 0, 0, -3, 0, 0, [negOne, one]⟩,
  ⟨-96, 1, 0, 0, 0, -3, 0, [negOne, one]⟩,
  ⟨192, 0, 0, 0, 0, -3, 0, [negOne, one, negOne]⟩,
  ⟨-96, 0, 0, 0, 0, 0, -3, [negOne, one, negOne]⟩,
  ⟨-36, 0, 0, 0, -3, 0, 0, [negOne, one, negOne]⟩,
  ⟨12, 0, 0, 0, -3, 0, 0, [negOne, one, zero]⟩,
  ⟨48, 0, 0, 0, 0, 0, -3, [negOne, one, zero]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [negOne, one, zero]⟩,
  ⟨-96, 0, 0, 0, 0, 0, -3, [negOne, one, one]⟩,
  ⟨96, 0, 0, 0, 0, -3, 0, [negOne, one, one]⟩,
  ⟨-24, 0, 0, 0, -3, 0, 0, [negOne, one, one]⟩,
  ⟨24, 0, 0, 0, -1, 0, 0, [zero]⟩,
  ⟨-480, 1, 0, 0, 0, 0, -3, [zero]⟩,
  ⟨408, 0, 0, 0, 0, 0, -3, [zero]⟩,
  ⟨96, 1, 0, 0, 0, -1, 0, [zero]⟩,
  ⟨-36, 0, 0, 0, 0, -1, 0, [zero]⟩,
  ⟨96, 1, 0, 0, 0, 0, -1, [zero]⟩,
  ⟨-60, 0, 0, 0, 0, 0, -1, [zero]⟩,
  ⟨-288, 1, 0, 0, 0, -3, 0, [zero]⟩,
  ⟨-24, 0, 0, 0, 0, -3, 0, [zero]⟩,
  ⟨72, 1, 0, 0, 0, -2, 0, [zero]⟩,
  ⟨24, 0, 0, 0, 0, -2, 0, [zero]⟩,
  ⟨240, 1, 0, 0, 0, 0, -4, [zero]⟩,
  ⟨-192, 0, 0, 0, 0, 0, -4, [zero]⟩,
  ⟨120, 1, 0, 0, 0, 0, -2, [zero]⟩,
  ⟨-120, 0, 0, 0, 0, 0, -2, [zero]⟩,
  ⟨144, 1, 0, 0, 0, -4, 0, [zero]⟩,
  ⟨288, 0, 0, 0, 0, -3, 0, [zero, negOne]⟩,
  ⟨-156, 0, 0, 0, 0, 0, -2, [zero, negOne]⟩,
  ⟨-144, 0, 0, 0, 0, -4, 0, [zero, negOne]⟩,
  ⟨-96, 0, 0, 0, 0, 0, -4, [zero, negOne]⟩,
  ⟨-84, 0, 0, 0, 0, 0, -1, [zero, negOne]⟩,
  ⟨-36, 0, 0, 0, 0, -2, 0, [zero, negOne]⟩,
  ⟨24, 0, 0, 0, -2, 0, 0, [zero, negOne]⟩,
  ⟨-84, 0, 0, 0, 0, -1, 0, [zero, negOne]⟩,
  ⟨192, 0, 0, 0, 0, 0, -3, [zero, negOne]⟩,
  ⟨12, 0, 0, 0, -3, 0, 0, [zero, negOne, negOne]⟩,
  ⟨48, 0, 0, 0, 0, 0, -3, [zero, negOne, negOne]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [zero, negOne, negOne]⟩,
  ⟨12, 0, 0, 0, -3, 0, 0, [zero, negOne, one]⟩,
  ⟨48, 0, 0, 0, 0, 0, -3, [zero, negOne, one]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [zero, negOne, one]⟩,
  ⟨-384, 0, 0, 0, 0, 0, -3, [zero, zero]⟩,
  ⟨72, 0, 0, 0, 0, -1, 0, [zero, zero]⟩,
  ⟨48, 0, 0, 0, 0, -2, 0, [zero, zero]⟩,
  ⟨72, 0, 0, 0, 0, 0, -1, [zero, zero]⟩,
  ⟨96, 0, 0, 0, 0, 0, -2, [zero, zero]⟩,
  ⟨96, 0, 0, 0, 0, -4, 0, [zero, zero]⟩,
  ⟨192, 0, 0, 0, 0, 0, -4, [zero, zero]⟩,
  ⟨-192, 0, 0, 0, 0, -3, 0, [zero, zero]⟩,
  ⟨-288, 0, 0, 0, 0, 0, -3, [zero, one]⟩,
  ⟨-36, 0, 0, 0, 0, 0, -2, [zero, one]⟩,
  ⟨12, 0, 0, 0, 0, -1, 0, [zero, one]⟩,
  ⟨12, 0, 0, 0, 0, 0, -1, [zero, one]⟩,
  ⟨24, 0, 0, 0, -2, 0, 0, [zero, one]⟩,
  ⟨36, 0, 0, 0, 0, -2, 0, [zero, one]⟩,
  ⟨144, 0, 0, 0, 0, 0, -4, [zero, one]⟩,
  ⟨12, 0, 0, 0, -3, 0, 0, [zero, one, negOne]⟩,
  ⟨48, 0, 0, 0, 0, 0, -3, [zero, one, negOne]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [zero, one, negOne]⟩,
  ⟨12, 0, 0, 0, -3, 0, 0, [zero, one, one]⟩,
  ⟨48, 0, 0, 0, 0, 0, -3, [zero, one, one]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [zero, one, one]⟩,
  ⟨12, 0, 0, 0, -1, 0, 0, [one]⟩,
  ⟨48, 1, 0, 0, 0, -1, 0, [one]⟩,
  ⟨-192, 1, 0, 0, 0, 0, -3, [one]⟩,
  ⟨408, 0, 0, 0, 0, 0, -3, [one]⟩,
  ⟨-24, 1, 0, 0, -2, 0, 0, [one]⟩,
  ⟨-36, 0, 0, 0, -2, 0, 0, [one]⟩,
  ⟨48, 1, 0, 0, 0, 0, -1, [one]⟩,
  ⟨-12, 0, 0, 0, 0, 0, -1, [one]⟩,
  ⟨48, 1, 0, 0, 0, 0, -2, [one]⟩,
  ⟨24, 0, 0, 0, 0, 0, -2, [one]⟩,
  ⟨72, 1, 0, 0, 0, -2, 0, [one]⟩,
  ⟨96, 1, 0, 0, 0, 0, -4, [one]⟩,
  ⟨-192, 0, 0, 0, 0, 0, -4, [one]⟩,
  ⟨-96, 0, 0, 0, 0, 0, -2, [one, negOne]⟩,
  ⟨-72, 0, 0, 0, 0, 0, -3, [one, negOne]⟩,
  ⟨-72, 0, 0, 0, 0, -2, 0, [one, negOne]⟩,
  ⟨-48, 0, 0, 0, 0, 0, -1, [one, negOne]⟩,
  ⟨-12, 0, 0, 0, -1, 0, 0, [one, negOne]⟩,
  ⟨48, 0, 0, 0, 0, 0, -4, [one, negOne]⟩,
  ⟨60, 0, 0, 0, -2, 0, 0, [one, negOne]⟩,
  ⟨-60, 0, 0, 0, 0, -1, 0, [one, negOne]⟩,
  ⟨12, 1, 0, 0, -3, 0, 0, [one, negOne]⟩,
  ⟨-6, 0, 0, 0, -3, 0, 0, [one, negOne]⟩,
  ⟨-96, 1, 0, 0, 0, -3, 0, [one, negOne]⟩,
  ⟨192, 0, 0, 0, 0, -3, 0, [one, negOne, negOne]⟩,
  ⟨24, 0, 0, 0, -3, 0, 0, [one, negOne, negOne]⟩,
  ⟨384, 0, 0, 0, 0, 0, -3, [one, negOne, negOne]⟩,
  ⟨12, 0, 0, 0, -3, 0, 0, [one, negOne, zero]⟩,
  ⟨48, 0, 0, 0, 0, 0, -3, [one, negOne, zero]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [one, negOne, zero]⟩,
  ⟨96, 0, 0, 0, 0, -3, 0, [one, negOne, one]⟩,
  ⟨36, 0, 0, 0, -3, 0, 0, [one, negOne, one]⟩,
  ⟨384, 0, 0, 0, 0, 0, -3, [one, negOne, one]⟩,
  ⟨-96, 0, 0, 0, 0, 0, -3, [one, zero]⟩,
  ⟨36, 0, 0, 0, 0, -1, 0, [one, zero]⟩,
  ⟨-24, 0, 0, 0, -2, 0, 0, [one, zero]⟩,
  ⟨36, 0, 0, 0, 0, 0, -1, [one, zero]⟩,
  ⟨36, 0, 0, 0, 0, -2, 0, [one, zero]⟩,
  ⟨48, 0, 0, 0, 0, 0, -4, [one, zero]⟩,
  ⟨60, 0, 0, 0, 0, 0, -2, [one, zero]⟩,
  ⟨-144, 0, 0, 0, 0, 0, -3, [one, zero, negOne]⟩,
  ⟨-12, 0, 0, 0, -3, 0, 0, [one, zero, negOne]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [one, zero, negOne]⟩,
  ⟨-144, 0, 0, 0, 0, 0, -3, [one, zero, one]⟩,
  ⟨-12, 0, 0, 0, -3, 0, 0, [one, zero, one]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [one, zero, one]⟩,
  ⟨-264, 0, 0, 0, 0, 0, -3, [one, one]⟩,
  ⟨-48, 0, 0, 0, 0, 0, -2, [one, one]⟩,
  ⟨-12, 0, 0, 0, -1, 0, 0, [one, one]⟩,
  ⟨-12, 0, 0, 0, 0, -1, 0, [one, one]⟩,
  ⟨36, 0, 0, 0, -2, 0, 0, [one, one]⟩,
  ⟨144, 0, 0, 0, 0, 0, -4, [one, one]⟩,
  ⟨12, 1, 0, 0, -3, 0, 0, [one, one]⟩,
  ⟨-6, 0, 0, 0, -3, 0, 0, [one, one]⟩,
  ⟨-96, 1, 0, 0, 0, -3, 0, [one, one]⟩,
  ⟨-96, 0, 0, 0, 0, 0, -3, [one, one, negOne]⟩,
  ⟨96, 0, 0, 0, 0, -3, 0, [one, one, negOne]⟩,
  ⟨-24, 0, 0, 0, -3, 0, 0, [one, one, negOne]⟩,
  ⟨12, 0, 0, 0, -3, 0, 0, [one, one, zero]⟩,
  ⟨48, 0, 0, 0, 0, 0, -3, [one, one, zero]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [one, one, zero]⟩,
  ⟨-96, 0, 0, 0, 0, 0, -3, [one, one, one]⟩,
  ⟨-12, 0, 0, 0, -3, 0, 0, [one, one, one]⟩]

@[expose] def i12HSBadBulkPrimitive2Chunk0 : List I12HSBadHplTerm := [
  ⟨-72, 2, 0, 0, 0, 0, -1, []⟩,
  ⟨84, 1, 0, 0, 0, 0, -1, []⟩,
  ⟨-2, 0, 1, 0, 0, 0, -1, []⟩,
  ⟨-299, 0, 0, 0, 0, 0, -1, []⟩,
  ⟨32, 2, 0, 0, 0, -3, 0, []⟩,
  ⟨-48, 2, 0, 0, 0, 0, -3, []⟩,
  ⟨(256 / 3), 1, 0, 0, 0, 0, -3, []⟩,
  ⟨(-4 / 3), 0, 1, 0, 0, 0, -3, []⟩,
  ⟨144, 2, 0, 0, 0, 0, -2, []⟩,
  ⟨-256, 1, 0, 0, 0, 0, -2, []⟩,
  ⟨4, 0, 1, 0, 0, 0, -2, []⟩,
  ⟨(-337 / 3), 0, 0, 0, 0, 0, -2, []⟩,
  ⟨48, 2, 0, 0, 0, -1, 0, []⟩,
  ⟨-56, 1, 0, 0, 0, -1, 0, []⟩,
  ⟨-96, 2, 0, 0, 0, -2, 0, []⟩,
  ⟨-44, 1, 0, 0, 0, -2, 0, []⟩,
  ⟨(193 / 6), 0, 0, 0, 0, 0, 0, [negOne]⟩,
  ⟨1, 0, 1, 0, 0, 0, 0, [negOne]⟩,
  ⟨56, 0, 0, 0, 0, -1, 0, [negOne]⟩,
  ⟨-38, 1, 0, 0, 0, 0, 0, [negOne]⟩,
  ⟨60, 2, 0, 0, 0, 0, 0, [negOne]⟩,
  ⟨-192, 1, 0, 0, 0, 0, -2, [negOne]⟩,
  ⟨-86, 0, 0, 0, 0, 0, -2, [negOne]⟩,
  ⟨216, 1, 0, 0, 0, -2, 0, [negOne]⟩,
  ⟨44, 0, 0, 0, 0, -2, 0, [negOne]⟩,
  ⟨96, 1, 0, 0, 0, 0, -1, [negOne]⟩,
  ⟨-390, 0, 0, 0, 0, 0, -1, [negOne]⟩,
  ⟨12, 1, 0, 0, -1, 0, 0, [negOne]⟩,
  ⟨24, 0, 0, 0, -1, 0, 0, [negOne]⟩,
  ⟨64, 1, 0, 0, 0, 0, -3, [negOne]⟩,
  ⟨-64, 1, 0, 0, 0, -3, 0, [negOne]⟩,
  ⟨233, 0, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
  ⟨-312, 0, 0, 0, 0, 0, -1, [negOne, negOne]⟩,
  ⟨-108, 0, 0, 0, 0, 0, -2, [negOne, negOne]⟩,
  ⟨64, 0, 0, 0, 0, -3, 0, [negOne, negOne]⟩,
  ⟨-54, 1, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
  ⟨18, 0, 0, 0, -1, 0, 0, [negOne, negOne]⟩,
  ⟨-96, 0, 0, 0, 0, -1, 0, [negOne, negOne]⟩,
  ⟨-48, 1, 0, 0, 0, -2, 0, [negOne, negOne]⟩,
  ⟨-240, 0, 0, 0, 0, -2, 0, [negOne, negOne]⟩,
  ⟨-6, 1, 0, 0, -2, 0, 0, [negOne, negOne]⟩,
  ⟨78, 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne]⟩,
  ⟨-192, 0, 0, 0, 0, 0, -2, [negOne, negOne, negOne]⟩,
  ⟨-6, 0, 0, 0, -2, 0, 0, [negOne, negOne, negOne]⟩,
  ⟨144, 0, 0, 0, 0, -2, 0, [negOne, negOne, negOne]⟩,
  ⟨-42, 0, 0, 0, 0, 0, 0, [negOne, negOne, zero]⟩,
  ⟨-24, 0, 0, 0, 0, 0, -2, [negOne, negOne, zero]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [negOne, negOne, zero]⟩]

@[expose] def i12HSBadBulkPrimitive2Chunk1 : List I12HSBadHplTerm := [
  ⟨-6, 0, 0, 0, -2, 0, 0, [negOne, negOne, zero]⟩,
  ⟨24, 0, 0, 0, 0, 0, 0, [negOne, negOne, one]⟩,
  ⟨-192, 0, 0, 0, 0, 0, -2, [negOne, negOne, one]⟩,
  ⟨-12, 0, 0, 0, -2, 0, 0, [negOne, negOne, one]⟩,
  ⟨96, 0, 0, 0, 0, -2, 0, [negOne, negOne, one]⟩,
  ⟨-8, 0, 0, 0, 0, 0, 0, [negOne, zero]⟩,
  ⟨-204, 0, 0, 0, 0, 0, -2, [negOne, zero]⟩,
  ⟨12, 0, 0, 0, -1, 0, 0, [negOne, zero]⟩,
  ⟨-24, 0, 0, 0, 0, -1, 0, [negOne, zero]⟩,
  ⟨48, 0, 0, 0, 0, 0, -1, [negOne, zero]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [negOne, zero]⟩,
  ⟨64, 0, 0, 0, 0, 0, -3, [negOne, zero]⟩,
  ⟨96, 1, 0, 0, 0, 0, 0, [negOne, zero]⟩,
  ⟨156, 0, 0, 0, 0, -2, 0, [negOne, zero]⟩,
  ⟨-102, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [negOne, zero, negOne]⟩,
  ⟨6, 0, 0, 0, -2, 0, 0, [negOne, zero, negOne]⟩,
  ⟨72, 0, 0, 0, 0, 0, -2, [negOne, zero, negOne]⟩,
  ⟨72, 0, 0, 0, 0, 0, 0, [negOne, zero, zero]⟩,
  ⟨-6, 0, 0, 0, 0, 0, 0, [negOne, zero, one]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [negOne, zero, one]⟩,
  ⟨6, 0, 0, 0, -2, 0, 0, [negOne, zero, one]⟩,
  ⟨72, 0, 0, 0, 0, 0, -2, [negOne, zero, one]⟩,
  ⟨195, 0, 0, 0, 0, 0, 0, [negOne, one]⟩,
  ⟨-300, 0, 0, 0, 0, 0, -2, [negOne, one]⟩,
  ⟨-216, 0, 0, 0, 0, 0, -1, [negOne, one]⟩,
  ⟨30, 0, 0, 0, -1, 0, 0, [negOne, one]⟩,
  ⟨64, 0, 0, 0, 0, 0, -3, [negOne, one]⟩,
  ⟨66, 1, 0, 0, 0, 0, 0, [negOne, one]⟩,
  ⟨-96, 0, 0, 0, 0, -1, 0, [negOne, one]⟩,
  ⟨-48, 1, 0, 0, 0, -2, 0, [negOne, one]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [negOne, one]⟩,
  ⟨-6, 1, 0, 0, -2, 0, 0, [negOne, one]⟩,
  ⟨-126, 0, 0, 0, 0, 0, 0, [negOne, one, negOne]⟩,
  ⟨18, 0, 0, 0, -2, 0, 0, [negOne, one, negOne]⟩,
  ⟨48, 0, 0, 0, 0, 0, -2, [negOne, one, negOne]⟩,
  ⟨96, 0, 0, 0, 0, -2, 0, [negOne, one, negOne]⟩,
  ⟨54, 0, 0, 0, 0, 0, 0, [negOne, one, zero]⟩,
  ⟨-24, 0, 0, 0, 0, 0, -2, [negOne, one, zero]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [negOne, one, zero]⟩,
  ⟨-6, 0, 0, 0, -2, 0, 0, [negOne, one, zero]⟩,
  ⟨-60, 0, 0, 0, 0, 0, 0, [negOne, one, one]⟩,
  ⟨12, 0, 0, 0, -2, 0, 0, [negOne, one, one]⟩,
  ⟨48, 0, 0, 0, 0, 0, -2, [negOne, one, one]⟩,
  ⟨48, 0, 0, 0, 0, -2, 0, [negOne, one, one]⟩,
  ⟨(524 / 3), 0, 0, 0, 0, 0, 0, [zero]⟩,
  ⟨-16, 1, 0, 0, 0, 0, 0, [zero]⟩,
  ⟨48, 1, 0, 0, 0, -3, 0, [zero]⟩]

@[expose] def i12HSBadBulkPrimitive2Chunk2 : List I12HSBadHplTerm := [
  ⟨-120, 1, 0, 0, 0, 0, -1, [zero]⟩,
  ⟨54, 0, 0, 0, 0, 0, -1, [zero]⟩,
  ⟨72, 1, 0, 0, 0, -1, 0, [zero]⟩,
  ⟨-26, 0, 0, 0, 0, -1, 0, [zero]⟩,
  ⟨-144, 1, 0, 0, 0, -2, 0, [zero]⟩,
  ⟨-22, 0, 0, 0, 0, -2, 0, [zero]⟩,
  ⟨240, 1, 0, 0, 0, 0, -2, [zero]⟩,
  ⟨-278, 0, 0, 0, 0, 0, -2, [zero]⟩,
  ⟨-80, 1, 0, 0, 0, 0, -3, [zero]⟩,
  ⟨(256 / 3), 0, 0, 0, 0, 0, -3, [zero]⟩,
  ⟨-248, 0, 0, 0, 0, 0, 0, [zero, negOne]⟩,
  ⟨-60, 0, 0, 0, 0, 0, -2, [zero, negOne]⟩,
  ⟨-12, 0, 0, 0, -1, 0, 0, [zero, negOne]⟩,
  ⟨-24, 0, 0, 0, 0, -1, 0, [zero, negOne]⟩,
  ⟨32, 0, 0, 0, 0, 0, -3, [zero, negOne]⟩,
  ⟨-48, 0, 0, 0, 0, -3, 0, [zero, negOne]⟩,
  ⟨156, 0, 0, 0, 0, -2, 0, [zero, negOne]⟩,
  ⟨192, 0, 0, 0, 0, 0, -1, [zero, negOne]⟩,
  ⟨42, 0, 0, 0, 0, 0, 0, [zero, negOne, negOne]⟩,
  ⟨-24, 0, 0, 0, 0, 0, -2, [zero, negOne, negOne]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [zero, negOne, negOne]⟩,
  ⟨-6, 0, 0, 0, -2, 0, 0, [zero, negOne, negOne]⟩,
  ⟨42, 0, 0, 0, 0, 0, 0, [zero, negOne, one]⟩,
  ⟨-24, 0, 0, 0, 0, 0, -2, [zero, negOne, one]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [zero, negOne, one]⟩,
  ⟨-6, 0, 0, 0, -2, 0, 0, [zero, negOne, one]⟩,
  ⟨-16, 0, 0, 0, 0, 0, 0, [zero, zero]⟩,
  ⟨-96, 0, 0, 0, 0, 0, -1, [zero, zero]⟩,
  ⟨-96, 0, 0, 0, 0, -2, 0, [zero, zero]⟩,
  ⟨-64, 0, 0, 0, 0, 0, -3, [zero, zero]⟩,
  ⟨48, 0, 0, 0, 0, -1, 0, [zero, zero]⟩,
  ⟨32, 0, 0, 0, 0, -3, 0, [zero, zero]⟩,
  ⟨192, 0, 0, 0, 0, 0, -2, [zero, zero]⟩,
  ⟨-264, 0, 0, 0, 0, 0, 0, [zero, one]⟩,
  ⟨-48, 0, 0, 0, 0, 0, -3, [zero, one]⟩,
  ⟨48, 0, 0, 0, 0, -1, 0, [zero, one]⟩,
  ⟨-12, 0, 0, 0, -1, 0, 0, [zero, one]⟩,
  ⟨12, 0, 0, 0, 0, -2, 0, [zero, one]⟩,
  ⟨72, 0, 0, 0, 0, 0, -1, [zero, one]⟩,
  ⟨180, 0, 0, 0, 0, 0, -2, [zero, one]⟩,
  ⟨42, 0, 0, 0, 0, 0, 0, [zero, one, negOne]⟩,
  ⟨-24, 0, 0, 0, 0, 0, -2, [zero, one, negOne]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [zero, one, negOne]⟩,
  ⟨-6, 0, 0, 0, -2, 0, 0, [zero, one, negOne]⟩,
  ⟨42, 0, 0, 0, 0, 0, 0, [zero, one, one]⟩,
  ⟨-24, 0, 0, 0, 0, 0, -2, [zero, one, one]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [zero, one, one]⟩,
  ⟨-6, 0, 0, 0, -2, 0, 0, [zero, one, one]⟩]

@[expose] def i12HSBadBulkPrimitive2Chunk3 : List I12HSBadHplTerm := [
  ⟨(1241 / 6), 0, 0, 0, 0, 0, 0, [one]⟩,
  ⟨1, 0, 1, 0, 0, 0, 0, [one]⟩,
  ⟨-54, 1, 0, 0, 0, 0, 0, [one]⟩,
  ⟨60, 2, 0, 0, 0, 0, 0, [one]⟩,
  ⟨96, 1, 0, 0, 0, -1, 0, [one]⟩,
  ⟨-48, 1, 0, 0, 0, 0, -1, [one]⟩,
  ⟨-306, 0, 0, 0, 0, 0, -1, [one]⟩,
  ⟨96, 1, 0, 0, 0, 0, -2, [one]⟩,
  ⟨-342, 0, 0, 0, 0, 0, -2, [one]⟩,
  ⟨12, 1, 0, 0, -1, 0, 0, [one]⟩,
  ⟨24, 0, 0, 0, -1, 0, 0, [one]⟩,
  ⟨24, 1, 0, 0, 0, -2, 0, [one]⟩,
  ⟨-32, 1, 0, 0, 0, 0, -3, [one]⟩,
  ⟨(256 / 3), 0, 0, 0, 0, 0, -3, [one]⟩,
  ⟨-15, 0, 0, 0, 0, 0, 0, [one, negOne]⟩,
  ⟨-54, 1, 0, 0, 0, 0, 0, [one, negOne]⟩,
  ⟨-30, 0, 0, 0, -1, 0, 0, [one, negOne]⟩,
  ⟨-16, 0, 0, 0, 0, 0, -3, [one, negOne]⟩,
  ⟨60, 0, 0, 0, 0, 0, -2, [one, negOne]⟩,
  ⟨-96, 0, 0, 0, 0, -1, 0, [one, negOne]⟩,
  ⟨144, 0, 0, 0, 0, 0, -1, [one, negOne]⟩,
  ⟨-48, 1, 0, 0, 0, -2, 0, [one, negOne]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [one, negOne]⟩,
  ⟨-6, 1, 0, 0, -2, 0, 0, [one, negOne]⟩,
  ⟨120, 0, 0, 0, 0, 0, 0, [one, negOne, negOne]⟩,
  ⟨-192, 0, 0, 0, 0, 0, -2, [one, negOne, negOne]⟩,
  ⟨-12, 0, 0, 0, -2, 0, 0, [one, negOne, negOne]⟩,
  ⟨96, 0, 0, 0, 0, -2, 0, [one, negOne, negOne]⟩,
  ⟨-42, 0, 0, 0, 0, 0, 0, [one, negOne, zero]⟩,
  ⟨-24, 0, 0, 0, 0, 0, -2, [one, negOne, zero]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [one, negOne, zero]⟩,
  ⟨-6, 0, 0, 0, -2, 0, 0, [one, negOne, zero]⟩,
  ⟨66, 0, 0, 0, 0, 0, 0, [one, negOne, one]⟩,
  ⟨-192, 0, 0, 0, 0, 0, -2, [one, negOne, one]⟩,
  ⟨-18, 0, 0, 0, -2, 0, 0, [one, negOne, one]⟩,
  ⟨48, 0, 0, 0, 0, -2, 0, [one, negOne, one]⟩,
  ⟨-24, 0, 0, 0, 0, 0, 0, [one, zero]⟩,
  ⟨-72, 0, 0, 0, 0, 0, -1, [one, zero]⟩,
  ⟨48, 0, 0, 0, 0, -1, 0, [one, zero]⟩,
  ⟨-16, 0, 0, 0, 0, 0, -3, [one, zero]⟩,
  ⟨12, 0, 0, 0, -1, 0, 0, [one, zero]⟩,
  ⟨12, 0, 0, 0, 0, -2, 0, [one, zero]⟩,
  ⟨36, 0, 0, 0, 0, 0, -2, [one, zero]⟩,
  ⟨96, 1, 0, 0, 0, 0, 0, [one, zero]⟩,
  ⟨-102, 0, 0, 0, 0, 0, 0, [one, zero, negOne]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [one, zero, negOne]⟩,
  ⟨6, 0, 0, 0, -2, 0, 0, [one, zero, negOne]⟩,
  ⟨72, 0, 0, 0, 0, 0, -2, [one, zero, negOne]⟩]

@[expose] def i12HSBadBulkPrimitive2Chunk4 : List I12HSBadHplTerm := [
  ⟨72, 0, 0, 0, 0, 0, 0, [one, zero, zero]⟩,
  ⟨-6, 0, 0, 0, 0, 0, 0, [one, zero, one]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [one, zero, one]⟩,
  ⟨6, 0, 0, 0, -2, 0, 0, [one, zero, one]⟩,
  ⟨72, 0, 0, 0, 0, 0, -2, [one, zero, one]⟩,
  ⟨-69, 0, 0, 0, 0, 0, 0, [one, one]⟩,
  ⟨-48, 0, 0, 0, 0, 0, -3, [one, one]⟩,
  ⟨-18, 0, 0, 0, -1, 0, 0, [one, one]⟩,
  ⟨66, 1, 0, 0, 0, 0, 0, [one, one]⟩,
  ⟨96, 0, 0, 0, 0, 0, -1, [one, one]⟩,
  ⟨156, 0, 0, 0, 0, 0, -2, [one, one]⟩,
  ⟨-48, 1, 0, 0, 0, -2, 0, [one, one]⟩,
  ⟨-6, 1, 0, 0, -2, 0, 0, [one, one]⟩,
  ⟨-84, 0, 0, 0, 0, 0, 0, [one, one, negOne]⟩,
  ⟨12, 0, 0, 0, -2, 0, 0, [one, one, negOne]⟩,
  ⟨48, 0, 0, 0, 0, 0, -2, [one, one, negOne]⟩,
  ⟨48, 0, 0, 0, 0, -2, 0, [one, one, negOne]⟩,
  ⟨54, 0, 0, 0, 0, 0, 0, [one, one, zero]⟩,
  ⟨-24, 0, 0, 0, 0, 0, -2, [one, one, zero]⟩,
  ⟨-24, 0, 0, 0, 0, -2, 0, [one, one, zero]⟩,
  ⟨-6, 0, 0, 0, -2, 0, 0, [one, one, zero]⟩,
  ⟨-18, 0, 0, 0, 0, 0, 0, [one, one, one]⟩,
  ⟨6, 0, 0, 0, -2, 0, 0, [one, one, one]⟩,
  ⟨48, 0, 0, 0, 0, 0, -2, [one, one, one]⟩]

/-- Rational HPL antiderivative of the bulk density. -/
@[expose] def i12HSBadBulkPrimitive2Terms : List I12HSBadHplTerm :=
  i12HSBadBulkPrimitive2Chunk0 ++
  i12HSBadBulkPrimitive2Chunk1 ++
  i12HSBadBulkPrimitive2Chunk2 ++
  i12HSBadBulkPrimitive2Chunk3 ++
  i12HSBadBulkPrimitive2Chunk4

private def i12HSBadBulk2PrimDerivativeTerms : List I12HSBadHplTerm :=
  i12HSBadBulkPrimitive2Terms.flatMap I12HSBadHplTerm.derivative

private def i12HSBadBulk2PrimNum : List I12HSBadHplTerm :=
  (i12HSBadBulk2PrimDerivativeTerms).map (I12HSBadHplTerm.shift 0 4 4)

private def i12HSBadBulk2PrimDen : List I12HSBadHplTerm :=
  (i12HSBadBulkDensity2Terms).map (I12HSBadHplTerm.shift 0 4 4)

private def i12HSBadBulk2PrimKey (w : List Letter) : ℕ := i12HSBadHplWordCode w % 16

private def i12HSBadBulk2PrimCheck (k : ℕ) : Bool :=
  i12HSBadHplCheck (i12HSBadHplBucket i12HSBadBulk2PrimKey k i12HSBadBulk2PrimNum)
    (i12HSBadHplBucket i12HSBadBulk2PrimKey k i12HSBadBulk2PrimDen)

private theorem i12HSBadBulk2PrimCheck0 : i12HSBadBulk2PrimCheck 0 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck1 : i12HSBadBulk2PrimCheck 1 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck2 : i12HSBadBulk2PrimCheck 2 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck3 : i12HSBadBulk2PrimCheck 3 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck4 : i12HSBadBulk2PrimCheck 4 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck5 : i12HSBadBulk2PrimCheck 5 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck6 : i12HSBadBulk2PrimCheck 6 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck7 : i12HSBadBulk2PrimCheck 7 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck8 : i12HSBadBulk2PrimCheck 8 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck9 : i12HSBadBulk2PrimCheck 9 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck10 : i12HSBadBulk2PrimCheck 10 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck11 : i12HSBadBulk2PrimCheck 11 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck12 : i12HSBadBulk2PrimCheck 12 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck13 : i12HSBadBulk2PrimCheck 13 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck14 : i12HSBadBulk2PrimCheck 14 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCheck15 : i12HSBadBulk2PrimCheck 15 = true := by
  decide +kernel

private theorem i12HSBadBulk2PrimCertificate (k : ℕ) : i12HSBadBulk2PrimCheck k = true := by
  by_cases hk : k < 16
  · interval_cases k
    · exact i12HSBadBulk2PrimCheck0
    · exact i12HSBadBulk2PrimCheck1
    · exact i12HSBadBulk2PrimCheck2
    · exact i12HSBadBulk2PrimCheck3
    · exact i12HSBadBulk2PrimCheck4
    · exact i12HSBadBulk2PrimCheck5
    · exact i12HSBadBulk2PrimCheck6
    · exact i12HSBadBulk2PrimCheck7
    · exact i12HSBadBulk2PrimCheck8
    · exact i12HSBadBulk2PrimCheck9
    · exact i12HSBadBulk2PrimCheck10
    · exact i12HSBadBulk2PrimCheck11
    · exact i12HSBadBulk2PrimCheck12
    · exact i12HSBadBulk2PrimCheck13
    · exact i12HSBadBulk2PrimCheck14
    · exact i12HSBadBulk2PrimCheck15
  · have h (w : List Letter) : i12HSBadBulk2PrimKey w ≠ k :=
      fun he => hk (he ▸ Nat.mod_lt _ (by norm_num))
    have he (ts : List I12HSBadHplTerm) : i12HSBadHplBucket i12HSBadBulk2PrimKey k ts = [] := by
      simp [i12HSBadHplBucket, h]
    simp only [i12HSBadBulk2PrimCheck, he]
    rfl

/-- The antiderivative certificate holds throughout the open scale interval. -/
theorem hasDerivAt_i12HSBadBulkPrimitive2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadHplEval i12HSBadBulkPrimitive2Terms)
      (i12HSBadHplEval i12HSBadBulkDensity2Terms x) x := by
  refine (hasDerivAt_i12HSBadHplEval _ hx).congr_deriv ?_
  apply i12HSBadHplEval_eq_of_normal 0 4 4 _ _ ?_ ?_ ?_ hx
  · change ∀ m ∈ i12HSBadBulk2PrimDerivativeTerms, 0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower
    have H : i12HSBadBulk2PrimDerivativeTerms.all
        (fun m => decide (0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : i12HSBadBulkDensity2Terms.all
        (fun m => decide (0 ≤ 4 + m.oneSubPower ∧ 0 ≤ 4 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · exact i12HSBadHplNormal_eq_of_buckets _ _ _ i12HSBadBulk2PrimCertificate

end QED.ThreeLoopD
