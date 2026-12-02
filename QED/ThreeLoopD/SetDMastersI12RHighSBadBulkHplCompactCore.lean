/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkHplCompactAtoms
import Mathlib.Tactic.IntervalCases

/-!
# Set (d), master I₁₂: collected HPL data for the bulk Taylor core

The central and noncentral gamma terms are now small lists.
The core combines them with the geometric factor before the
last convolution with the hypergeometric coefficients.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

open Letter

/-- Collected rational HPL coefficients for this factor. -/
@[expose] def i12HSBadBulkCompactT : ℕ → List I12HSBadHplTerm
  | 1 => [
    ⟨6, 1, 0, 0, 4, 0, 0, []⟩,
    ⟨(3 / 2), 0, 0, 0, 4, 0, 0, []⟩,
    ⟨(-3 / 2), 0, 0, 0, 2, 0, 0, []⟩,
    ⟨-3, 0, 0, 0, 4, 0, 0, [negOne]⟩,
    ⟨(-9 / 2), 0, 0, 0, 3, 0, 0, [negOne]⟩,
    ⟨(3 / 2), 0, 0, 0, 1, 0, 0, [negOne]⟩,
    ⟨(9 / 4), 0, 0, 0, 4, 0, 0, [negOne, negOne]⟩,
    ⟨(-3 / 2), 0, 0, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨(-3 / 4), 0, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨(9 / 4), 0, 0, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨(-3 / 2), 0, 0, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨(-3 / 4), 0, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨6, 0, 0, 0, 4, 0, 0, [zero]⟩,
    ⟨3, 0, 0, 0, 4, 0, 0, [one]⟩,
    ⟨(-9 / 2), 0, 0, 0, 3, 0, 0, [one]⟩,
    ⟨(3 / 2), 0, 0, 0, 1, 0, 0, [one]⟩,
    ⟨(9 / 4), 0, 0, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨(-3 / 2), 0, 0, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨(-3 / 4), 0, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨(9 / 4), 0, 0, 0, 4, 0, 0, [one, one]⟩,
    ⟨(-3 / 2), 0, 0, 0, 2, 0, 0, [one, one]⟩,
    ⟨(-3 / 4), 0, 0, 0, 0, 0, 0, [one, one]⟩]
  | 2 => [
    ⟨-6, 2, 0, 0, 4, 0, 0, []⟩,
    ⟨15, 1, 0, 0, 4, 0, 0, []⟩,
    ⟨(-1 / 2), 0, 1, 0, 4, 0, 0, []⟩,
    ⟨3, 0, 0, 0, 4, 0, 0, []⟩,
    ⟨-3, 1, 0, 0, 2, 0, 0, []⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, []⟩,
    ⟨6, 1, 0, 0, 4, 0, 0, [negOne]⟩,
    ⟨(-15 / 2), 0, 0, 0, 4, 0, 0, [negOne]⟩,
    ⟨-9, 1, 0, 0, 3, 0, 0, [negOne]⟩,
    ⟨-9, 0, 0, 0, 3, 0, 0, [negOne]⟩,
    ⟨(3 / 2), 0, 0, 0, 2, 0, 0, [negOne]⟩,
    ⟨3, 1, 0, 0, 1, 0, 0, [negOne]⟩,
    ⟨3, 0, 0, 0, 1, 0, 0, [negOne]⟩,
    ⟨(9 / 2), 1, 0, 0, 4, 0, 0, [negOne, negOne]⟩,
    ⟨-12, 0, 0, 0, 4, 0, 0, [negOne, negOne]⟩,
    ⟨(-27 / 2), 0, 0, 0, 3, 0, 0, [negOne, negOne]⟩,
    ⟨-3, 1, 0, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨(3 / 2), 0, 0, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 1, 0, 0, [negOne, negOne]⟩,
    ⟨(-3 / 2), 1, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨(3 / 2), 0, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 4, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨(-3 / 2), 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 4, 0, 0, [negOne, negOne, zero]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [negOne, negOne, zero]⟩,
    ⟨(-3 / 2), 0, 0, 0, 0, 0, 0, [negOne, negOne, zero]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, negOne, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, negOne, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, negOne, one]⟩,
    ⟨6, 0, 0, 0, 4, 0, 0, [negOne, zero]⟩,
    ⟨-9, 0, 0, 0, 3, 0, 0, [negOne, zero]⟩,
    ⟨3, 0, 0, 0, 1, 0, 0, [negOne, zero]⟩,
    ⟨(-9 / 2), 0, 0, 0, 4, 0, 0, [negOne, zero, negOne]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [negOne, zero, negOne]⟩,
    ⟨(3 / 2), 0, 0, 0, 0, 0, 0, [negOne, zero, negOne]⟩,
    ⟨(-9 / 2), 0, 0, 0, 4, 0, 0, [negOne, zero, one]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [negOne, zero, one]⟩,
    ⟨(3 / 2), 0, 0, 0, 0, 0, 0, [negOne, zero, one]⟩,
    ⟨(9 / 2), 1, 0, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨-6, 0, 0, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨(-45 / 2), 0, 0, 0, 3, 0, 0, [negOne, one]⟩,
    ⟨-3, 1, 0, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨(3 / 2), 0, 0, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨(15 / 2), 0, 0, 0, 1, 0, 0, [negOne, one]⟩,
    ⟨(-3 / 2), 1, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨(3 / 2), 0, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨(-27 / 2), 0, 0, 0, 4, 0, 0, [negOne, one, negOne]⟩,
    ⟨9, 0, 0, 0, 2, 0, 0, [negOne, one, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 0, 0, 0, [negOne, one, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 4, 0, 0, [negOne, one, zero]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [negOne, one, zero]⟩,
    ⟨(-3 / 2), 0, 0, 0, 0, 0, 0, [negOne, one, zero]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [negOne, one, one]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [negOne, one, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, one, one]⟩,
    ⟨-12, 1, 0, 0, 4, 0, 0, [zero]⟩,
    ⟨15, 0, 0, 0, 4, 0, 0, [zero]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [zero]⟩,
    ⟨6, 0, 0, 0, 4, 0, 0, [zero, negOne]⟩,
    ⟨9, 0, 0, 0, 3, 0, 0, [zero, negOne]⟩,
    ⟨-3, 0, 0, 0, 1, 0, 0, [zero, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 4, 0, 0, [zero, negOne, negOne]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [zero, negOne, negOne]⟩,
    ⟨(-3 / 2), 0, 0, 0, 0, 0, 0, [zero, negOne, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 4, 0, 0, [zero, negOne, one]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [zero, negOne, one]⟩,
    ⟨(-3 / 2), 0, 0, 0, 0, 0, 0, [zero, negOne, one]⟩,
    ⟨-12, 0, 0, 0, 4, 0, 0, [zero, zero]⟩,
    ⟨-6, 0, 0, 0, 4, 0, 0, [zero, one]⟩,
    ⟨9, 0, 0, 0, 3, 0, 0, [zero, one]⟩,
    ⟨-3, 0, 0, 0, 1, 0, 0, [zero, one]⟩,
    ⟨(9 / 2), 0, 0, 0, 4, 0, 0, [zero, one, negOne]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [zero, one, negOne]⟩,
    ⟨(-3 / 2), 0, 0, 0, 0, 0, 0, [zero, one, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 4, 0, 0, [zero, one, one]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [zero, one, one]⟩,
    ⟨(-3 / 2), 0, 0, 0, 0, 0, 0, [zero, one, one]⟩,
    ⟨-6, 1, 0, 0, 4, 0, 0, [one]⟩,
    ⟨(15 / 2), 0, 0, 0, 4, 0, 0, [one]⟩,
    ⟨-9, 1, 0, 0, 3, 0, 0, [one]⟩,
    ⟨-9, 0, 0, 0, 3, 0, 0, [one]⟩,
    ⟨(-3 / 2), 0, 0, 0, 2, 0, 0, [one]⟩,
    ⟨3, 1, 0, 0, 1, 0, 0, [one]⟩,
    ⟨3, 0, 0, 0, 1, 0, 0, [one]⟩,
    ⟨(9 / 2), 1, 0, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨-6, 0, 0, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨(45 / 2), 0, 0, 0, 3, 0, 0, [one, negOne]⟩,
    ⟨-3, 1, 0, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨(3 / 2), 0, 0, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨(-15 / 2), 0, 0, 0, 1, 0, 0, [one, negOne]⟩,
    ⟨(-3 / 2), 1, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨(3 / 2), 0, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [one, negOne, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, negOne, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, negOne, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 4, 0, 0, [one, negOne, zero]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [one, negOne, zero]⟩,
    ⟨(-3 / 2), 0, 0, 0, 0, 0, 0, [one, negOne, zero]⟩,
    ⟨(27 / 2), 0, 0, 0, 4, 0, 0, [one, negOne, one]⟩,
    ⟨-9, 0, 0, 0, 2, 0, 0, [one, negOne, one]⟩,
    ⟨(-9 / 2), 0, 0, 0, 0, 0, 0, [one, negOne, one]⟩,
    ⟨-6, 0, 0, 0, 4, 0, 0, [one, zero]⟩,
    ⟨-9, 0, 0, 0, 3, 0, 0, [one, zero]⟩,
    ⟨3, 0, 0, 0, 1, 0, 0, [one, zero]⟩,
    ⟨(-9 / 2), 0, 0, 0, 4, 0, 0, [one, zero, negOne]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [one, zero, negOne]⟩,
    ⟨(3 / 2), 0, 0, 0, 0, 0, 0, [one, zero, negOne]⟩,
    ⟨(-9 / 2), 0, 0, 0, 4, 0, 0, [one, zero, one]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [one, zero, one]⟩,
    ⟨(3 / 2), 0, 0, 0, 0, 0, 0, [one, zero, one]⟩,
    ⟨(9 / 2), 1, 0, 0, 4, 0, 0, [one, one]⟩,
    ⟨-12, 0, 0, 0, 4, 0, 0, [one, one]⟩,
    ⟨(27 / 2), 0, 0, 0, 3, 0, 0, [one, one]⟩,
    ⟨-3, 1, 0, 0, 2, 0, 0, [one, one]⟩,
    ⟨(3 / 2), 0, 0, 0, 2, 0, 0, [one, one]⟩,
    ⟨(-9 / 2), 0, 0, 0, 1, 0, 0, [one, one]⟩,
    ⟨(-3 / 2), 1, 0, 0, 0, 0, 0, [one, one]⟩,
    ⟨(3 / 2), 0, 0, 0, 0, 0, 0, [one, one]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [one, one, negOne]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [one, one, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, one, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 4, 0, 0, [one, one, zero]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [one, one, zero]⟩,
    ⟨(-3 / 2), 0, 0, 0, 0, 0, 0, [one, one, zero]⟩,
    ⟨(-9 / 2), 0, 0, 0, 4, 0, 0, [one, one, one]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [one, one, one]⟩,
    ⟨(3 / 2), 0, 0, 0, 0, 0, 0, [one, one, one]⟩]
  | 3 => [
    ⟨12, 3, 0, 0, 4, 0, 0, []⟩,
    ⟨-9, 2, 0, 0, 4, 0, 0, []⟩,
    ⟨-2, 1, 1, 0, 4, 0, 0, []⟩,
    ⟨30, 1, 0, 0, 4, 0, 0, []⟩,
    ⟨-2, 0, 1, 0, 4, 0, 0, []⟩,
    ⟨18, 0, 0, 1, 4, 0, 0, []⟩,
    ⟨6, 0, 0, 0, 4, 0, 0, []⟩,
    ⟨-3, 2, 0, 0, 2, 0, 0, []⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, []⟩,
    ⟨1, 0, 1, 0, 2, 0, 0, []⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, []⟩,
    ⟨-18, 2, 0, 0, 4, 0, 0, [negOne]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [negOne]⟩,
    ⟨1, 0, 1, 0, 4, 0, 0, [negOne]⟩,
    ⟨-15, 0, 0, 0, 4, 0, 0, [negOne]⟩,
    ⟨-9, 2, 0, 0, 3, 0, 0, [negOne]⟩,
    ⟨-18, 1, 0, 0, 3, 0, 0, [negOne]⟩,
    ⟨3, 0, 1, 0, 3, 0, 0, [negOne]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [negOne]⟩,
    ⟨3, 1, 0, 0, 2, 0, 0, [negOne]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [negOne]⟩,
    ⟨3, 2, 0, 0, 1, 0, 0, [negOne]⟩,
    ⟨6, 1, 0, 0, 1, 0, 0, [negOne]⟩,
    ⟨-1, 0, 1, 0, 1, 0, 0, [negOne]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [negOne]⟩,
    ⟨(9 / 2), 2, 0, 0, 4, 0, 0, [negOne, negOne]⟩,
    ⟨(-3 / 2), 0, 1, 0, 4, 0, 0, [negOne, negOne]⟩,
    ⟨(-45 / 2), 0, 0, 0, 4, 0, 0, [negOne, negOne]⟩,
    ⟨-27, 1, 0, 0, 3, 0, 0, [negOne, negOne]⟩,
    ⟨-27, 0, 0, 0, 3, 0, 0, [negOne, negOne]⟩,
    ⟨-3, 2, 0, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨3, 1, 0, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨1, 0, 1, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨(3 / 2), 0, 0, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨9, 1, 0, 0, 1, 0, 0, [negOne, negOne]⟩,
    ⟨9, 0, 0, 0, 1, 0, 0, [negOne, negOne]⟩,
    ⟨(-3 / 2), 2, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨3, 1, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨(1 / 2), 0, 1, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨-27, 0, 0, 0, 4, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨(-63 / 2), 0, 0, 0, 3, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨(21 / 2), 0, 0, 0, 1, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨-3, 1, 0, 0, 0, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨(45 / 4), 0, 0, 0, 4, 0, 0, [negOne, negOne, negOne, negOne]⟩,
    ⟨(-15 / 2), 0, 0, 0, 2, 0, 0, [negOne, negOne, negOne, negOne]⟩,
    ⟨(-15 / 4), 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, negOne, negOne, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, negOne, negOne, zero]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne, zero]⟩,
    ⟨(81 / 4), 0, 0, 0, 4, 0, 0, [negOne, negOne, negOne, one]⟩,
    ⟨(-27 / 2), 0, 0, 0, 2, 0, 0, [negOne, negOne, negOne, one]⟩,
    ⟨(-27 / 4), 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne, one]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [negOne, negOne, zero]⟩,
    ⟨-27, 0, 0, 0, 3, 0, 0, [negOne, negOne, zero]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [negOne, negOne, zero]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [negOne, negOne, zero]⟩,
    ⟨9, 0, 0, 0, 1, 0, 0, [negOne, negOne, zero]⟩,
    ⟨-3, 1, 0, 0, 0, 0, 0, [negOne, negOne, zero]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, negOne, zero]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [negOne, negOne, zero, negOne]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [negOne, negOne, zero, negOne]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [negOne, negOne, zero, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, negOne, zero, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, negOne, zero, zero]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, negOne, zero, zero]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [negOne, negOne, zero, one]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [negOne, negOne, zero, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, negOne, zero, one]⟩,
    ⟨18, 1, 0, 0, 4, 0, 0, [negOne, negOne, one]⟩,
    ⟨-27, 0, 0, 0, 4, 0, 0, [negOne, negOne, one]⟩,
    ⟨(-117 / 2), 0, 0, 0, 3, 0, 0, [negOne, negOne, one]⟩,
    ⟨-12, 1, 0, 0, 2, 0, 0, [negOne, negOne, one]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [negOne, negOne, one]⟩,
    ⟨(39 / 2), 0, 0, 0, 1, 0, 0, [negOne, negOne, one]⟩,
    ⟨-6, 1, 0, 0, 0, 0, 0, [negOne, negOne, one]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [negOne, negOne, one]⟩,
    ⟨(-189 / 4), 0, 0, 0, 4, 0, 0, [negOne, negOne, one, negOne]⟩,
    ⟨(63 / 2), 0, 0, 0, 2, 0, 0, [negOne, negOne, one, negOne]⟩,
    ⟨(63 / 4), 0, 0, 0, 0, 0, 0, [negOne, negOne, one, negOne]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [negOne, negOne, one, zero]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [negOne, negOne, one, zero]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [negOne, negOne, one, zero]⟩,
    ⟨(-117 / 4), 0, 0, 0, 4, 0, 0, [negOne, negOne, one, one]⟩,
    ⟨(39 / 2), 0, 0, 0, 2, 0, 0, [negOne, negOne, one, one]⟩,
    ⟨(39 / 4), 0, 0, 0, 0, 0, 0, [negOne, negOne, one, one]⟩,
    ⟨-36, 1, 0, 0, 4, 0, 0, [negOne, zero]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, zero]⟩,
    ⟨-18, 1, 0, 0, 3, 0, 0, [negOne, zero]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [negOne, zero]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [negOne, zero]⟩,
    ⟨6, 1, 0, 0, 1, 0, 0, [negOne, zero]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [negOne, zero]⟩,
    ⟨-9, 1, 0, 0, 4, 0, 0, [negOne, zero, negOne]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [negOne, zero, negOne]⟩,
    ⟨45, 0, 0, 0, 3, 0, 0, [negOne, zero, negOne]⟩,
    ⟨6, 1, 0, 0, 2, 0, 0, [negOne, zero, negOne]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [negOne, zero, negOne]⟩,
    ⟨-15, 0, 0, 0, 1, 0, 0, [negOne, zero, negOne]⟩,
    ⟨3, 1, 0, 0, 0, 0, 0, [negOne, zero, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [negOne, zero, negOne, negOne]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [negOne, zero, negOne, negOne]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [negOne, zero, negOne, zero]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [negOne, zero, negOne, zero]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne, zero]⟩,
    ⟨-27, 0, 0, 0, 4, 0, 0, [negOne, zero, negOne, one]⟩,
    ⟨18, 0, 0, 0, 2, 0, 0, [negOne, zero, negOne, one]⟩,
    ⟨9, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne, one]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [negOne, zero, zero]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [negOne, zero, zero]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [negOne, zero, zero]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, zero, zero, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, zero, zero, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, zero, zero, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, zero, zero, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, zero, zero, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, zero, zero, one]⟩,
    ⟨-9, 1, 0, 0, 4, 0, 0, [negOne, zero, one]⟩,
    ⟨27, 0, 0, 0, 3, 0, 0, [negOne, zero, one]⟩,
    ⟨6, 1, 0, 0, 2, 0, 0, [negOne, zero, one]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [negOne, zero, one]⟩,
    ⟨-9, 0, 0, 0, 1, 0, 0, [negOne, zero, one]⟩,
    ⟨3, 1, 0, 0, 0, 0, 0, [negOne, zero, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, zero, one]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [negOne, zero, one, negOne]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [negOne, zero, one, negOne]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [negOne, zero, one, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [negOne, zero, one, zero]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [negOne, zero, one, zero]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, zero, one, zero]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, zero, one, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, zero, one, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, zero, one, one]⟩,
    ⟨(9 / 2), 2, 0, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨-36, 1, 0, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨(-3 / 2), 0, 1, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨(-27 / 2), 0, 0, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨-45, 1, 0, 0, 3, 0, 0, [negOne, one]⟩,
    ⟨-45, 0, 0, 0, 3, 0, 0, [negOne, one]⟩,
    ⟨-3, 2, 0, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨3, 1, 0, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨1, 0, 1, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨(9 / 2), 0, 0, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨15, 1, 0, 0, 1, 0, 0, [negOne, one]⟩,
    ⟨15, 0, 0, 0, 1, 0, 0, [negOne, one]⟩,
    ⟨(-3 / 2), 2, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨3, 1, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨(1 / 2), 0, 1, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨-27, 1, 0, 0, 4, 0, 0, [negOne, one, negOne]⟩,
    ⟨63, 0, 0, 0, 4, 0, 0, [negOne, one, negOne]⟩,
    ⟨(243 / 2), 0, 0, 0, 3, 0, 0, [negOne, one, negOne]⟩,
    ⟨18, 1, 0, 0, 2, 0, 0, [negOne, one, negOne]⟩,
    ⟨-9, 0, 0, 0, 2, 0, 0, [negOne, one, negOne]⟩,
    ⟨(-81 / 2), 0, 0, 0, 1, 0, 0, [negOne, one, negOne]⟩,
    ⟨9, 1, 0, 0, 0, 0, 0, [negOne, one, negOne]⟩,
    ⟨-9, 0, 0, 0, 0, 0, 0, [negOne, one, negOne]⟩,
    ⟨(-189 / 4), 0, 0, 0, 4, 0, 0, [negOne, one, negOne, negOne]⟩,
    ⟨(63 / 2), 0, 0, 0, 2, 0, 0, [negOne, one, negOne, negOne]⟩,
    ⟨(63 / 4), 0, 0, 0, 0, 0, 0, [negOne, one, negOne, negOne]⟩,
    ⟨-27, 0, 0, 0, 4, 0, 0, [negOne, one, negOne, zero]⟩,
    ⟨18, 0, 0, 0, 2, 0, 0, [negOne, one, negOne, zero]⟩,
    ⟨9, 0, 0, 0, 0, 0, 0, [negOne, one, negOne, zero]⟩,
    ⟨(-297 / 4), 0, 0, 0, 4, 0, 0, [negOne, one, negOne, one]⟩,
    ⟨(99 / 2), 0, 0, 0, 2, 0, 0, [negOne, one, negOne, one]⟩,
    ⟨(99 / 4), 0, 0, 0, 0, 0, 0, [negOne, one, negOne, one]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [negOne, one, zero]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [negOne, one, zero]⟩,
    ⟨-45, 0, 0, 0, 3, 0, 0, [negOne, one, zero]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [negOne, one, zero]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [negOne, one, zero]⟩,
    ⟨15, 0, 0, 0, 1, 0, 0, [negOne, one, zero]⟩,
    ⟨-3, 1, 0, 0, 0, 0, 0, [negOne, one, zero]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, one, zero]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [negOne, one, zero, negOne]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [negOne, one, zero, negOne]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [negOne, one, zero, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, one, zero, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, one, zero, zero]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, one, zero, zero]⟩,
    ⟨27, 0, 0, 0, 4, 0, 0, [negOne, one, zero, one]⟩,
    ⟨-18, 0, 0, 0, 2, 0, 0, [negOne, one, zero, one]⟩,
    ⟨-9, 0, 0, 0, 0, 0, 0, [negOne, one, zero, one]⟩,
    ⟨-18, 1, 0, 0, 4, 0, 0, [negOne, one, one]⟩,
    ⟨27, 0, 0, 0, 4, 0, 0, [negOne, one, one]⟩,
    ⟨(153 / 2), 0, 0, 0, 3, 0, 0, [negOne, one, one]⟩,
    ⟨12, 1, 0, 0, 2, 0, 0, [negOne, one, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, one, one]⟩,
    ⟨(-51 / 2), 0, 0, 0, 1, 0, 0, [negOne, one, one]⟩,
    ⟨6, 1, 0, 0, 0, 0, 0, [negOne, one, one]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [negOne, one, one]⟩,
    ⟨(153 / 4), 0, 0, 0, 4, 0, 0, [negOne, one, one, negOne]⟩,
    ⟨(-51 / 2), 0, 0, 0, 2, 0, 0, [negOne, one, one, negOne]⟩,
    ⟨(-51 / 4), 0, 0, 0, 0, 0, 0, [negOne, one, one, negOne]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [negOne, one, one, zero]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [negOne, one, one, zero]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [negOne, one, one, zero]⟩,
    ⟨(81 / 4), 0, 0, 0, 4, 0, 0, [negOne, one, one, one]⟩,
    ⟨(-27 / 2), 0, 0, 0, 2, 0, 0, [negOne, one, one, one]⟩,
    ⟨(-27 / 4), 0, 0, 0, 0, 0, 0, [negOne, one, one, one]⟩,
    ⟨36, 2, 0, 0, 4, 0, 0, [zero]⟩,
    ⟨-18, 1, 0, 0, 4, 0, 0, [zero]⟩,
    ⟨-2, 0, 1, 0, 4, 0, 0, [zero]⟩,
    ⟨30, 0, 0, 0, 4, 0, 0, [zero]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero]⟩,
    ⟨-36, 1, 0, 0, 4, 0, 0, [zero, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, negOne]⟩,
    ⟨18, 1, 0, 0, 3, 0, 0, [zero, negOne]⟩,
    ⟨18, 0, 0, 0, 3, 0, 0, [zero, negOne]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [zero, negOne]⟩,
    ⟨-6, 1, 0, 0, 1, 0, 0, [zero, negOne]⟩,
    ⟨-6, 0, 0, 0, 1, 0, 0, [zero, negOne]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [zero, negOne, negOne]⟩,
    ⟨27, 0, 0, 0, 3, 0, 0, [zero, negOne, negOne]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [zero, negOne, negOne]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [zero, negOne, negOne]⟩,
    ⟨-9, 0, 0, 0, 1, 0, 0, [zero, negOne, negOne]⟩,
    ⟨-3, 1, 0, 0, 0, 0, 0, [zero, negOne, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [zero, negOne, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, negOne, negOne, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, negOne, negOne, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [zero, negOne, negOne, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, negOne, negOne, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, negOne, negOne, zero]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [zero, negOne, negOne, zero]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [zero, negOne, negOne, one]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [zero, negOne, negOne, one]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [zero, negOne, negOne, one]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [zero, negOne, zero]⟩,
    ⟨18, 0, 0, 0, 3, 0, 0, [zero, negOne, zero]⟩,
    ⟨-6, 0, 0, 0, 1, 0, 0, [zero, negOne, zero]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [zero, negOne, zero, negOne]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [zero, negOne, zero, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [zero, negOne, zero, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [zero, negOne, zero, one]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [zero, negOne, zero, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [zero, negOne, zero, one]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [zero, negOne, one]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [zero, negOne, one]⟩,
    ⟨45, 0, 0, 0, 3, 0, 0, [zero, negOne, one]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [zero, negOne, one]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [zero, negOne, one]⟩,
    ⟨-15, 0, 0, 0, 1, 0, 0, [zero, negOne, one]⟩,
    ⟨-3, 1, 0, 0, 0, 0, 0, [zero, negOne, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [zero, negOne, one]⟩,
    ⟨-27, 0, 0, 0, 4, 0, 0, [zero, negOne, one, negOne]⟩,
    ⟨18, 0, 0, 0, 2, 0, 0, [zero, negOne, one, negOne]⟩,
    ⟨9, 0, 0, 0, 0, 0, 0, [zero, negOne, one, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, negOne, one, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, negOne, one, zero]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [zero, negOne, one, zero]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [zero, negOne, one, one]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [zero, negOne, one, one]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [zero, negOne, one, one]⟩,
    ⟨72, 1, 0, 0, 4, 0, 0, [zero, zero]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [zero, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, zero]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [zero, zero, negOne]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [zero, zero, negOne]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [zero, zero, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, zero, negOne, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, zero, negOne, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [zero, zero, negOne, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, zero, negOne, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, zero, negOne, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [zero, zero, negOne, one]⟩,
    ⟨72, 0, 0, 0, 4, 0, 0, [zero, zero, zero]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [zero, zero, one]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [zero, zero, one]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [zero, zero, one]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, zero, one, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, zero, one, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [zero, zero, one, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, zero, one, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, zero, one, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [zero, zero, one, one]⟩,
    ⟨36, 1, 0, 0, 4, 0, 0, [zero, one]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [zero, one]⟩,
    ⟨18, 1, 0, 0, 3, 0, 0, [zero, one]⟩,
    ⟨18, 0, 0, 0, 3, 0, 0, [zero, one]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [zero, one]⟩,
    ⟨-6, 1, 0, 0, 1, 0, 0, [zero, one]⟩,
    ⟨-6, 0, 0, 0, 1, 0, 0, [zero, one]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [zero, one, negOne]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [zero, one, negOne]⟩,
    ⟨-45, 0, 0, 0, 3, 0, 0, [zero, one, negOne]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [zero, one, negOne]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [zero, one, negOne]⟩,
    ⟨15, 0, 0, 0, 1, 0, 0, [zero, one, negOne]⟩,
    ⟨-3, 1, 0, 0, 0, 0, 0, [zero, one, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [zero, one, negOne]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [zero, one, negOne, negOne]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [zero, one, negOne, negOne]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [zero, one, negOne, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, one, negOne, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, one, negOne, zero]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [zero, one, negOne, zero]⟩,
    ⟨27, 0, 0, 0, 4, 0, 0, [zero, one, negOne, one]⟩,
    ⟨-18, 0, 0, 0, 2, 0, 0, [zero, one, negOne, one]⟩,
    ⟨-9, 0, 0, 0, 0, 0, 0, [zero, one, negOne, one]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [zero, one, zero]⟩,
    ⟨18, 0, 0, 0, 3, 0, 0, [zero, one, zero]⟩,
    ⟨-6, 0, 0, 0, 1, 0, 0, [zero, one, zero]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [zero, one, zero, negOne]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [zero, one, zero, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [zero, one, zero, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [zero, one, zero, one]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [zero, one, zero, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [zero, one, zero, one]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [zero, one, one]⟩,
    ⟨-27, 0, 0, 0, 3, 0, 0, [zero, one, one]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [zero, one, one]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [zero, one, one]⟩,
    ⟨9, 0, 0, 0, 1, 0, 0, [zero, one, one]⟩,
    ⟨-3, 1, 0, 0, 0, 0, 0, [zero, one, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [zero, one, one]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [zero, one, one, negOne]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [zero, one, one, negOne]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [zero, one, one, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [zero, one, one, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [zero, one, one, zero]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [zero, one, one, zero]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [zero, one, one, one]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [zero, one, one, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [zero, one, one, one]⟩,
    ⟨18, 2, 0, 0, 4, 0, 0, [one]⟩,
    ⟨-9, 1, 0, 0, 4, 0, 0, [one]⟩,
    ⟨-1, 0, 1, 0, 4, 0, 0, [one]⟩,
    ⟨15, 0, 0, 0, 4, 0, 0, [one]⟩,
    ⟨-9, 2, 0, 0, 3, 0, 0, [one]⟩,
    ⟨-18, 1, 0, 0, 3, 0, 0, [one]⟩,
    ⟨3, 0, 1, 0, 3, 0, 0, [one]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [one]⟩,
    ⟨-3, 1, 0, 0, 2, 0, 0, [one]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [one]⟩,
    ⟨3, 2, 0, 0, 1, 0, 0, [one]⟩,
    ⟨6, 1, 0, 0, 1, 0, 0, [one]⟩,
    ⟨-1, 0, 1, 0, 1, 0, 0, [one]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [one]⟩,
    ⟨(9 / 2), 2, 0, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨-36, 1, 0, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨(-3 / 2), 0, 1, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨(-27 / 2), 0, 0, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨45, 1, 0, 0, 3, 0, 0, [one, negOne]⟩,
    ⟨45, 0, 0, 0, 3, 0, 0, [one, negOne]⟩,
    ⟨-3, 2, 0, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨3, 1, 0, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨1, 0, 1, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨(9 / 2), 0, 0, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨-15, 1, 0, 0, 1, 0, 0, [one, negOne]⟩,
    ⟨-15, 0, 0, 0, 1, 0, 0, [one, negOne]⟩,
    ⟨(-3 / 2), 2, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨3, 1, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨(1 / 2), 0, 1, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨18, 1, 0, 0, 4, 0, 0, [one, negOne, negOne]⟩,
    ⟨-27, 0, 0, 0, 4, 0, 0, [one, negOne, negOne]⟩,
    ⟨(153 / 2), 0, 0, 0, 3, 0, 0, [one, negOne, negOne]⟩,
    ⟨-12, 1, 0, 0, 2, 0, 0, [one, negOne, negOne]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [one, negOne, negOne]⟩,
    ⟨(-51 / 2), 0, 0, 0, 1, 0, 0, [one, negOne, negOne]⟩,
    ⟨-6, 1, 0, 0, 0, 0, 0, [one, negOne, negOne]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [one, negOne, negOne]⟩,
    ⟨(81 / 4), 0, 0, 0, 4, 0, 0, [one, negOne, negOne, negOne]⟩,
    ⟨(-27 / 2), 0, 0, 0, 2, 0, 0, [one, negOne, negOne, negOne]⟩,
    ⟨(-27 / 4), 0, 0, 0, 0, 0, 0, [one, negOne, negOne, negOne]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [one, negOne, negOne, zero]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [one, negOne, negOne, zero]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [one, negOne, negOne, zero]⟩,
    ⟨(153 / 4), 0, 0, 0, 4, 0, 0, [one, negOne, negOne, one]⟩,
    ⟨(-51 / 2), 0, 0, 0, 2, 0, 0, [one, negOne, negOne, one]⟩,
    ⟨(-51 / 4), 0, 0, 0, 0, 0, 0, [one, negOne, negOne, one]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [one, negOne, zero]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [one, negOne, zero]⟩,
    ⟨45, 0, 0, 0, 3, 0, 0, [one, negOne, zero]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [one, negOne, zero]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [one, negOne, zero]⟩,
    ⟨-15, 0, 0, 0, 1, 0, 0, [one, negOne, zero]⟩,
    ⟨-3, 1, 0, 0, 0, 0, 0, [one, negOne, zero]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, negOne, zero]⟩,
    ⟨-27, 0, 0, 0, 4, 0, 0, [one, negOne, zero, negOne]⟩,
    ⟨18, 0, 0, 0, 2, 0, 0, [one, negOne, zero, negOne]⟩,
    ⟨9, 0, 0, 0, 0, 0, 0, [one, negOne, zero, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [one, negOne, zero, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, negOne, zero, zero]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, negOne, zero, zero]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [one, negOne, zero, one]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [one, negOne, zero, one]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [one, negOne, zero, one]⟩,
    ⟨27, 1, 0, 0, 4, 0, 0, [one, negOne, one]⟩,
    ⟨-63, 0, 0, 0, 4, 0, 0, [one, negOne, one]⟩,
    ⟨(243 / 2), 0, 0, 0, 3, 0, 0, [one, negOne, one]⟩,
    ⟨-18, 1, 0, 0, 2, 0, 0, [one, negOne, one]⟩,
    ⟨9, 0, 0, 0, 2, 0, 0, [one, negOne, one]⟩,
    ⟨(-81 / 2), 0, 0, 0, 1, 0, 0, [one, negOne, one]⟩,
    ⟨-9, 1, 0, 0, 0, 0, 0, [one, negOne, one]⟩,
    ⟨9, 0, 0, 0, 0, 0, 0, [one, negOne, one]⟩,
    ⟨(-297 / 4), 0, 0, 0, 4, 0, 0, [one, negOne, one, negOne]⟩,
    ⟨(99 / 2), 0, 0, 0, 2, 0, 0, [one, negOne, one, negOne]⟩,
    ⟨(99 / 4), 0, 0, 0, 0, 0, 0, [one, negOne, one, negOne]⟩,
    ⟨27, 0, 0, 0, 4, 0, 0, [one, negOne, one, zero]⟩,
    ⟨-18, 0, 0, 0, 2, 0, 0, [one, negOne, one, zero]⟩,
    ⟨-9, 0, 0, 0, 0, 0, 0, [one, negOne, one, zero]⟩,
    ⟨(-189 / 4), 0, 0, 0, 4, 0, 0, [one, negOne, one, one]⟩,
    ⟨(63 / 2), 0, 0, 0, 2, 0, 0, [one, negOne, one, one]⟩,
    ⟨(63 / 4), 0, 0, 0, 0, 0, 0, [one, negOne, one, one]⟩,
    ⟨36, 1, 0, 0, 4, 0, 0, [one, zero]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [one, zero]⟩,
    ⟨-18, 1, 0, 0, 3, 0, 0, [one, zero]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [one, zero]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [one, zero]⟩,
    ⟨6, 1, 0, 0, 1, 0, 0, [one, zero]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [one, zero]⟩,
    ⟨-9, 1, 0, 0, 4, 0, 0, [one, zero, negOne]⟩,
    ⟨-27, 0, 0, 0, 3, 0, 0, [one, zero, negOne]⟩,
    ⟨6, 1, 0, 0, 2, 0, 0, [one, zero, negOne]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [one, zero, negOne]⟩,
    ⟨9, 0, 0, 0, 1, 0, 0, [one, zero, negOne]⟩,
    ⟨3, 1, 0, 0, 0, 0, 0, [one, zero, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, zero, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [one, zero, negOne, negOne]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [one, zero, negOne, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, zero, negOne, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [one, zero, negOne, zero]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [one, zero, negOne, zero]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, zero, negOne, zero]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [one, zero, negOne, one]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [one, zero, negOne, one]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [one, zero, negOne, one]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [one, zero, zero]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [one, zero, zero]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [one, zero, zero]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [one, zero, zero, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, zero, zero, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, zero, zero, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [one, zero, zero, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, zero, zero, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, zero, zero, one]⟩,
    ⟨-9, 1, 0, 0, 4, 0, 0, [one, zero, one]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [one, zero, one]⟩,
    ⟨-45, 0, 0, 0, 3, 0, 0, [one, zero, one]⟩,
    ⟨6, 1, 0, 0, 2, 0, 0, [one, zero, one]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [one, zero, one]⟩,
    ⟨15, 0, 0, 0, 1, 0, 0, [one, zero, one]⟩,
    ⟨3, 1, 0, 0, 0, 0, 0, [one, zero, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, zero, one]⟩,
    ⟨27, 0, 0, 0, 4, 0, 0, [one, zero, one, negOne]⟩,
    ⟨-18, 0, 0, 0, 2, 0, 0, [one, zero, one, negOne]⟩,
    ⟨-9, 0, 0, 0, 0, 0, 0, [one, zero, one, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [one, zero, one, zero]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [one, zero, one, zero]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, zero, one, zero]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [one, zero, one, one]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [one, zero, one, one]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [one, zero, one, one]⟩,
    ⟨(9 / 2), 2, 0, 0, 4, 0, 0, [one, one]⟩,
    ⟨(-3 / 2), 0, 1, 0, 4, 0, 0, [one, one]⟩,
    ⟨(-45 / 2), 0, 0, 0, 4, 0, 0, [one, one]⟩,
    ⟨27, 1, 0, 0, 3, 0, 0, [one, one]⟩,
    ⟨27, 0, 0, 0, 3, 0, 0, [one, one]⟩,
    ⟨-3, 2, 0, 0, 2, 0, 0, [one, one]⟩,
    ⟨3, 1, 0, 0, 2, 0, 0, [one, one]⟩,
    ⟨1, 0, 1, 0, 2, 0, 0, [one, one]⟩,
    ⟨(3 / 2), 0, 0, 0, 2, 0, 0, [one, one]⟩,
    ⟨-9, 1, 0, 0, 1, 0, 0, [one, one]⟩,
    ⟨-9, 0, 0, 0, 1, 0, 0, [one, one]⟩,
    ⟨(-3 / 2), 2, 0, 0, 0, 0, 0, [one, one]⟩,
    ⟨3, 1, 0, 0, 0, 0, 0, [one, one]⟩,
    ⟨(1 / 2), 0, 1, 0, 0, 0, 0, [one, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, one]⟩,
    ⟨-18, 1, 0, 0, 4, 0, 0, [one, one, negOne]⟩,
    ⟨27, 0, 0, 0, 4, 0, 0, [one, one, negOne]⟩,
    ⟨(-117 / 2), 0, 0, 0, 3, 0, 0, [one, one, negOne]⟩,
    ⟨12, 1, 0, 0, 2, 0, 0, [one, one, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, one, negOne]⟩,
    ⟨(39 / 2), 0, 0, 0, 1, 0, 0, [one, one, negOne]⟩,
    ⟨6, 1, 0, 0, 0, 0, 0, [one, one, negOne]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [one, one, negOne]⟩,
    ⟨(-117 / 4), 0, 0, 0, 4, 0, 0, [one, one, negOne, negOne]⟩,
    ⟨(39 / 2), 0, 0, 0, 2, 0, 0, [one, one, negOne, negOne]⟩,
    ⟨(39 / 4), 0, 0, 0, 0, 0, 0, [one, one, negOne, negOne]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [one, one, negOne, zero]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [one, one, negOne, zero]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [one, one, negOne, zero]⟩,
    ⟨(-189 / 4), 0, 0, 0, 4, 0, 0, [one, one, negOne, one]⟩,
    ⟨(63 / 2), 0, 0, 0, 2, 0, 0, [one, one, negOne, one]⟩,
    ⟨(63 / 4), 0, 0, 0, 0, 0, 0, [one, one, negOne, one]⟩,
    ⟨9, 1, 0, 0, 4, 0, 0, [one, one, zero]⟩,
    ⟨27, 0, 0, 0, 3, 0, 0, [one, one, zero]⟩,
    ⟨-6, 1, 0, 0, 2, 0, 0, [one, one, zero]⟩,
    ⟨3, 0, 0, 0, 2, 0, 0, [one, one, zero]⟩,
    ⟨-9, 0, 0, 0, 1, 0, 0, [one, one, zero]⟩,
    ⟨-3, 1, 0, 0, 0, 0, 0, [one, one, zero]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, one, zero]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [one, one, zero, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, one, zero, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, one, zero, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [one, one, zero, zero]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, one, zero, zero]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, one, zero, zero]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [one, one, zero, one]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [one, one, zero, one]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [one, one, zero, one]⟩,
    ⟨-9, 1, 0, 0, 4, 0, 0, [one, one, one]⟩,
    ⟨27, 0, 0, 0, 4, 0, 0, [one, one, one]⟩,
    ⟨(-63 / 2), 0, 0, 0, 3, 0, 0, [one, one, one]⟩,
    ⟨6, 1, 0, 0, 2, 0, 0, [one, one, one]⟩,
    ⟨-3, 0, 0, 0, 2, 0, 0, [one, one, one]⟩,
    ⟨(21 / 2), 0, 0, 0, 1, 0, 0, [one, one, one]⟩,
    ⟨3, 1, 0, 0, 0, 0, 0, [one, one, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, one, one]⟩,
    ⟨(81 / 4), 0, 0, 0, 4, 0, 0, [one, one, one, negOne]⟩,
    ⟨(-27 / 2), 0, 0, 0, 2, 0, 0, [one, one, one, negOne]⟩,
    ⟨(-27 / 4), 0, 0, 0, 0, 0, 0, [one, one, one, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [one, one, one, zero]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [one, one, one, zero]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, one, one, zero]⟩,
    ⟨(45 / 4), 0, 0, 0, 4, 0, 0, [one, one, one, one]⟩,
    ⟨(-15 / 2), 0, 0, 0, 2, 0, 0, [one, one, one, one]⟩,
    ⟨(-15 / 4), 0, 0, 0, 0, 0, 0, [one, one, one, one]⟩]
  | _ => []


/-- The core formula with the numerator and gamma factors already collected. -/
@[expose] def i12HSBadBulkCompactCoreRaw (n : ℕ) : List I12HSBadHplTerm :=
  if n = 0 then [] else
    i12HSBadHplScale (1 / 4) (i12HSBadHplSumTerms (n + 1) fun i =>
      i12HSBadHplProduct (i12HSBadBulkCompactPlus i) (i12HSBadBulkCompactN (n + 1 - i))) ++
    i12HSBadHplProduct [⟨-1, 0, 0, 0, 4, 0, 0, []⟩] (i12HSBadBulkCompactMinus n)

/-- Core formula after including the geometric regulator factor. -/
@[expose] def i12HSBadBulkCompactGeomRaw (n : ℕ) : List I12HSBadHplTerm :=
  i12HSBadHplSumTerms n fun i => i12HSBadHplScale (2 ^ i) (i12HSBadBulkCompactCoreRaw (n - i))

private theorem i12HSBadBulkCompactCoreRaw_eval {n : ℕ} (hn : n < 4) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactCoreRaw n) x = i12HSBadBulkCoreCoeff x n := by
  by_cases h0 : n = 0
  · subst n
    simp [i12HSBadBulkCompactCoreRaw, i12HSBadHplEval, i12HSBadBulkCoreCoeff_zero hx]
  have hS :
      (∑ i ∈ Finset.range (n + 1),
        i12HSBadHplEval (i12HSBadHplProduct (i12HSBadBulkCompactPlus i)
          (i12HSBadBulkCompactN (n + 1 - i))) x) =
        ∑ i ∈ Finset.range (n + 1), i12HSBadBulkGammaExpCoeff (i12HSBadBulkPlusSlope x) 1 i *
          i12HSBadBulkNCoeff x (n + 1 - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [i12HSBadHplEval_product _ _ hx, i12HSBadBulkCompactPlus_eval (by omega) hx,
      i12HSBadBulkCompactN_eval (by omega) (by omega) hx]
  rw [i12HSBadBulkCompactCoreRaw, ite_eq_right h0, i12HSBadHplEval_append, i12HSBadHplEval_scale,
    i12HSBadHplEval_sumTerms, hS, i12HSBadHplEval_product _ _ hx, i12HSBadHplEval_single,
    i12HSBadBulkCompactMinus_eval hn hx]
  simp [i12HSBadBulkCoreCoeff, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant]
  ring

private theorem i12HSBadBulkCompactGeomRaw_eval {n : ℕ} (hn : n < 4) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactGeomRaw n) x =
      ∑ j ∈ Finset.range (n + 1), 2 ^ j * i12HSBadBulkCoreCoeff x (n - j) := by
  rw [i12HSBadBulkCompactGeomRaw, i12HSBadHplEval_sumTerms, Finset.sum_range_succ, Nat.sub_self,
    i12HSBadBulkCoreCoeff_zero hx, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [i12HSBadHplEval_scale, Rat.cast_pow, Rat.cast_ofNat,
    i12HSBadBulkCompactCoreRaw_eval (show n - i < 4 by omega) hx]

private theorem i12HSBadBulkCompactT1_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactT 1) x =
      i12HSBadHplEval (i12HSBadBulkCompactGeomRaw 1) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactT 1).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkCompactGeomRaw 1).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactT2_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactT 2) x =
      i12HSBadHplEval (i12HSBadBulkCompactGeomRaw 2) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactT 2).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkCompactGeomRaw 2).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private def i12HSBadBulkCompactT3Num : List I12HSBadHplTerm :=
  (i12HSBadBulkCompactT 3).map (I12HSBadHplTerm.shift 0 0 0)

private def i12HSBadBulkCompactT3Den : List I12HSBadHplTerm :=
  (i12HSBadBulkCompactGeomRaw 3).map (I12HSBadHplTerm.shift 0 0 0)

private def i12HSBadBulkCompactT3Key (w : List Letter) : ℕ := i12HSBadHplWordCode w % 12

private def i12HSBadBulkCompactT3Check (k : ℕ) : Bool :=
  i12HSBadHplCheck (i12HSBadHplBucket i12HSBadBulkCompactT3Key k i12HSBadBulkCompactT3Num)
    (i12HSBadHplBucket i12HSBadBulkCompactT3Key k i12HSBadBulkCompactT3Den)

private theorem i12HSBadBulkCompactT3Check0 : i12HSBadBulkCompactT3Check 0 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check1 : i12HSBadBulkCompactT3Check 1 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check2 : i12HSBadBulkCompactT3Check 2 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check3 : i12HSBadBulkCompactT3Check 3 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check4 : i12HSBadBulkCompactT3Check 4 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check5 : i12HSBadBulkCompactT3Check 5 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check6 : i12HSBadBulkCompactT3Check 6 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check7 : i12HSBadBulkCompactT3Check 7 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check8 : i12HSBadBulkCompactT3Check 8 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check9 : i12HSBadBulkCompactT3Check 9 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check10 : i12HSBadBulkCompactT3Check 10 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Check11 : i12HSBadBulkCompactT3Check 11 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactT3Certificate (k : ℕ) : i12HSBadBulkCompactT3Check k = true := by
  by_cases hk : k < 12
  · interval_cases k
    · exact i12HSBadBulkCompactT3Check0
    · exact i12HSBadBulkCompactT3Check1
    · exact i12HSBadBulkCompactT3Check2
    · exact i12HSBadBulkCompactT3Check3
    · exact i12HSBadBulkCompactT3Check4
    · exact i12HSBadBulkCompactT3Check5
    · exact i12HSBadBulkCompactT3Check6
    · exact i12HSBadBulkCompactT3Check7
    · exact i12HSBadBulkCompactT3Check8
    · exact i12HSBadBulkCompactT3Check9
    · exact i12HSBadBulkCompactT3Check10
    · exact i12HSBadBulkCompactT3Check11
  · have h (w : List Letter) : i12HSBadBulkCompactT3Key w ≠ k :=
      fun he => hk (he ▸ Nat.mod_lt _ (by norm_num))
    have he (ts : List I12HSBadHplTerm) : i12HSBadHplBucket i12HSBadBulkCompactT3Key k ts = [] := by
      simp [i12HSBadHplBucket, h]
    simp only [i12HSBadBulkCompactT3Check, he]
    rfl

private theorem i12HSBadBulkCompactT3_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactT 3) x =
      i12HSBadHplEval (i12HSBadBulkCompactGeomRaw 3) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactT 3).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkCompactGeomRaw 3).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · exact i12HSBadHplNormal_eq_of_buckets _ _ _ i12HSBadBulkCompactT3Certificate

theorem i12HSBadBulkCompactT_eval {n : ℕ} (hn : n < 4) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactT n) x =
      ∑ j ∈ Finset.range (n + 1), 2 ^ j * i12HSBadBulkCoreCoeff x (n - j) := by
  interval_cases n
  · simp [i12HSBadBulkCompactT, i12HSBadHplEval, i12HSBadBulkCoreCoeff_zero hx]
  · exact (i12HSBadBulkCompactT1_eval hx).trans (i12HSBadBulkCompactGeomRaw_eval (by decide) hx)
  · exact (i12HSBadBulkCompactT2_eval hx).trans (i12HSBadBulkCompactGeomRaw_eval (by decide) hx)
  · exact (i12HSBadBulkCompactT3_eval hx).trans (i12HSBadBulkCompactGeomRaw_eval (by decide) hx)

end QED.ThreeLoopD
