/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkHplCore
public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplNorm
import Mathlib.Tactic.IntervalCases

/-!
# Set (d), master I₁₂: collected HPL data for the bulk numerator and gamma factors

Terms with equal scalar monomials and HPL words are collected
before the final Taylor convolutions.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

open Letter

/-- Collected rational HPL coefficients for this factor. -/
@[expose] def i12HSBadBulkCompactN : ℕ → List I12HSBadHplTerm
  | 1 => [
    ⟨4, 0, 0, 0, 4, 0, 0, []⟩]
  | 2 => [
    ⟨6, 0, 0, 0, 4, 0, 0, []⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, []⟩,
    ⟨-12, 0, 0, 0, 4, 0, 0, [negOne]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [negOne]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨12, 0, 0, 0, 4, 0, 0, [one]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [one]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [one]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [one, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, one]⟩]
  | 3 => [
    ⟨-18, 0, 0, 0, 4, 0, 0, [negOne]⟩,
    ⟨18, 0, 0, 0, 2, 0, 0, [negOne]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [negOne, negOne]⟩,
    ⟨18, 0, 0, 0, 3, 0, 0, [negOne, negOne]⟩,
    ⟨18, 0, 0, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨-6, 0, 0, 0, 1, 0, 0, [negOne, negOne]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨24, 0, 0, 0, 2, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [negOne, negOne, one]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [negOne, negOne, one]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [negOne, negOne, one]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [negOne, zero, negOne]⟩,
    ⟨24, 0, 0, 0, 2, 0, 0, [negOne, zero, negOne]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [negOne, zero, one]⟩,
    ⟨24, 0, 0, 0, 2, 0, 0, [negOne, zero, one]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [negOne, zero, one]⟩,
    ⟨-90, 0, 0, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨-90, 0, 0, 0, 3, 0, 0, [negOne, one]⟩,
    ⟨18, 0, 0, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨30, 0, 0, 0, 1, 0, 0, [negOne, one]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨-72, 0, 0, 0, 4, 0, 0, [negOne, one, negOne]⟩,
    ⟨48, 0, 0, 0, 2, 0, 0, [negOne, one, negOne]⟩,
    ⟨24, 0, 0, 0, 0, 0, 0, [negOne, one, negOne]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [negOne, one, one]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [negOne, one, one]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [negOne, one, one]⟩,
    ⟨72, 0, 0, 0, 3, 0, 0, [zero, negOne]⟩,
    ⟨-24, 0, 0, 0, 1, 0, 0, [zero, negOne]⟩,
    ⟨72, 0, 0, 0, 3, 0, 0, [zero, one]⟩,
    ⟨-24, 0, 0, 0, 1, 0, 0, [zero, one]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [one]⟩,
    ⟨-18, 0, 0, 0, 2, 0, 0, [one]⟩,
    ⟨-90, 0, 0, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨90, 0, 0, 0, 3, 0, 0, [one, negOne]⟩,
    ⟨18, 0, 0, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨-30, 0, 0, 0, 1, 0, 0, [one, negOne]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨18, 0, 0, 0, 4, 0, 0, [one, negOne, negOne]⟩,
    ⟨-12, 0, 0, 0, 2, 0, 0, [one, negOne, negOne]⟩,
    ⟨-6, 0, 0, 0, 0, 0, 0, [one, negOne, negOne]⟩,
    ⟨72, 0, 0, 0, 4, 0, 0, [one, negOne, one]⟩,
    ⟨-48, 0, 0, 0, 2, 0, 0, [one, negOne, one]⟩,
    ⟨-24, 0, 0, 0, 0, 0, 0, [one, negOne, one]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [one, zero, negOne]⟩,
    ⟨24, 0, 0, 0, 2, 0, 0, [one, zero, negOne]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [one, zero, negOne]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [one, zero, one]⟩,
    ⟨24, 0, 0, 0, 2, 0, 0, [one, zero, one]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [one, zero, one]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [one, one]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [one, one]⟩,
    ⟨18, 0, 0, 0, 2, 0, 0, [one, one]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [one, one]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [one, one]⟩,
    ⟨-18, 0, 0, 0, 4, 0, 0, [one, one, negOne]⟩,
    ⟨12, 0, 0, 0, 2, 0, 0, [one, one, negOne]⟩,
    ⟨6, 0, 0, 0, 0, 0, 0, [one, one, negOne]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [one, one, one]⟩,
    ⟨-24, 0, 0, 0, 2, 0, 0, [one, one, one]⟩,
    ⟨-12, 0, 0, 0, 0, 0, 0, [one, one, one]⟩]
  | 4 => [
    ⟨54, 0, 0, 0, 4, 0, 0, [negOne, negOne]⟩,
    ⟨-54, 0, 0, 0, 2, 0, 0, [negOne, negOne]⟩,
    ⟨108, 0, 0, 0, 4, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨-72, 0, 0, 0, 2, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨-48, 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨117, 0, 0, 0, 4, 0, 0, [negOne, negOne, negOne, negOne]⟩,
    ⟨-78, 0, 0, 0, 2, 0, 0, [negOne, negOne, negOne, negOne]⟩,
    ⟨-39, 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne, negOne]⟩,
    ⟨-99, 0, 0, 0, 4, 0, 0, [negOne, negOne, negOne, one]⟩,
    ⟨66, 0, 0, 0, 2, 0, 0, [negOne, negOne, negOne, one]⟩,
    ⟨33, 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne, one]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [negOne, negOne, zero, negOne]⟩,
    ⟨-24, 0, 0, 0, 2, 0, 0, [negOne, negOne, zero, negOne]⟩,
    ⟨-12, 0, 0, 0, 0, 0, 0, [negOne, negOne, zero, negOne]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [negOne, negOne, zero, one]⟩,
    ⟨-24, 0, 0, 0, 2, 0, 0, [negOne, negOne, zero, one]⟩,
    ⟨-12, 0, 0, 0, 0, 0, 0, [negOne, negOne, zero, one]⟩,
    ⟨90, 0, 0, 0, 3, 0, 0, [negOne, negOne, one]⟩,
    ⟨36, 0, 0, 0, 2, 0, 0, [negOne, negOne, one]⟩,
    ⟨-30, 0, 0, 0, 1, 0, 0, [negOne, negOne, one]⟩,
    ⟨24, 0, 0, 0, 0, 0, 0, [negOne, negOne, one]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [negOne, negOne, one, negOne]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [negOne, negOne, one, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, negOne, one, negOne]⟩,
    ⟨99, 0, 0, 0, 4, 0, 0, [negOne, negOne, one, one]⟩,
    ⟨-66, 0, 0, 0, 2, 0, 0, [negOne, negOne, one, one]⟩,
    ⟨-33, 0, 0, 0, 0, 0, 0, [negOne, negOne, one, one]⟩,
    ⟨216, 0, 0, 0, 4, 0, 0, [negOne, zero, negOne]⟩,
    ⟨144, 0, 0, 0, 3, 0, 0, [negOne, zero, negOne]⟩,
    ⟨-72, 0, 0, 0, 2, 0, 0, [negOne, zero, negOne]⟩,
    ⟨-48, 0, 0, 0, 1, 0, 0, [negOne, zero, negOne]⟩,
    ⟨-48, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [negOne, zero, negOne, negOne]⟩,
    ⟨-24, 0, 0, 0, 2, 0, 0, [negOne, zero, negOne, negOne]⟩,
    ⟨-12, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne, negOne]⟩,
    ⟨-180, 0, 0, 0, 4, 0, 0, [negOne, zero, negOne, one]⟩,
    ⟨120, 0, 0, 0, 2, 0, 0, [negOne, zero, negOne, one]⟩,
    ⟨60, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne, one]⟩,
    ⟨144, 0, 0, 0, 4, 0, 0, [negOne, zero, zero, negOne]⟩,
    ⟨-96, 0, 0, 0, 2, 0, 0, [negOne, zero, zero, negOne]⟩,
    ⟨-48, 0, 0, 0, 0, 0, 0, [negOne, zero, zero, negOne]⟩,
    ⟨144, 0, 0, 0, 4, 0, 0, [negOne, zero, zero, one]⟩,
    ⟨-96, 0, 0, 0, 2, 0, 0, [negOne, zero, zero, one]⟩,
    ⟨-48, 0, 0, 0, 0, 0, 0, [negOne, zero, zero, one]⟩,
    ⟨216, 0, 0, 0, 4, 0, 0, [negOne, zero, one]⟩,
    ⟨144, 0, 0, 0, 3, 0, 0, [negOne, zero, one]⟩,
    ⟨-72, 0, 0, 0, 2, 0, 0, [negOne, zero, one]⟩,
    ⟨-48, 0, 0, 0, 1, 0, 0, [negOne, zero, one]⟩,
    ⟨-48, 0, 0, 0, 0, 0, 0, [negOne, zero, one]⟩,
    ⟨180, 0, 0, 0, 4, 0, 0, [negOne, zero, one, negOne]⟩,
    ⟨-120, 0, 0, 0, 2, 0, 0, [negOne, zero, one, negOne]⟩,
    ⟨-60, 0, 0, 0, 0, 0, 0, [negOne, zero, one, negOne]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [negOne, zero, one, one]⟩,
    ⟨24, 0, 0, 0, 2, 0, 0, [negOne, zero, one, one]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [negOne, zero, one, one]⟩,
    ⟨-54, 0, 0, 0, 4, 0, 0, [negOne, one]⟩,
    ⟨54, 0, 0, 0, 2, 0, 0, [negOne, one]⟩,
    ⟨540, 0, 0, 0, 4, 0, 0, [negOne, one, negOne]⟩,
    ⟨450, 0, 0, 0, 3, 0, 0, [negOne, one, negOne]⟩,
    ⟨-144, 0, 0, 0, 2, 0, 0, [negOne, one, negOne]⟩,
    ⟨-150, 0, 0, 0, 1, 0, 0, [negOne, one, negOne]⟩,
    ⟨-96, 0, 0, 0, 0, 0, 0, [negOne, one, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [negOne, one, negOne, negOne]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [negOne, one, negOne, negOne]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [negOne, one, negOne, negOne]⟩,
    ⟨-441, 0, 0, 0, 4, 0, 0, [negOne, one, negOne, one]⟩,
    ⟨294, 0, 0, 0, 2, 0, 0, [negOne, one, negOne, one]⟩,
    ⟨147, 0, 0, 0, 0, 0, 0, [negOne, one, negOne, one]⟩,
    ⟨180, 0, 0, 0, 4, 0, 0, [negOne, one, zero, negOne]⟩,
    ⟨-120, 0, 0, 0, 2, 0, 0, [negOne, one, zero, negOne]⟩,
    ⟨-60, 0, 0, 0, 0, 0, 0, [negOne, one, zero, negOne]⟩,
    ⟨180, 0, 0, 0, 4, 0, 0, [negOne, one, zero, one]⟩,
    ⟨-120, 0, 0, 0, 2, 0, 0, [negOne, one, zero, one]⟩,
    ⟨-60, 0, 0, 0, 0, 0, 0, [negOne, one, zero, one]⟩,
    ⟨-90, 0, 0, 0, 3, 0, 0, [negOne, one, one]⟩,
    ⟨-36, 0, 0, 0, 2, 0, 0, [negOne, one, one]⟩,
    ⟨30, 0, 0, 0, 1, 0, 0, [negOne, one, one]⟩,
    ⟨-24, 0, 0, 0, 0, 0, 0, [negOne, one, one]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [negOne, one, one, negOne]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [negOne, one, one, negOne]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [negOne, one, one, negOne]⟩,
    ⟨-99, 0, 0, 0, 4, 0, 0, [negOne, one, one, one]⟩,
    ⟨66, 0, 0, 0, 2, 0, 0, [negOne, one, one, one]⟩,
    ⟨33, 0, 0, 0, 0, 0, 0, [negOne, one, one, one]⟩,
    ⟨-72, 0, 0, 0, 3, 0, 0, [zero, negOne, negOne]⟩,
    ⟨24, 0, 0, 0, 1, 0, 0, [zero, negOne, negOne]⟩,
    ⟨360, 0, 0, 0, 3, 0, 0, [zero, negOne, one]⟩,
    ⟨-120, 0, 0, 0, 1, 0, 0, [zero, negOne, one]⟩,
    ⟨-288, 0, 0, 0, 3, 0, 0, [zero, zero, negOne]⟩,
    ⟨96, 0, 0, 0, 1, 0, 0, [zero, zero, negOne]⟩,
    ⟨-288, 0, 0, 0, 3, 0, 0, [zero, zero, one]⟩,
    ⟨96, 0, 0, 0, 1, 0, 0, [zero, zero, one]⟩,
    ⟨-360, 0, 0, 0, 3, 0, 0, [zero, one, negOne]⟩,
    ⟨120, 0, 0, 0, 1, 0, 0, [zero, one, negOne]⟩,
    ⟨72, 0, 0, 0, 3, 0, 0, [zero, one, one]⟩,
    ⟨-24, 0, 0, 0, 1, 0, 0, [zero, one, one]⟩,
    ⟨-54, 0, 0, 0, 4, 0, 0, [one, negOne]⟩,
    ⟨54, 0, 0, 0, 2, 0, 0, [one, negOne]⟩,
    ⟨-90, 0, 0, 0, 3, 0, 0, [one, negOne, negOne]⟩,
    ⟨36, 0, 0, 0, 2, 0, 0, [one, negOne, negOne]⟩,
    ⟨30, 0, 0, 0, 1, 0, 0, [one, negOne, negOne]⟩,
    ⟨24, 0, 0, 0, 0, 0, 0, [one, negOne, negOne]⟩,
    ⟨-99, 0, 0, 0, 4, 0, 0, [one, negOne, negOne, negOne]⟩,
    ⟨66, 0, 0, 0, 2, 0, 0, [one, negOne, negOne, negOne]⟩,
    ⟨33, 0, 0, 0, 0, 0, 0, [one, negOne, negOne, negOne]⟩,
    ⟨9, 0, 0, 0, 4, 0, 0, [one, negOne, negOne, one]⟩,
    ⟨-6, 0, 0, 0, 2, 0, 0, [one, negOne, negOne, one]⟩,
    ⟨-3, 0, 0, 0, 0, 0, 0, [one, negOne, negOne, one]⟩,
    ⟨-180, 0, 0, 0, 4, 0, 0, [one, negOne, zero, negOne]⟩,
    ⟨120, 0, 0, 0, 2, 0, 0, [one, negOne, zero, negOne]⟩,
    ⟨60, 0, 0, 0, 0, 0, 0, [one, negOne, zero, negOne]⟩,
    ⟨-180, 0, 0, 0, 4, 0, 0, [one, negOne, zero, one]⟩,
    ⟨120, 0, 0, 0, 2, 0, 0, [one, negOne, zero, one]⟩,
    ⟨60, 0, 0, 0, 0, 0, 0, [one, negOne, zero, one]⟩,
    ⟨-540, 0, 0, 0, 4, 0, 0, [one, negOne, one]⟩,
    ⟨450, 0, 0, 0, 3, 0, 0, [one, negOne, one]⟩,
    ⟨144, 0, 0, 0, 2, 0, 0, [one, negOne, one]⟩,
    ⟨-150, 0, 0, 0, 1, 0, 0, [one, negOne, one]⟩,
    ⟨96, 0, 0, 0, 0, 0, 0, [one, negOne, one]⟩,
    ⟨-441, 0, 0, 0, 4, 0, 0, [one, negOne, one, negOne]⟩,
    ⟨294, 0, 0, 0, 2, 0, 0, [one, negOne, one, negOne]⟩,
    ⟨147, 0, 0, 0, 0, 0, 0, [one, negOne, one, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [one, negOne, one, one]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [one, negOne, one, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, negOne, one, one]⟩,
    ⟨216, 0, 0, 0, 4, 0, 0, [one, zero, negOne]⟩,
    ⟨-144, 0, 0, 0, 3, 0, 0, [one, zero, negOne]⟩,
    ⟨-72, 0, 0, 0, 2, 0, 0, [one, zero, negOne]⟩,
    ⟨48, 0, 0, 0, 1, 0, 0, [one, zero, negOne]⟩,
    ⟨-48, 0, 0, 0, 0, 0, 0, [one, zero, negOne]⟩,
    ⟨36, 0, 0, 0, 4, 0, 0, [one, zero, negOne, negOne]⟩,
    ⟨-24, 0, 0, 0, 2, 0, 0, [one, zero, negOne, negOne]⟩,
    ⟨-12, 0, 0, 0, 0, 0, 0, [one, zero, negOne, negOne]⟩,
    ⟨-180, 0, 0, 0, 4, 0, 0, [one, zero, negOne, one]⟩,
    ⟨120, 0, 0, 0, 2, 0, 0, [one, zero, negOne, one]⟩,
    ⟨60, 0, 0, 0, 0, 0, 0, [one, zero, negOne, one]⟩,
    ⟨144, 0, 0, 0, 4, 0, 0, [one, zero, zero, negOne]⟩,
    ⟨-96, 0, 0, 0, 2, 0, 0, [one, zero, zero, negOne]⟩,
    ⟨-48, 0, 0, 0, 0, 0, 0, [one, zero, zero, negOne]⟩,
    ⟨144, 0, 0, 0, 4, 0, 0, [one, zero, zero, one]⟩,
    ⟨-96, 0, 0, 0, 2, 0, 0, [one, zero, zero, one]⟩,
    ⟨-48, 0, 0, 0, 0, 0, 0, [one, zero, zero, one]⟩,
    ⟨216, 0, 0, 0, 4, 0, 0, [one, zero, one]⟩,
    ⟨-144, 0, 0, 0, 3, 0, 0, [one, zero, one]⟩,
    ⟨-72, 0, 0, 0, 2, 0, 0, [one, zero, one]⟩,
    ⟨48, 0, 0, 0, 1, 0, 0, [one, zero, one]⟩,
    ⟨-48, 0, 0, 0, 0, 0, 0, [one, zero, one]⟩,
    ⟨180, 0, 0, 0, 4, 0, 0, [one, zero, one, negOne]⟩,
    ⟨-120, 0, 0, 0, 2, 0, 0, [one, zero, one, negOne]⟩,
    ⟨-60, 0, 0, 0, 0, 0, 0, [one, zero, one, negOne]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [one, zero, one, one]⟩,
    ⟨24, 0, 0, 0, 2, 0, 0, [one, zero, one, one]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [one, zero, one, one]⟩,
    ⟨54, 0, 0, 0, 4, 0, 0, [one, one]⟩,
    ⟨-54, 0, 0, 0, 2, 0, 0, [one, one]⟩,
    ⟨90, 0, 0, 0, 3, 0, 0, [one, one, negOne]⟩,
    ⟨-36, 0, 0, 0, 2, 0, 0, [one, one, negOne]⟩,
    ⟨-30, 0, 0, 0, 1, 0, 0, [one, one, negOne]⟩,
    ⟨-24, 0, 0, 0, 0, 0, 0, [one, one, negOne]⟩,
    ⟨99, 0, 0, 0, 4, 0, 0, [one, one, negOne, negOne]⟩,
    ⟨-66, 0, 0, 0, 2, 0, 0, [one, one, negOne, negOne]⟩,
    ⟨-33, 0, 0, 0, 0, 0, 0, [one, one, negOne, negOne]⟩,
    ⟨-9, 0, 0, 0, 4, 0, 0, [one, one, negOne, one]⟩,
    ⟨6, 0, 0, 0, 2, 0, 0, [one, one, negOne, one]⟩,
    ⟨3, 0, 0, 0, 0, 0, 0, [one, one, negOne, one]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [one, one, zero, negOne]⟩,
    ⟨24, 0, 0, 0, 2, 0, 0, [one, one, zero, negOne]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [one, one, zero, negOne]⟩,
    ⟨-36, 0, 0, 0, 4, 0, 0, [one, one, zero, one]⟩,
    ⟨24, 0, 0, 0, 2, 0, 0, [one, one, zero, one]⟩,
    ⟨12, 0, 0, 0, 0, 0, 0, [one, one, zero, one]⟩,
    ⟨-108, 0, 0, 0, 4, 0, 0, [one, one, one]⟩,
    ⟨-18, 0, 0, 0, 3, 0, 0, [one, one, one]⟩,
    ⟨72, 0, 0, 0, 2, 0, 0, [one, one, one]⟩,
    ⟨6, 0, 0, 0, 1, 0, 0, [one, one, one]⟩,
    ⟨48, 0, 0, 0, 0, 0, 0, [one, one, one]⟩,
    ⟨-99, 0, 0, 0, 4, 0, 0, [one, one, one, negOne]⟩,
    ⟨66, 0, 0, 0, 2, 0, 0, [one, one, one, negOne]⟩,
    ⟨33, 0, 0, 0, 0, 0, 0, [one, one, one, negOne]⟩,
    ⟨117, 0, 0, 0, 4, 0, 0, [one, one, one, one]⟩,
    ⟨-78, 0, 0, 0, 2, 0, 0, [one, one, one, one]⟩,
    ⟨-39, 0, 0, 0, 0, 0, 0, [one, one, one, one]⟩]
  | _ => []

/-- Collected rational HPL coefficients for this factor. -/
@[expose] def i12HSBadBulkCompactPlus : ℕ → List I12HSBadHplTerm
  | 0 => [
    ⟨1, 0, 0, 0, 0, 0, 0, []⟩]
  | 1 => [
    ⟨2, 1, 0, 0, 0, 0, 0, []⟩,
    ⟨2, 0, 0, 0, 0, 0, 0, [negOne]⟩,
    ⟨2, 0, 0, 0, 0, 0, 0, [zero]⟩,
    ⟨-2, 0, 0, 0, 0, 0, 0, [one]⟩]
  | 2 => [
    ⟨2, 2, 0, 0, 0, 0, 0, []⟩,
    ⟨(-2 / 3), 0, 1, 0, 0, 0, 0, []⟩,
    ⟨4, 1, 0, 0, 0, 0, 0, [negOne]⟩,
    ⟨4, 0, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨4, 0, 0, 0, 0, 0, 0, [negOne, zero]⟩,
    ⟨-4, 0, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨4, 1, 0, 0, 0, 0, 0, [zero]⟩,
    ⟨4, 0, 0, 0, 0, 0, 0, [zero, negOne]⟩,
    ⟨4, 0, 0, 0, 0, 0, 0, [zero, zero]⟩,
    ⟨-4, 0, 0, 0, 0, 0, 0, [zero, one]⟩,
    ⟨-4, 1, 0, 0, 0, 0, 0, [one]⟩,
    ⟨-4, 0, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨-4, 0, 0, 0, 0, 0, 0, [one, zero]⟩,
    ⟨4, 0, 0, 0, 0, 0, 0, [one, one]⟩]
  | 3 => [
    ⟨(4 / 3), 3, 0, 0, 0, 0, 0, []⟩,
    ⟨(-4 / 3), 1, 1, 0, 0, 0, 0, []⟩,
    ⟨16, 0, 0, 1, 0, 0, 0, []⟩,
    ⟨4, 2, 0, 0, 0, 0, 0, [negOne]⟩,
    ⟨(-4 / 3), 0, 1, 0, 0, 0, 0, [negOne]⟩,
    ⟨8, 1, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [negOne, negOne, zero]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [negOne, negOne, one]⟩,
    ⟨8, 1, 0, 0, 0, 0, 0, [negOne, zero]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [negOne, zero, zero]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [negOne, zero, one]⟩,
    ⟨-8, 1, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [negOne, one, negOne]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [negOne, one, zero]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [negOne, one, one]⟩,
    ⟨4, 2, 0, 0, 0, 0, 0, [zero]⟩,
    ⟨(-4 / 3), 0, 1, 0, 0, 0, 0, [zero]⟩,
    ⟨8, 1, 0, 0, 0, 0, 0, [zero, negOne]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [zero, negOne, negOne]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [zero, negOne, zero]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [zero, negOne, one]⟩,
    ⟨8, 1, 0, 0, 0, 0, 0, [zero, zero]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [zero, zero, negOne]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [zero, zero, zero]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [zero, zero, one]⟩,
    ⟨-8, 1, 0, 0, 0, 0, 0, [zero, one]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [zero, one, negOne]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [zero, one, zero]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [zero, one, one]⟩,
    ⟨-4, 2, 0, 0, 0, 0, 0, [one]⟩,
    ⟨(4 / 3), 0, 1, 0, 0, 0, 0, [one]⟩,
    ⟨-8, 1, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [one, negOne, negOne]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [one, negOne, zero]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [one, negOne, one]⟩,
    ⟨-8, 1, 0, 0, 0, 0, 0, [one, zero]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [one, zero, negOne]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [one, zero, zero]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [one, zero, one]⟩,
    ⟨8, 1, 0, 0, 0, 0, 0, [one, one]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [one, one, negOne]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [one, one, zero]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [one, one, one]⟩]
  | _ => []

/-- Collected rational HPL coefficients for this factor. -/
@[expose] def i12HSBadBulkCompactMinus : ℕ → List I12HSBadHplTerm
  | 0 => [
    ⟨1, 0, 0, 0, 0, 0, 0, []⟩]
  | 1 => [
    ⟨-4, 1, 0, 0, 0, 0, 0, []⟩,
    ⟨2, 0, 0, 0, 0, 0, 0, [negOne]⟩,
    ⟨-4, 0, 0, 0, 0, 0, 0, [zero]⟩,
    ⟨-2, 0, 0, 0, 0, 0, 0, [one]⟩]
  | 2 => [
    ⟨8, 2, 0, 0, 0, 0, 0, []⟩,
    ⟨(-1 / 6), 0, 1, 0, 0, 0, 0, []⟩,
    ⟨-8, 1, 0, 0, 0, 0, 0, [negOne]⟩,
    ⟨4, 0, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [negOne, zero]⟩,
    ⟨-4, 0, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨16, 1, 0, 0, 0, 0, 0, [zero]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [zero, negOne]⟩,
    ⟨16, 0, 0, 0, 0, 0, 0, [zero, zero]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [zero, one]⟩,
    ⟨8, 1, 0, 0, 0, 0, 0, [one]⟩,
    ⟨-4, 0, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [one, zero]⟩,
    ⟨4, 0, 0, 0, 0, 0, 0, [one, one]⟩]
  | 3 => [
    ⟨(-32 / 3), 3, 0, 0, 0, 0, 0, []⟩,
    ⟨(2 / 3), 1, 1, 0, 0, 0, 0, []⟩,
    ⟨-2, 0, 0, 1, 0, 0, 0, []⟩,
    ⟨16, 2, 0, 0, 0, 0, 0, [negOne]⟩,
    ⟨(-1 / 3), 0, 1, 0, 0, 0, 0, [negOne]⟩,
    ⟨-16, 1, 0, 0, 0, 0, 0, [negOne, negOne]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [negOne, negOne, negOne]⟩,
    ⟨-16, 0, 0, 0, 0, 0, 0, [negOne, negOne, zero]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [negOne, negOne, one]⟩,
    ⟨32, 1, 0, 0, 0, 0, 0, [negOne, zero]⟩,
    ⟨-16, 0, 0, 0, 0, 0, 0, [negOne, zero, negOne]⟩,
    ⟨32, 0, 0, 0, 0, 0, 0, [negOne, zero, zero]⟩,
    ⟨16, 0, 0, 0, 0, 0, 0, [negOne, zero, one]⟩,
    ⟨16, 1, 0, 0, 0, 0, 0, [negOne, one]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [negOne, one, negOne]⟩,
    ⟨16, 0, 0, 0, 0, 0, 0, [negOne, one, zero]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [negOne, one, one]⟩,
    ⟨-32, 2, 0, 0, 0, 0, 0, [zero]⟩,
    ⟨(2 / 3), 0, 1, 0, 0, 0, 0, [zero]⟩,
    ⟨32, 1, 0, 0, 0, 0, 0, [zero, negOne]⟩,
    ⟨-16, 0, 0, 0, 0, 0, 0, [zero, negOne, negOne]⟩,
    ⟨32, 0, 0, 0, 0, 0, 0, [zero, negOne, zero]⟩,
    ⟨16, 0, 0, 0, 0, 0, 0, [zero, negOne, one]⟩,
    ⟨-64, 1, 0, 0, 0, 0, 0, [zero, zero]⟩,
    ⟨32, 0, 0, 0, 0, 0, 0, [zero, zero, negOne]⟩,
    ⟨-64, 0, 0, 0, 0, 0, 0, [zero, zero, zero]⟩,
    ⟨-32, 0, 0, 0, 0, 0, 0, [zero, zero, one]⟩,
    ⟨-32, 1, 0, 0, 0, 0, 0, [zero, one]⟩,
    ⟨16, 0, 0, 0, 0, 0, 0, [zero, one, negOne]⟩,
    ⟨-32, 0, 0, 0, 0, 0, 0, [zero, one, zero]⟩,
    ⟨-16, 0, 0, 0, 0, 0, 0, [zero, one, one]⟩,
    ⟨-16, 2, 0, 0, 0, 0, 0, [one]⟩,
    ⟨(1 / 3), 0, 1, 0, 0, 0, 0, [one]⟩,
    ⟨16, 1, 0, 0, 0, 0, 0, [one, negOne]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [one, negOne, negOne]⟩,
    ⟨16, 0, 0, 0, 0, 0, 0, [one, negOne, zero]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [one, negOne, one]⟩,
    ⟨-32, 1, 0, 0, 0, 0, 0, [one, zero]⟩,
    ⟨16, 0, 0, 0, 0, 0, 0, [one, zero, negOne]⟩,
    ⟨-32, 0, 0, 0, 0, 0, 0, [one, zero, zero]⟩,
    ⟨-16, 0, 0, 0, 0, 0, 0, [one, zero, one]⟩,
    ⟨-16, 1, 0, 0, 0, 0, 0, [one, one]⟩,
    ⟨8, 0, 0, 0, 0, 0, 0, [one, one, negOne]⟩,
    ⟨-16, 0, 0, 0, 0, 0, 0, [one, one, zero]⟩,
    ⟨-8, 0, 0, 0, 0, 0, 0, [one, one, one]⟩]
  | _ => []

private theorem i12HSBadBulkCompactN1_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactN 1) x =
      i12HSBadHplEval (i12HSBadBulkNTerms 1) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactN 1).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkNTerms 1).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactN2_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactN 2) x =
      i12HSBadHplEval (i12HSBadBulkNTerms 2) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactN 2).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkNTerms 2).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactN3_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactN 3) x =
      i12HSBadHplEval (i12HSBadBulkNTerms 3) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactN 3).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkNTerms 3).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private def i12HSBadBulkCompactN4Num : List I12HSBadHplTerm :=
  (i12HSBadBulkCompactN 4).map (I12HSBadHplTerm.shift 0 0 0)

private def i12HSBadBulkCompactN4Den : List I12HSBadHplTerm :=
  (i12HSBadBulkNTerms 4).map (I12HSBadHplTerm.shift 0 0 0)

private def i12HSBadBulkCompactN4Key (w : List Letter) : ℕ := i12HSBadHplWordCode w % 12

private def i12HSBadBulkCompactN4Check (k : ℕ) : Bool :=
  i12HSBadHplCheck (i12HSBadHplBucket i12HSBadBulkCompactN4Key k i12HSBadBulkCompactN4Num)
    (i12HSBadHplBucket i12HSBadBulkCompactN4Key k i12HSBadBulkCompactN4Den)

private theorem i12HSBadBulkCompactN4Check0 : i12HSBadBulkCompactN4Check 0 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check1 : i12HSBadBulkCompactN4Check 1 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check2 : i12HSBadBulkCompactN4Check 2 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check3 : i12HSBadBulkCompactN4Check 3 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check4 : i12HSBadBulkCompactN4Check 4 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check5 : i12HSBadBulkCompactN4Check 5 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check6 : i12HSBadBulkCompactN4Check 6 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check7 : i12HSBadBulkCompactN4Check 7 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check8 : i12HSBadBulkCompactN4Check 8 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check9 : i12HSBadBulkCompactN4Check 9 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check10 : i12HSBadBulkCompactN4Check 10 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Check11 : i12HSBadBulkCompactN4Check 11 = true := by
  decide +kernel

private theorem i12HSBadBulkCompactN4Certificate (k : ℕ) : i12HSBadBulkCompactN4Check k = true := by
  by_cases hk : k < 12
  · interval_cases k
    · exact i12HSBadBulkCompactN4Check0
    · exact i12HSBadBulkCompactN4Check1
    · exact i12HSBadBulkCompactN4Check2
    · exact i12HSBadBulkCompactN4Check3
    · exact i12HSBadBulkCompactN4Check4
    · exact i12HSBadBulkCompactN4Check5
    · exact i12HSBadBulkCompactN4Check6
    · exact i12HSBadBulkCompactN4Check7
    · exact i12HSBadBulkCompactN4Check8
    · exact i12HSBadBulkCompactN4Check9
    · exact i12HSBadBulkCompactN4Check10
    · exact i12HSBadBulkCompactN4Check11
  · have h (w : List Letter) : i12HSBadBulkCompactN4Key w ≠ k :=
      fun he => hk (he ▸ Nat.mod_lt _ (by norm_num))
    have he (ts : List I12HSBadHplTerm) : i12HSBadHplBucket i12HSBadBulkCompactN4Key k ts = [] := by
      simp [i12HSBadHplBucket, h]
    simp only [i12HSBadBulkCompactN4Check, he]
    rfl

private theorem i12HSBadBulkCompactN4_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactN 4) x =
      i12HSBadHplEval (i12HSBadBulkNTerms 4) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactN 4).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkNTerms 4).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · exact i12HSBadHplNormal_eq_of_buckets _ _ _ i12HSBadBulkCompactN4Certificate

private theorem i12HSBadBulkCompactPlus0_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactPlus 0) x =
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 0) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactPlus 0).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 0).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactPlus1_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactPlus 1) x =
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 1) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactPlus 1).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 1).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactPlus2_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactPlus 2) x =
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 2) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactPlus 2).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 2).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactPlus3_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactPlus 3) x =
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 3) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactPlus 3).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 3).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactMinus0_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactMinus 0) x =
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) 0) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactMinus 0).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) 0).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactMinus1_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactMinus 1) x =
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) 1) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactMinus 1).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) 1).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactMinus2_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactMinus 2) x =
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) 2) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactMinus 2).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) 2).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadBulkCompactMinus3_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactMinus 3) x =
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) 3) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · have H : (i12HSBadBulkCompactMinus 3).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · have H : (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) 3).all
        (fun m => decide (0 ≤ 0 + m.oneSubPower ∧ 0 ≤ 0 + m.oneAddPower)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

theorem i12HSBadBulkCompactN_eval {j : ℕ} (h1 : 0 < j) (h2 : j < 5)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactN j) x = i12HSBadBulkNCoeff x j := by
  interval_cases j
  · exact (i12HSBadBulkCompactN1_eval hx).trans (i12HSBadBulkNTerms_eval 1 hx)
  · exact (i12HSBadBulkCompactN2_eval hx).trans (i12HSBadBulkNTerms_eval 2 hx)
  · exact (i12HSBadBulkCompactN3_eval hx).trans (i12HSBadBulkNTerms_eval 3 hx)
  · exact (i12HSBadBulkCompactN4_eval hx).trans (i12HSBadBulkNTerms_eval 4 hx)

theorem i12HSBadBulkCompactPlus_eval {j : ℕ} (hj : j < 4)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactPlus j) x =
      i12HSBadBulkGammaExpCoeff (i12HSBadBulkPlusSlope x) 1 j := by
  have H (j : ℕ) (hj : j < 4) :
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 j) x =
        i12HSBadBulkGammaExpCoeff (i12HSBadBulkPlusSlope x) 1 j := by
    simpa [i12HSBadBulkPlusSlopeTerms_eval hx] using
      i12HSBadBulkGammaExpTerms_eval i12HSBadBulkPlusSlopeTerms 1 hj hx
  interval_cases j
  · exact (i12HSBadBulkCompactPlus0_eval hx).trans (H 0 (by decide))
  · exact (i12HSBadBulkCompactPlus1_eval hx).trans (H 1 (by decide))
  · exact (i12HSBadBulkCompactPlus2_eval hx).trans (H 2 (by decide))
  · exact (i12HSBadBulkCompactPlus3_eval hx).trans (H 3 (by decide))

theorem i12HSBadBulkCompactMinus_eval {j : ℕ} (hj : j < 4)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCompactMinus j) x =
      i12HSBadBulkGammaExpCoeff (i12HSBadBulkMinusSlope x) (-1 / 2) j := by
  have H (j : ℕ) (hj : j < 4) :
      i12HSBadHplEval (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) j) x =
        i12HSBadBulkGammaExpCoeff (i12HSBadBulkMinusSlope x) (-1 / 2) j := by
    simpa [i12HSBadBulkMinusSlopeTerms_eval hx] using
      i12HSBadBulkGammaExpTerms_eval i12HSBadBulkMinusSlopeTerms (-1 / 2) hj hx
  interval_cases j
  · exact (i12HSBadBulkCompactMinus0_eval hx).trans (H 0 (by decide))
  · exact (i12HSBadBulkCompactMinus1_eval hx).trans (H 1 (by decide))
  · exact (i12HSBadBulkCompactMinus2_eval hx).trans (H 2 (by decide))
  · exact (i12HSBadBulkCompactMinus3_eval hx).trans (H 3 (by decide))

end QED.ThreeLoopD
