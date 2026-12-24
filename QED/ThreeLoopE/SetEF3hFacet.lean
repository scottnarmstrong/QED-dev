/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetLine
public import QED.DimReg.FacetCone

/-!
# The facet family of `f3h` (generated data)

The Lee–Pomeransky polynomial `U + F` of the six lines of `f3h` (35 terms), a complete list of 19
rows (the 17 facets of its Newton polytope and the rows `ν₅ ≥ 0`, `ν₆ ≥ 0`), and the certificate
of completeness. All checks are done by the kernel. The line direction is `(3, …, 3; 5)`.

The polynomial was computed offline from the propagators of `QED.ThreeLoopE.SetECert.f3h`; that
link is not proved here.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.ThreeLoopE

/-- The Lee–Pomeransky polynomial of `f3h` (generated). -/
def f3hFacetG : NPoly := [
  ([0, 0, 0, 1, 1, 1], 1), ([0, 0, 0, 1, 1, 2], 1), ([0, 0, 0, 1, 2, 1], 1),
  ([0, 0, 0, 2, 1, 1], 1), ([0, 0, 1, 0, 1, 1], 1), ([0, 0, 1, 0, 1, 2], 1),
  ([0, 0, 1, 0, 2, 1], 1), ([0, 0, 1, 1, 1, 0], 1), ([0, 0, 1, 1, 1, 1], 2),
  ([0, 0, 1, 1, 2, 0], 1), ([0, 0, 1, 2, 1, 0], 1), ([0, 1, 0, 0, 1, 1], 1),
  ([0, 1, 0, 0, 1, 2], 1), ([0, 1, 0, 0, 2, 1], 1), ([0, 1, 0, 1, 0, 1], 1),
  ([0, 1, 0, 1, 0, 2], 1), ([0, 1, 0, 1, 1, 1], 2), ([0, 1, 0, 2, 0, 1], 1),
  ([0, 1, 1, 0, 0, 1], 1), ([0, 1, 1, 0, 0, 2], 1), ([0, 1, 1, 0, 1, 0], 1),
  ([0, 1, 1, 0, 1, 1], 2), ([0, 1, 1, 0, 2, 0], 1), ([0, 1, 1, 1, 0, 0], 1),
  ([0, 1, 1, 1, 0, 1], 2), ([0, 1, 1, 1, 1, 0], 2), ([0, 1, 1, 2, 0, 0], 1),
  ([1, 0, 0, 0, 1, 1], 1), ([1, 0, 0, 0, 1, 2], 1), ([1, 0, 0, 0, 2, 1], 1),
  ([1, 0, 1, 0, 1, 0], 1), ([1, 0, 1, 0, 2, 0], 1), ([1, 1, 0, 0, 0, 1], 1),
  ([1, 1, 0, 0, 0, 2], 1), ([1, 1, 1, 0, 0, 0], 1)]

/-- The rows `(μ, -m)` of `f3h` (generated). -/
def f3hFacetU : List (List ℤ) := [
  [-2, -2, -2, -1, -1, -1, 6], [-2, -2, 0, -1, -1, 0, 4], [-2, 0, -2, -1, 0, -1, 4],
  [-2, 0, 0, -1, 0, 0, 2], [-1, -1, -1, -1, -1, -1, 4], [0, -1, 0, 0, 0, 0, 1],
  [0, 0, -1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, -1], [0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, -1],
  [1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, -1], [1, 1, 1, 1, 0, 1, -2], [1, 1, 1, 1, 1, 0, -2],
  [1, 1, 1, 1, 1, 1, -3]]

/-- The completeness certificate of `f3h`: new rows with their crossing vectors (generated). -/
def f3hFacetS : List (List ℤ × List (List ℤ)) := [
  ([0, 0, 1, 0, 0, 1, -1], [
    [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1], [3, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 1, 1], [0, 0, 1, 0, 3, 0, 1], [0, 0, 1, 3, 0, 0, 1], [0, 3, 1, 0, 0, 0, 1],
    [3, 0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 1]]),
  ([-2, 0, 0, -1, 0, 0, 2], [
    [1, 0, 1, 0, 0, 0, 1], [0, 0, 1, 2, 0, 0, 1], [1, 2, 1, 0, 0, 0, 1], [0, 1, 1, 2, 0, 0, 1],
    [1, 0, 1, 0, 2, 0, 1], [0, 0, 1, 2, 1, 0, 1], [1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 2, 0, 1, 1],
    [1, 2, 0, 0, 0, 1, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 0, 2, 1, 1], [0, 0, 0, 2, 1, 1, 1],
    [1, 0, 0, 0, 0, 3, 1], [0, 0, 0, 2, 0, 2, 1], [1, 0, 3, 0, 0, 0, 1], [0, 0, 2, 2, 0, 0, 1]]),
  ([0, 1, 0, 0, 1, 0, -1], [
    [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 1, 1, 1], [1, 1, 0, 0, 0, 2, 1], [1, 1, 0, 0, 0, 1, 1],
    [1, 0, 2, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 1], [1, 1, 2, 0, 0, 0, 1], [1, 1, 1, 0, 0, 0, 1],
    [0, 1, 1, 0, 0, 0, 1], [0, 1, 3, 0, 0, 0, 1], [0, 0, 1, 0, 1, 0, 1], [0, 0, 3, 0, 1, 0, 1],
    [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 3, 1], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 3, 1]]),
  ([0, 0, -1, 0, 0, 0, 1], [
    [0, 0, 1, 0, 1, 2, 1], [0, 1, 1, 0, 0, 2, 1], [1, 1, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 1, 1]]),
  ([-2, 0, -2, -1, 0, -1, 4], []),
  ([1, 1, 1, 1, 0, 0, -1], [
    [0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 2, 1, 1], [0, 1, 0, 0, 2, 1, 1]]),
  ([1, 1, 1, 1, 1, 1, -3], [
    [0, 0, 1, 0, 2, 0, 1], [0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 2, 1], [0, 0, 1, 1, 1, 0, 1],
    [0, 1, 1, 1, 0, 0, 1], [0, 2, 1, 0, 0, 0, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 1, 0, 0, 1, 1],
    [0, 1, 0, 1, 0, 1, 1], [0, 2, 0, 0, 0, 1, 1]]),
  ([1, 1, 1, 1, 1, 0, -2], [
    [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1, 0, 2, 1], [0, 2, 0, 0, 0, 2, 1]]),
  ([-2, -2, 0, -1, -1, 0, 4], [
    [0, 1, 1, 0, 2, 0, 1], [1, 3, 2, 0, 0, 2, 2], [0, 2, 1, 0, 0, 1, 1]]),
  ([1, 1, 1, 1, 0, 1, -2], [
    [0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 1, 2, 0, 1]]),
  ([-2, -2, -2, -1, -1, -1, 6], []),
  ([0, -1, 0, 0, 0, 0, 1], [])]

theorem f3hFacet_coneCheck : coneCheck 6 4 f3hFacetG f3hFacetU f3hFacetS = true := by
  decide +kernel

theorem f3hFacet_valid : ∀ u ∈ f3hFacetU, ∀ t ∈ f3hFacetG, 0 ≤ rowNat 6 u t.1 := by
  decide +kernel

/-- **The facet family of `f3h`.** -/
def f3hFacet : FacetFamily 6 where
  G := f3hFacetG
  U := f3hFacetU
  w := fun _ => 3
  one_le_w := by decide
  h := 5
  one_le_h := by decide
  Lp := 4
  ne_nil := by decide
  coeff_pos := by decide +kernel
  deg := by decide +kernel
  valid := f3hFacet_valid
  zero_row := by decide +kernel
  slope := by decide +kernel
  complete := complete_of_coneCheck f3hFacet_coneCheck

end QED.ThreeLoopE
