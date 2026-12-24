/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetCone
public import QED.DimReg.SplitJet

/-!
# The split of `f2b` with its fifth denominator (generated data)

The Lee–Pomeransky polynomial of the four lines of `f2b` (11 terms), a complete list of 11
rows with the certificate of completeness, and the Symanzik polynomials with the numerator `(k₀ + k₁)²` as
fifth variable. The order of the variables is that of the labels of `SetECert.f2b`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.ThreeLoopE

/-- The Lee–Pomeransky polynomial of `f2b` (generated). -/
def f2bFacetG : NPoly := [
  ([0, 0, 1, 1], 1), ([0, 0, 1, 2], 1), ([0, 0, 2, 1], 1), ([0, 1, 0, 1], 1), ([0, 1, 0, 2], 1),
  ([0, 1, 1, 0], 1), ([0, 1, 1, 1], 2), ([0, 1, 2, 0], 1), ([1, 0, 0, 1], 1), ([1, 0, 0, 2], 1),
  ([1, 1, 0, 0], 1)]

/-- The rows `(μ, -m)` of `f2b` (generated). -/
def f2bFacetU : List (List ℤ) := [
  [-2, -2, -1, -1, 4], [-2, 0, -1, 0, 2], [-1, -1, -1, -1, 3], [0, -1, 0, 0, 1], [0, 0, 0, 1, 0],
  [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [0, 1, 0, 1, -1], [1, 0, 0, 0, 0], [1, 1, 1, 0, -1],
  [1, 1, 1, 1, -2]]

/-- The completeness certificate of `f2b` (generated). -/
def f2bFacetS : List (List ℤ × List (List ℤ)) := [
  ([0, 1, 0, 1, -1], [
    [0, 1, 0, 0, 1], [2, 1, 0, 0, 1], [0, 1, 2, 0, 1], [0, 0, 0, 1, 1], [2, 0, 0, 1, 1],
    [0, 0, 2, 1, 1]]),
  ([0, -1, 0, 0, 1], [
    [0, 1, 0, 2, 1]]),
  ([-2, 0, -1, 0, 2], [
    [1, 1, 0, 0, 1], [1, 0, 0, 2, 1], [1, 0, 0, 1, 1], [1, 1, 0, 1, 1]]),
  ([1, 1, 1, 0, -1], [
    [0, 0, 1, 2, 1], [0, 0, 1, 1, 1]]),
  ([1, 1, 1, 1, -2], [
    [0, 1, 1, 0, 1], [0, 1, 0, 1, 1]]),
  ([-2, -2, -1, -1, 4], [])]

/-- **The facet family of `f2b`.** -/
def f2bFacet : FacetFamily 4 where
  G := f2bFacetG
  U := f2bFacetU
  w := fun _ => 3
  one_le_w := by decide
  h := 5
  one_le_h := by decide
  Lp := 3
  ne_nil := by decide
  coeff_pos := by decide +kernel
  deg := by decide +kernel
  valid := by decide +kernel
  zero_row := by decide +kernel
  slope := by decide +kernel
  complete := complete_of_coneCheck (Lp := 3) (S := f2bFacetS) (by decide +kernel)

/-- **The split of `f2b`.** -/
def f2bSplit : f2bFacet.Split where
  l := 2
  U := f2bFacetG.filter fun t => Nat.beq t.1.sum 2
  Φ := f2bFacetG.filter fun t => !Nat.beq t.1.sum 2
  perm := (List.filter_append_perm _ _).symm
  Lp_eq := rfl
  ne_nil := by decide +kernel
  degU := by decide +kernel
  degΦ := by decide +kernel
  degRow := by decide +kernel

/-- The first Symanzik polynomial in five variables (generated). -/
def f2bU5 : ZPoly := [
  ([0, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 0], 1), ([0, 1, 0, 0, 1], 1), ([0, 1, 0, 1, 0], 1),
  ([0, 1, 1, 0, 0], 1), ([1, 0, 0, 0, 1], 1), ([1, 0, 0, 1, 0], 1), ([1, 1, 0, 0, 0], 1)]

/-- The second Symanzik polynomial in five variables (generated). -/
def f2bΦ5 : ZPoly := [
  ([0, 0, 1, 2, 0], 1), ([0, 0, 2, 0, 1], 1), ([0, 0, 2, 1, 0], 1), ([0, 1, 0, 2, 0], 1),
  ([0, 1, 1, 1, 0], 2), ([0, 1, 2, 0, 0], 1), ([1, 0, 0, 2, 0], 1)]

/-- **The split of `f2b` in five variables.** -/
def f2bSplit5 : f2bSplit.Jet 5 where
  g := Fin.castLEEmb (by decide)
  U := f2bU5
  Φ := f2bΦ5
  degU := by decide +kernel
  degΦ := by decide +kernel
  faceU := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)
  faceΦ := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)

end QED.ThreeLoopE
