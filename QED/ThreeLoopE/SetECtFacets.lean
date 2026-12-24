/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetCheck
public import QED.DimReg.SplitJet
public import QED.ThreeLoopE.SetEF1Facet

/-!
# Facet data of the lower families of set (e) (generated data)

The facet families of the two-loop families `f2a`, `f2b` and of the products of one- and two-loop
masters that occur in the counterterm: `T` (tadpole), `S0`, `S3` (sunrises with one and three
massive lines) and `TT`, `TTT`, `TS0`, `TS3`. The facet family of `f1a` is `f1Facet`. The jets
`f1aJet`, `f2aJet`, `f2bJet` have the variables of the certificate families.
-/

@[expose] public section

open QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop

namespace QED.ThreeLoopE

/-- The first Symanzik polynomial of `f2a` (generated). -/
def f2aU : NPoly := [
  ([0, 0, 0, 1, 1], 1), ([0, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 0], 1), ([0, 1, 0, 1, 0], 1),
  ([0, 1, 1, 0, 0], 1), ([1, 0, 0, 0, 1], 1), ([1, 0, 0, 1, 0], 1), ([1, 1, 0, 0, 0], 1)]

/-- The second Symanzik polynomial of `f2a` (generated). -/
def f2aΦ : NPoly := [
  ([0, 0, 0, 1, 2], 1), ([0, 0, 0, 2, 1], 1), ([0, 0, 1, 0, 2], 1), ([0, 0, 1, 1, 1], 2),
  ([0, 0, 1, 2, 0], 1), ([0, 0, 2, 0, 1], 1), ([0, 0, 2, 1, 0], 1), ([0, 1, 0, 2, 0], 1),
  ([0, 1, 1, 1, 0], 2), ([0, 1, 2, 0, 0], 1), ([1, 0, 0, 0, 2], 1), ([1, 0, 0, 1, 1], 2),
  ([1, 0, 0, 2, 0], 1)]

/-- The rows (generated). -/
def f2aRows : List (List ℤ) := [
  [-2, -2, -1, -1, -1, 4], [-2, 0, -1, 0, 0, 2], [-1, -1, -1, -1, -1, 3], [0, -2, 0, 0, -1, 2],
  [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0],
  [0, 1, 0, 1, 1, -1], [1, 0, 0, 0, 0, 0], [1, 0, 1, 1, 0, -1], [1, 1, 1, 0, 1, -1],
  [1, 1, 1, 1, 1, -2]]

/-- **The facet family of `f2a`.** -/
def f2aFacet : FacetFamily 5 := .ofCheck (f2aU ++ f2aΦ) f2aRows
  ![1, 1, 1, 1, 1] 2 3 [([1, 1, 1, 1, 1, -2], [[0, 0, 0, 0, 2, 1], [0, 0, 0, 2, 0, 1], [0, 0, 2,
    0, 0, 1], [0, 2, 0, 0, 0, 1], [2, 0, 0, 0, 0, 1]]), ([1, 1, 1, 0, 1, -1], [[1, 0, 0, 1, 0, 1],
    [0, 1, 0, 1, 0, 1], [0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 1], [0, 0, 0, 2, 1, 1], [0, 0, 1, 2,
    0, 1], [0, 1, 0, 2, 0, 1], [1, 0, 0, 2, 0, 1]]), ([0, -2, 0, 0, -1, 2], [[0, 0, 0, 1, 2, 1],
    [1, 1, 0, 0, 0, 1], [0, 1, 1, 0, 0, 1], [0, 0, 1, 0, 2, 1], [0, 1, 2, 0, 0, 1], [1, 0, 0, 0,
    2, 1], [2, 1, 0, 0, 0, 1]]), ([1, 0, 1, 1, 0, -1], [[1, 0, 0, 0, 1, 1], [0, 0, 1, 0, 1, 1]]),
    ([-2, -2, -1, -1, -1, 4], [[1, 0, 2, 0, 0, 1]]), ([-2, 0, -1, 0, 0, 2], [[0, 0, 2, 0, 1, 1],
    [0, 0, 2, 1, 0, 1]]), ([0, 1, 0, 1, 1, -1], [])] (by decide +kernel)

/-- The split of `f2aFacet`. -/
def f2aSplit : f2aFacet.Split := .ofCheck 2 f2aU f2aΦ (by decide +kernel)

/-- The first Symanzik polynomial of `f2b` (generated). -/
def f2bU : NPoly := [
  ([0, 0, 1, 1], 1), ([0, 1, 0, 1], 1), ([0, 1, 1, 0], 1), ([1, 0, 0, 1], 1), ([1, 1, 0, 0], 1)]

/-- The second Symanzik polynomial of `f2b` (generated). -/
def f2bΦ : NPoly := [
  ([0, 0, 1, 2], 1), ([0, 0, 2, 1], 1), ([0, 1, 0, 2], 1), ([0, 1, 1, 1], 2), ([0, 1, 2, 0], 1),
  ([1, 0, 0, 2], 1)]

/-- The rows (generated). -/
def f2bRows : List (List ℤ) := [
  [-2, -2, -1, -1, 4], [-2, 0, -1, 0, 2], [-1, -1, -1, -1, 3], [0, -1, 0, 0, 1], [0, 0, 0, 1, 0],
  [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [0, 1, 0, 1, -1], [1, 0, 0, 0, 0], [1, 1, 1, 0, -1],
  [1, 1, 1, 1, -2]]

/-- **The facet family of `f2b`.** -/
def ctF2bFacet : FacetFamily 4 := .ofCheck (f2bU ++ f2bΦ) f2bRows
  ![1, 1, 1, 2] 2 3 [([1, 1, 1, 1, -2], [[0, 0, 0, 2, 1], [0, 0, 2, 0, 1], [0, 2, 0, 0, 1], [2, 0,
    0, 0, 1]]), ([-2, -2, -1, -1, 4], [[0, 1, 0, 2, 1], [1, 0, 0, 2, 1], [0, 1, 2, 0, 1], [1, 0,
    2, 0, 1]]), ([1, 1, 1, 0, -1], [[1, 0, 0, 1, 1], [0, 1, 0, 1, 1], [0, 0, 1, 1, 1], [0, 0, 1,
    2, 1]]), ([-2, 0, -1, 0, 2], [[1, 1, 0, 0, 1], [0, 0, 2, 1, 1]]), ([0, 1, 0, 1, -1], [[0, 1,
    1, 0, 1]]), ([0, -1, 0, 0, 1], [])] (by decide +kernel)

/-- The split of `ctF2bFacet`. -/
def ctF2bSplit : ctF2bFacet.Split := .ofCheck 2 f2bU f2bΦ (by decide +kernel)

/-- The first Symanzik polynomial of `T` (generated). -/
def ctTU : NPoly := [
  ([1], 1)]

/-- The second Symanzik polynomial of `T` (generated). -/
def ctTΦ : NPoly := [
  ([2], 1)]

/-- The rows (generated). -/
def ctTRows : List (List ℤ) := [
  [-1, 2], [1, -1], [1, 0]]

/-- **The facet family of `T`**, the unit tadpole. -/
def ctTFacet : FacetFamily 1 := .ofCheck (ctTU ++ ctTΦ) ctTRows
  ![3] 2 2 [([1, -1], [[1, 1]])] (by decide +kernel)

/-- The split of `ctTFacet`. -/
def ctTSplit : ctTFacet.Split := .ofCheck 1 ctTU ctTΦ (by decide +kernel)

/-- The first Symanzik polynomial of `TT` (generated). -/
def ctTTU : NPoly := [
  ([1, 1], 1)]

/-- The second Symanzik polynomial of `TT` (generated). -/
def ctTTΦ : NPoly := [
  ([1, 2], 1), ([2, 1], 1)]

/-- The rows (generated). -/
def ctTTRows : List (List ℤ) := [
  [-1, -1, 3], [0, 1, -1], [0, 1, 0], [1, 0, -1], [1, 0, 0]]

/-- **The facet family of `TT`**, two tadpoles. -/
def ctTTFacet : FacetFamily 2 := .ofCheck (ctTTU ++ ctTTΦ) ctTTRows
  ![4, 4] 3 3 [([0, 1, -1], [[2, 1, 1], [0, 1, 1]]), ([1, 0, -1], [[1, 1, 1], [1, 2, 1]])] (by
    decide +kernel)

/-- The split of `ctTTFacet`. -/
def ctTTSplit : ctTTFacet.Split := .ofCheck 2 ctTTU ctTTΦ (by decide +kernel)

/-- The first Symanzik polynomial of `TTT` (generated). -/
def ctTTTU : NPoly := [
  ([1, 1, 1], 1)]

/-- The second Symanzik polynomial of `TTT` (generated). -/
def ctTTTΦ : NPoly := [
  ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)]

/-- The rows (generated). -/
def ctTTTRows : List (List ℤ) := [
  [-1, -1, -1, 4], [0, 0, 1, -1], [0, 0, 1, 0], [0, 1, 0, -1], [0, 1, 0, 0], [1, 0, 0, -1],
  [1, 0, 0, 0]]

/-- **The facet family of `TTT`**, three tadpoles. -/
def ctTTTFacet : FacetFamily 3 := .ofCheck (ctTTTU ++ ctTTTΦ) ctTTTRows
  ![5, 5, 5] 4 4 [([0, 0, 1, -1], [[0, 3, 1, 1], [3, 0, 1, 1], [0, 0, 1, 1]]), ([0, 1, 0, -1],
    [[0, 1, 1, 1], [2, 1, 1, 1], [0, 1, 3, 1]]), ([1, 0, 0, -1], [[1, 1, 2, 1], [1, 1, 1, 1], [1,
    2, 1, 1]])] (by decide +kernel)

/-- The split of `ctTTTFacet`. -/
def ctTTTSplit : ctTTTFacet.Split := .ofCheck 3 ctTTTU ctTTTΦ (by decide +kernel)

/-- The first Symanzik polynomial of `S0` (generated). -/
def ctS0U : NPoly := [
  ([0, 1, 1], 1), ([1, 0, 1], 1), ([1, 1, 0], 1)]

/-- The second Symanzik polynomial of `S0` (generated). -/
def ctS0Φ : NPoly := [
  ([2, 0, 1], 1), ([2, 1, 0], 1)]

/-- The rows (generated). -/
def ctS0Rows : List (List ℤ) := [
  [-1, -2, -2, 4], [-1, -1, -1, 3], [0, -1, 0, 1], [0, 0, -1, 1], [0, 0, 1, 0], [0, 1, 0, 0],
  [0, 1, 1, -1], [1, 0, 0, 0], [1, 1, 1, -2]]

/-- **The facet family of `S0`**, the sunrise with one massive line. -/
def ctS0Facet : FacetFamily 3 := .ofCheck (ctS0U ++ ctS0Φ) ctS0Rows
  ![3, 2, 2] 3 3 [([1, 1, 1, -2], [[0, 0, 2, 1], [0, 2, 0, 1], [2, 0, 0, 1]]), ([-1, -2, -2, 4],
    [[2, 0, 1, 1], [2, 1, 0, 1]]), ([0, 0, -1, 1], [[0, 1, 1, 1], [1, 0, 1, 1]]), ([0, 1, 1, -1],
    [[1, 1, 0, 1]]), ([0, -1, 0, 1], [])] (by decide +kernel)

/-- The split of `ctS0Facet`. -/
def ctS0Split : ctS0Facet.Split := .ofCheck 2 ctS0U ctS0Φ (by decide +kernel)

/-- The first Symanzik polynomial of `S3` (generated). -/
def ctS3U : NPoly := [
  ([0, 1, 1], 1), ([1, 0, 1], 1), ([1, 1, 0], 1)]

/-- The second Symanzik polynomial of `S3` (generated). -/
def ctS3Φ : NPoly := [
  ([0, 1, 2], 1), ([0, 2, 1], 1), ([1, 0, 2], 1), ([1, 1, 1], 2), ([1, 2, 0], 1), ([2, 0, 1], 1),
  ([2, 1, 0], 1)]

/-- The rows (generated). -/
def ctS3Rows : List (List ℤ) := [
  [-1, -1, -1, 3], [0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 1, -1], [1, 0, 0, 0], [1, 0, 1, -1],
  [1, 1, 0, -1], [1, 1, 1, -2]]

/-- **The facet family of `S3`**, the sunrise with three massive lines. -/
def ctS3Facet : FacetFamily 3 := .ofCheck (ctS3U ++ ctS3Φ) ctS3Rows
  ![1, 2, 2] 2 3 [([0, 1, 1, -1], [[2, 0, 1, 1], [0, 0, 1, 1], [2, 1, 0, 1], [0, 1, 0, 1]]), ([1,
    0, 1, -1], [[1, 1, 0, 1], [1, 2, 0, 1], [0, 2, 1, 1]]), ([1, 1, 1, -2], [[0, 1, 1, 1], [1, 0,
    1, 1], [0, 0, 2, 1]]), ([1, 1, 0, -1], [[0, 1, 2, 1], [1, 0, 2, 1]])] (by decide +kernel)

/-- The split of `ctS3Facet`. -/
def ctS3Split : ctS3Facet.Split := .ofCheck 2 ctS3U ctS3Φ (by decide +kernel)

/-- The first Symanzik polynomial of `TS0` (generated). -/
def ctTS0U : NPoly := [
  ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1)]

/-- The second Symanzik polynomial of `TS0` (generated). -/
def ctTS0Φ : NPoly := [
  ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]

/-- The rows (generated). -/
def ctTS0Rows : List (List ℤ) := [
  [-1, -1, -1, -1, 4], [0, -1, -2, -2, 4], [0, 0, -1, 0, 1], [0, 0, 0, -1, 1], [0, 0, 0, 1, 0],
  [0, 0, 1, 0, 0], [0, 0, 1, 1, -1], [0, 1, 0, 0, 0], [0, 1, 1, 1, -2], [1, 0, 0, 0, -1],
  [1, 0, 0, 0, 0]]

/-- **The facet family of `TS0`**, a tadpole and the sunrise `S0`. -/
def ctTS0Facet : FacetFamily 4 := .ofCheck (ctTS0U ++ ctTS0Φ) ctTS0Rows
  ![4, 3, 2, 2] 3 4 [([1, 0, 0, 0, -1], [[1, 0, 0, 3, 1], [1, 0, 3, 0, 1], [1, 3, 0, 0, 1], [1, 0,
    0, 0, 1]]), ([0, -1, -2, -2, 4], [[1, 0, 2, 0, 1], [1, 0, 0, 2, 1], [1, 2, 1, 0, 1], [1, 2, 0,
    1, 1], [2, 0, 2, 0, 1], [2, 0, 0, 2, 1]]), ([0, 1, 1, 1, -2], [[1, 2, 0, 0, 1], [2, 2, 0, 0,
    1]]), ([0, 0, -1, 0, 1], [[2, 0, 1, 1, 1], [1, 0, 1, 1, 1], [2, 1, 1, 0, 1], [1, 1, 1, 0,
    1]]), ([0, 0, 1, 1, -1], [[2, 1, 0, 1, 1], [1, 1, 0, 1, 1]]), ([0, 0, 0, -1, 1], [])] (by
    decide +kernel)

/-- The split of `ctTS0Facet`. -/
def ctTS0Split : ctTS0Facet.Split := .ofCheck 3 ctTS0U ctTS0Φ (by decide +kernel)

/-- The first Symanzik polynomial of `TS3` (generated). -/
def ctTS3U : NPoly := [
  ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1)]

/-- The second Symanzik polynomial of `TS3` (generated). -/
def ctTS3Φ : NPoly := [
  ([1, 0, 1, 2], 1), ([1, 0, 2, 1], 1), ([1, 1, 0, 2], 1), ([1, 1, 1, 1], 2), ([1, 1, 2, 0], 1),
  ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]

/-- The rows (generated). -/
def ctTS3Rows : List (List ℤ) := [
  [-1, -1, -1, -1, 4], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 1, 1, -1], [0, 1, 0, 0, 0],
  [0, 1, 0, 1, -1], [0, 1, 1, 0, -1], [0, 1, 1, 1, -2], [1, 0, 0, 0, -1], [1, 0, 0, 0, 0]]

/-- **The facet family of `TS3`**, a tadpole and the sunrise `S3`. -/
def ctTS3Facet : FacetFamily 4 := .ofCheck (ctTS3U ++ ctTS3Φ) ctTS3Rows
  ![4, 1, 3, 3] 3 4 [([1, 0, 0, 0, -1], [[1, 0, 0, 3, 1], [1, 0, 3, 0, 1], [1, 3, 0, 0, 1], [1, 0,
    0, 0, 1]]), ([0, 1, 0, 1, -1], [[1, 1, 0, 0, 1], [1, 1, 2, 0, 1], [3, 1, 0, 0, 1], [1, 0, 0,
    1, 1], [1, 0, 2, 1, 1], [3, 0, 0, 1, 1]]), ([0, 0, 1, 1, -1], [[2, 1, 1, 0, 1], [1, 1, 1, 0,
    1], [1, 2, 1, 0, 1], [1, 2, 0, 1, 1]]), ([0, 1, 1, 0, -1], [[2, 1, 0, 1, 1], [1, 1, 0, 1, 1],
    [1, 1, 0, 2, 1], [2, 1, 1, 1, 2], [5, 1, 1, 1, 2], [2, 0, 1, 1, 1], [1, 0, 1, 1, 1], [1, 0, 1,
    2, 1]]), ([0, 1, 1, 1, -2], [])] (by decide +kernel)

/-- The split of `ctTS3Facet`. -/
def ctTS3Split : ctTS3Facet.Split := .ofCheck 3 ctTS3U ctTS3Φ (by decide +kernel)

/-- **`f1a` in its two variables**, both on the face. -/
def f1aJet : f1Split.Jet 2 where
  g := Function.Embedding.refl _
  U := ZPoly.ofN f1Split.U
  Φ := ZPoly.ofN f1Split.Φ
  degU := by decide +kernel
  degΦ := by decide +kernel
  faceU := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)
  faceΦ := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)

/-- **`f2a` in its five variables**, all on the face. -/
def f2aJet : f2aSplit.Jet 5 where
  g := Function.Embedding.refl _
  U := ZPoly.ofN f2aU
  Φ := ZPoly.ofN f2aΦ
  degU := by decide +kernel
  degΦ := by decide +kernel
  faceU := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)
  faceΦ := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)

/-- `U` of `f2b` in its five variables (generated). -/
def f2bUK : ZPoly := [
  ([0, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 0], 1), ([0, 1, 0, 0, 1], 1), ([0, 1, 0, 1, 0], 1),
  ([0, 1, 1, 0, 0], 1), ([1, 0, 0, 0, 1], 1), ([1, 0, 0, 1, 0], 1), ([1, 1, 0, 0, 0], 1)]

/-- `Φ` of `f2b` in its five variables (generated). -/
def f2bΦK : ZPoly := [
  ([0, 0, 1, 2, 0], 1), ([0, 0, 2, 0, 1], 1), ([0, 0, 2, 1, 0], 1), ([0, 1, 0, 2, 0], 1),
  ([0, 1, 1, 1, 0], 2), ([0, 1, 2, 0, 0], 1), ([1, 0, 0, 2, 0], 1)]

/-- **`f2b` in its five variables**, the last one a numerator. -/
def f2bJet : ctF2bSplit.Jet 5 where
  g := Fin.castLEEmb (by decide)
  U := f2bUK
  Φ := f2bΦK
  degU := by decide +kernel
  degΦ := by decide +kernel
  faceU := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)
  faceΦ := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)

end QED.ThreeLoopE
