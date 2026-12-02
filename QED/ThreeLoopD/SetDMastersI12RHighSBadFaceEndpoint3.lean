/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFacePrimitive3
public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceEndpoint
public import QED.Polylog.Zeta5
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.HPLValues3
import QED.Polylog.HPLLowWeight
import QED.Polylog.LiHalf

/-!
# Set (d), master I₁₂: endpoint values of the order-3 face primitive

The simple pole residues are polynomials in the elementary logarithms.
The regular terms are evaluated by endpoint shuffle and the weight
tables in `QED/Polylog`.
-/

public section

open Set Real Filter QED.Polylog QED.Polylog.HPL
open scoped Topology

namespace QED.ThreeLoopD

open Letter

private def i12HSBadFaceLeftPole3 : List I12HSBadFacePoleTerm := [
  ⟨(3 / 2), 2, 1, 1, 0⟩,
  ⟨(3 / 2), 2, 0, 2, 0⟩,
  ⟨(-9 / 2), 1, 2, 1, 0⟩,
  ⟨(-9 / 2), 1, 1, 2, 0⟩,
  ⟨3, 1, 1, 1, 1⟩,
  ⟨6, 1, 1, 1, 0⟩,
  ⟨3, 1, 0, 2, 1⟩,
  ⟨6, 1, 0, 2, 0⟩,
  ⟨(9 / 2), 0, 3, 1, 0⟩,
  ⟨(27 / 4), 0, 2, 2, 0⟩,
  ⟨(-9 / 2), 0, 2, 1, 1⟩,
  ⟨-9, 0, 2, 1, 0⟩,
  ⟨(7 / 2), 0, 1, 3, 0⟩,
  ⟨(-9 / 2), 0, 1, 2, 1⟩,
  ⟨-9, 0, 1, 2, 0⟩,
  ⟨(3 / 2), 0, 1, 1, 2⟩,
  ⟨6, 0, 1, 1, 1⟩,
  ⟨9, 0, 1, 1, 0⟩,
  ⟨(5 / 4), 0, 0, 4, 0⟩,
  ⟨(3 / 2), 0, 0, 2, 2⟩,
  ⟨6, 0, 0, 2, 1⟩,
  ⟨9, 0, 0, 2, 0⟩]

private def i12HSBadFaceRightPole3 : List I12HSBadFacePoleTerm := [
  ⟨24, 2, 1, 0, 1⟩,
  ⟨-24, 2, 1, 0, 0⟩,
  ⟨-24, 2, 0, 1, 1⟩,
  ⟨24, 2, 0, 1, 0⟩,
  ⟨12, 1, 2, 0, 1⟩,
  ⟨-12, 1, 2, 0, 0⟩,
  ⟨24, 1, 1, 1, 1⟩,
  ⟨-24, 1, 1, 1, 0⟩,
  ⟨36, 1, 1, 0, 2⟩,
  ⟨-96, 1, 1, 0, 1⟩,
  ⟨96, 1, 1, 0, 0⟩,
  ⟨-36, 1, 0, 2, 1⟩,
  ⟨36, 1, 0, 2, 0⟩,
  ⟨-36, 1, 0, 1, 2⟩,
  ⟨96, 1, 0, 1, 1⟩,
  ⟨-96, 1, 0, 1, 0⟩,
  ⟨6, 0, 3, 0, 1⟩,
  ⟨-6, 0, 3, 0, 0⟩,
  ⟨-6, 0, 2, 1, 1⟩,
  ⟨6, 0, 2, 1, 0⟩,
  ⟨9, 0, 2, 0, 2⟩,
  ⟨-24, 0, 2, 0, 1⟩,
  ⟨24, 0, 2, 0, 0⟩,
  ⟨18, 0, 1, 2, 1⟩,
  ⟨-18, 0, 1, 2, 0⟩,
  ⟨18, 0, 1, 1, 2⟩,
  ⟨-48, 0, 1, 1, 1⟩,
  ⟨48, 0, 1, 1, 0⟩,
  ⟨14, 0, 1, 0, 3⟩,
  ⟨-60, 0, 1, 0, 2⟩,
  ⟨132, 0, 1, 0, 1⟩,
  ⟨-132, 0, 1, 0, 0⟩,
  ⟨-18, 0, 0, 3, 1⟩,
  ⟨18, 0, 0, 3, 0⟩,
  ⟨-27, 0, 0, 2, 2⟩,
  ⟨72, 0, 0, 2, 1⟩,
  ⟨-72, 0, 0, 2, 0⟩,
  ⟨-14, 0, 0, 1, 3⟩,
  ⟨60, 0, 0, 1, 2⟩,
  ⟨-132, 0, 0, 1, 1⟩,
  ⟨132, 0, 0, 1, 0⟩]

private theorem i12HSBadFaceLeftPole3_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadLeftSingular i12HSBadFacePrimitive3Terms) x =
      i12HSBadHplEval (i12HSBadFaceLeftPole3.flatMap (·.terms false)) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · decide +kernel
  · decide +kernel
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadFaceRightPole3_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadRightSingular i12HSBadFacePrimitive3Terms) x =
      i12HSBadHplEval (i12HSBadFaceRightPole3.flatMap (·.terms true)) x := by
  apply i12HSBadHplEval_eq_of_normal 0 1 0 _ _ ?_ ?_ ?_ hx
  · decide +kernel
  · decide +kernel
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadFace3LeftReg_append (ts us : List I12HSBadHplTerm) (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular (ts ++ us)) x =
      i12HSBadHplLeftReg (i12HSBadLeftRegular ts) x +
        i12HSBadHplLeftReg (i12HSBadLeftRegular us) x := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular]

private theorem i12HSBadFace3RightReg_append (ts us : List I12HSBadHplTerm) (x : ℝ) :
    i12HSBadHplRightReg (i12HSBadRightRegular (ts ++ us)) x =
      i12HSBadHplRightReg (i12HSBadRightRegular ts) x +
        i12HSBadHplRightReg (i12HSBadRightRegular us) x := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular]

private theorem i12HSBadFace3LeftChunk0 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk0) x =
      -6 * log 2 ^ 3 + 24 * log 2 ^ 2 - 132 * log 2 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk0,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]
  ring

private theorem i12HSBadFace3RightChunk0 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk0) x =
      25 / 2 * log 2 ^ 4 + 15 * log 2 ^ 3 - 13 / 2 * log 2 ^ 2 * π ^ 2 + 12 * log 2 ^ 2 + 1 / 2
      * log 2 * π ^ 2 + 351 / 2 * log 2 * zeta3 - 66 * log 2 - 5 / 2 * π ^ 4 + 2 * π ^ 2 - 81 /
      4 * zeta3 + 264 * Li 4 (1 / 2) := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk0,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_negOne_at_one,
    hpl_negOne_negOne_negOne_one_at_one, hpl_negOne_negOne_one_at_one,
    hpl_negOne_negOne_one_negOne_at_one, hpl_negOne_negOne_one_one_at_one,
    hpl_negOne_negOne_one_zero_at_one, hpl_negOne_negOne_zero_at_one,
    hpl_negOne_negOne_zero_one_at_one, hpl_negOne_zero_at_one, hpl_negOne_zero_negOne_at_one,
    hpl_negOne_zero_negOne_one_at_one, hpl_negOne_zero_zero_at_one,
    hpl_negOne_zero_zero_one_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk1 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk1) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk1,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk1 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk1) x =
      -47 / 8 * log 2 ^ 4 + 21 / 8 * log 2 ^ 2 * π ^ 2 - 42 * log 2 ^ 2 + 3 * log 2 * π ^ 2 -
      753 / 4 * log 2 * zeta3 + 1237 / 480 * π ^ 4 + 7 * π ^ 2 - 63 / 2 * zeta3 - 213 * Li 4 (1
      / 2) := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk1,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one, hpl_negOne_one_negOne_negOne_at_one,
    hpl_negOne_one_negOne_one_at_one, hpl_negOne_one_negOne_zero_at_one,
    hpl_negOne_one_zero_at_one, hpl_negOne_one_zero_negOne_at_one,
    hpl_negOne_one_zero_one_at_one, hpl_negOne_one_zero_zero_at_one, hpl_negOne_zero_one_at_one,
    hpl_negOne_zero_one_negOne_at_one, hpl_negOne_zero_one_one_at_one,
    hpl_negOne_zero_one_zero_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk2 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk2) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk2,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk2) x =
      -9 / 5 * log 2 ^ 5 - 21 / 4 * log 2 ^ 4 + 1 / 2 * log 2 ^ 3 * π ^ 2 - 16 * log 2 ^ 3 - 7 /
      2 * log 2 ^ 2 * π ^ 2 + 63 / 4 * log 2 ^ 2 * zeta3 - 209 / 40 * log 2 * π ^ 4 + 13 / 2 *
      log 2 * π ^ 2 + 117 / 2 * log 2 * zeta3 - 252 * log 2 * Li 4 (1 / 2) + 3 / 8 * π ^ 4 - 33
      / 4 * π ^ 2 * zeta3 - 19 / 4 * π ^ 2 - 201 / 4 * zeta3 + 4071 / 4 * zeta5 - 6 * Li 4 (1 /
      2) - 1044 * Li 5 (1 / 2) := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk2,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp,
    hpl_negOne_one_one_at_one, hpl_negOne_one_one_negOne_at_one, hpl_negOne_one_one_one_at_one,
    hpl_negOne_one_one_zero_at_one, hpl_negOne_one_zero_one_at_one, hpl_zero_at_one,
    hpl_zero_negOne_at_one, hpl_zero_negOne_negOne_at_one, hpl_zero_negOne_negOne_negOne_at_one,
    hpl_zero_negOne_negOne_negOne_one_at_one, hpl_zero_negOne_negOne_one_at_one,
    hpl_zero_negOne_negOne_one_negOne_at_one, hpl_zero_negOne_negOne_one_one_at_one,
    hpl_zero_negOne_negOne_one_zero_at_one, hpl_zero_negOne_negOne_zero_at_one,
    hpl_zero_negOne_negOne_zero_one_at_one, hpl_zero_negOne_zero_at_one,
    hpl_zero_negOne_zero_negOne_at_one, hpl_zero_negOne_zero_negOne_one_at_one,
    hpl_zero_negOne_zero_one_at_one, hpl_zero_negOne_zero_zero_at_one,
    hpl_zero_negOne_zero_zero_one_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk3 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk3) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk3,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk3 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk3) x =
      49 / 10 * log 2 ^ 5 - 65 / 8 * log 2 ^ 4 - 9 / 2 * log 2 ^ 3 * π ^ 2 + 23 / 2 * log 2 ^ 2
      * π ^ 2 + 213 / 4 * log 2 ^ 2 * zeta3 + 29 / 6 * log 2 * π ^ 4 - 39 / 2 * log 2 * π ^ 2 -
      471 / 4 * log 2 * zeta3 + 276 * log 2 * Li 4 (1 / 2) + 233 / 160 * π ^ 4 + 23 / 2 * π ^ 2
      * zeta3 + 453 / 4 * zeta3 - 7581 / 8 * zeta5 - 195 * Li 4 (1 / 2) + 792 * Li 5 (1 / 2) :=
      by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk3,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp,
    hpl_zero_negOne_one_at_one, hpl_zero_negOne_one_negOne_at_one,
    hpl_zero_negOne_one_negOne_negOne_at_one, hpl_zero_negOne_one_negOne_one_at_one,
    hpl_zero_negOne_one_negOne_zero_at_one, hpl_zero_negOne_one_one_at_one,
    hpl_zero_negOne_one_one_negOne_at_one, hpl_zero_negOne_one_one_one_at_one,
    hpl_zero_negOne_one_one_zero_at_one, hpl_zero_negOne_one_zero_at_one,
    hpl_zero_negOne_one_zero_negOne_at_one, hpl_zero_negOne_one_zero_one_at_one,
    hpl_zero_negOne_one_zero_zero_at_one, hpl_zero_negOne_zero_one_negOne_at_one,
    hpl_zero_negOne_zero_one_one_at_one, hpl_zero_negOne_zero_one_zero_at_one,
    hpl_zero_zero_at_one, hpl_zero_zero_negOne_at_one, hpl_zero_zero_negOne_negOne_at_one,
    hpl_zero_zero_negOne_negOne_one_at_one, hpl_zero_zero_negOne_one_at_one,
    hpl_zero_zero_negOne_one_negOne_at_one, hpl_zero_zero_negOne_one_one_at_one,
    hpl_zero_zero_negOne_one_zero_at_one, hpl_zero_zero_negOne_zero_at_one,
    hpl_zero_zero_negOne_zero_one_at_one, hpl_zero_zero_zero_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk4 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk4) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk4,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk4 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk4) x =
      -33 / 5 * log 2 ^ 5 + 21 / 4 * log 2 ^ 4 + 9 * log 2 ^ 3 * π ^ 2 - 85 / 8 * log 2 ^ 2 * π
      ^ 2 - 183 / 2 * log 2 ^ 2 * zeta3 - 29 / 120 * log 2 * π ^ 4 + 49 / 2 * log 2 * π ^ 2 +
      1185 / 8 * log 2 * zeta3 - 216 * log 2 * Li 4 (1 / 2) - 93 / 80 * π ^ 4 + 7 * π ^ 2 *
      zeta3 - 51 / 2 * π ^ 2 - 48 * zeta3 + 2055 / 8 * zeta5 + 126 * Li 4 (1 / 2) - 288 * Li 5
      (1 / 2) := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk4,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp,
    hpl_zero_one_at_one, hpl_zero_one_negOne_at_one, hpl_zero_one_negOne_negOne_at_one,
    hpl_zero_zero_one_at_one, hpl_zero_zero_one_negOne_at_one,
    hpl_zero_zero_one_negOne_negOne_at_one, hpl_zero_zero_one_negOne_one_at_one,
    hpl_zero_zero_one_negOne_zero_at_one, hpl_zero_zero_one_one_at_one,
    hpl_zero_zero_one_one_negOne_at_one, hpl_zero_zero_one_one_one_at_one,
    hpl_zero_zero_one_one_zero_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_zero_one_zero_negOne_at_one, hpl_zero_zero_one_zero_one_at_one,
    hpl_zero_zero_one_zero_zero_at_one, hpl_zero_zero_zero_negOne_at_one,
    hpl_zero_zero_zero_negOne_one_at_one, hpl_zero_zero_zero_one_at_one,
    hpl_zero_zero_zero_one_negOne_at_one, hpl_zero_zero_zero_one_one_at_one,
    hpl_zero_zero_zero_one_zero_at_one, hpl_zero_zero_zero_zero_one_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk5 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk5) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk5,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk5 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk5) x =
      63 / 10 * log 2 ^ 5 + 19 / 4 * log 2 ^ 4 - 11 / 2 * log 2 ^ 3 * π ^ 2 + 19 / 8 * log 2 ^ 2
      * π ^ 2 + 24 * log 2 ^ 2 * zeta3 + 431 / 60 * log 2 * π ^ 4 - 627 / 8 * log 2 * zeta3 +
      396 * log 2 * Li 4 (1 / 2) - 223 / 160 * π ^ 4 - 33 / 2 * π ^ 2 * zeta3 + 72 * zeta3 -
      2205 / 2 * zeta5 + 114 * Li 4 (1 / 2) + 1224 * Li 5 (1 / 2) := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk5,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp,
    hpl_zero_one_negOne_negOne_negOne_at_one, hpl_zero_one_negOne_negOne_one_at_one,
    hpl_zero_one_negOne_negOne_zero_at_one, hpl_zero_one_negOne_one_at_one,
    hpl_zero_one_negOne_one_negOne_at_one, hpl_zero_one_negOne_one_one_at_one,
    hpl_zero_one_negOne_one_zero_at_one, hpl_zero_one_negOne_zero_at_one,
    hpl_zero_one_negOne_zero_negOne_at_one, hpl_zero_one_negOne_zero_one_at_one,
    hpl_zero_one_negOne_zero_zero_at_one, hpl_zero_one_one_at_one,
    hpl_zero_one_one_negOne_at_one, hpl_zero_one_zero_at_one, hpl_zero_one_zero_negOne_at_one,
    hpl_zero_one_zero_negOne_negOne_at_one, hpl_zero_one_zero_negOne_one_at_one,
    hpl_zero_one_zero_negOne_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_one_zero_one_negOne_at_one, hpl_zero_one_zero_one_one_at_one,
    hpl_zero_one_zero_one_zero_at_one, hpl_zero_one_zero_zero_at_one,
    hpl_zero_one_zero_zero_negOne_at_one, hpl_zero_one_zero_zero_one_at_one,
    hpl_zero_one_zero_zero_zero_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk6 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk6) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk6,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk6 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk6) x =
      -2 * log 2 ^ 5 - 15 / 2 * log 2 ^ 4 * (-log (1 - x)) - 27 / 4 * log 2 ^ 4 + 19 / 6 * log 2
      ^ 3 * π ^ 2 - 9 * log 2 ^ 3 * (-log (1 - x)) - 3 * log 2 ^ 3 + 21 / 2 * log 2 ^ 2 * π ^ 2
      * (-log (1 - x)) + 9 / 4 * log 2 ^ 2 * π ^ 2 - 3 / 2 * log 2 ^ 2 * zeta3 + 12 * log 2 ^ 2
      * (-log (1 - x)) + 12 * log 2 ^ 2 - 827 / 120 * log 2 * π ^ 4 + log 2 * π ^ 2 - 297 / 2 *
      log 2 * zeta3 * (-log (1 - x)) - 204 * log 2 * Li 4 (1 / 2) - 48 * log 2 * (-log (1 - x))
      + 29 / 20 * π ^ 4 * (-log (1 - x)) - 223 / 240 * π ^ 4 + 67 / 4 * π ^ 2 * zeta3 - 2 * π ^
      2 + 27 / 4 * zeta3 * (-log (1 - x)) - 9 / 4 * zeta3 + 12159 / 16 * zeta5 - 144 * Li 4 (1 /
      2) * (-log (1 - x)) - 888 * Li 5 (1 / 2) + 66 * (-log (1 - x)) := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk6,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_negOne_at_one,
    hpl_negOne_negOne_negOne_one_at_one, hpl_negOne_negOne_negOne_one_one_at_one,
    hpl_negOne_negOne_one_at_one, hpl_negOne_negOne_one_negOne_at_one,
    hpl_negOne_negOne_one_negOne_one_at_one, hpl_negOne_negOne_one_one_at_one,
    hpl_negOne_negOne_one_one_negOne_at_one, hpl_negOne_negOne_one_one_one_at_one,
    hpl_negOne_negOne_one_one_zero_at_one, hpl_negOne_negOne_one_zero_at_one,
    hpl_negOne_negOne_one_zero_one_at_one, hpl_negOne_negOne_zero_at_one,
    hpl_negOne_negOne_zero_one_at_one, hpl_negOne_negOne_zero_one_one_at_one,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one, hpl_negOne_one_negOne_negOne_at_one,
    hpl_negOne_one_negOne_negOne_one_at_one, hpl_negOne_one_negOne_one_at_one,
    hpl_negOne_one_negOne_one_negOne_at_one, hpl_negOne_one_negOne_one_one_at_one,
    hpl_negOne_one_negOne_one_zero_at_one, hpl_negOne_one_negOne_zero_at_one,
    hpl_negOne_one_negOne_zero_one_at_one, hpl_negOne_one_zero_at_one, hpl_negOne_zero_at_one,
    hpl_negOne_zero_one_at_one, hpl_zero_one_one_negOne_at_one,
    hpl_zero_one_one_negOne_negOne_at_one, hpl_zero_one_one_negOne_one_at_one,
    hpl_zero_one_one_negOne_zero_at_one, hpl_zero_one_one_one_at_one,
    hpl_zero_one_one_one_negOne_at_one, hpl_zero_one_one_one_zero_at_one,
    hpl_zero_one_one_zero_at_one, hpl_zero_one_one_zero_negOne_at_one,
    hpl_zero_one_one_zero_one_at_one, hpl_zero_one_one_zero_zero_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk7 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk7) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk7,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk7 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk7) x =
      -13 / 2 * log 2 ^ 5 + 1 / 2 * log 2 ^ 4 * (-log (1 - x)) - 21 / 4 * log 2 ^ 4 + 25 / 6 *
      log 2 ^ 3 * π ^ 2 + 9 * log 2 ^ 3 * (-log (1 - x)) + 12 * log 2 ^ 3 - 11 / 2 * log 2 ^ 2 *
      π ^ 2 * (-log (1 - x)) + 15 / 4 * log 2 ^ 2 * π ^ 2 - 159 / 2 * log 2 ^ 2 * zeta3 + 18 *
      log 2 ^ 2 * (-log (1 - x)) + 47 / 60 * log 2 * π ^ 4 - 25 / 4 * log 2 * π ^ 2 * (-log (1 -
      x)) - 25 / 2 * log 2 * π ^ 2 + 201 / 2 * log 2 * zeta3 * (-log (1 - x)) - 597 / 8 * log 2
      * zeta3 - 108 * log 2 * Li 4 (1 / 2) - 13 / 12 * π ^ 4 * (-log (1 - x)) + 71 / 80 * π ^ 4
      + π ^ 2 * zeta3 - 7 / 2 * π ^ 2 * (-log (1 - x)) + 12 * π ^ 2 + 63 * zeta3 * (-log (1 -
      x)) + 291 / 4 * zeta3 + 801 / 16 * zeta5 - 36 * Li 4 (1 / 2) * (-log (1 - x)) - 270 * Li 4
      (1 / 2) + 384 * Li 5 (1 / 2) := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk7,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one, hpl_negOne_one_negOne_negOne_at_one,
    hpl_negOne_one_negOne_negOne_one_at_one, hpl_negOne_one_negOne_one_at_one,
    hpl_negOne_one_negOne_one_negOne_at_one, hpl_negOne_one_negOne_one_one_at_one,
    hpl_negOne_one_negOne_one_zero_at_one, hpl_negOne_one_negOne_zero_at_one,
    hpl_negOne_one_negOne_zero_one_at_one, hpl_negOne_one_one_at_one,
    hpl_negOne_one_one_negOne_at_one, hpl_negOne_one_one_negOne_negOne_at_one,
    hpl_negOne_one_one_negOne_one_at_one, hpl_negOne_one_one_negOne_zero_at_one,
    hpl_negOne_one_one_one_at_one, hpl_negOne_one_one_one_negOne_at_one,
    hpl_negOne_one_one_one_one_at_one, hpl_negOne_one_one_one_zero_at_one,
    hpl_negOne_one_one_zero_at_one, hpl_negOne_one_one_zero_negOne_at_one,
    hpl_negOne_one_one_zero_one_at_one, hpl_negOne_one_one_zero_zero_at_one,
    hpl_negOne_one_zero_at_one, hpl_negOne_one_zero_negOne_at_one,
    hpl_negOne_one_zero_negOne_one_at_one, hpl_negOne_one_zero_one_at_one,
    hpl_negOne_one_zero_one_negOne_at_one, hpl_negOne_one_zero_one_one_at_one,
    hpl_negOne_one_zero_one_zero_at_one, hpl_negOne_one_zero_zero_at_one,
    hpl_negOne_one_zero_zero_one_at_one, hpl_negOne_zero_at_one, hpl_negOne_zero_negOne_at_one,
    hpl_negOne_zero_negOne_one_at_one, hpl_negOne_zero_negOne_one_one_at_one,
    hpl_negOne_zero_one_at_one, hpl_negOne_zero_one_negOne_at_one,
    hpl_negOne_zero_one_negOne_one_at_one, hpl_negOne_zero_one_one_at_one,
    hpl_negOne_zero_one_one_negOne_at_one, hpl_negOne_zero_one_one_one_at_one,
    hpl_negOne_zero_one_one_zero_at_one, hpl_negOne_zero_one_zero_at_one,
    hpl_negOne_zero_one_zero_one_at_one, hpl_negOne_zero_zero_at_one,
    hpl_negOne_zero_zero_one_at_one, hpl_negOne_zero_zero_one_one_at_one, hpl_zero_at_one,
    hpl_zero_negOne_at_one, hpl_zero_negOne_one_at_one, hpl_zero_one_at_one,
    hpl_zero_one_negOne_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk8 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk8) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk8,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk8 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk8) x =
      -17 / 10 * log 2 ^ 5 - log 2 ^ 4 * (-log (1 - x)) + 3 / 2 * log 2 ^ 4 + 3 / 2 * log 2 ^ 3
      * π ^ 2 - 1 / 2 * log 2 ^ 2 * π ^ 2 * (-log (1 - x)) - 3 / 2 * log 2 ^ 2 * π ^ 2 - 15 *
      log 2 ^ 2 * zeta3 + 71 / 120 * log 2 * π ^ 4 - 11 / 4 * log 2 * π ^ 2 * (-log (1 - x)) +
      15 / 2 * log 2 * zeta3 * (-log (1 - x)) + 525 / 8 * log 2 * zeta3 - 48 * log 2 * Li 4 (1 /
      2) + 1 / 15 * π ^ 4 * (-log (1 - x)) - 9 / 40 * π ^ 4 - 9 / 2 * π ^ 2 * zeta3 + 25 / 2 * π
      ^ 2 * (-log (1 - x)) + 27 / 4 * zeta3 * (-log (1 - x)) - 471 / 4 * zeta3 - 45 / 4 * zeta5
      - 24 * Li 4 (1 / 2) * (-log (1 - x)) + 36 * Li 4 (1 / 2) - 36 * Li 5 (1 / 2) := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk8,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp,
    hpl_zero_negOne_at_one, hpl_zero_negOne_negOne_at_one, hpl_zero_negOne_negOne_one_at_one,
    hpl_zero_negOne_negOne_one_one_at_one, hpl_zero_negOne_one_at_one,
    hpl_zero_negOne_one_negOne_at_one, hpl_zero_negOne_one_negOne_one_at_one,
    hpl_zero_negOne_one_one_at_one, hpl_zero_negOne_one_one_negOne_at_one,
    hpl_zero_negOne_one_one_one_at_one, hpl_zero_negOne_one_one_zero_at_one,
    hpl_zero_negOne_one_zero_at_one, hpl_zero_negOne_one_zero_one_at_one,
    hpl_zero_negOne_zero_at_one, hpl_zero_negOne_zero_one_at_one,
    hpl_zero_negOne_zero_one_one_at_one, hpl_zero_one_at_one, hpl_zero_one_negOne_at_one,
    hpl_zero_one_negOne_negOne_at_one, hpl_zero_one_negOne_negOne_one_at_one,
    hpl_zero_one_negOne_one_at_one, hpl_zero_one_negOne_one_negOne_at_one,
    hpl_zero_one_negOne_one_one_at_one, hpl_zero_one_negOne_one_zero_at_one,
    hpl_zero_one_negOne_zero_at_one, hpl_zero_one_negOne_zero_one_at_one,
    hpl_zero_one_one_at_one, hpl_zero_one_one_negOne_at_one,
    hpl_zero_one_one_negOne_negOne_at_one, hpl_zero_one_one_negOne_one_at_one,
    hpl_zero_one_one_negOne_zero_at_one, hpl_zero_one_one_zero_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_zero_negOne_at_one, hpl_zero_one_zero_negOne_one_at_one,
    hpl_zero_one_zero_one_at_one, hpl_zero_one_zero_one_negOne_at_one,
    hpl_zero_one_zero_one_one_at_one, hpl_zero_one_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_one_at_one, hpl_zero_zero_at_one, hpl_zero_zero_negOne_at_one,
    hpl_zero_zero_negOne_one_at_one, hpl_zero_zero_negOne_one_one_at_one,
    hpl_zero_zero_one_at_one, hpl_zero_zero_one_negOne_at_one,
    hpl_zero_zero_one_negOne_one_at_one, hpl_zero_zero_one_one_at_one,
    hpl_zero_zero_one_one_negOne_at_one, hpl_zero_zero_one_one_one_at_one,
    hpl_zero_zero_one_one_zero_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_zero_one_zero_one_at_one, hpl_zero_zero_zero_one_at_one,
    hpl_zero_zero_zero_one_one_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk9 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk9) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk9,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk9 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk9) x =
      14 * log 2 ^ 5 + 45 / 2 * log 2 ^ 4 * (-log (1 - x)) + 6 * log 2 ^ 4 - 38 / 3 * log 2 ^ 3
      * π ^ 2 + 2 * log 2 ^ 3 * (-log (1 - x)) ^ 2 - 9 * log 2 ^ 3 * (-log (1 - x)) - 6 * log 2
      ^ 3 - 13 * log 2 ^ 2 * π ^ 2 * (-log (1 - x)) - 3 * log 2 ^ 2 * π ^ 2 + 747 / 4 * log 2 ^
      2 * zeta3 - 27 / 2 * log 2 ^ 2 * (-log (1 - x)) ^ 2 - 18 * log 2 ^ 2 * (-log (1 - x)) - 28
      / 15 * log 2 * π ^ 4 + 11 / 2 * log 2 * π ^ 2 * (-log (1 - x)) ^ 2 + 29 / 2 * log 2 * π ^
      2 * (-log (1 - x)) + 3 * log 2 * π ^ 2 + 162 * log 2 * zeta3 * (-log (1 - x)) + 57 / 4 *
      log 2 * zeta3 + 264 * log 2 * Li 4 (1 / 2) + 18 * log 2 * (-log (1 - x)) ^ 2 - 7 / 40 * π
      ^ 4 * (-log (1 - x)) + 29 / 20 * π ^ 4 - 145 / 8 * π ^ 2 * zeta3 + 3 * π ^ 2 * (-log (1 -
      x)) ^ 2 - 7 * π ^ 2 * (-log (1 - x)) - 66 * zeta3 * (-log (1 - x)) ^ 2 - 171 * zeta3 *
      (-log (1 - x)) + 57 / 2 * zeta3 - 3321 / 8 * zeta5 + 540 * Li 4 (1 / 2) * (-log (1 - x)) +
      216 * Li 4 (1 / 2) - 336 * Li 5 (1 / 2) - 30 * (-log (1 - x)) ^ 2 := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk9,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_negOne_at_one,
    hpl_negOne_negOne_negOne_one_at_one, hpl_negOne_negOne_negOne_one_one_at_one,
    hpl_negOne_negOne_one_at_one, hpl_negOne_negOne_one_negOne_at_one,
    hpl_negOne_negOne_one_negOne_one_at_one, hpl_negOne_negOne_one_one_at_one,
    hpl_negOne_negOne_one_one_negOne_at_one, hpl_negOne_negOne_one_one_one_at_one,
    hpl_negOne_negOne_one_one_zero_at_one, hpl_negOne_negOne_one_zero_at_one,
    hpl_negOne_negOne_one_zero_one_at_one, hpl_negOne_negOne_zero_at_one,
    hpl_negOne_negOne_zero_one_at_one, hpl_negOne_negOne_zero_one_one_at_one,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one, hpl_negOne_one_negOne_negOne_at_one,
    hpl_negOne_one_negOne_negOne_one_at_one, hpl_negOne_one_negOne_one_at_one,
    hpl_negOne_one_negOne_one_negOne_at_one, hpl_negOne_one_negOne_one_one_at_one,
    hpl_negOne_one_negOne_one_zero_at_one, hpl_negOne_one_negOne_zero_at_one,
    hpl_negOne_one_negOne_zero_one_at_one, hpl_negOne_one_one_at_one,
    hpl_negOne_one_one_negOne_at_one, hpl_negOne_one_one_negOne_negOne_at_one,
    hpl_negOne_one_one_negOne_one_at_one, hpl_negOne_one_one_negOne_zero_at_one,
    hpl_negOne_one_one_one_at_one, hpl_negOne_one_one_one_negOne_at_one,
    hpl_negOne_one_one_one_one_at_one, hpl_negOne_one_one_one_zero_at_one,
    hpl_negOne_one_one_zero_at_one, hpl_negOne_one_one_zero_negOne_at_one,
    hpl_negOne_one_one_zero_one_at_one, hpl_negOne_one_one_zero_zero_at_one,
    hpl_negOne_one_zero_at_one, hpl_negOne_one_zero_negOne_at_one,
    hpl_negOne_one_zero_negOne_one_at_one, hpl_negOne_one_zero_one_at_one,
    hpl_negOne_one_zero_one_negOne_at_one, hpl_negOne_one_zero_one_one_at_one,
    hpl_negOne_one_zero_one_zero_at_one, hpl_negOne_one_zero_zero_at_one,
    hpl_negOne_one_zero_zero_one_at_one, hpl_negOne_zero_at_one, hpl_negOne_zero_negOne_at_one,
    hpl_negOne_zero_negOne_one_at_one, hpl_negOne_zero_negOne_one_one_at_one,
    hpl_negOne_zero_one_at_one, hpl_negOne_zero_one_negOne_at_one,
    hpl_negOne_zero_one_negOne_one_at_one, hpl_negOne_zero_one_one_at_one,
    hpl_negOne_zero_one_one_negOne_at_one, hpl_negOne_zero_one_one_one_at_one,
    hpl_negOne_zero_one_one_zero_at_one, hpl_negOne_zero_one_zero_at_one,
    hpl_negOne_zero_one_zero_one_at_one, hpl_negOne_zero_zero_at_one,
    hpl_negOne_zero_zero_one_at_one, hpl_negOne_zero_zero_one_one_at_one, hpl_zero_at_one,
    hpl_zero_one_at_one, hpl_zero_one_one_at_one, hpl_zero_one_one_negOne_at_one,
    hpl_zero_one_one_negOne_one_at_one, hpl_zero_one_one_one_at_one,
    hpl_zero_one_one_one_negOne_at_one, hpl_zero_one_one_one_one_at_one,
    hpl_zero_one_one_one_zero_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_zero_negOne_at_one, hpl_zero_one_one_zero_one_at_one,
    hpl_zero_one_one_zero_zero_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_zero_negOne_at_one, hpl_zero_one_zero_negOne_one_at_one,
    hpl_zero_one_zero_one_at_one, hpl_zero_one_zero_one_negOne_at_one,
    hpl_zero_one_zero_one_one_at_one, hpl_zero_one_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_zero_one_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadFace3LeftChunk10 (x : ℝ) :
    i12HSBadHplLeftReg (i12HSBadLeftRegular i12HSBadFacePrimitive3Chunk10) x =
      0 := by
  simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive3Chunk10,
    I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]

private theorem i12HSBadFace3RightChunk10 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplRightReg (i12HSBadRightRegular i12HSBadFacePrimitive3Chunk10) x =
      -61 / 10 * log 2 ^ 5 - 29 / 2 * log 2 ^ 4 * (-log (1 - x)) - 3 / 4 * log 2 ^ 4 + 31 / 6 *
      log 2 ^ 3 * π ^ 2 - 2 * log 2 ^ 3 * (-log (1 - x)) ^ 2 + 9 * log 2 ^ 3 * (-log (1 - x)) +
      17 / 2 * log 2 ^ 2 * π ^ 2 * (-log (1 - x)) + 3 / 4 * log 2 ^ 2 * π ^ 2 - 363 / 4 * log 2
      ^ 2 * zeta3 + 27 / 2 * log 2 ^ 2 * (-log (1 - x)) ^ 2 + 25 / 24 * log 2 * π ^ 4 - 11 / 2 *
      log 2 * π ^ 2 * (-log (1 - x)) ^ 2 - 11 / 2 * log 2 * π ^ 2 * (-log (1 - x)) - 243 / 2 *
      log 2 * zeta3 * (-log (1 - x)) - 39 / 4 * log 2 * zeta3 - 108 * log 2 * Li 4 (1 / 2) - 31
      / 120 * π ^ 4 * (-log (1 - x)) - 87 / 80 * π ^ 4 + 123 / 8 * π ^ 2 * zeta3 - 3 * π ^ 2 *
      (-log (1 - x)) ^ 2 - 2 * π ^ 2 * (-log (1 - x)) + 66 * zeta3 * (-log (1 - x)) ^ 2 + 189 /
      2 * zeta3 * (-log (1 - x)) + 12 * zeta3 + 1833 / 8 * zeta5 - 336 * Li 4 (1 / 2) * (-log (1
      - x)) - 72 * Li 4 (1 / 2) + 192 * Li 5 (1 / 2) + 7 * (-log (1 - x)) ^ 3 := by
  simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive3Chunk10,
    I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_one_at_one,
    hpl_negOne_negOne_one_one_at_one, hpl_negOne_negOne_one_one_one_at_one,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one, hpl_negOne_one_negOne_one_at_one,
    hpl_negOne_one_negOne_one_one_at_one, hpl_negOne_one_one_at_one,
    hpl_negOne_one_one_negOne_at_one, hpl_negOne_one_one_negOne_one_at_one,
    hpl_negOne_one_one_one_at_one, hpl_negOne_one_one_one_negOne_at_one,
    hpl_negOne_one_one_one_one_at_one, hpl_negOne_one_one_one_zero_at_one,
    hpl_negOne_one_one_zero_at_one, hpl_negOne_one_one_zero_one_at_one,
    hpl_negOne_one_zero_at_one, hpl_negOne_one_zero_one_at_one,
    hpl_negOne_one_zero_one_one_at_one, hpl_negOne_zero_at_one, hpl_negOne_zero_one_at_one,
    hpl_negOne_zero_one_one_at_one, hpl_negOne_zero_one_one_one_at_one, hpl_zero_at_one,
    hpl_zero_negOne_at_one, hpl_zero_negOne_negOne_at_one, hpl_zero_negOne_negOne_one_at_one,
    hpl_zero_negOne_negOne_one_one_at_one, hpl_zero_negOne_one_at_one,
    hpl_zero_negOne_one_negOne_at_one, hpl_zero_negOne_one_negOne_one_at_one,
    hpl_zero_negOne_one_one_at_one, hpl_zero_negOne_one_one_negOne_at_one,
    hpl_zero_negOne_one_one_one_at_one, hpl_zero_negOne_one_one_zero_at_one,
    hpl_zero_negOne_one_zero_at_one, hpl_zero_negOne_one_zero_one_at_one,
    hpl_zero_negOne_zero_at_one, hpl_zero_negOne_zero_one_at_one,
    hpl_zero_negOne_zero_one_one_at_one, hpl_zero_one_at_one, hpl_zero_one_negOne_at_one,
    hpl_zero_one_negOne_negOne_at_one, hpl_zero_one_negOne_negOne_one_at_one,
    hpl_zero_one_negOne_one_at_one, hpl_zero_one_negOne_one_negOne_at_one,
    hpl_zero_one_negOne_one_one_at_one, hpl_zero_one_negOne_one_zero_at_one,
    hpl_zero_one_negOne_zero_at_one, hpl_zero_one_negOne_zero_one_at_one,
    hpl_zero_one_one_at_one, hpl_zero_one_one_negOne_at_one,
    hpl_zero_one_one_negOne_negOne_at_one, hpl_zero_one_one_negOne_one_at_one,
    hpl_zero_one_one_negOne_zero_at_one, hpl_zero_one_one_one_at_one,
    hpl_zero_one_one_one_negOne_at_one, hpl_zero_one_one_one_one_at_one,
    hpl_zero_one_one_one_zero_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_zero_negOne_at_one, hpl_zero_one_one_zero_one_at_one,
    hpl_zero_one_one_zero_zero_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_zero_negOne_at_one, hpl_zero_one_zero_negOne_one_at_one,
    hpl_zero_one_zero_one_at_one, hpl_zero_one_zero_one_negOne_at_one,
    hpl_zero_one_zero_one_one_at_one, hpl_zero_one_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_zero_one_at_one, hpl_zero_zero_at_one,
    hpl_zero_zero_negOne_at_one, hpl_zero_zero_negOne_one_at_one,
    hpl_zero_zero_negOne_one_one_at_one, hpl_zero_zero_one_at_one,
    hpl_zero_zero_one_negOne_at_one, hpl_zero_zero_one_negOne_one_at_one,
    hpl_zero_zero_one_one_at_one, hpl_zero_zero_one_one_negOne_at_one,
    hpl_zero_zero_one_one_one_at_one, hpl_zero_zero_one_one_zero_at_one,
    hpl_zero_zero_one_zero_at_one, hpl_zero_zero_one_zero_one_at_one, hpl_zero_zero_zero_at_one,
    hpl_zero_zero_zero_one_at_one, hpl_zero_zero_zero_one_one_at_one, hpl_one hx]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

/-- Left endpoint of the order-3 face primitive. -/
theorem tendsto_i12HSBadFacePrimitive3_left :
    Tendsto (i12HSBadHplEval i12HSBadFacePrimitive3Terms) (𝓝[>] 0)
      (𝓝 (-6 * log 2 ^ 3 + 24 * log 2 ^ 2 - 132 * log 2)) := by
  apply i12HSBad_left_endpoint _ i12HSBadFaceLeftPole3
  · decide +kernel
  · exact fun _ hx => i12HSBadFaceLeftPole3_eval hx
  · intro x
    simp only [i12HSBadFacePrimitive3Terms, i12HSBadFace3LeftReg_append]
    rw [i12HSBadFace3LeftChunk0]
    rw [i12HSBadFace3LeftChunk1]
    rw [i12HSBadFace3LeftChunk2]
    rw [i12HSBadFace3LeftChunk3]
    rw [i12HSBadFace3LeftChunk4]
    rw [i12HSBadFace3LeftChunk5]
    rw [i12HSBadFace3LeftChunk6]
    rw [i12HSBadFace3LeftChunk7]
    rw [i12HSBadFace3LeftChunk8]
    rw [i12HSBadFace3LeftChunk9]
    rw [i12HSBadFace3LeftChunk10]
    ring

/-- Right endpoint of the order-3 face primitive. -/
theorem tendsto_i12HSBadFacePrimitive3_right :
    Tendsto (i12HSBadHplEval i12HSBadFacePrimitive3Terms) (𝓝[<] 1)
      (𝓝 (log 2 ^ 5 / 2 - 2 * log 2 ^ 4 + 5 / 6 * log 2 ^ 3 * π ^ 2 + 2 * log 2 ^ 3 -
        15 / 8 * log 2 ^ 2 * π ^ 2 + 3 / 2 * log 2 ^ 2 * zeta3 - 6 * log 2 ^ 2 +
        5 / 24 * log 2 * π ^ 4 + 13 / 2 * log 2 * π ^ 2 - 27 / 4 * log 2 * zeta3 -
        114 * log 2 - 53 / 96 * π ^ 4 + 17 / 4 * π ^ 2 * zeta3 - 45 / 4 * π ^ 2 -
        651 / 4 * zeta5 + 57 / 2 * zeta3 + 66)) := by
  apply i12HSBad_right_endpoint _ i12HSBadFaceRightPole3
  · decide +kernel
  · exact fun _ hx => i12HSBadFaceRightPole3_eval hx
  · intro x hx
    simp only [i12HSBadFacePrimitive3Terms, i12HSBadFace3RightReg_append]
    rw [i12HSBadFace3RightChunk0 hx]
    rw [i12HSBadFace3RightChunk1 hx]
    rw [i12HSBadFace3RightChunk2 hx]
    rw [i12HSBadFace3RightChunk3 hx]
    rw [i12HSBadFace3RightChunk4 hx]
    rw [i12HSBadFace3RightChunk5 hx]
    rw [i12HSBadFace3RightChunk6 hx]
    rw [i12HSBadFace3RightChunk7 hx]
    rw [i12HSBadFace3RightChunk8 hx]
    rw [i12HSBadFace3RightChunk9 hx]
    rw [i12HSBadFace3RightChunk10 hx]
    simp [i12HSBadFaceRightPole3, I12HSBadFacePoleTerm.linear, i12HSBadFacePoleLinear]
    ring

end QED.ThreeLoopD
