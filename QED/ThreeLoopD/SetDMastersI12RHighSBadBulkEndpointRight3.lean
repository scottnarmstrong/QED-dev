/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkEndpointModel
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrimitive3Data
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.HPLValues3
import QED.Polylog.HPLLowWeight
import QED.Polylog.LiHalf

/-!
# Set (d), master I₁₂: right limit of the order-3 bulk primitive

The partial fractions use the finite HPL endpoint expansions. The
Laurent and logarithmic terms cancel in the sum.
-/

public section

open Set Real Filter QED.Polylog QED.Polylog.HPL
open scoped Topology

namespace QED.ThreeLoopD

open Letter

private theorem i12HSBadBulk3_zShift_append (s : ℤ)
    (xs ys : List I12HSBadPowerLogTerm) (t : ℝ) :
    i12HSBadPowerLogEval_zShift s (xs ++ ys) t =
      i12HSBadPowerLogEval_zShift s xs t + i12HSBadPowerLogEval_zShift s ys t := by
  simp [i12HSBadPowerLogEval_zShift]

private theorem i12HSBadBulk3_zShift_logScale (s : ℤ) (c : ℝ) (k : ℕ)
    (xs : List I12HSBadPowerLogTerm) (t : ℝ) :
    i12HSBadPowerLogEval_zShift s (xs.map (I12HSBadPowerLogTerm.logScale c k)) t =
      c * log t ^ k * i12HSBadPowerLogEval_zShift s xs t := by
  induction xs with
  | nil => simp [i12HSBadPowerLogEval_zShift]
  | cons m ms ih =>
    simp only [i12HSBadPowerLogEval_zShift, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [I12HSBadPowerLogTerm.logScale, pow_add]
    ring

private theorem i12HSBadBulk3_zShift_rightShuffle (s : ℤ)
    (F : List Letter → List I12HSBadPowerLogTerm) (rs : List (ℚ × ℕ × List Letter)) (t : ℝ) :
    i12HSBadPowerLogEval_zShift s (i12HSBadHplRightShuffle F rs) t =
      (rs.map fun p => ((p.1 : ℝ) * (-1) ^ p.2.1) * log t ^ p.2.1 *
        i12HSBadPowerLogEval_zShift s (F p.2.2) t).sum := by
  induction rs with
  | nil => simp [i12HSBadHplRightShuffle, i12HSBadPowerLogEval_zShift]
  | cons p rs ih =>
    have he : i12HSBadHplRightShuffle F (p :: rs) =
        (F p.2.2).map (I12HSBadPowerLogTerm.logScale ((p.1 : ℝ) * (-1) ^ p.2.1) p.2.1) ++
          i12HSBadHplRightShuffle F rs := by simp [i12HSBadHplRightShuffle]
    rw [he, i12HSBadBulk3_zShift_append, i12HSBadBulk3_zShift_logScale, ih]
    rfl

private theorem i12HSBadBulk3RightSeries111 (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-1) (i12HSBadHplRightSeries 1 [one, one]) t =
      1 / 2 * log t ^ 2 * t ^ (-1 : ℤ) := by
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightSeries, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle,
    ]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries111m (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-1) (i12HSBadHplRightSeries 1 [one, one, negOne]) t =
      1 / 6 * log 2 ^ 3 * t ^ (-1 : ℤ) - 1 / 2 * log 2 ^ 2 * log t * t ^ (-1 : ℤ) - 1 / 12 * log
      2 * π ^ 2 * t ^ (-1 : ℤ) + 1 / 2 * log 2 * log t ^ 2 * t ^ (-1 : ℤ) + 1 / 12 * π ^ 2 * log
      t * t ^ (-1 : ℤ) + 7 / 8 * zeta3 * t ^ (-1 : ℤ) - 1 / 2 := by
  simp only [i12HSBadHplRightSeries, i12HSBadBulk3_zShift_rightShuffle,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    List.map_cons, List.map_nil]
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt, i12HSBadPowerLogIntPos, I12HSBadPowerLogTerm.shift,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    hpl_negOne_at_one, hpl_negOne_one_at_one, hpl_negOne_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries21011 (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-2) (i12HSBadHplRightSeries 2 [one, zero, one, one]) t =
      -1 / 30 * π ^ 4 * t ^ (-2 : ℤ) - zeta3 * log t * t ^ (-2 : ℤ) + 1 / 2 * log t ^ 2 * t ^
      (-1 : ℤ) - 2 * log t * t ^ (-1 : ℤ) + 3 * t ^ (-1 : ℤ) + 1 / 8 * log t ^ 2 - 1 / 4 * log t
      + 3 / 16 := by
  simp only [i12HSBadHplRightSeries, i12HSBadBulk3_zShift_rightShuffle,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    List.map_cons, List.map_nil]
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt, i12HSBadPowerLogIntPos, I12HSBadPowerLogTerm.shift,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    splitOnes, regExpand, insertOne, shuffle,
    hpl_zero_one_one_at_one, hpl_zero_one_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries211 (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-2) (i12HSBadHplRightSeries 2 [one, one]) t =
      1 / 2 * log t ^ 2 * t ^ (-2 : ℤ) := by
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightSeries, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle,
    ]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries211m (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-2) (i12HSBadHplRightSeries 2 [one, one, negOne]) t =
      1 / 6 * log 2 ^ 3 * t ^ (-2 : ℤ) - 1 / 2 * log 2 ^ 2 * log t * t ^ (-2 : ℤ) - 1 / 12 * log
      2 * π ^ 2 * t ^ (-2 : ℤ) + 1 / 2 * log 2 * log t ^ 2 * t ^ (-2 : ℤ) + 1 / 12 * π ^ 2 * log
      t * t ^ (-2 : ℤ) + 7 / 8 * zeta3 * t ^ (-2 : ℤ) - 1 / 2 * t ^ (-1 : ℤ) - 1 / 32 := by
  simp only [i12HSBadHplRightSeries, i12HSBadBulk3_zShift_rightShuffle,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    List.map_cons, List.map_nil]
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt, i12HSBadPowerLogIntPos, I12HSBadPowerLogTerm.shift,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    hpl_negOne_at_one, hpl_negOne_one_at_one, hpl_negOne_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries211mm (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-2) (i12HSBadHplRightSeries 2 [one, one, negOne, negOne]) t =
      1 / 8 * log 2 ^ 4 * t ^ (-2 : ℤ) - 1 / 3 * log 2 ^ 3 * log t * t ^ (-2 : ℤ) - 1 / 12 * log
      2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) + 1 / 4 * log 2 ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) + 1 / 12 * log
      2 * π ^ 2 * log t * t ^ (-2 : ℤ) + log 2 * zeta3 * t ^ (-2 : ℤ) - 1 / 720 * π ^ 4 * t ^
      (-2 : ℤ) - 1 / 8 * zeta3 * log t * t ^ (-2 : ℤ) - 1 / 2 * log 2 * t ^ (-1 : ℤ) - 1 / 32 *
      log 2 + 1 / 32 := by
  simp only [i12HSBadHplRightSeries, i12HSBadBulk3_zShift_rightShuffle,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    List.map_cons, List.map_nil]
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt, i12HSBadPowerLogIntPos, I12HSBadPowerLogTerm.shift,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_one_at_one,
    hpl_negOne_negOne_one_one_at_one, hpl_negOne_one_negOne_at_one,
    hpl_negOne_one_negOne_one_at_one, hpl_negOne_one_one_negOne_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries211m0 (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-2) (i12HSBadHplRightSeries 2 [one, one, negOne, zero]) t =
      -1 / 8 * log 2 ^ 4 * t ^ (-2 : ℤ) + 1 / 4 * log 2 * π ^ 2 * log t * t ^ (-2 : ℤ) + 11 /
      720 * π ^ 4 * t ^ (-2 : ℤ) - 1 / 24 * π ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) - 13 / 8 * zeta3 *
      log t * t ^ (-2 : ℤ) - 3 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) + 1 / 16 := by
  simp only [i12HSBadHplRightSeries, i12HSBadBulk3_zShift_rightShuffle,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    List.map_cons, List.map_nil]
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt, i12HSBadPowerLogIntPos, I12HSBadPowerLogTerm.shift,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    hpl_negOne_one_one_zero_at_one, hpl_negOne_one_zero_at_one, hpl_negOne_one_zero_one_at_one,
    hpl_negOne_zero_at_one, hpl_negOne_zero_one_at_one, hpl_negOne_zero_one_one_at_one,
    hpl_zero_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries211m1 (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-2) (i12HSBadHplRightSeries 2 [one, one, negOne, one]) t =
      1 / 3 * log 2 ^ 3 * log t * t ^ (-2 : ℤ) - 1 / 4 * log 2 ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) -
      1 / 6 * log 2 * π ^ 2 * log t * t ^ (-2 : ℤ) + 1 / 24 * π ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) +
      7 / 4 * zeta3 * log t * t ^ (-2 : ℤ) + 3 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) + 1 / 2 * log t *
      t ^ (-1 : ℤ) - 3 / 2 * t ^ (-1 : ℤ) + 1 / 32 * log t - 3 / 64 := by
  simp only [i12HSBadHplRightSeries, i12HSBadBulk3_zShift_rightShuffle,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    List.map_cons, List.map_nil]
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt, i12HSBadPowerLogIntPos, I12HSBadPowerLogTerm.shift,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    hpl_negOne_one_at_one, hpl_negOne_one_one_at_one, hpl_negOne_one_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries2110m (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-2) (i12HSBadHplRightSeries 2 [one, one, zero, negOne]) t =
      1 / 24 * log 2 ^ 4 * t ^ (-2 : ℤ) - 1 / 24 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) + 7 / 8 *
      log 2 * zeta3 * t ^ (-2 : ℤ) - 1 / 288 * π ^ 4 * t ^ (-2 : ℤ) + 1 / 24 * π ^ 2 * log t ^ 2
      * t ^ (-2 : ℤ) + 5 / 8 * zeta3 * log t * t ^ (-2 : ℤ) + Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) -
      log 2 * t ^ (-1 : ℤ) - 1 / 8 * log 2 + 1 / 16 := by
  simp only [i12HSBadHplRightSeries, i12HSBadBulk3_zShift_rightShuffle,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    List.map_cons, List.map_nil]
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt, i12HSBadPowerLogIntPos, I12HSBadPowerLogTerm.shift,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    hpl_negOne_at_one, hpl_zero_negOne_at_one, hpl_zero_negOne_one_at_one,
    hpl_zero_negOne_one_one_at_one, hpl_zero_one_negOne_at_one, hpl_zero_one_negOne_one_at_one,
    hpl_zero_one_one_negOne_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries21100 (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-2) (i12HSBadHplRightSeries 2 [one, one, zero, zero]) t =
      -1 / 360 * π ^ 4 * t ^ (-2 : ℤ) - zeta3 * log t * t ^ (-2 : ℤ) + 1 / 8 := by
  simp only [i12HSBadHplRightSeries, i12HSBadBulk3_zShift_rightShuffle,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    List.map_cons, List.map_nil]
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt, i12HSBadPowerLogIntPos, I12HSBadPowerLogTerm.shift,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    hpl_zero_at_one, hpl_zero_one_one_zero_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_zero_one_at_one, hpl_zero_zero_at_one, hpl_zero_zero_one_at_one,
    hpl_zero_zero_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightSeries21101 (t : ℝ) :
    i12HSBadPowerLogEval_zShift (-2) (i12HSBadHplRightSeries 2 [one, one, zero, one]) t =
      1 / 30 * π ^ 4 * t ^ (-2 : ℤ) + 1 / 12 * π ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) + 2 * zeta3 *
      log t * t ^ (-2 : ℤ) + log t * t ^ (-1 : ℤ) - 3 * t ^ (-1 : ℤ) + 1 / 8 * log t - 3 / 16 :=
      by
  simp only [i12HSBadHplRightSeries, i12HSBadBulk3_zShift_rightShuffle,
    regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    List.map_cons, List.map_nil]
  simp [i12HSBadPowerLogEval_zShift, i12HSBadHplRightShuffle,
    i12HSBadHplRightStep, i12HSBadPowerLogGeomInt, i12HSBadPowerLogGeom,
    i12HSBadPowerLogLow, List.range_succ, i12HSBadPowerLogIntegrate,
    i12HSBadPowerLogInt, i12HSBadPowerLogIntPos, I12HSBadPowerLogTerm.shift,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    hpl_zero_one_at_one, hpl_zero_one_one_at_one, hpl_zero_one_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk0 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk0 t =
      -96 * log 2 ^ 3 * t ^ (-3 : ℤ) + 512 / 3 * log 2 ^ 2 * t ^ (-3 : ℤ) - 16 / 3 * log 2 * π ^
      2 * t ^ (-3 : ℤ) + 288 * log 2 ^ 3 * t ^ (-2 : ℤ) - 512 * log 2 ^ 2 * t ^ (-2 : ℤ) + 16 *
      log 2 * π ^ 2 * t ^ (-2 : ℤ) - 674 / 3 * log 2 * t ^ (-2 : ℤ) + 11 / 3 * π ^ 2 * t ^ (-2 :
      ℤ) - 144 * log 2 ^ 3 * t ^ (-1 : ℤ) + 156 * log 2 ^ 2 * t ^ (-1 : ℤ) - 8 * log 2 * π ^ 2 *
      t ^ (-1 : ℤ) - 1718 / 3 * log 2 * t ^ (-1 : ℤ) + 14 / 3 * π ^ 2 * t ^ (-1 : ℤ) - 168 * log
      2 ^ 4 - 102 * log 2 ^ 3 - 4 * log 2 ^ 2 * π ^ 2 + 78 * log 2 ^ 2 + log 2 * π ^ 2 - 36 *
      log 2 * zeta3 - 44135 / 36 * log 2 + 403 / 36 * π ^ 2 + 6 * zeta3 - 74441 / 72 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk0,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt,
    I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one]

  ring

private theorem i12HSBadBulk3RightChunk1 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk1 t =
      96 * log 2 ^ 3 * t ^ (-3 : ℤ) - 512 / 3 * log 2 ^ 2 * t ^ (-3 : ℤ) + 16 / 3 * log 2 * π ^
      2 * t ^ (-3 : ℤ) - 16 * log 2 ^ 4 * t ^ (-2 : ℤ) - 312 * log 2 ^ 3 * t ^ (-2 : ℤ) + 2 *
      log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) + 500 * log 2 ^ 2 * t ^ (-2 : ℤ) - 18 * log 2 * π ^ 2 * t
      ^ (-2 : ℤ) + 674 / 3 * log 2 * t ^ (-2 : ℤ) - 8 / 3 * π ^ 2 * t ^ (-2 : ℤ) + 72 * log 2 ^
      3 * t ^ (-1 : ℤ) + 90 * log 2 ^ 2 * t ^ (-1 : ℤ) - 2 * log 2 * π ^ 2 * t ^ (-1 : ℤ) + 1916
      / 3 * log 2 * t ^ (-1 : ℤ) + 25 / 3 * π ^ 2 * t ^ (-1 : ℤ) - 209 / 3 * t ^ (-1 : ℤ) + 835
      / 8 * log 2 ^ 4 + 521 / 3 * log 2 ^ 3 - 1 / 2 * log 2 ^ 2 * π ^ 2 + 55 / 6 * log 2 ^ 2 + 5
      * log 2 * π ^ 2 + 2125 / 12 * log 2 + 91 / 36 * π ^ 2 - 5557 / 12 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk1,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_negOne_at_one,
    hpl_negOne_negOne_negOne_negOne_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk2 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk2 t =
      -32 * log 2 ^ 3 * t ^ (-3 : ℤ) + 44 / 3 * log 2 * π ^ 2 * t ^ (-3 : ℤ) + 2 * zeta3 * t ^
      (-3 : ℤ) + 34 * log 2 ^ 4 * t ^ (-2 : ℤ) + 128 * log 2 ^ 3 * t ^ (-2 : ℤ) - 60 * log 2 ^ 2
      * π ^ 2 * t ^ (-2 : ℤ) + 48 * log 2 ^ 2 * t ^ (-2 : ℤ) - 41 * log 2 * π ^ 2 * t ^ (-2 : ℤ)
      + 576 * log 2 * zeta3 * t ^ (-2 : ℤ) - 67 / 15 * π ^ 4 * t ^ (-2 : ℤ) - 46 / 3 * π ^ 2 * t
      ^ (-2 : ℤ) - 69 / 2 * zeta3 * t ^ (-2 : ℤ) + 336 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) + 128 *
      log 2 ^ 3 * t ^ (-1 : ℤ) - 180 * log 2 ^ 2 * t ^ (-1 : ℤ) + 76 * log 2 * π ^ 2 * t ^ (-1 :
      ℤ) + 146 / 3 * π ^ 2 * t ^ (-1 : ℤ) - 360 * zeta3 * t ^ (-1 : ℤ) - 24 * log t * t ^ (-1 :
      ℤ) + 36 * t ^ (-1 : ℤ) - 625 / 8 * log 2 ^ 4 - 247 / 3 * log 2 ^ 3 + 261 / 8 * log 2 ^ 2 *
      π ^ 2 - 278 * log 2 ^ 2 + 57 / 4 * log 2 * π ^ 2 - 3597 / 4 * log 2 * zeta3 + 12 * log 2 *
      log t - 18 * log 2 + 563 / 40 * π ^ 4 + 2617 / 72 * π ^ 2 + 23 / 8 * zeta3 - 1275 * Li 4
      (2 : ℝ)⁻¹ + 84 * log t - 368 / 3 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk2,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_negOne_at_one, hpl_negOne_negOne_negOne_at_one,
    hpl_negOne_negOne_negOne_negOne_at_one, hpl_negOne_negOne_negOne_one_at_one,
    hpl_negOne_negOne_negOne_zero_at_one, hpl_negOne_negOne_one_at_one,
    hpl_negOne_negOne_one_negOne_at_one, hpl_negOne_negOne_zero_at_one,
    hpl_negOne_negOne_zero_negOne_at_one, hpl_negOne_negOne_zero_one_at_one,
    hpl_negOne_negOne_zero_zero_at_one, hpl_negOne_one_at_one, hpl_negOne_zero_at_one,
    hpl_negOne_zero_negOne_at_one, hpl_negOne_zero_one_at_one, hpl_negOne_zero_zero_at_one,
    hpl_zero_at_one, hpl_zero_negOne_at_one, hpl_zero_one_at_one, hpl_zero_zero_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk3 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk3 t =
      -124 / 3 * log 2 * π ^ 2 * t ^ (-3 : ℤ) + 64 / 3 * π ^ 2 * t ^ (-3 : ℤ) + 68 * zeta3 * t ^
      (-3 : ℤ) - 72 * log 2 ^ 4 * t ^ (-2 : ℤ) + 82 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) + 129 *
      log 2 * π ^ 2 * t ^ (-2 : ℤ) - 1506 * log 2 * zeta3 * t ^ (-2 : ℤ) + 529 / 30 * π ^ 4 * t
      ^ (-2 : ℤ) - 127 / 2 * π ^ 2 * t ^ (-2 : ℤ) - 225 * zeta3 * t ^ (-2 : ℤ) - 1632 * Li 4 (2
      : ℝ)⁻¹ * t ^ (-2 : ℤ) + 8 * log 2 ^ 3 * t ^ (-1 : ℤ) - 44 * log 2 * π ^ 2 * t ^ (-1 : ℤ) -
      12 * log 2 * t ^ (-1 : ℤ) - 313 / 6 * π ^ 2 * t ^ (-1 : ℤ) + 138 * zeta3 * t ^ (-1 : ℤ) -
      64 * t ^ (-1 : ℤ) + 227 / 4 * log 2 ^ 4 + 2 * log 2 ^ 3 + 79 / 8 * log 2 ^ 2 * π ^ 2 - 24
      * log 2 ^ 2 - 97 / 4 * log 2 * π ^ 2 + 2733 / 4 * log 2 * zeta3 + 24 * log 2 * log t + 19
      * log 2 - 601 / 40 * π ^ 4 + 59 / 18 * π ^ 2 + 395 / 4 * zeta3 + 1539 * Li 4 (2 : ℝ)⁻¹ -
      18 * log t ^ 2 + 54 * log t + 781 / 6 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk3,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_one_negOne_at_one,
    hpl_negOne_negOne_one_one_at_one, hpl_negOne_negOne_one_zero_at_one, hpl_negOne_one_at_one,
    hpl_negOne_one_negOne_at_one, hpl_negOne_one_one_at_one, hpl_negOne_one_zero_at_one,
    hpl_negOne_zero_at_one, hpl_negOne_zero_negOne_at_one, hpl_negOne_zero_negOne_negOne_at_one,
    hpl_negOne_zero_negOne_zero_at_one, hpl_zero_at_one, hpl_zero_negOne_at_one,
    hpl_zero_negOne_negOne_at_one, hpl_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk4 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk4 t =
      -8 * log 2 * π ^ 2 * t ^ (-3 : ℤ) + 150 * zeta3 * t ^ (-3 : ℤ) + 38 * log 2 ^ 4 * t ^ (-2
      : ℤ) + 46 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) + 42 * log 2 * π ^ 2 * t ^ (-2 : ℤ) + 336 *
      log 2 * zeta3 * t ^ (-2 : ℤ) - 142 / 15 * π ^ 4 * t ^ (-2 : ℤ) + 4 * π ^ 2 * t ^ (-2 : ℤ)
      - 999 / 2 * zeta3 * t ^ (-2 : ℤ) + 912 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) + 38 * log 2 * π ^
      2 * t ^ (-1 : ℤ) - 20 * π ^ 2 * t ^ (-1 : ℤ) + 33 * zeta3 * t ^ (-1 : ℤ) + 12 * log t * t
      ^ (-1 : ℤ) - 18 * t ^ (-1 : ℤ) + 103 * log 2 ^ 4 + 15 * log 2 ^ 3 - 79 / 2 * log 2 ^ 2 * π
      ^ 2 - 2101 / 4 * log 2 ^ 2 - 313 / 6 * log 2 * π ^ 2 + 195 * log 2 * zeta3 - 36 * log 2 *
      log t + 54 * log 2 + 7 / 5 * π ^ 4 + 389 / 8 * π ^ 2 + 1253 / 8 * zeta3 + 96 * Li 4 (2 :
      ℝ)⁻¹ + 18 * log t ^ 2 - 109 * log t + 271 / 2 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk4,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_one_at_one, hpl_negOne_zero_at_one, hpl_negOne_zero_negOne_one_at_one,
    hpl_negOne_zero_negOne_zero_at_one, hpl_negOne_zero_one_at_one,
    hpl_negOne_zero_one_negOne_at_one, hpl_negOne_zero_one_one_at_one,
    hpl_negOne_zero_one_zero_at_one, hpl_negOne_zero_zero_at_one,
    hpl_negOne_zero_zero_negOne_at_one, hpl_negOne_zero_zero_one_at_one,
    hpl_negOne_zero_zero_zero_at_one, hpl_zero_at_one, hpl_zero_negOne_at_one,
    hpl_zero_negOne_one_at_one, hpl_zero_negOne_zero_at_one, hpl_zero_one_at_one,
    hpl_zero_one_one_at_one, hpl_zero_one_zero_at_one, hpl_zero_zero_at_one,
    hpl_zero_zero_negOne_at_one, hpl_zero_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk5 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk5 t =
      -32 / 3 * log 2 ^ 3 * t ^ (-3 : ℤ) + 8 * zeta3 * t ^ (-3 : ℤ) - 12 * log 2 ^ 4 * t ^ (-2 :
      ℤ) + 4 * log 2 ^ 3 * t ^ (-2 : ℤ) - 10 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) + 50 * log 2 ^ 2
      * t ^ (-2 : ℤ) + 10 * log 2 * π ^ 2 * t ^ (-2 : ℤ) + 468 * log 2 * zeta3 * t ^ (-2 : ℤ) -
      42 / 5 * π ^ 4 * t ^ (-2 : ℤ) - 25 / 3 * π ^ 2 * t ^ (-2 : ℤ) - 48 * zeta3 * t ^ (-2 : ℤ)
      + 864 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) - 200 * log 2 ^ 3 * t ^ (-1 : ℤ) + 96 * log 2 ^ 2 *
      log t * t ^ (-1 : ℤ) + 194 * log 2 ^ 2 * t ^ (-1 : ℤ) + 64 * log 2 * π ^ 2 * t ^ (-1 : ℤ)
      + 60 * log 2 * log t * t ^ (-1 : ℤ) - 60 * log 2 * t ^ (-1 : ℤ) - 6 * π ^ 2 * log t * t ^
      (-1 : ℤ) - 127 / 3 * π ^ 2 * t ^ (-1 : ℤ) - 240 * zeta3 * t ^ (-1 : ℤ) - 42 * log t * t ^
      (-1 : ℤ) + 46 * t ^ (-1 : ℤ) + 30 * log 2 ^ 4 + 45 * log 2 ^ 3 - 99 / 2 * log 2 ^ 2 * π ^
      2 + 24 * log 2 ^ 2 * log t + 6841 / 12 * log 2 ^ 2 - 29 / 2 * log 2 * π ^ 2 + 948 * log 2
      * zeta3 + 135 * log 2 * log t - 279 / 2 * log 2 - 99 / 10 * π ^ 4 - 3 / 2 * π ^ 2 * log t
      - 6067 / 72 * π ^ 2 + 157 / 2 * zeta3 + 864 * Li 4 (2 : ℝ)⁻¹ - 669 / 2 * log t + 3467 / 12
      := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk5,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_one_at_one,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one, hpl_negOne_one_negOne_negOne_at_one,
    hpl_negOne_one_negOne_one_at_one, hpl_negOne_one_negOne_zero_at_one,
    hpl_negOne_one_one_at_one, hpl_negOne_one_zero_at_one, hpl_negOne_zero_at_one,
    hpl_negOne_zero_one_at_one, hpl_zero_at_one, hpl_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk6 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk6 t =
      4 * log 2 * π ^ 2 * t ^ (-3 : ℤ) - 48 * zeta3 * t ^ (-3 : ℤ) + 26 * log 2 ^ 4 * t ^ (-2 :
      ℤ) + 20 * log 2 ^ 3 * t ^ (-2 : ℤ) - 10 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) - 23 * log 2 *
      π ^ 2 * t ^ (-2 : ℤ) - 126 * log 2 * zeta3 * t ^ (-2 : ℤ) + 29 / 10 * π ^ 4 * t ^ (-2 : ℤ)
      + 4 * π ^ 2 * t ^ (-2 : ℤ) + 261 * zeta3 * t ^ (-2 : ℤ) - 528 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 :
      ℤ) + 80 * log 2 ^ 3 * t ^ (-1 : ℤ) - 120 * log 2 ^ 2 * log t * t ^ (-1 : ℤ) + 120 * log 2
      ^ 2 * t ^ (-1 : ℤ) - 44 * log 2 * π ^ 2 * t ^ (-1 : ℤ) + 24 * log 2 * log t ^ 2 * t ^ (-1
      : ℤ) - 48 * log 2 * log t * t ^ (-1 : ℤ) + 48 * log 2 * t ^ (-1 : ℤ) + 2 * π ^ 2 * log t *
      t ^ (-1 : ℤ) - 14 * π ^ 2 * t ^ (-1 : ℤ) + 339 * zeta3 * t ^ (-1 : ℤ) - 8 * log t ^ 3 * t
      ^ (-1 : ℤ) - 6 * log t ^ 2 * t ^ (-1 : ℤ) + 12 * log t * t ^ (-1 : ℤ) - 24 * t ^ (-1 : ℤ)
      - 159 / 2 * log 2 ^ 4 - 80 / 3 * log 2 ^ 3 + 93 / 2 * log 2 ^ 2 * π ^ 2 - 30 * log 2 ^ 2 *
      log t + 15 * log 2 ^ 2 + 223 / 12 * log 2 * π ^ 2 - 804 * log 2 * zeta3 + 6 * log 2 * log
      t ^ 2 - 6 * log 2 * log t + 3 * log 2 + 161 / 15 * π ^ 4 + 1 / 2 * π ^ 2 * log t - 19 / 6
      * π ^ 2 - 941 / 4 * zeta3 - 972 * Li 4 (2 : ℝ)⁻¹ - 2 * log t ^ 3 - 129 / 2 * log t ^ 2 +
      249 / 2 * log t - 357 / 4 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk6,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_one_at_one, hpl_negOne_one_one_at_one,
    hpl_negOne_one_one_negOne_at_one, hpl_negOne_one_one_one_at_one,
    hpl_negOne_one_one_zero_at_one, hpl_negOne_one_zero_at_one,
    hpl_negOne_one_zero_negOne_at_one, hpl_negOne_one_zero_one_at_one,
    hpl_negOne_one_zero_zero_at_one, hpl_zero_at_one, hpl_zero_negOne_at_one,
    hpl_zero_negOne_one_at_one, hpl_zero_one_at_one, hpl_zero_one_negOne_at_one,
    hpl_zero_one_one_at_one, hpl_zero_one_zero_at_one, hpl_zero_zero_at_one,
    hpl_zero_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk7 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk7 t =
      80 / 3 * log 2 * π ^ 2 * t ^ (-3 : ℤ) - 64 / 3 * π ^ 2 * t ^ (-3 : ℤ) - 46 * zeta3 * t ^
      (-3 : ℤ) + 72 * log 2 ^ 2 * t ^ (-2 : ℤ) - 86 * log 2 * π ^ 2 * t ^ (-2 : ℤ) - 6 * log 2 *
      zeta3 * t ^ (-2 : ℤ) + 451 / 6 * π ^ 2 * t ^ (-2 : ℤ) + 327 / 2 * zeta3 * t ^ (-2 : ℤ) +
      24 * log 2 ^ 3 * t ^ (-1 : ℤ) - 210 * log 2 ^ 2 * t ^ (-1 : ℤ) + 16 * log 2 * π ^ 2 * t ^
      (-1 : ℤ) - 54 * log 2 * t ^ (-1 : ℤ) + 19 / 6 * π ^ 2 * t ^ (-1 : ℤ) + 48 * zeta3 * t ^
      (-1 : ℤ) + 145 / 3 * t ^ (-1 : ℤ) + 12 * log 2 ^ 3 - 183 * log 2 ^ 2 + 57 / 2 * log 2 * π
      ^ 2 + 15 / 2 * log 2 * zeta3 - 292 * log 2 - 8021 / 72 * π ^ 2 - 2075 / 8 * zeta3 + 1516 /
      3 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk7,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_zero_at_one, hpl_zero_negOne_at_one,
    hpl_zero_negOne_negOne_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk8 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk8 t =
      12 * log 2 * π ^ 2 * t ^ (-3 : ℤ) - 414 * zeta3 * t ^ (-3 : ℤ) - 6 * log 2 ^ 4 * t ^ (-2 :
      ℤ) - 30 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) - 24 * log 2 ^ 2 * t ^ (-2 : ℤ) - 69 * log 2 *
      π ^ 2 * t ^ (-2 : ℤ) + 174 * log 2 * zeta3 * t ^ (-2 : ℤ) + 19 / 15 * π ^ 4 * t ^ (-2 : ℤ)
      + 68 / 3 * π ^ 2 * t ^ (-2 : ℤ) + 2985 / 2 * zeta3 * t ^ (-2 : ℤ) - 144 * Li 4 (2 : ℝ)⁻¹ *
      t ^ (-2 : ℤ) - 8 * log 2 ^ 3 * t ^ (-1 : ℤ) + 126 * log 2 ^ 2 * t ^ (-1 : ℤ) - 164 * log 2
      * π ^ 2 * t ^ (-1 : ℤ) - 209 / 3 * π ^ 2 * t ^ (-1 : ℤ) + 624 * zeta3 * t ^ (-1 : ℤ) + 12
      * log t * t ^ (-1 : ℤ) - 18 * t ^ (-1 : ℤ) + 15 / 2 * log 2 ^ 4 - 4 * log 2 ^ 3 + 75 / 2 *
      log 2 ^ 2 * π ^ 2 + 373 * log 2 ^ 2 + 1693 / 4 * log 2 * π ^ 2 - 435 / 2 * log 2 * zeta3 -
      24 * log 2 * log t + 36 * log 2 - 19 / 12 * π ^ 4 - 1079 / 18 * π ^ 2 - 21641 / 8 * zeta3
      + 180 * Li 4 (2 : ℝ)⁻¹ - 59 * log t + 145 / 2 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk8,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_negOne_at_one,
    hpl_negOne_negOne_one_at_one, hpl_negOne_negOne_zero_at_one, hpl_negOne_one_at_one,
    hpl_negOne_one_negOne_at_one, hpl_negOne_one_zero_at_one, hpl_negOne_zero_at_one,
    hpl_negOne_zero_negOne_at_one, hpl_negOne_zero_one_at_one, hpl_zero_at_one,
    hpl_zero_negOne_at_one, hpl_zero_negOne_negOne_negOne_at_one,
    hpl_zero_negOne_negOne_one_at_one, hpl_zero_negOne_negOne_zero_at_one,
    hpl_zero_negOne_one_at_one, hpl_zero_negOne_one_negOne_at_one,
    hpl_zero_negOne_one_zero_at_one, hpl_zero_negOne_zero_at_one,
    hpl_zero_negOne_zero_negOne_at_one, hpl_zero_negOne_zero_one_at_one, hpl_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk9 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk9 t =
      216 * zeta3 * t ^ (-3 : ℤ) + 4 * log 2 ^ 4 * t ^ (-2 : ℤ) + 8 * log 2 ^ 2 * π ^ 2 * t ^
      (-2 : ℤ) - 84 * log 2 * zeta3 * t ^ (-2 : ℤ) - 1 / 5 * π ^ 4 * t ^ (-2 : ℤ) - 24 * π ^ 2 *
      t ^ (-2 : ℤ) - 774 * zeta3 * t ^ (-2 : ℤ) + 96 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) - 16 * log
      2 ^ 3 * t ^ (-1 : ℤ) - 4 * log 2 * π ^ 2 * t ^ (-1 : ℤ) + 78 * π ^ 2 * t ^ (-1 : ℤ) - 180
      * zeta3 * t ^ (-1 : ℤ) + 256 / 3 * t ^ (-1 : ℤ) - 5 * log 2 ^ 4 - 8 * log 2 ^ 3 - 10 * log
      2 ^ 2 * π ^ 2 - 2 * log 2 * π ^ 2 + 105 * log 2 * zeta3 - 36 * log 2 + 1 / 4 * π ^ 4 + 71
      * π ^ 2 + 2755 / 2 * zeta3 - 120 * Li 4 (2 : ℝ)⁻¹ + 12 * log t ^ 2 - 590 / 3 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk9,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_one_at_one,
    hpl_negOne_one_one_at_one, hpl_zero_at_one, hpl_zero_negOne_at_one,
    hpl_zero_negOne_negOne_at_one, hpl_zero_negOne_one_at_one, hpl_zero_negOne_one_one_at_one,
    hpl_zero_one_at_one, hpl_zero_zero_at_one, hpl_zero_zero_negOne_at_one,
    hpl_zero_zero_negOne_negOne_at_one, hpl_zero_zero_negOne_one_at_one,
    hpl_zero_zero_one_at_one, hpl_zero_zero_zero_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk10 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk10 t =
      8 * log 2 * π ^ 2 * t ^ (-3 : ℤ) - 96 * zeta3 * t ^ (-3 : ℤ) + 18 * log 2 ^ 4 * t ^ (-2 :
      ℤ) - 6 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) - 48 * log 2 ^ 2 * t ^ (-2 : ℤ) - 33 * log 2 * π
      ^ 2 * t ^ (-2 : ℤ) + 216 * log 2 * zeta3 * t ^ (-2 : ℤ) - 127 / 30 * π ^ 4 * t ^ (-2 : ℤ)
      + 15 * π ^ 2 * t ^ (-2 : ℤ) + 276 * zeta3 * t ^ (-2 : ℤ) + 432 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2
      : ℤ) + 8 * log 2 ^ 3 * t ^ (-1 : ℤ) - 24 * log 2 ^ 2 * log t * t ^ (-1 : ℤ) + 138 * log 2
      ^ 2 * t ^ (-1 : ℤ) + 18 * log 2 * π ^ 2 * t ^ (-1 : ℤ) - 60 * log 2 * log t * t ^ (-1 : ℤ)
      + 60 * log 2 * t ^ (-1 : ℤ) - 8 * π ^ 2 * log t * t ^ (-1 : ℤ) + 44 * π ^ 2 * t ^ (-1 : ℤ)
      - 474 * zeta3 * t ^ (-1 : ℤ) + 42 * log t * t ^ (-1 : ℤ) - 66 * t ^ (-1 : ℤ) - 45 / 2 *
      log 2 ^ 4 + 4 * log 2 ^ 3 + 15 / 2 * log 2 ^ 2 * π ^ 2 - 12 * log 2 ^ 2 * log t - 109 *
      log 2 ^ 2 + 1577 / 12 * log 2 * π ^ 2 - 270 * log 2 * zeta3 - 126 * log 2 * log t + 135 *
      log 2 + 127 / 24 * π ^ 4 - 4 * π ^ 2 * log t - 2371 / 12 * π ^ 2 - 336 * zeta3 - 540 * Li
      4 (2 : ℝ)⁻¹ - 12 * log t ^ 2 + 351 * log t - 483 / 2 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk10,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_one_at_one,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one, hpl_negOne_one_one_at_one,
    hpl_negOne_one_zero_at_one, hpl_negOne_zero_at_one, hpl_negOne_zero_one_at_one,
    hpl_zero_at_one, hpl_zero_one_at_one, hpl_zero_one_negOne_at_one,
    hpl_zero_one_negOne_negOne_at_one, hpl_zero_one_negOne_one_at_one,
    hpl_zero_one_negOne_zero_at_one, hpl_zero_one_one_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_zero_one_negOne_at_one, hpl_zero_zero_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk11 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk11 t =
      128 * zeta3 * t ^ (-3 : ℤ) - 4 * log 2 ^ 4 * t ^ (-2 : ℤ) + 16 * log 2 ^ 2 * π ^ 2 * t ^
      (-2 : ℤ) - 132 * log 2 * zeta3 * t ^ (-2 : ℤ) + 83 / 30 * π ^ 4 * t ^ (-2 : ℤ) - 32 / 3 *
      π ^ 2 * t ^ (-2 : ℤ) - 396 * zeta3 * t ^ (-2 : ℤ) - 96 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) -
      16 * log 2 ^ 3 * t ^ (-1 : ℤ) + 48 * log 2 ^ 2 * log t * t ^ (-1 : ℤ) - 48 * log 2 ^ 2 * t
      ^ (-1 : ℤ) + 8 * log 2 * π ^ 2 * t ^ (-1 : ℤ) - 24 * log 2 * log t ^ 2 * t ^ (-1 : ℤ) + 48
      * log 2 * log t * t ^ (-1 : ℤ) - 48 * log 2 * t ^ (-1 : ℤ) + 12 * π ^ 2 * log t * t ^ (-1
      : ℤ) + 32 / 3 * π ^ 2 * t ^ (-1 : ℤ) + 354 * zeta3 * t ^ (-1 : ℤ) + 8 * log t ^ 3 * t ^
      (-1 : ℤ) + 6 * log t ^ 2 * t ^ (-1 : ℤ) - 12 * log t * t ^ (-1 : ℤ) + 44 * t ^ (-1 : ℤ) +
      5 * log 2 ^ 4 + 168 * log 2 ^ 3 * log t - 8 * log 2 ^ 3 - 20 * log 2 ^ 2 * π ^ 2 - 206 *
      log 2 ^ 2 * log t - 12 * log 2 ^ 2 + 4 * log 2 * π ^ 2 + 165 * log 2 * zeta3 - 12 * log 2
      * log t ^ 2 + 307 * log 2 * log t - 30 * log 2 - 83 / 24 * π ^ 4 + 3 * π ^ 2 * log t - 221
      / 9 * π ^ 2 + 36 * zeta3 * log t + 618 * zeta3 + 120 * Li 4 (2 : ℝ)⁻¹ + 4 * log t ^ 3 + 69
      * log t ^ 2 - 11845 / 36 * log t + 43 / 6 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk11,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_one_at_one, hpl_negOne_one_one_at_one, hpl_zero_at_one,
    hpl_zero_negOne_at_one, hpl_zero_negOne_one_at_one, hpl_zero_one_at_one,
    hpl_zero_one_negOne_at_one, hpl_zero_one_one_at_one, hpl_zero_one_one_negOne_at_one,
    hpl_zero_one_one_one_at_one, hpl_zero_one_one_zero_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_zero_negOne_at_one, hpl_zero_one_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk12 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk12 t =
      128 * log 2 ^ 3 * t ^ (-3 : ℤ) - 128 * log 2 ^ 2 * log t * t ^ (-3 : ℤ) - 64 / 3 * log 2 *
      π ^ 2 * t ^ (-3 : ℤ) - 492 * log 2 ^ 3 * t ^ (-2 : ℤ) + 2 * log 2 ^ 2 * π ^ 2 * t ^ (-2 :
      ℤ) + 600 * log 2 ^ 2 * log t * t ^ (-2 : ℤ) - 86 * log 2 ^ 2 * t ^ (-2 : ℤ) - 4 * log 2 *
      π ^ 2 * log t * t ^ (-2 : ℤ) + 82 * log 2 * π ^ 2 * t ^ (-2 : ℤ) + 128 * log 2 * t ^ (-2 :
      ℤ) - 1 / 3 * π ^ 4 * t ^ (-2 : ℤ) + 2 * π ^ 2 * log t * t ^ (-2 : ℤ) + 43 / 3 * π ^ 2 * t
      ^ (-2 : ℤ) + 104 * log 2 ^ 3 * t ^ (-1 : ℤ) + 96 * log 2 ^ 2 * log t * t ^ (-1 : ℤ) - 386
      * log 2 ^ 2 * t ^ (-1 : ℤ) - 36 * log 2 * π ^ 2 * t ^ (-1 : ℤ) - 476 * log 2 * t ^ (-1 :
      ℤ) + 8 * π ^ 2 * log t * t ^ (-1 : ℤ) + 199 / 3 * π ^ 2 * t ^ (-1 : ℤ) + 84 * zeta3 * t ^
      (-1 : ℤ) - 86 * t ^ (-1 : ℤ) + 72 * log 2 ^ 4 - 180 * log 2 ^ 3 * log t - 1270 / 3 * log 2
      ^ 3 - 13 / 2 * log 2 ^ 2 * π ^ 2 + 1463 / 2 * log 2 ^ 2 * log t + 212 / 3 * log 2 ^ 2 + 5
      * log 2 * π ^ 2 * log t + 435 / 4 * log 2 * π ^ 2 - 27 * log 2 * zeta3 - 274 * log 2 * log
      t + 2845 / 18 * log 2 + 1 / 12 * π ^ 4 - 5 / 6 * π ^ 2 * log t - 415 / 36 * π ^ 2 - 1375 /
      8 * zeta3 + 7579 / 36 * log t - 1587 / 4 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk12,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_one_at_one,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk13 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk13 t =
      -256 / 3 * log 2 ^ 3 * t ^ (-3 : ℤ) + 128 * log 2 ^ 2 * log t * t ^ (-3 : ℤ) - 80 / 3 *
      log 2 * π ^ 2 * t ^ (-3 : ℤ) + 16 * π ^ 2 * log t * t ^ (-3 : ℤ) + 280 * zeta3 * t ^ (-3 :
      ℤ) - 58 * log 2 ^ 4 * t ^ (-2 : ℤ) + 32 * log 2 ^ 3 * log t * t ^ (-2 : ℤ) + 384 * log 2 ^
      3 * t ^ (-2 : ℤ) + 18 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) - 576 * log 2 ^ 2 * log t * t ^
      (-2 : ℤ) + 56 * log 2 * π ^ 2 * log t * t ^ (-2 : ℤ) + 81 * log 2 * π ^ 2 * t ^ (-2 : ℤ) -
      18 * log 2 * zeta3 * t ^ (-2 : ℤ) - 128 * log 2 * t ^ (-2 : ℤ) + 163 / 30 * π ^ 4 * t ^
      (-2 : ℤ) - 59 * π ^ 2 * log t * t ^ (-2 : ℤ) - 228 * zeta3 * log t * t ^ (-2 : ℤ) - 2013 /
      2 * zeta3 * t ^ (-2 : ℤ) - 912 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) - 144 * log 2 ^ 3 * t ^ (-1
      : ℤ) + 216 * log 2 ^ 2 * log t * t ^ (-1 : ℤ) - 24 * log 2 ^ 2 * t ^ (-1 : ℤ) + 102 * log
      2 * π ^ 2 * t ^ (-1 : ℤ) + 560 * log 2 * t ^ (-1 : ℤ) - 46 * π ^ 2 * log t * t ^ (-1 : ℤ)
      - 10 * π ^ 2 * t ^ (-1 : ℤ) - 951 * zeta3 * t ^ (-1 : ℤ) - 8 * t ^ (-1 : ℤ) - 325 / 2 *
      log 2 ^ 4 + 178 * log 2 ^ 3 * log t + 784 * log 2 ^ 3 + 25 * log 2 ^ 2 * π ^ 2 - 1176 *
      log 2 ^ 2 * log t - 3 * log 2 ^ 2 - 5 * log 2 * π ^ 2 * log t - 591 / 2 * log 2 * π ^ 2 -
      696 * log 2 * zeta3 + 616 / 9 * log 2 + 65 / 8 * π ^ 4 + 299 / 3 * π ^ 2 * log t - 5 / 4 *
      π ^ 2 - 495 / 2 * zeta3 * log t + 4475 / 2 * zeta3 - 1140 * Li 4 (2 : ℝ)⁻¹ - 216 * log t +
      2659 / 6 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk13,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_negOne_at_one,
    hpl_negOne_negOne_negOne_one_at_one, hpl_negOne_negOne_one_at_one,
    hpl_negOne_negOne_one_negOne_at_one, hpl_negOne_negOne_one_one_at_one,
    hpl_negOne_negOne_one_zero_at_one, hpl_negOne_negOne_zero_at_one,
    hpl_negOne_negOne_zero_one_at_one, hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one,
    hpl_negOne_one_negOne_negOne_at_one, hpl_negOne_one_negOne_one_at_one,
    hpl_negOne_one_negOne_zero_at_one, hpl_negOne_one_one_at_one, hpl_negOne_one_zero_at_one,
    hpl_negOne_one_zero_negOne_at_one, hpl_negOne_one_zero_one_at_one,
    hpl_negOne_one_zero_zero_at_one, hpl_negOne_zero_at_one, hpl_negOne_zero_negOne_at_one,
    hpl_negOne_zero_negOne_one_at_one, hpl_negOne_zero_one_at_one,
    hpl_negOne_zero_one_negOne_at_one, hpl_negOne_zero_one_one_at_one,
    hpl_negOne_zero_one_zero_at_one, hpl_negOne_zero_zero_at_one,
    hpl_negOne_zero_zero_one_at_one, hpl_zero_at_one, hpl_zero_negOne_at_one,
    hpl_zero_one_at_one, hpl_zero_zero_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk14 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk14 t =
      32 * log 2 * π ^ 2 * t ^ (-3 : ℤ) - 16 * π ^ 2 * log t * t ^ (-3 : ℤ) - 120 * zeta3 * t ^
      (-3 : ℤ) + 44 * log 2 ^ 4 * t ^ (-2 : ℤ) - 32 * log 2 ^ 3 * log t * t ^ (-2 : ℤ) - 56 *
      log 2 ^ 3 * t ^ (-2 : ℤ) - 28 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) + 84 * log 2 ^ 2 * log t
      * t ^ (-2 : ℤ) - 12 * log 2 * π ^ 2 * log t * t ^ (-2 : ℤ) - 72 * log 2 * π ^ 2 * t ^ (-2
      : ℤ) + 270 * log 2 * zeta3 * t ^ (-2 : ℤ) + 3 / 10 * π ^ 4 * t ^ (-2 : ℤ) + 43 * π ^ 2 *
      log t * t ^ (-2 : ℤ) - 43 / 3 * π ^ 2 * t ^ (-2 : ℤ) + 198 * zeta3 * log t * t ^ (-2 : ℤ)
      + 267 / 2 * zeta3 * t ^ (-2 : ℤ) + 576 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) - 96 * log 2 ^ 2 *
      t ^ (-1 : ℤ) + 32 * log 2 * π ^ 2 * t ^ (-1 : ℤ) + 96 * log 2 * log t * t ^ (-1 : ℤ) - 276
      * log 2 * t ^ (-1 : ℤ) + 2 * π ^ 2 * log t * t ^ (-1 : ℤ) - 179 / 3 * π ^ 2 * t ^ (-1 : ℤ)
      + 15 * zeta3 * t ^ (-1 : ℤ) - 48 * log t ^ 2 * t ^ (-1 : ℤ) + 108 * log t * t ^ (-1 : ℤ) -
      58 * t ^ (-1 : ℤ) + 103 * log 2 ^ 4 - 94 * log 2 ^ 3 * log t - 349 * log 2 ^ 3 + 13 * log
      2 ^ 2 * π ^ 2 + 1047 / 2 * log 2 ^ 2 * log t - 21 * log 2 ^ 2 - 21 * log 2 * π ^ 2 * log t
      + 865 / 6 * log 2 * π ^ 2 + 1257 / 2 * log 2 * zeta3 + 12 * log 2 * log t - 213 * log 2 -
      107 / 30 * π ^ 4 - 247 / 3 * π ^ 2 * log t + 691 / 36 * π ^ 2 + 471 / 2 * zeta3 * log t -
      14363 / 8 * zeta3 + 864 * Li 4 (2 : ℝ)⁻¹ - 6 * log t ^ 2 + 3 / 2 * log t + 2827 / 6 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk14,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_one_at_one,
    hpl_negOne_one_negOne_at_one, hpl_negOne_one_negOne_one_at_one, hpl_negOne_one_one_at_one,
    hpl_negOne_one_one_negOne_at_one, hpl_negOne_one_one_one_at_one,
    hpl_negOne_one_one_zero_at_one, hpl_negOne_one_zero_at_one, hpl_negOne_one_zero_one_at_one,
    hpl_zero_at_one, hpl_zero_negOne_at_one, hpl_zero_negOne_negOne_at_one,
    hpl_zero_negOne_negOne_one_at_one, hpl_zero_negOne_one_at_one,
    hpl_zero_negOne_one_negOne_at_one, hpl_zero_one_at_one, hpl_zero_one_negOne_at_one,
    hpl_zero_one_negOne_negOne_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk15 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk15 t =
      36 * log 2 ^ 4 * t ^ (-2 : ℤ) - 36 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) - 72 * log 2 * π ^ 2
      * log t * t ^ (-2 : ℤ) - 37 / 30 * π ^ 4 * t ^ (-2 : ℤ) + 540 * zeta3 * log t * t ^ (-2 :
      ℤ) + 864 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) + 144 * log 2 ^ 2 * t ^ (-1 : ℤ) - 28 * π ^ 2 * t
      ^ (-1 : ℤ) - 45 / 2 * log 2 ^ 4 + 45 / 2 * log 2 ^ 2 * π ^ 2 + 36 * log 2 ^ 2 + 45 * log 2
      * π ^ 2 * log t + 74 / 15 * π ^ 4 - 7 * π ^ 2 + 423 / 2 * zeta3 * log t - 30 * zeta3 - 540
      * Li 4 (2 : ℝ)⁻¹ - 36 * log t + 72 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk15,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_one_at_one, hpl_negOne_zero_at_one, hpl_zero_at_one,
    hpl_zero_negOne_negOne_at_one, hpl_zero_negOne_negOne_one_at_one,
    hpl_zero_negOne_one_at_one, hpl_zero_negOne_one_negOne_at_one,
    hpl_zero_negOne_one_one_at_one, hpl_zero_negOne_one_zero_at_one,
    hpl_zero_negOne_zero_at_one, hpl_zero_negOne_zero_one_at_one,
    hpl_zero_one_negOne_negOne_at_one, hpl_zero_one_negOne_one_at_one,
    hpl_zero_one_negOne_zero_at_one, hpl_zero_one_zero_at_one, hpl_zero_zero_at_one,
    hpl_zero_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk16 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk16 t =
      -128 * zeta3 * t ^ (-3 : ℤ) + 12 * log 2 ^ 4 * t ^ (-2 : ℤ) - 12 * log 2 ^ 2 * π ^ 2 * t ^
      (-2 : ℤ) + 252 * log 2 * zeta3 * t ^ (-2 : ℤ) - 22 / 5 * π ^ 4 * t ^ (-2 : ℤ) - 108 *
      zeta3 * log t * t ^ (-2 : ℤ) + 408 * zeta3 * t ^ (-2 : ℤ) + 288 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2
      : ℤ) + 12 * π ^ 2 * t ^ (-1 : ℤ) - 96 * zeta3 * t ^ (-1 : ℤ) + 32 * t ^ (-1 : ℤ) + 35 *
      log 2 ^ 4 - 35 * log 2 ^ 2 * π ^ 2 + 159 * log 2 * zeta3 - 36 * log 2 - 241 / 30 * π ^ 4 +
      3 * π ^ 2 - 315 * zeta3 * log t + 172 * zeta3 + 840 * Li 4 (2 : ℝ)⁻¹ - 242 / 3 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk16,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_zero_at_one, hpl_zero_negOne_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_zero_negOne_at_one, hpl_zero_one_zero_zero_at_one, hpl_zero_zero_at_one,
    hpl_zero_zero_negOne_at_one, hpl_zero_zero_negOne_one_at_one, hpl_zero_zero_one_at_one,
    hpl_zero_zero_one_negOne_at_one, hpl_zero_zero_one_zero_at_one, hpl_zero_zero_zero_at_one,
    hpl_zero_zero_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk17 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk17 t =
      -2 * π ^ 4 * t ^ (-2 : ℤ) - 144 * zeta3 * log t * t ^ (-2 : ℤ) + 36 * π ^ 2 * log t * t ^
      (-1 : ℤ) + 24 * π ^ 2 * t ^ (-1 : ℤ) + 432 * zeta3 * t ^ (-1 : ℤ) + 60 * log 2 * π ^ 2 *
      log t + 720 * log 2 * zeta3 + 13 / 6 * π ^ 4 - 41 / 2 * π ^ 2 * log t + 6 * π ^ 2 + 156 *
      zeta3 * log t - 246 * zeta3 + 252 * log t - 504 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk17,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_zero_one_at_one, hpl_zero_one_one_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_zero_one_at_one, hpl_zero_zero_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk18 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk18 t =
      -2 * log 2 ^ 4 * t ^ (-2 : ℤ) + 2 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) - 12 * log 2 * π ^ 2
      * log t * t ^ (-2 : ℤ) - 204 * log 2 * zeta3 * t ^ (-2 : ℤ) + 9 / 10 * π ^ 4 * t ^ (-2 :
      ℤ) + 14 * π ^ 2 * log t * t ^ (-2 : ℤ) + 48 * zeta3 * log t * t ^ (-2 : ℤ) + 168 * zeta3 *
      t ^ (-2 : ℤ) - 48 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) - 24 * log 2 ^ 2 * t ^ (-1 : ℤ) - 96 *
      log 2 * log t * t ^ (-1 : ℤ) + 192 * log 2 * t ^ (-1 : ℤ) - 4 * π ^ 2 * t ^ (-1 : ℤ) + 84
      * log t * t ^ (-1 : ℤ) - 168 * t ^ (-1 : ℤ) + 14 * log 2 ^ 4 - 14 * log 2 ^ 2 * π ^ 2 - 6
      * log 2 ^ 2 - 86 * log 2 * π ^ 2 * log t - 612 * log 2 * zeta3 - 24 * log 2 * log t + 24 *
      log 2 - 7 * π ^ 4 - π ^ 2 - 204 * zeta3 * log t + 336 * Li 4 (2 : ℝ)⁻¹ + 21 * log t - 15
      := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk18,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_one_at_one, hpl_zero_at_one, hpl_zero_one_at_one,
    hpl_zero_one_negOne_at_one, hpl_zero_one_negOne_one_at_one, hpl_zero_one_one_at_one,
    hpl_zero_one_one_negOne_at_one, hpl_zero_one_one_one_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_zero_at_one, hpl_zero_one_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk19 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk19 t =
      -16 / 5 * π ^ 4 * t ^ (-2 : ℤ) - 96 * zeta3 * log t * t ^ (-2 : ℤ) + 48 * log t ^ 2 * t ^
      (-1 : ℤ) - 192 * log t * t ^ (-1 : ℤ) + 288 * t ^ (-1 : ℤ) - 102 * log 2 ^ 2 * log t ^ 2 +
      247 * log 2 * log t ^ 2 + 16 / 5 * π ^ 4 - 4 * π ^ 2 * log t ^ 2 + 96 * zeta3 * log t -
      1581 / 4 * log t ^ 2 - 24 * log t + 18 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk19,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant,
    i12HSBadBulk3RightSeries21011,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_zero_one_one_at_one, hpl_zero_one_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk20 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk20 t =
      -108 * log 2 * log t ^ 2 * t ^ (-2 : ℤ) + 2 * π ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) - 312 * log
      2 * log t ^ 2 * t ^ (-1 : ℤ) - 373 / 6 * log 2 ^ 3 - 6 * log 2 ^ 2 * log t ^ 2 + 373 / 2 *
      log 2 ^ 2 * log t + 373 / 12 * log 2 * π ^ 2 - 565 / 2 * log 2 * log t ^ 2 + 3 / 2 * π ^ 2
      * log t ^ 2 - 373 / 12 * π ^ 2 * log t - 2611 / 8 * zeta3 + 1587 / 4 * log t ^ 2 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk20,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant,
    i12HSBadBulk3RightSeries111,
    i12HSBadBulk3RightSeries211,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_one_at_one, hpl_negOne_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk21 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk21 t =
      -20 * log 2 ^ 4 * t ^ (-2 : ℤ) + 32 * log 2 ^ 3 * log t * t ^ (-2 : ℤ) + 36 * log 2 ^ 3 *
      t ^ (-2 : ℤ) + 24 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) + 24 * log 2 ^ 2 * log t ^ 2 * t ^
      (-2 : ℤ) - 108 * log 2 ^ 2 * log t * t ^ (-2 : ℤ) - 24 * log 2 * π ^ 2 * log t * t ^ (-2 :
      ℤ) - 18 * log 2 * π ^ 2 * t ^ (-2 : ℤ) - 336 * log 2 * zeta3 * t ^ (-2 : ℤ) + 108 * log 2
      * log t ^ 2 * t ^ (-2 : ℤ) + 14 / 15 * π ^ 4 * t ^ (-2 : ℤ) + 18 * π ^ 2 * log t * t ^ (-2
      : ℤ) + 84 * zeta3 * log t * t ^ (-2 : ℤ) + 189 * zeta3 * t ^ (-2 : ℤ) + 104 * log 2 ^ 3 *
      t ^ (-1 : ℤ) - 312 * log 2 ^ 2 * log t * t ^ (-1 : ℤ) - 52 * log 2 * π ^ 2 * t ^ (-1 : ℤ)
      + 312 * log 2 * log t ^ 2 * t ^ (-1 : ℤ) + 144 * log 2 * t ^ (-1 : ℤ) + 52 * π ^ 2 * log t
      * t ^ (-1 : ℤ) + 546 * zeta3 * t ^ (-1 : ℤ) - 108 * t ^ (-1 : ℤ) - 157 / 8 * log 2 ^ 4 +
      43 * log 2 ^ 3 * log t + 83 / 6 * log 2 ^ 3 + 71 / 4 * log 2 ^ 2 * π ^ 2 - 45 / 4 * log 2
      ^ 2 * log t ^ 2 - 83 / 2 * log 2 ^ 2 * log t - 71 / 4 * log 2 * π ^ 2 * log t - 83 / 12 *
      log 2 * π ^ 2 - 234 * log 2 * zeta3 + 83 / 2 * log 2 * log t ^ 2 + 9 * log 2 + 127 / 240 *
      π ^ 4 + 83 / 12 * π ^ 2 * log t + 381 / 8 * zeta3 * log t + 581 / 8 * zeta3 - 1359 / 4 :=
      by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk21,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant,
    i12HSBadBulk3RightSeries111m,
    i12HSBadBulk3RightSeries211m,
    i12HSBadBulk3RightSeries211mm,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_one_at_one,
    hpl_negOne_negOne_one_one_at_one, hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one,
    hpl_negOne_one_negOne_one_at_one, hpl_negOne_one_one_at_one,
    hpl_negOne_one_one_negOne_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk22 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk22 t =
      -30 * log 2 ^ 4 * t ^ (-2 : ℤ) - 96 * log 2 ^ 3 * log t * t ^ (-2 : ℤ) + 72 * log 2 ^ 2 *
      log t ^ 2 * t ^ (-2 : ℤ) + 108 * log 2 * π ^ 2 * log t * t ^ (-2 : ℤ) + 11 / 3 * π ^ 4 * t
      ^ (-2 : ℤ) - 22 * π ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) - 894 * zeta3 * log t * t ^ (-2 : ℤ) -
      1584 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) - 144 * log t * t ^ (-1 : ℤ) + 432 * t ^ (-1 : ℤ) +
      141 / 8 * log 2 ^ 4 - 71 * log 2 ^ 3 * log t - 95 / 4 * log 2 ^ 2 * π ^ 2 + 213 / 4 * log
      2 ^ 2 * log t ^ 2 + 7 / 4 * log 2 * π ^ 2 * log t + 9 * log 2 * zeta3 + 433 / 240 * π ^ 4
      - 3 * π ^ 2 * log t ^ 2 + 38 * π ^ 2 * log t - 1149 / 8 * zeta3 * log t + 228 * zeta3 -
      216 * Li 4 (2 : ℝ)⁻¹ - 9 * log t + 57 / 2 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk22,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant,
    i12HSBadBulk3RightSeries211m0,
    i12HSBadBulk3RightSeries211m1,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_negOne_at_one, hpl_negOne_negOne_one_at_one, hpl_negOne_negOne_one_one_at_one,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one, hpl_negOne_one_negOne_one_at_one,
    hpl_negOne_one_one_at_one, hpl_negOne_one_one_negOne_at_one, hpl_negOne_one_one_one_at_one,
    hpl_negOne_one_one_zero_at_one, hpl_negOne_one_zero_at_one, hpl_negOne_one_zero_one_at_one,
    hpl_negOne_zero_at_one, hpl_negOne_zero_one_at_one, hpl_negOne_zero_one_one_at_one,
    hpl_zero_at_one, hpl_zero_one_at_one, hpl_zero_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk23 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk23 t =
      -8 * log 2 * π ^ 2 * log t * t ^ (-2 : ℤ) - 48 * log 2 * zeta3 * t ^ (-2 : ℤ) - 18 * π ^ 2
      * log t * t ^ (-2 : ℤ) - 108 * zeta3 * t ^ (-2 : ℤ) + 48 * log 2 * t ^ (-1 : ℤ) - 52 * π ^
      2 * log t * t ^ (-1 : ℤ) - 312 * zeta3 * t ^ (-1 : ℤ) + 108 * t ^ (-1 : ℤ) + 19 / 2 * log
      2 ^ 4 - 19 / 2 * log 2 ^ 2 * π ^ 2 - 4 * log 2 * π ^ 2 * log t + 351 / 2 * log 2 * zeta3 +
      6 * log 2 - 19 / 24 * π ^ 4 + 19 / 2 * π ^ 2 * log t ^ 2 - 47 / 6 * π ^ 2 * log t + 285 /
      2 * zeta3 * log t - 47 * zeta3 + 228 * Li 4 (2 : ℝ)⁻¹ + 651 / 2 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk23,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_zero_at_one, hpl_zero_negOne_at_one, hpl_zero_negOne_one_at_one,
    hpl_zero_negOne_one_one_at_one, hpl_zero_one_at_one, hpl_zero_one_negOne_at_one,
    hpl_zero_one_negOne_one_at_one, hpl_zero_one_one_at_one, hpl_zero_one_one_negOne_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk24 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk24 t =
      8 * log 2 ^ 4 * t ^ (-2 : ℤ) - 8 * log 2 ^ 2 * π ^ 2 * t ^ (-2 : ℤ) + 168 * log 2 * zeta3
      * t ^ (-2 : ℤ) + 64 / 15 * π ^ 4 * t ^ (-2 : ℤ) + 20 * π ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) +
      456 * zeta3 * log t * t ^ (-2 : ℤ) + 192 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) - 192 * log 2 * t
      ^ (-1 : ℤ) + 144 * log t * t ^ (-1 : ℤ) - 432 * t ^ (-1 : ℤ) + 34 * log 2 * log t ^ 3 - 24
      * log 2 - 11 / 6 * π ^ 4 - 6 * π ^ 2 * log t ^ 2 + 60 * zeta3 * log t - 49 / 6 * log t ^ 3
      + 18 * log t - 21 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk24,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant,
    i12HSBadBulk3RightSeries2110m,
    i12HSBadBulk3RightSeries21100,
    i12HSBadBulk3RightSeries21101,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,

    hpl_zero_one_at_one,
    hpl_zero_one_one_at_one,
    hpl_zero_one_one_one_at_one, hpl_zero_one_one_zero_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_zero_one_at_one, hpl_zero_zero_at_one, hpl_zero_zero_one_at_one,
    hpl_zero_zero_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk25 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk25 t =
      64 * log 2 ^ 3 * log t * t ^ (-2 : ℤ) - 96 * log 2 ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) - 32 *
      log 2 * π ^ 2 * log t * t ^ (-2 : ℤ) + 16 * π ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) + 336 * zeta3
      * log t * t ^ (-2 : ℤ) + 384 * Li 4 (2 : ℝ)⁻¹ * t ^ (-2 : ℤ) - 192 * t ^ (-1 : ℤ) - 44 *
      log 2 ^ 3 * log t + 66 * log 2 ^ 2 * log t ^ 2 + 22 * log 2 * π ^ 2 * log t - 34 * log 2 *
      log t ^ 3 + 28 / 15 * π ^ 4 + 3 * π ^ 2 * log t ^ 2 - 63 * zeta3 * log t - 264 * Li 4 (2 :
      ℝ)⁻¹ + 37 / 6 * log t ^ 3 - 6 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk25,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_one_at_one, hpl_negOne_one_one_at_one,
    hpl_negOne_one_one_one_at_one, hpl_zero_at_one, hpl_zero_one_at_one,
    hpl_zero_one_one_at_one, hpl_zero_one_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk3RightChunk26 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive3Chunk26 t =
      -32 / 15 * π ^ 4 * t ^ (-2 : ℤ) - 16 * π ^ 2 * log t ^ 2 * t ^ (-2 : ℤ) - 192 * zeta3 *
      log t * t ^ (-2 : ℤ) + 192 * t ^ (-1 : ℤ) - 2 / 15 * π ^ 4 - π ^ 2 * log t ^ 2 - 12 *
      zeta3 * log t + 12 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive3Chunk26,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_zero_at_one, hpl_zero_one_at_one, hpl_zero_one_one_at_one, hpl_zero_one_one_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

/-- The finite right limit of the order-3 bulk primitive. -/
theorem tendsto_i12HSBadBulkPrimitive3_right :
    Tendsto (i12HSBadHplEval i12HSBadBulkPrimitive3Terms) (𝓝[<] 1)
      (𝓝 (-16 * log 2 ^ 3 - 28 / 3 * log 2 ^ 2 + 1544 / 3 * log 2 * π ^ 2 - 11924 / 9 * log 2 +
      47 / 15 * π ^ 4 - 10819 / 36 * π ^ 2 - 1104 * zeta3 - 72023 / 72)) := by
  apply tendsto_i12HSBadHplEval_of_bulkRightModel
  · have H : i12HSBadBulkPrimitive3Terms.all
        (fun m => decide (0 ≤ m.oneSubPower ∨ m.xPower = 0 ∧ m.oneAddPower = 0)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · intro t ht
    simp only [i12HSBadBulkPrimitive3Terms, i12HSBadBulkRightModel_append]
    rw [i12HSBadBulk3RightChunk0 t ht]
    rw [i12HSBadBulk3RightChunk1 t ht]
    rw [i12HSBadBulk3RightChunk2 t ht]
    rw [i12HSBadBulk3RightChunk3 t ht]
    rw [i12HSBadBulk3RightChunk4 t ht]
    rw [i12HSBadBulk3RightChunk5 t ht]
    rw [i12HSBadBulk3RightChunk6 t ht]
    rw [i12HSBadBulk3RightChunk7 t ht]
    rw [i12HSBadBulk3RightChunk8 t ht]
    rw [i12HSBadBulk3RightChunk9 t ht]
    rw [i12HSBadBulk3RightChunk10 t ht]
    rw [i12HSBadBulk3RightChunk11 t ht]
    rw [i12HSBadBulk3RightChunk12 t ht]
    rw [i12HSBadBulk3RightChunk13 t ht]
    rw [i12HSBadBulk3RightChunk14 t ht]
    rw [i12HSBadBulk3RightChunk15 t ht]
    rw [i12HSBadBulk3RightChunk16 t ht]
    rw [i12HSBadBulk3RightChunk17 t ht]
    rw [i12HSBadBulk3RightChunk18 t ht]
    rw [i12HSBadBulk3RightChunk19 t ht]
    rw [i12HSBadBulk3RightChunk20 t ht]
    rw [i12HSBadBulk3RightChunk21 t ht]
    rw [i12HSBadBulk3RightChunk22 t ht]
    rw [i12HSBadBulk3RightChunk23 t ht]
    rw [i12HSBadBulk3RightChunk24 t ht]
    rw [i12HSBadBulk3RightChunk25 t ht]
    rw [i12HSBadBulk3RightChunk26 t ht]
    ring

end QED.ThreeLoopD
