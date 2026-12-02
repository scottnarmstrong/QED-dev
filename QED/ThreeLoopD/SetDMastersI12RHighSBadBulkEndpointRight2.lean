/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkEndpointModel
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrimitive2
import QED.Polylog.HPLValuesAlt4
import QED.Polylog.HPLValues3
import QED.Polylog.HPLLowWeight
import QED.Polylog.LiHalf

/-!
# Set (d), master I₁₂: right limit of the order-2 bulk primitive

The partial fractions use the finite HPL endpoint expansions. The
Laurent and logarithmic terms cancel in the sum.
-/

public section

open Set Real Filter QED.Polylog QED.Polylog.HPL
open scoped Topology

namespace QED.ThreeLoopD

open Letter

private theorem i12HSBadBulk2RightChunk0 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive2Chunk0 t =
      2 * log 2 * π ^ 2 * t ^ (-2 : ℤ) - 3 * zeta3 * t ^ (-2 : ℤ) - 12 * log 2 ^ 2 * t ^ (-1 :
      ℤ) + 12 * log 2 * t ^ (-1 : ℤ) - π ^ 2 * t ^ (-1 : ℤ) - 14 * t ^ (-1 : ℤ) + 34 * log 2 ^ 3
      + 7 * log 2 ^ 2 + 5 * log 2 * π ^ 2 - 326 / 3 * log 2 - 5 / 12 * π ^ 2 - 6 * zeta3 - 2845
      / 12 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive2Chunk0,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_negOne_at_one,
    hpl_negOne_negOne_zero_at_one, hpl_negOne_zero_at_one, hpl_zero_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk2RightChunk1 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive2Chunk1 t =
      4 * π ^ 2 * t ^ (-3 : ℤ) + 12 * log 2 ^ 2 * t ^ (-2 : ℤ) - 8 * log 2 * π ^ 2 * t ^ (-2 :
      ℤ) - 48 * log 2 * t ^ (-2 : ℤ) - 15 * π ^ 2 * t ^ (-2 : ℤ) + 75 * zeta3 * t ^ (-2 : ℤ) +
      48 * log 2 ^ 2 * t ^ (-1 : ℤ) + 24 * log 2 * log t * t ^ (-1 : ℤ) - 48 * log 2 * t ^ (-1 :
      ℤ) - 5 * π ^ 2 * t ^ (-1 : ℤ) - 12 * log t ^ 2 * t ^ (-1 : ℤ) + 12 * log t * t ^ (-1 : ℤ)
      - 24 * t ^ (-1 : ℤ) - 14 * log 2 ^ 3 - 25 * log 2 ^ 2 - 15 / 2 * log 2 * π ^ 2 + 6 * log 2
      * log t - 25 * log 2 + 17 / 3 * π ^ 2 + 15 / 2 * zeta3 - 3 * log t ^ 2 - 54 * log t + 82
      := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive2Chunk1,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_one_at_one, hpl_negOne_negOne_zero_at_one,
    hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one, hpl_negOne_one_one_at_one,
    hpl_negOne_one_zero_at_one, hpl_negOne_zero_at_one, hpl_negOne_zero_negOne_at_one,
    hpl_negOne_zero_one_at_one, hpl_negOne_zero_zero_at_one, hpl_zero_at_one,
    hpl_zero_negOne_at_one, hpl_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk2RightChunk2 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive2Chunk2 t =
      -4 * π ^ 2 * t ^ (-3 : ℤ) + 48 * log 2 * t ^ (-2 : ℤ) + 15 * π ^ 2 * t ^ (-2 : ℤ) - 42 *
      zeta3 * t ^ (-2 : ℤ) + 12 * log 2 ^ 2 * t ^ (-1 : ℤ) - 24 * log 2 * log t * t ^ (-1 : ℤ) +
      36 * log 2 * t ^ (-1 : ℤ) + 6 * π ^ 2 * t ^ (-1 : ℤ) + 12 * log t ^ 2 * t ^ (-1 : ℤ) - 12
      * log t * t ^ (-1 : ℤ) + 38 * t ^ (-1 : ℤ) + 6 * log 2 ^ 2 - 12 * log 2 * log t - 38 * log
      2 - 577 / 12 * π ^ 2 + 105 / 2 * zeta3 + 6 * log t ^ 2 + 54 * log t - 17 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive2Chunk2,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_one_at_one, hpl_zero_at_one,
    hpl_zero_negOne_at_one, hpl_zero_negOne_negOne_at_one, hpl_zero_negOne_one_at_one,
    hpl_zero_one_at_one, hpl_zero_one_negOne_at_one, hpl_zero_one_one_at_one,
    hpl_zero_zero_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk2RightChunk3 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive2Chunk3 t =
      -8 * log 2 ^ 3 * t ^ (-2 : ℤ) + 24 * log 2 ^ 2 * log t * t ^ (-2 : ℤ) - 12 * log 2 ^ 2 * t
      ^ (-2 : ℤ) + 10 * log 2 * π ^ 2 * t ^ (-2 : ℤ) - 4 * π ^ 2 * log t * t ^ (-2 : ℤ) - 96 *
      zeta3 * t ^ (-2 : ℤ) - 48 * log 2 ^ 2 * t ^ (-1 : ℤ) - 24 * log t * t ^ (-1 : ℤ) + 48 * t
      ^ (-1 : ℤ) - 10 * log 2 ^ 3 - 30 * log 2 ^ 2 * log t + 20 * log 2 ^ 2 - 5 / 2 * log 2 * π
      ^ 2 + 6 * log 2 * log t - 3 * log 2 + π ^ 2 * log t + 7 / 2 * π ^ 2 - 63 / 2 * zeta3 - 6 *
      log t + 9 / 2 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive2Chunk3,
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
    hpl_zero_at_one, hpl_zero_negOne_at_one, hpl_zero_negOne_one_at_one, hpl_zero_one_at_one,
    hpl_zero_one_negOne_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

private theorem i12HSBadBulk2RightChunk4 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    i12HSBadBulkRightModel i12HSBadBulkPrimitive2Chunk4 t =
      8 * log 2 ^ 3 * t ^ (-2 : ℤ) - 24 * log 2 ^ 2 * log t * t ^ (-2 : ℤ) - 4 * log 2 * π ^ 2 *
      t ^ (-2 : ℤ) + 4 * π ^ 2 * log t * t ^ (-2 : ℤ) + 66 * zeta3 * t ^ (-2 : ℤ) + 24 * log t *
      t ^ (-1 : ℤ) - 48 * t ^ (-1 : ℤ) - 10 * log 2 ^ 3 + 30 * log 2 ^ 2 * log t + 5 * log 2 * π
      ^ 2 - π ^ 2 * log t + 51 / 2 * zeta3 - 3 * log t ^ 2 + 6 * log t - 9 / 2 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  simp [i12HSBadBulkRightModel, i12HSBadBulkPrimitive2Chunk4,
    I12HSBadHplTerm.bulkRightPoly, I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplRightSeries, i12HSBadHplRightShuffle, i12HSBadHplRightStep,
    i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux,
    evalExp, hpl_one ht', sub_sub_cancel,
    hpl_negOne_at_one, hpl_negOne_one_at_one, hpl_negOne_one_one_at_one, hpl_zero_at_one,
    hpl_zero_one_at_one, hpl_zero_one_one_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_zero_at_one, hpl_zero_zero_one_at_one]
  try rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
  ring

/-- The finite right limit of the order-2 bulk primitive. -/
theorem tendsto_i12HSBadBulkPrimitive2_right :
    Tendsto (i12HSBadHplEval i12HSBadBulkPrimitive2Terms) (𝓝[<] 1)
      (𝓝 (8 * log 2 ^ 2 - 524 / 3 * log 2 - 118 / 3 * π ^ 2 + 48 * zeta3 - 2065 / 12)) := by
  apply tendsto_i12HSBadHplEval_of_bulkRightModel
  · have H : i12HSBadBulkPrimitive2Terms.all
        (fun m => decide (0 ≤ m.oneSubPower ∨ m.xPower = 0 ∧ m.oneAddPower = 0)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · intro t ht
    simp only [i12HSBadBulkPrimitive2Terms, i12HSBadBulkRightModel_append]
    rw [i12HSBadBulk2RightChunk0 t ht]
    rw [i12HSBadBulk2RightChunk1 t ht]
    rw [i12HSBadBulk2RightChunk2 t ht]
    rw [i12HSBadBulk2RightChunk3 t ht]
    rw [i12HSBadBulk2RightChunk4 t ht]
    ring

end QED.ThreeLoopD
