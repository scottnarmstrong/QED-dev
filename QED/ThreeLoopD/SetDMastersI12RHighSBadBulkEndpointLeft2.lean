/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkEndpointModel
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrimitive2

/-!
# Set (d), master I₁₂: left limit of the order-2 bulk primitive

The partial fractions use the finite HPL endpoint expansions. The
Laurent and logarithmic terms cancel in the sum.
-/

public section

open Set Real Filter QED.Polylog QED.Polylog.HPL
open scoped Topology

namespace QED.ThreeLoopD

open Letter

private theorem i12HSBadBulk2LeftChunk0 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive2Chunk0 t =
      8 * log 2 ^ 2 - 533 / 3 * log 2 + 2 / 3 * π ^ 2 - 1162 / 3 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive2Chunk0,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk2LeftChunk1 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive2Chunk1 t =
      32 * log 2 * log t - 3 * log 2 + 542 / 3 * log t + 3 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive2Chunk1,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk2LeftChunk2 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive2Chunk2 t =
      -32 * log 2 * log t - 560 / 3 * log t - 30 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive2Chunk2,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk2LeftChunk3 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive2Chunk3 t =
      9 * log 2 + 9 * log t + 39 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive2Chunk3,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk2LeftChunk4 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive2Chunk4 t =
      -3 * log 2 - 3 * log t + 15 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive2Chunk4,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

/-- The finite left limit of the order-2 bulk primitive. -/
theorem tendsto_i12HSBadBulkPrimitive2_left :
    Tendsto (i12HSBadHplEval i12HSBadBulkPrimitive2Terms) (𝓝[>] 0)
      (𝓝 (8 * log 2 ^ 2 - 524 / 3 * log 2 + 2 / 3 * π ^ 2 - 1162 / 3)) := by
  apply tendsto_i12HSBadHplEval_of_bulkLeftModel
  · have H : i12HSBadBulkPrimitive2Terms.all
        (fun m => decide (0 ≤ m.xPower ∨ m.oneSubPower = 0 ∧ m.oneAddPower = 0)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · intro t ht
    simp only [i12HSBadBulkPrimitive2Terms, i12HSBadBulkLeftModel_append]
    rw [i12HSBadBulk2LeftChunk0 t]
    rw [i12HSBadBulk2LeftChunk1 t]
    rw [i12HSBadBulk2LeftChunk2 t]
    rw [i12HSBadBulk2LeftChunk3 t]
    rw [i12HSBadBulk2LeftChunk4 t]
    ring

end QED.ThreeLoopD
