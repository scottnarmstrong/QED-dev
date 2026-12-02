/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkEndpointModel
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrimitive3Data

/-!
# Set (d), master I₁₂: left limit of the order-3 bulk primitive

The partial fractions use the finite HPL endpoint expansions. The
Laurent and logarithmic terms cancel in the sum.
-/

public section

open Set Real Filter QED.Polylog QED.Polylog.HPL
open scoped Topology

namespace QED.ThreeLoopD

open Letter

private theorem i12HSBadBulk3LeftChunk0 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk0 t =
      -16 * log 2 ^ 3 - 28 / 3 * log 2 ^ 2 + 8 / 3 * log 2 * π ^ 2 - 11924 / 9 * log 2 + 338 / 9
      * π ^ 2 - 24 * zeta3 - 19777 / 9 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk0,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk1 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk1 t =
      -3 * log 2 ^ 2 + π ^ 2 + 15 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk1,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk2 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk2 t =
      -6 * log 2 * log t + 9 * log 2 - 3 * log t ^ 2 + 9 * log t - 21 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk2,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk3 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk3 t =
      24 * log 2 * log t - 18 * log 2 + 54 * log t - 63 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk3,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk4 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk4 t =
      6 * log 2 + 12 * log t ^ 2 - 18 * log t - 3 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk4,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk5 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk5 t =
      -3 * log 2 ^ 2 + π ^ 2 + 15 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk5,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk6 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk6 t =
      504 * log 2 ^ 2 * log t - 1366 / 3 * log 2 * log t + 9 * log 2 - 14 / 3 * π ^ 2 * log t -
      3 * log t ^ 2 + 12005 / 9 * log t - 21 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk6,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk7 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk7 t =
      -504 * log 2 ^ 2 * log t + 1276 / 3 * log 2 * log t - 27 * log 2 + 14 / 3 * π ^ 2 * log t
      - 12356 / 9 * log t - 48 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk7,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk8 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk8 t =
      -3 * log 2 - 30 * log t + 66 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk8,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk9 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk9 t =
      -12 * log t ^ 2 + 45 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk9,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk10 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk10 t =
      -27 * log 2 - 3 * log t - 45 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk10,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk11 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk11 t =
      -3 * log 2 - 27 * log t + 60 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk11,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk12 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk12 t =
      9 * log 2 ^ 2 + 48 * log 2 - 3 * π ^ 2 + 147 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk12,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk13 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk13 t =
      -6 * log 2 * log t + 9 * log 2 - 3 * log t ^ 2 + 9 * log t - 21 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk13,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk14 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk14 t =
      24 * log 2 * log t - 18 * log 2 + 48 * log t - 48 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk14,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk15 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk15 t =
      6 * log t - 15 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk15,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk16 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk16 t =
      12 * log t ^ 2 - 24 * log t + 18 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk16,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk17 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk17 t =
      -6 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk17,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk18 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk18 t =
      6 * log 2 + 6 * log t - 15 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk18,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk19 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk19 t =
      -3 * log 2 ^ 2 + π ^ 2 + 15 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk19,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk20 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk20 t =
      0 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk20,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,



    AllZero]


private theorem i12HSBadBulk3LeftChunk21 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk21 t =
      0 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk21,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]


private theorem i12HSBadBulk3LeftChunk22 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk22 t =
      0 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk22,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]


private theorem i12HSBadBulk3LeftChunk23 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk23 t =
      -6 * log 2 * log t + 9 * log 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk23,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk24 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk24 t =
      -3 * log t ^ 2 + 9 * log t - 21 / 2 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk24,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]
  ring

private theorem i12HSBadBulk3LeftChunk25 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk25 t =
      0 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk25,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]


private theorem i12HSBadBulk3LeftChunk26 (t : ℝ) :
    i12HSBadBulkLeftModel i12HSBadBulkPrimitive3Chunk26 t =
      0 := by
  simp [i12HSBadBulkLeftModel, i12HSBadBulkPrimitive3Chunk26,
    I12HSBadHplTerm.bulkLeftPoly, I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar,
    I12HSBadHplTerm.constant, i12HSBadPowerLogEval_zShift,
    i12HSBadPowerLogGeomInt, i12HSBadPowerLogLow, i12HSBadPowerLogGeom, List.range_succ,
    i12HSBadPowerLogIntegrate, i12HSBadPowerLogInt, i12HSBadPowerLogIntPos,
    I12HSBadPowerLogTerm.shift, I12HSBadPowerLogTerm.logScale, i12HSBadPowerLogConstant,
    i12HSBadHplLeftSeries, AllZero]


/-- The finite left limit of the order-3 bulk primitive. -/
theorem tendsto_i12HSBadBulkPrimitive3_left :
    Tendsto (i12HSBadHplEval i12HSBadBulkPrimitive3Terms) (𝓝[>] 0)
      (𝓝 (-16 * log 2 ^ 3 - 28 / 3 * log 2 ^ 2 + 8 / 3 * log 2 * π ^ 2 - 11924 / 9 * log 2 + 338
      / 9 * π ^ 2 - 24 * zeta3 - 19777 / 9)) := by
  apply tendsto_i12HSBadHplEval_of_bulkLeftModel
  · have H : i12HSBadBulkPrimitive3Terms.all
        (fun m => decide (0 ≤ m.xPower ∨ m.oneSubPower = 0 ∧ m.oneAddPower = 0)) = true := by
      decide +kernel
    exact fun m hm => of_decide_eq_true (List.all_eq_true.mp H m hm)
  · intro t ht
    simp only [i12HSBadBulkPrimitive3Terms, i12HSBadBulkLeftModel_append]
    rw [i12HSBadBulk3LeftChunk0 t]
    rw [i12HSBadBulk3LeftChunk1 t]
    rw [i12HSBadBulk3LeftChunk2 t]
    rw [i12HSBadBulk3LeftChunk3 t]
    rw [i12HSBadBulk3LeftChunk4 t]
    rw [i12HSBadBulk3LeftChunk5 t]
    rw [i12HSBadBulk3LeftChunk6 t]
    rw [i12HSBadBulk3LeftChunk7 t]
    rw [i12HSBadBulk3LeftChunk8 t]
    rw [i12HSBadBulk3LeftChunk9 t]
    rw [i12HSBadBulk3LeftChunk10 t]
    rw [i12HSBadBulk3LeftChunk11 t]
    rw [i12HSBadBulk3LeftChunk12 t]
    rw [i12HSBadBulk3LeftChunk13 t]
    rw [i12HSBadBulk3LeftChunk14 t]
    rw [i12HSBadBulk3LeftChunk15 t]
    rw [i12HSBadBulk3LeftChunk16 t]
    rw [i12HSBadBulk3LeftChunk17 t]
    rw [i12HSBadBulk3LeftChunk18 t]
    rw [i12HSBadBulk3LeftChunk19 t]
    rw [i12HSBadBulk3LeftChunk20 t]
    rw [i12HSBadBulk3LeftChunk21 t]
    rw [i12HSBadBulk3LeftChunk22 t]
    rw [i12HSBadBulk3LeftChunk23 t]
    rw [i12HSBadBulk3LeftChunk24 t]
    rw [i12HSBadBulk3LeftChunk25 t]
    rw [i12HSBadBulk3LeftChunk26 t]
    ring

end QED.ThreeLoopD
