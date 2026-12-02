/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.CrossedBridgeCerts2
public import QED.DimReg.TwoLoopBridgeX
public import QED.DimReg.CrossedBridgeLabelCheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Crossed numerator 2 in group coordinates
-/

public section

namespace QED.DimReg.CrossedBridge

open QED.TwoLoop.UnitXClose QED.TwoLoop.UnitXGraph

open QED.DimReg.TwoLoopBridgeX QED.DimReg.TwoLoopBridgeTrace

private def xNumerator2Chunk0 : List DimensionTerm := [
  (![(-1/2), (3/2), (1/2), (-3/2)], ![3, 3, 0, 0, 0], ![0, 1, 2, 3, 4]),
  (![(1/2), (-1/2), (7/2), (-7/2)], ![3, 2, 1, 0, 0], ![5, 2, 6, 7, 8]),
  (![(1/2), (5/2), (-1/2), (-5/2)], ![3, 2, 0, 0, 1], ![9, 4, 8, 10, 11]),
  (![1, (-2), 3, (-2)], ![3, 1, 2, 0, 0], ![12, 6, 13, 14, 15]),
  (![2, (-1), 2, (-3)], ![3, 1, 1, 0, 1], ![16, 8, 15, 17, 18]),
  (![1, 1, (-1), (-1)], ![3, 1, 0, 0, 2], ![19, 11, 18, 20, 21]),
  (![0, 5, (-3), (-1)], ![2, 4, 0, 0, 0], ![1, 22, 23, 24, 25]),
  (![(3/2), (17/2), (-9/2), (-11/2)], ![2, 3, 1, 0, 0], ![2, 23, 26, 27, 28]),
  (![(-1/2), 3, (1/2), (-2)], ![2, 3, 0, 1, 0], ![3, 24, 27, 29, 30]),
  (![(-1/2), 12, (-7/2), (-5)], ![2, 3, 0, 0, 1], ![4, 25, 28, 30, 31]),
  (![(-4), 8, 2, (-7)], ![2, 2, 2, 0, 0], ![6, 26, 32, 33, 34]),
  (![(-3/2), 0, (13/2), (-5)], ![2, 2, 1, 1, 0], ![7, 27, 33, 35, 36]),
  (![2, (11/2), 2, (-19/2)], ![2, 2, 1, 0, 1], ![8, 28, 34, 36, 37]),
  (![(1/2), 10, (-7/2), (-3)], ![2, 2, 0, 1, 1], ![10, 30, 36, 38, 39]),
  (![0, (9/2), 0, (-7/2)], ![2, 2, 0, 0, 2], ![11, 31, 37, 39, 40]),
  (![1, (-2), 3, (-2)], ![2, 1, 3, 0, 0], ![13, 32, 41, 42, 43]),
  (![(-1), (-3), 6, (-3)], ![2, 1, 2, 1, 0], ![14, 33, 42, 44, 45]),
  (![(-1), (-3), 6, (-3)], ![2, 1, 2, 0, 1], ![15, 34, 43, 45, 46]),
  (![0, 4, 2, (-4)], ![2, 1, 1, 1, 1], ![17, 36, 45, 47, 48]),
  (![(-3), (-3), 5, (-1)], ![2, 1, 1, 0, 2], ![18, 37, 46, 48, 49])
]

private theorem xNumerator2Chunk0_ok :
    (xNumerator2Chunk0.map dimensionTermBound).all
      (termOK 1000000 900000 1 xNumeratorCerts2) = true := by decide +kernel

private theorem eval_xNumerator2Chunk0 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator2Chunk0 e (gz A0 M0 c0 a0 b0) =
      ((-1/2) + (3/2) * e + (1/2) * e ^ 2 + (-3/2) * e ^ 3) * (A ^ 3 * M ^ 3) +
      ((1/2) + (-1/2) * e + (7/2) * e ^ 2 + (-7/2) * e ^ 3) * (A ^ 3 * M ^ 2 * c) +
      ((1/2) + (5/2) * e + (-1/2) * e ^ 2 + (-5/2) * e ^ 3) * (A ^ 3 * M ^ 2 * b) +
      (1 + (-2) * e + 3 * e ^ 2 + (-2) * e ^ 3) * (A ^ 3 * M * c ^ 2) +
      (2 + (-1) * e + 2 * e ^ 2 + (-3) * e ^ 3) * (A ^ 3 * M * c * b) +
      (1 + 1 * e + (-1) * e ^ 2 + (-1) * e ^ 3) * (A ^ 3 * M * b ^ 2) +
      (5 * e + (-3) * e ^ 2 + (-1) * e ^ 3) * (A ^ 2 * M ^ 4) +
      ((3/2) + (17/2) * e + (-9/2) * e ^ 2 + (-11/2) * e ^ 3) * (A ^ 2 * M ^ 3 * c) +
      ((-1/2) + 3 * e + (1/2) * e ^ 2 + (-2) * e ^ 3) * (A ^ 2 * M ^ 3 * a) +
      ((-1/2) + 12 * e + (-7/2) * e ^ 2 + (-5) * e ^ 3) * (A ^ 2 * M ^ 3 * b) +
      ((-4) + 8 * e + 2 * e ^ 2 + (-7) * e ^ 3) * (A ^ 2 * M ^ 2 * c ^ 2) +
      ((-3/2) + (13/2) * e ^ 2 + (-5) * e ^ 3) * (A ^ 2 * M ^ 2 * c * a) +
      (2 + (11/2) * e + 2 * e ^ 2 + (-19/2) * e ^ 3) * (A ^ 2 * M ^ 2 * c * b) +
      ((1/2) + 10 * e + (-7/2) * e ^ 2 + (-3) * e ^ 3) * (A ^ 2 * M ^ 2 * a * b) +
      ((9/2) * e + (-7/2) * e ^ 3) * (A ^ 2 * M ^ 2 * b ^ 2) +
      (1 + (-2) * e + 3 * e ^ 2 + (-2) * e ^ 3) * (A ^ 2 * M * c ^ 3) +
      ((-1) + (-3) * e + 6 * e ^ 2 + (-3) * e ^ 3) * (A ^ 2 * M * c ^ 2 * a) +
      ((-1) + (-3) * e + 6 * e ^ 2 + (-3) * e ^ 3) * (A ^ 2 * M * c ^ 2 * b) +
      (4 * e + 2 * e ^ 2 + (-4) * e ^ 3) * (A ^ 2 * M * c * a * b) +
      ((-3) + (-3) * e + 5 * e ^ 2 + (-1) * e ^ 3) * (A ^ 2 * M * c * b ^ 2) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator2Chunk0, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator2Chunk1 : List DimensionTerm := [
  (![1, 7, (-4), (-1)], ![2, 1, 0, 1, 2], ![20, 39, 48, 50, 51]),
  (![(-1), (-2), 2, 0], ![2, 1, 0, 0, 3], ![21, 40, 49, 51, 52]),
  (![0, 10, (-6), (-2)], ![1, 4, 1, 0, 0], ![23, 53, 54, 55, 56]),
  (![0, 10, (-6), (-2)], ![1, 4, 0, 1, 0], ![24, 57, 55, 58, 59]),
  (![0, 10, (-6), (-2)], ![1, 4, 0, 0, 1], ![25, 60, 56, 59, 61]),
  (![(3/2), (17/2), (-9/2), (-11/2)], ![1, 3, 2, 0, 0], ![26, 54, 62, 63, 64]),
  (![2, 19, (-9), (-8)], ![1, 3, 1, 1, 0], ![27, 55, 63, 65, 66]),
  (![2, 19, (-9), (-8)], ![1, 3, 1, 0, 1], ![28, 56, 64, 66, 67]),
  (![(1/2), (1/2), (3/2), (-1/2)], ![1, 3, 0, 2, 0], ![29, 58, 65, 68, 69]),
  (![(-2), 28, (-11), (-5)], ![1, 3, 0, 1, 1], ![30, 59, 66, 69, 70]),
  (![(1/2), (19/2), (-5/2), (-7/2)], ![1, 3, 0, 0, 2], ![31, 61, 67, 70, 71]),
  (![(1/2), (-1/2), (7/2), (-7/2)], ![1, 2, 3, 0, 0], ![32, 62, 72, 73, 74]),
  (![2, (11/2), 2, (-19/2)], ![1, 2, 2, 1, 0], ![33, 63, 73, 75, 76]),
  (![(-3/2), 0, (13/2), (-5)], ![1, 2, 2, 0, 1], ![34, 64, 74, 76, 77]),
  (![(-5/2), (-5/2), (13/2), (-3/2)], ![1, 2, 1, 2, 0], ![35, 65, 75, 78, 79]),
  (![12, 14, (-4), (-10)], ![1, 2, 1, 1, 1], ![36, 66, 76, 79, 80]),
  (![(-5/2), (-5/2), (13/2), (-3/2)], ![1, 2, 1, 0, 2], ![37, 67, 77, 80, 81]),
  (![(3/2), (17/2), (-3/2), (-1/2)], ![1, 2, 0, 2, 1], ![38, 69, 79, 82, 83]),
  (![(-2), (45/2), (-6), (-5/2)], ![1, 2, 0, 1, 2], ![39, 70, 80, 83, 84]),
  (![(-1/2), (-3), (7/2), 0], ![1, 2, 0, 0, 3], ![40, 71, 81, 84, 85])
]

private theorem xNumerator2Chunk1_ok :
    (xNumerator2Chunk1.map dimensionTermBound).all
      (termOK 1000000 900000 1 xNumeratorCerts2) = true := by decide +kernel

private theorem eval_xNumerator2Chunk1 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator2Chunk1 e (gz A0 M0 c0 a0 b0) =
      (1 + 7 * e + (-4) * e ^ 2 + (-1) * e ^ 3) * (A ^ 2 * M * a * b ^ 2) +
      ((-1) + (-2) * e + 2 * e ^ 2) * (A ^ 2 * M * b ^ 3) +
      (10 * e + (-6) * e ^ 2 + (-2) * e ^ 3) * (A * M ^ 4 * c) +
      (10 * e + (-6) * e ^ 2 + (-2) * e ^ 3) * (A * M ^ 4 * a) +
      (10 * e + (-6) * e ^ 2 + (-2) * e ^ 3) * (A * M ^ 4 * b) +
      ((3/2) + (17/2) * e + (-9/2) * e ^ 2 + (-11/2) * e ^ 3) * (A * M ^ 3 * c ^ 2) +
      (2 + 19 * e + (-9) * e ^ 2 + (-8) * e ^ 3) * (A * M ^ 3 * c * a) +
      (2 + 19 * e + (-9) * e ^ 2 + (-8) * e ^ 3) * (A * M ^ 3 * c * b) +
      ((1/2) + (1/2) * e + (3/2) * e ^ 2 + (-1/2) * e ^ 3) * (A * M ^ 3 * a ^ 2) +
      ((-2) + 28 * e + (-11) * e ^ 2 + (-5) * e ^ 3) * (A * M ^ 3 * a * b) +
      ((1/2) + (19/2) * e + (-5/2) * e ^ 2 + (-7/2) * e ^ 3) * (A * M ^ 3 * b ^ 2) +
      ((1/2) + (-1/2) * e + (7/2) * e ^ 2 + (-7/2) * e ^ 3) * (A * M ^ 2 * c ^ 3) +
      (2 + (11/2) * e + 2 * e ^ 2 + (-19/2) * e ^ 3) * (A * M ^ 2 * c ^ 2 * a) +
      ((-3/2) + (13/2) * e ^ 2 + (-5) * e ^ 3) * (A * M ^ 2 * c ^ 2 * b) +
      ((-5/2) + (-5/2) * e + (13/2) * e ^ 2 + (-3/2) * e ^ 3) * (A * M ^ 2 * c * a ^ 2) +
      (12 + 14 * e + (-4) * e ^ 2 + (-10) * e ^ 3) * (A * M ^ 2 * c * a * b) +
      ((-5/2) + (-5/2) * e + (13/2) * e ^ 2 + (-3/2) * e ^ 3) * (A * M ^ 2 * c * b ^ 2) +
      ((3/2) + (17/2) * e + (-3/2) * e ^ 2 + (-1/2) * e ^ 3) * (A * M ^ 2 * a ^ 2 * b) +
      ((-2) + (45/2) * e + (-6) * e ^ 2 + (-5/2) * e ^ 3) * (A * M ^ 2 * a * b ^ 2) +
      ((-1/2) + (-3) * e + (7/2) * e ^ 2) * (A * M ^ 2 * b ^ 3) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator2Chunk1, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator2Chunk2 : List DimensionTerm := [
  (![2, (-1), 2, (-3)], ![1, 1, 3, 1, 0], ![42, 73, 86, 87, 88]),
  (![(-3), (-3), 5, (-1)], ![1, 1, 2, 2, 0], ![44, 75, 87, 89, 90]),
  (![0, 4, 2, (-4)], ![1, 1, 2, 1, 1], ![45, 76, 88, 90, 91]),
  (![(-2), 5, 2, (-1)], ![1, 1, 1, 2, 1], ![47, 79, 90, 92, 93]),
  (![(-2), 5, 2, (-1)], ![1, 1, 1, 1, 2], ![48, 80, 91, 93, 94]),
  (![1, 8, (-3), 0], ![1, 1, 0, 2, 2], ![50, 83, 93, 95, 96]),
  (![0, 0, 2, 0], ![1, 1, 0, 1, 3], ![51, 84, 94, 96, 97]),
  (![0, 5, (-3), (-1)], ![0, 4, 2, 0, 0], ![54, 98, 99, 100, 101]),
  (![0, 10, (-6), (-2)], ![0, 4, 1, 1, 0], ![55, 102, 100, 103, 104]),
  (![0, 10, (-6), (-2)], ![0, 4, 1, 0, 1], ![56, 105, 101, 104, 106]),
  (![0, 5, (-3), (-1)], ![0, 4, 0, 2, 0], ![58, 107, 103, 108, 109]),
  (![0, 10, (-6), (-2)], ![0, 4, 0, 1, 1], ![59, 110, 104, 109, 111]),
  (![0, 5, (-3), (-1)], ![0, 4, 0, 0, 2], ![61, 112, 106, 111, 113]),
  (![(-1/2), (3/2), (1/2), (-3/2)], ![0, 3, 3, 0, 0], ![62, 99, 114, 115, 116]),
  (![(-1/2), 12, (-7/2), (-5)], ![0, 3, 2, 1, 0], ![63, 100, 115, 117, 118]),
  (![(-1/2), 3, (1/2), (-2)], ![0, 3, 2, 0, 1], ![64, 101, 116, 118, 119]),
  (![(1/2), (19/2), (-5/2), (-7/2)], ![0, 3, 1, 2, 0], ![65, 103, 117, 120, 121]),
  (![(-2), 28, (-11), (-5)], ![0, 3, 1, 1, 1], ![66, 104, 118, 121, 122]),
  (![(1/2), (1/2), (3/2), (-1/2)], ![0, 3, 1, 0, 2], ![67, 106, 119, 122, 123]),
  (![(1/2), (-1), (3/2), 0], ![0, 3, 0, 3, 0], ![68, 108, 120, 124, 125])
]

private theorem xNumerator2Chunk2_ok :
    (xNumerator2Chunk2.map dimensionTermBound).all
      (termOK 1000000 900000 1 xNumeratorCerts2) = true := by decide +kernel

private theorem eval_xNumerator2Chunk2 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator2Chunk2 e (gz A0 M0 c0 a0 b0) =
      (2 + (-1) * e + 2 * e ^ 2 + (-3) * e ^ 3) * (A * M * c ^ 3 * a) +
      ((-3) + (-3) * e + 5 * e ^ 2 + (-1) * e ^ 3) * (A * M * c ^ 2 * a ^ 2) +
      (4 * e + 2 * e ^ 2 + (-4) * e ^ 3) * (A * M * c ^ 2 * a * b) +
      ((-2) + 5 * e + 2 * e ^ 2 + (-1) * e ^ 3) * (A * M * c * a ^ 2 * b) +
      ((-2) + 5 * e + 2 * e ^ 2 + (-1) * e ^ 3) * (A * M * c * a * b ^ 2) +
      (1 + 8 * e + (-3) * e ^ 2) * (A * M * a ^ 2 * b ^ 2) +
      (2 * e ^ 2) * (A * M * a * b ^ 3) +
      (5 * e + (-3) * e ^ 2 + (-1) * e ^ 3) * (M ^ 4 * c ^ 2) +
      (10 * e + (-6) * e ^ 2 + (-2) * e ^ 3) * (M ^ 4 * c * a) +
      (10 * e + (-6) * e ^ 2 + (-2) * e ^ 3) * (M ^ 4 * c * b) +
      (5 * e + (-3) * e ^ 2 + (-1) * e ^ 3) * (M ^ 4 * a ^ 2) +
      (10 * e + (-6) * e ^ 2 + (-2) * e ^ 3) * (M ^ 4 * a * b) +
      (5 * e + (-3) * e ^ 2 + (-1) * e ^ 3) * (M ^ 4 * b ^ 2) +
      ((-1/2) + (3/2) * e + (1/2) * e ^ 2 + (-3/2) * e ^ 3) * (M ^ 3 * c ^ 3) +
      ((-1/2) + 12 * e + (-7/2) * e ^ 2 + (-5) * e ^ 3) * (M ^ 3 * c ^ 2 * a) +
      ((-1/2) + 3 * e + (1/2) * e ^ 2 + (-2) * e ^ 3) * (M ^ 3 * c ^ 2 * b) +
      ((1/2) + (19/2) * e + (-5/2) * e ^ 2 + (-7/2) * e ^ 3) * (M ^ 3 * c * a ^ 2) +
      ((-2) + 28 * e + (-11) * e ^ 2 + (-5) * e ^ 3) * (M ^ 3 * c * a * b) +
      ((1/2) + (1/2) * e + (3/2) * e ^ 2 + (-1/2) * e ^ 3) * (M ^ 3 * c * b ^ 2) +
      ((1/2) + (-1) * e + (3/2) * e ^ 2) * (M ^ 3 * a ^ 3) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator2Chunk2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator2Chunk3 : List DimensionTerm := [
  (![(-3/2), 15, (-11/2), (-1)], ![0, 3, 0, 2, 1], ![69, 109, 121, 125, 126]),
  (![(-3/2), 15, (-11/2), (-1)], ![0, 3, 0, 1, 2], ![70, 111, 122, 126, 127]),
  (![(1/2), (-1), (3/2), 0], ![0, 3, 0, 0, 3], ![71, 113, 123, 127, 128]),
  (![(1/2), (5/2), (-1/2), (-5/2)], ![0, 2, 3, 1, 0], ![73, 115, 129, 130, 131]),
  (![0, (9/2), 0, (-7/2)], ![0, 2, 2, 2, 0], ![75, 117, 130, 132, 133]),
  (![(1/2), 10, (-7/2), (-3)], ![0, 2, 2, 1, 1], ![76, 118, 131, 133, 134]),
  (![(-1/2), (-3), (7/2), 0], ![0, 2, 1, 3, 0], ![78, 120, 132, 135, 136]),
  (![(-2), (45/2), (-6), (-5/2)], ![0, 2, 1, 2, 1], ![79, 121, 133, 136, 137]),
  (![(3/2), (17/2), (-3/2), (-1/2)], ![0, 2, 1, 1, 2], ![80, 122, 134, 137, 138]),
  (![(3/2), 1, (3/2), 0], ![0, 2, 0, 3, 1], ![82, 125, 136, 139, 140]),
  (![(-8), 25, (-6), 0], ![0, 2, 0, 2, 2], ![83, 126, 137, 140, 141]),
  (![(3/2), 1, (3/2), 0], ![0, 2, 0, 1, 3], ![84, 127, 138, 141, 142]),
  (![1, 1, (-1), (-1)], ![0, 1, 3, 2, 0], ![87, 130, 143, 144, 145]),
  (![(-1), (-2), 2, 0], ![0, 1, 2, 3, 0], ![89, 132, 144, 146, 147]),
  (![1, 7, (-4), (-1)], ![0, 1, 2, 2, 1], ![90, 133, 145, 147, 148]),
  (![0, 0, 2, 0], ![0, 1, 1, 3, 1], ![92, 136, 147, 149, 150]),
  (![1, 8, (-3), 0], ![0, 1, 1, 2, 2], ![93, 137, 148, 150, 151]),
  (![1, 2, 0, 0], ![0, 1, 0, 3, 2], ![95, 140, 150, 152, 153]),
  (![1, 2, 0, 0], ![0, 1, 0, 2, 3], ![96, 141, 151, 153, 154])
]

private theorem xNumerator2Chunk3_ok :
    (xNumerator2Chunk3.map dimensionTermBound).all
      (termOK 1000000 900000 1 xNumeratorCerts2) = true := by decide +kernel

private theorem eval_xNumerator2Chunk3 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator2Chunk3 e (gz A0 M0 c0 a0 b0) =
      ((-3/2) + 15 * e + (-11/2) * e ^ 2 + (-1) * e ^ 3) * (M ^ 3 * a ^ 2 * b) +
      ((-3/2) + 15 * e + (-11/2) * e ^ 2 + (-1) * e ^ 3) * (M ^ 3 * a * b ^ 2) +
      ((1/2) + (-1) * e + (3/2) * e ^ 2) * (M ^ 3 * b ^ 3) +
      ((1/2) + (5/2) * e + (-1/2) * e ^ 2 + (-5/2) * e ^ 3) * (M ^ 2 * c ^ 3 * a) +
      ((9/2) * e + (-7/2) * e ^ 3) * (M ^ 2 * c ^ 2 * a ^ 2) +
      ((1/2) + 10 * e + (-7/2) * e ^ 2 + (-3) * e ^ 3) * (M ^ 2 * c ^ 2 * a * b) +
      ((-1/2) + (-3) * e + (7/2) * e ^ 2) * (M ^ 2 * c * a ^ 3) +
      ((-2) + (45/2) * e + (-6) * e ^ 2 + (-5/2) * e ^ 3) * (M ^ 2 * c * a ^ 2 * b) +
      ((3/2) + (17/2) * e + (-3/2) * e ^ 2 + (-1/2) * e ^ 3) * (M ^ 2 * c * a * b ^ 2) +
      ((3/2) + 1 * e + (3/2) * e ^ 2) * (M ^ 2 * a ^ 3 * b) +
      ((-8) + 25 * e + (-6) * e ^ 2) * (M ^ 2 * a ^ 2 * b ^ 2) +
      ((3/2) + 1 * e + (3/2) * e ^ 2) * (M ^ 2 * a * b ^ 3) +
      (1 + 1 * e + (-1) * e ^ 2 + (-1) * e ^ 3) * (M * c ^ 3 * a ^ 2) +
      ((-1) + (-2) * e + 2 * e ^ 2) * (M * c ^ 2 * a ^ 3) +
      (1 + 7 * e + (-4) * e ^ 2 + (-1) * e ^ 3) * (M * c ^ 2 * a ^ 2 * b) +
      (2 * e ^ 2) * (M * c * a ^ 3 * b) +
      (1 + 8 * e + (-3) * e ^ 2) * (M * c * a ^ 2 * b ^ 2) +
      (1 + 2 * e) * (M * a ^ 3 * b ^ 2) +
      (1 + 2 * e) * (M * a ^ 2 * b ^ 3) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator2Chunk3, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

/-- The monomial expansion grouped by the simplex exponents. -/
def xNumeratorTerms2 :
    List DimensionTerm :=
    xNumerator2Chunk0 ++
    xNumerator2Chunk1 ++
    xNumerator2Chunk2 ++
    xNumerator2Chunk3

theorem xNumeratorTerms2_ok :
    (xNumeratorTerms2.map dimensionTermBound).all
      (termOK 1000000 900000 1 xNumeratorCerts2) = true := by
  simp only [xNumeratorTerms2, List.map_append, List.all_append,
    xNumerator2Chunk0_ok,
    xNumerator2Chunk1_ok,
    xNumerator2Chunk2_ok,
    xNumerator2Chunk3_ok, Bool.and_self]

theorem eval_xNumeratorTerms2 (d : ℂ) (A M c a b : ℝ) :
    evalDimensionTerms xNumeratorTerms2 ((4 - d) / 2) (gz A M c a b) =
      M * gPsi2d d A (M / 2) M c a b := by
  simp only [xNumeratorTerms2, evalDimensionTerms_append,
    eval_xNumerator2Chunk0 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator2Chunk1 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator2Chunk2 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator2Chunk3 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩]
  simp only [gPsi2d, psiT2d, gXan, gXbn, gXU, Matrix.cons_val]
  push_cast
  generalize (4 - d) / 2 = e
  ring

private theorem xNumerator2Chunk0_labels :
    xNumerator2Chunk0.all (fun t => crossedLabelOK 1 t.2.1) = true := by decide +kernel

private theorem xNumerator2Chunk1_labels :
    xNumerator2Chunk1.all (fun t => crossedLabelOK 1 t.2.1) = true := by decide +kernel

private theorem xNumerator2Chunk2_labels :
    xNumerator2Chunk2.all (fun t => crossedLabelOK 1 t.2.1) = true := by decide +kernel

private theorem xNumerator2Chunk3_labels :
    xNumerator2Chunk3.all (fun t => crossedLabelOK 1 t.2.1) = true := by decide +kernel

theorem xNumeratorTerms2_labels :
    xNumeratorTerms2.all (fun t => crossedLabelOK 1 t.2.1) = true := by
  simp only [xNumeratorTerms2, List.all_append,
    xNumerator2Chunk0_labels,
    xNumerator2Chunk1_labels,
    xNumerator2Chunk2_labels,
    xNumerator2Chunk3_labels, Bool.and_self]

end QED.DimReg.CrossedBridge
