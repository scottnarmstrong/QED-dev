/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.CrossedBridgeCerts1
public import QED.DimReg.TwoLoopBridgeX
public import QED.DimReg.CrossedBridgeLabelCheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Crossed numerator 1 in group coordinates
-/

public section

namespace QED.DimReg.CrossedBridge

open QED.TwoLoop.UnitXClose QED.TwoLoop.UnitXGraph

open QED.DimReg.TwoLoopBridgeX QED.DimReg.TwoLoopBridgeTrace

private def xNumerator1Chunk0 : List DimensionTerm := [
  (![(1/2), 2, (-1/2), 0], ![4, 5, 0, 0, 0], ![0, 1, 2, 3, 4]),
  (![(5/2), 7, (-5/2), 0], ![4, 4, 1, 0, 0], ![5, 2, 6, 7, 8]),
  (![(3/2), 8, (-3/2), 0], ![4, 4, 0, 0, 1], ![9, 4, 8, 10, 11]),
  (![1, 13, (-4), 0], ![4, 3, 2, 0, 0], ![12, 6, 13, 14, 15]),
  (![6, 21, (-6), 0], ![4, 3, 1, 0, 1], ![16, 8, 15, 17, 18]),
  (![(3/2), 12, (-3/2), 0], ![4, 3, 0, 0, 2], ![19, 11, 18, 20, 21]),
  (![(-3), 12, (-2), 0], ![4, 2, 3, 0, 0], ![22, 13, 23, 24, 25]),
  (![1, 26, (-7), 0], ![4, 2, 2, 0, 1], ![26, 15, 25, 27, 28]),
  (![(9/2), 21, (-9/2), 0], ![4, 2, 1, 0, 2], ![29, 18, 28, 30, 31]),
  (![(1/2), 8, (-1/2), 0], ![4, 2, 0, 0, 3], ![32, 21, 31, 33, 34]),
  (![(-2), 4, 0, 0], ![4, 1, 4, 0, 0], ![35, 23, 36, 37, 38]),
  (![(-3), 12, (-2), 0], ![4, 1, 3, 0, 1], ![39, 25, 38, 40, 41]),
  (![0, 13, (-3), 0], ![4, 1, 2, 0, 2], ![42, 28, 41, 43, 44]),
  (![1, 7, (-1), 0], ![4, 1, 1, 0, 3], ![45, 31, 44, 46, 47]),
  (![0, 2, 0, 0], ![4, 1, 0, 0, 4], ![48, 34, 47, 49, 50]),
  (![3, 4, (-2), 0], ![3, 5, 1, 0, 0], ![2, 51, 52, 53, 54]),
  (![2, (7/2), (-3/2), 0], ![3, 5, 0, 1, 0], ![3, 55, 53, 56, 57]),
  (![1, (15/2), (-3/2), 0], ![3, 5, 0, 0, 1], ![4, 58, 54, 57, 59]),
  (![(17/2), 15, (-15/2), 0], ![3, 4, 2, 0, 0], ![6, 52, 60, 61, 62]),
  (![8, (35/2), (-15/2), 0], ![3, 4, 1, 1, 0], ![7, 53, 61, 63, 64])
]

private theorem xNumerator1Chunk0_ok :
    (xNumerator1Chunk0.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk0 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk0 e (gz A0 M0 c0 a0 b0) =
      ((1/2) + 2 * e + (-1/2) * e ^ 2) * (A ^ 4 * M ^ 5) +
      ((5/2) + 7 * e + (-5/2) * e ^ 2) * (A ^ 4 * M ^ 4 * c) +
      ((3/2) + 8 * e + (-3/2) * e ^ 2) * (A ^ 4 * M ^ 4 * b) +
      (1 + 13 * e + (-4) * e ^ 2) * (A ^ 4 * M ^ 3 * c ^ 2) +
      (6 + 21 * e + (-6) * e ^ 2) * (A ^ 4 * M ^ 3 * c * b) +
      ((3/2) + 12 * e + (-3/2) * e ^ 2) * (A ^ 4 * M ^ 3 * b ^ 2) +
      ((-3) + 12 * e + (-2) * e ^ 2) * (A ^ 4 * M ^ 2 * c ^ 3) +
      (1 + 26 * e + (-7) * e ^ 2) * (A ^ 4 * M ^ 2 * c ^ 2 * b) +
      ((9/2) + 21 * e + (-9/2) * e ^ 2) * (A ^ 4 * M ^ 2 * c * b ^ 2) +
      ((1/2) + 8 * e + (-1/2) * e ^ 2) * (A ^ 4 * M ^ 2 * b ^ 3) +
      ((-2) + 4 * e) * (A ^ 4 * M * c ^ 4) +
      ((-3) + 12 * e + (-2) * e ^ 2) * (A ^ 4 * M * c ^ 3 * b) +
      (13 * e + (-3) * e ^ 2) * (A ^ 4 * M * c ^ 2 * b ^ 2) +
      (1 + 7 * e + (-1) * e ^ 2) * (A ^ 4 * M * c * b ^ 3) +
      (2 * e) * (A ^ 4 * M * b ^ 4) +
      (3 + 4 * e + (-2) * e ^ 2) * (A ^ 3 * M ^ 5 * c) +
      (2 + (7/2) * e + (-3/2) * e ^ 2) * (A ^ 3 * M ^ 5 * a) +
      (1 + (15/2) * e + (-3/2) * e ^ 2) * (A ^ 3 * M ^ 5 * b) +
      ((17/2) + 15 * e + (-15/2) * e ^ 2) * (A ^ 3 * M ^ 4 * c ^ 2) +
      (8 + (35/2) * e + (-15/2) * e ^ 2) * (A ^ 3 * M ^ 4 * c * a) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk0, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator1Chunk1 : List DimensionTerm := [
  (![12, (63/2), (-21/2), 0], ![3, 4, 1, 0, 1], ![8, 54, 62, 64, 65]),
  (![6, (29/2), (-9/2), 0], ![3, 4, 0, 1, 1], ![10, 57, 64, 66, 67]),
  (![(3/2), (45/2), (-3), 0], ![3, 4, 0, 0, 2], ![11, 59, 65, 67, 68]),
  (![4, 22, (-8), 0], ![3, 3, 3, 0, 0], ![13, 60, 69, 70, 71]),
  (![9, 36, (-13), 0], ![3, 3, 2, 1, 0], ![14, 61, 70, 72, 73]),
  (![14, 55, (-19), 0], ![3, 3, 2, 0, 1], ![15, 62, 71, 73, 74]),
  (![25, 46, (-19), 0], ![3, 3, 1, 1, 1], ![17, 64, 73, 75, 76]),
  (![12, 51, (-12), 0], ![3, 3, 1, 0, 2], ![18, 65, 74, 76, 77]),
  (![6, (45/2), (-9/2), 0], ![3, 3, 0, 1, 2], ![20, 67, 76, 78, 79]),
  (![0, (45/2), (-3/2), 0], ![3, 3, 0, 0, 3], ![21, 68, 77, 79, 80]),
  (![(-3), 12, (-2), 0], ![3, 2, 4, 0, 0], ![23, 69, 81, 82, 83]),
  (![0, 34, (-9), 0], ![3, 2, 3, 1, 0], ![24, 70, 82, 84, 85]),
  (![0, 34, (-9), 0], ![3, 2, 3, 0, 1], ![25, 71, 83, 85, 86]),
  (![25, 61, (-25), 0], ![3, 2, 2, 1, 1], ![27, 73, 85, 87, 88]),
  (![(9/2), 40, (-21/2), 0], ![3, 2, 2, 0, 2], ![28, 74, 86, 88, 89]),
  (![25, (79/2), (-29/2), 0], ![3, 2, 1, 1, 2], ![30, 76, 88, 90, 91]),
  (![3, (47/2), (-7/2), 0], ![3, 2, 1, 0, 3], ![31, 77, 89, 91, 92]),
  (![2, (31/2), (-3/2), 0], ![3, 2, 0, 1, 3], ![33, 79, 91, 93, 94]),
  (![(-1/2), (15/2), 0, 0], ![3, 2, 0, 0, 4], ![34, 80, 92, 94, 95]),
  (![(-3), 12, (-2), 0], ![3, 1, 4, 1, 0], ![37, 82, 96, 97, 98])
]

private theorem xNumerator1Chunk1_ok :
    (xNumerator1Chunk1.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk1 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk1 e (gz A0 M0 c0 a0 b0) =
      (12 + (63/2) * e + (-21/2) * e ^ 2) * (A ^ 3 * M ^ 4 * c * b) +
      (6 + (29/2) * e + (-9/2) * e ^ 2) * (A ^ 3 * M ^ 4 * a * b) +
      ((3/2) + (45/2) * e + (-3) * e ^ 2) * (A ^ 3 * M ^ 4 * b ^ 2) +
      (4 + 22 * e + (-8) * e ^ 2) * (A ^ 3 * M ^ 3 * c ^ 3) +
      (9 + 36 * e + (-13) * e ^ 2) * (A ^ 3 * M ^ 3 * c ^ 2 * a) +
      (14 + 55 * e + (-19) * e ^ 2) * (A ^ 3 * M ^ 3 * c ^ 2 * b) +
      (25 + 46 * e + (-19) * e ^ 2) * (A ^ 3 * M ^ 3 * c * a * b) +
      (12 + 51 * e + (-12) * e ^ 2) * (A ^ 3 * M ^ 3 * c * b ^ 2) +
      (6 + (45/2) * e + (-9/2) * e ^ 2) * (A ^ 3 * M ^ 3 * a * b ^ 2) +
      ((45/2) * e + (-3/2) * e ^ 2) * (A ^ 3 * M ^ 3 * b ^ 3) +
      ((-3) + 12 * e + (-2) * e ^ 2) * (A ^ 3 * M ^ 2 * c ^ 4) +
      (34 * e + (-9) * e ^ 2) * (A ^ 3 * M ^ 2 * c ^ 3 * a) +
      (34 * e + (-9) * e ^ 2) * (A ^ 3 * M ^ 2 * c ^ 3 * b) +
      (25 + 61 * e + (-25) * e ^ 2) * (A ^ 3 * M ^ 2 * c ^ 2 * a * b) +
      ((9/2) + 40 * e + (-21/2) * e ^ 2) * (A ^ 3 * M ^ 2 * c ^ 2 * b ^ 2) +
      (25 + (79/2) * e + (-29/2) * e ^ 2) * (A ^ 3 * M ^ 2 * c * a * b ^ 2) +
      (3 + (47/2) * e + (-7/2) * e ^ 2) * (A ^ 3 * M ^ 2 * c * b ^ 3) +
      (2 + (31/2) * e + (-3/2) * e ^ 2) * (A ^ 3 * M ^ 2 * a * b ^ 3) +
      ((-1/2) + (15/2) * e) * (A ^ 3 * M ^ 2 * b ^ 4) +
      ((-3) + 12 * e + (-2) * e ^ 2) * (A ^ 3 * M * c ^ 4 * a) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk1, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator1Chunk2 : List DimensionTerm := [
  (![4, 30, (-10), 0], ![3, 1, 3, 1, 1], ![40, 85, 98, 99, 100]),
  (![15, 25, (-11), 0], ![3, 1, 2, 1, 2], ![43, 88, 100, 101, 102]),
  (![8, 11, (-3), 0], ![3, 1, 1, 1, 3], ![46, 91, 102, 103, 104]),
  (![0, 4, 0, 0], ![3, 1, 0, 1, 4], ![49, 94, 104, 105, 106]),
  (![5, 4, (-3), 0], ![2, 5, 2, 0, 0], ![52, 107, 108, 109, 110]),
  (![7, (13/2), (-9/2), 0], ![2, 5, 1, 1, 0], ![53, 111, 109, 112, 113]),
  (![6, (21/2), (-9/2), 0], ![2, 5, 1, 0, 1], ![54, 114, 110, 113, 115]),
  (![2, (5/2), (-3/2), 0], ![2, 5, 0, 2, 0], ![56, 116, 112, 117, 118]),
  (![3, 9, (-3), 0], ![2, 5, 0, 1, 1], ![57, 119, 113, 118, 120]),
  (![0, (21/2), (-3/2), 0], ![2, 5, 0, 0, 2], ![59, 121, 115, 120, 122]),
  (![(17/2), 15, (-15/2), 0], ![2, 4, 3, 0, 0], ![60, 108, 123, 124, 125]),
  (![(39/2), 35, (-33/2), 0], ![2, 4, 2, 1, 0], ![61, 109, 124, 126, 127]),
  (![(39/2), 35, (-33/2), 0], ![2, 4, 2, 0, 1], ![62, 110, 125, 127, 128]),
  (![8, (37/2), (-15/2), 0], ![2, 4, 1, 2, 0], ![63, 112, 126, 129, 130]),
  (![28, (99/2), (-45/2), 0], ![2, 4, 1, 1, 1], ![64, 113, 127, 130, 131]),
  (![(21/2), 39, (-21/2), 0], ![2, 4, 1, 0, 2], ![65, 115, 128, 131, 132]),
  (![7, (11/2), (-9/2), 0], ![2, 4, 0, 2, 1], ![66, 118, 130, 133, 134]),
  (![(9/2), (57/2), (-6), 0], ![2, 4, 0, 1, 2], ![67, 120, 131, 134, 135]),
  (![(-3/2), 21, (-3/2), 0], ![2, 4, 0, 0, 3], ![68, 122, 132, 135, 136]),
  (![1, 13, (-4), 0], ![2, 3, 4, 0, 0], ![69, 123, 137, 138, 139])
]

private theorem xNumerator1Chunk2_ok :
    (xNumerator1Chunk2.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk2 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk2 e (gz A0 M0 c0 a0 b0) =
      (4 + 30 * e + (-10) * e ^ 2) * (A ^ 3 * M * c ^ 3 * a * b) +
      (15 + 25 * e + (-11) * e ^ 2) * (A ^ 3 * M * c ^ 2 * a * b ^ 2) +
      (8 + 11 * e + (-3) * e ^ 2) * (A ^ 3 * M * c * a * b ^ 3) +
      (4 * e) * (A ^ 3 * M * a * b ^ 4) +
      (5 + 4 * e + (-3) * e ^ 2) * (A ^ 2 * M ^ 5 * c ^ 2) +
      (7 + (13/2) * e + (-9/2) * e ^ 2) * (A ^ 2 * M ^ 5 * c * a) +
      (6 + (21/2) * e + (-9/2) * e ^ 2) * (A ^ 2 * M ^ 5 * c * b) +
      (2 + (5/2) * e + (-3/2) * e ^ 2) * (A ^ 2 * M ^ 5 * a ^ 2) +
      (3 + 9 * e + (-3) * e ^ 2) * (A ^ 2 * M ^ 5 * a * b) +
      ((21/2) * e + (-3/2) * e ^ 2) * (A ^ 2 * M ^ 5 * b ^ 2) +
      ((17/2) + 15 * e + (-15/2) * e ^ 2) * (A ^ 2 * M ^ 4 * c ^ 3) +
      ((39/2) + 35 * e + (-33/2) * e ^ 2) * (A ^ 2 * M ^ 4 * c ^ 2 * a) +
      ((39/2) + 35 * e + (-33/2) * e ^ 2) * (A ^ 2 * M ^ 4 * c ^ 2 * b) +
      (8 + (37/2) * e + (-15/2) * e ^ 2) * (A ^ 2 * M ^ 4 * c * a ^ 2) +
      (28 + (99/2) * e + (-45/2) * e ^ 2) * (A ^ 2 * M ^ 4 * c * a * b) +
      ((21/2) + 39 * e + (-21/2) * e ^ 2) * (A ^ 2 * M ^ 4 * c * b ^ 2) +
      (7 + (11/2) * e + (-9/2) * e ^ 2) * (A ^ 2 * M ^ 4 * a ^ 2 * b) +
      ((9/2) + (57/2) * e + (-6) * e ^ 2) * (A ^ 2 * M ^ 4 * a * b ^ 2) +
      ((-3/2) + 21 * e + (-3/2) * e ^ 2) * (A ^ 2 * M ^ 4 * b ^ 3) +
      (1 + 13 * e + (-4) * e ^ 2) * (A ^ 2 * M ^ 3 * c ^ 4) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator1Chunk3 : List DimensionTerm := [
  (![14, 55, (-19), 0], ![2, 3, 3, 1, 0], ![70, 124, 138, 140, 141]),
  (![9, 36, (-13), 0], ![2, 3, 3, 0, 1], ![71, 125, 139, 141, 142]),
  (![(21/2), 43, (-27/2), 0], ![2, 3, 2, 2, 0], ![72, 126, 140, 143, 144]),
  (![50, 100, (-44), 0], ![2, 3, 2, 1, 1], ![73, 127, 141, 144, 145]),
  (![(21/2), 43, (-27/2), 0], ![2, 3, 2, 0, 2], ![74, 128, 142, 145, 146]),
  (![27, 33, (-19), 0], ![2, 3, 1, 2, 1], ![75, 130, 144, 147, 148]),
  (![38, (131/2), (-53/2), 0], ![2, 3, 1, 1, 2], ![76, 131, 145, 148, 149]),
  (![3, (57/2), (-9/2), 0], ![2, 3, 1, 0, 3], ![77, 132, 146, 149, 150]),
  (![(11/2), (11/2), (-4), 0], ![2, 3, 0, 2, 2], ![78, 134, 148, 151, 152]),
  (![0, 30, (-3), 0], ![2, 3, 0, 1, 3], ![79, 135, 149, 152, 153]),
  (![(-3/2), (21/2), 0, 0], ![2, 3, 0, 0, 4], ![80, 136, 150, 153, 154]),
  (![1, 26, (-7), 0], ![2, 2, 4, 1, 0], ![82, 138, 155, 156, 157]),
  (![(9/2), 40, (-21/2), 0], ![2, 2, 3, 2, 0], ![84, 140, 156, 158, 159]),
  (![25, 61, (-25), 0], ![2, 2, 3, 1, 1], ![85, 141, 157, 159, 160]),
  (![(71/2), 53, (-51/2), 0], ![2, 2, 2, 2, 1], ![87, 144, 159, 161, 162]),
  (![(71/2), 53, (-51/2), 0], ![2, 2, 2, 1, 2], ![88, 145, 160, 162, 163]),
  (![(47/2), (29/2), (-13), 0], ![2, 2, 1, 2, 2], ![90, 148, 162, 164, 165]),
  (![16, (45/2), (-15/2), 0], ![2, 2, 1, 1, 3], ![91, 149, 163, 165, 166]),
  (![(-3/2), (9/2), (-1), 0], ![2, 2, 0, 2, 3], ![93, 152, 165, 167, 168]),
  (![(-3/2), (21/2), 0, 0], ![2, 2, 0, 1, 4], ![94, 153, 166, 168, 169])
]

private theorem xNumerator1Chunk3_ok :
    (xNumerator1Chunk3.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk3 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk3 e (gz A0 M0 c0 a0 b0) =
      (14 + 55 * e + (-19) * e ^ 2) * (A ^ 2 * M ^ 3 * c ^ 3 * a) +
      (9 + 36 * e + (-13) * e ^ 2) * (A ^ 2 * M ^ 3 * c ^ 3 * b) +
      ((21/2) + 43 * e + (-27/2) * e ^ 2) * (A ^ 2 * M ^ 3 * c ^ 2 * a ^ 2) +
      (50 + 100 * e + (-44) * e ^ 2) * (A ^ 2 * M ^ 3 * c ^ 2 * a * b) +
      ((21/2) + 43 * e + (-27/2) * e ^ 2) * (A ^ 2 * M ^ 3 * c ^ 2 * b ^ 2) +
      (27 + 33 * e + (-19) * e ^ 2) * (A ^ 2 * M ^ 3 * c * a ^ 2 * b) +
      (38 + (131/2) * e + (-53/2) * e ^ 2) * (A ^ 2 * M ^ 3 * c * a * b ^ 2) +
      (3 + (57/2) * e + (-9/2) * e ^ 2) * (A ^ 2 * M ^ 3 * c * b ^ 3) +
      ((11/2) + (11/2) * e + (-4) * e ^ 2) * (A ^ 2 * M ^ 3 * a ^ 2 * b ^ 2) +
      (30 * e + (-3) * e ^ 2) * (A ^ 2 * M ^ 3 * a * b ^ 3) +
      ((-3/2) + (21/2) * e) * (A ^ 2 * M ^ 3 * b ^ 4) +
      (1 + 26 * e + (-7) * e ^ 2) * (A ^ 2 * M ^ 2 * c ^ 4 * a) +
      ((9/2) + 40 * e + (-21/2) * e ^ 2) * (A ^ 2 * M ^ 2 * c ^ 3 * a ^ 2) +
      (25 + 61 * e + (-25) * e ^ 2) * (A ^ 2 * M ^ 2 * c ^ 3 * a * b) +
      ((71/2) + 53 * e + (-51/2) * e ^ 2) * (A ^ 2 * M ^ 2 * c ^ 2 * a ^ 2 * b) +
      ((71/2) + 53 * e + (-51/2) * e ^ 2) * (A ^ 2 * M ^ 2 * c ^ 2 * a * b ^ 2) +
      ((47/2) + (29/2) * e + (-13) * e ^ 2) * (A ^ 2 * M ^ 2 * c * a ^ 2 * b ^ 2) +
      (16 + (45/2) * e + (-15/2) * e ^ 2) * (A ^ 2 * M ^ 2 * c * a * b ^ 3) +
      ((-3/2) + (9/2) * e + (-1) * e ^ 2) * (A ^ 2 * M ^ 2 * a ^ 2 * b ^ 3) +
      ((-3/2) + (21/2) * e) * (A ^ 2 * M ^ 2 * a * b ^ 4) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk3, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator1Chunk4 : List DimensionTerm := [
  (![0, 13, (-3), 0], ![2, 1, 4, 2, 0], ![97, 156, 170, 171, 172]),
  (![15, 25, (-11), 0], ![2, 1, 3, 2, 1], ![99, 159, 172, 173, 174]),
  (![22, 10, (-10), 0], ![2, 1, 2, 2, 2], ![101, 162, 174, 175, 176]),
  (![5, 0, (-2), 0], ![2, 1, 1, 2, 3], ![103, 165, 176, 177, 178]),
  (![(-2), 2, 0, 0], ![2, 1, 0, 2, 4], ![105, 168, 178, 179, 180]),
  (![3, 4, (-2), 0], ![1, 5, 3, 0, 0], ![108, 181, 182, 183, 184]),
  (![6, (21/2), (-9/2), 0], ![1, 5, 2, 1, 0], ![109, 185, 183, 186, 187]),
  (![7, (13/2), (-9/2), 0], ![1, 5, 2, 0, 1], ![110, 188, 184, 187, 189]),
  (![3, 9, (-3), 0], ![1, 5, 1, 2, 0], ![112, 190, 186, 191, 192]),
  (![8, 10, (-6), 0], ![1, 5, 1, 1, 1], ![113, 193, 187, 192, 194]),
  (![3, 9, (-3), 0], ![1, 5, 1, 0, 2], ![115, 195, 189, 194, 196]),
  (![0, (5/2), (-1/2), 0], ![1, 5, 0, 3, 0], ![117, 197, 191, 198, 199]),
  (![1, (7/2), (-3/2), 0], ![1, 5, 0, 2, 1], ![118, 200, 192, 199, 201]),
  (![0, (15/2), (-3/2), 0], ![1, 5, 0, 1, 2], ![120, 202, 194, 201, 203]),
  (![(-1), (13/2), (-1/2), 0], ![1, 5, 0, 0, 3], ![122, 204, 196, 203, 205]),
  (![(5/2), 7, (-5/2), 0], ![1, 4, 4, 0, 0], ![123, 182, 206, 207, 208]),
  (![12, (63/2), (-21/2), 0], ![1, 4, 3, 1, 0], ![124, 183, 207, 209, 210]),
  (![8, (35/2), (-15/2), 0], ![1, 4, 3, 0, 1], ![125, 184, 208, 210, 211]),
  (![(21/2), 39, (-21/2), 0], ![1, 4, 2, 2, 0], ![126, 186, 209, 212, 213]),
  (![28, (99/2), (-45/2), 0], ![1, 4, 2, 1, 1], ![127, 187, 210, 213, 214])
]

private theorem xNumerator1Chunk4_ok :
    (xNumerator1Chunk4.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk4 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk4 e (gz A0 M0 c0 a0 b0) =
      (13 * e + (-3) * e ^ 2) * (A ^ 2 * M * c ^ 4 * a ^ 2) +
      (15 + 25 * e + (-11) * e ^ 2) * (A ^ 2 * M * c ^ 3 * a ^ 2 * b) +
      (22 + 10 * e + (-10) * e ^ 2) * (A ^ 2 * M * c ^ 2 * a ^ 2 * b ^ 2) +
      (5 + (-2) * e ^ 2) * (A ^ 2 * M * c * a ^ 2 * b ^ 3) +
      ((-2) + 2 * e) * (A ^ 2 * M * a ^ 2 * b ^ 4) +
      (3 + 4 * e + (-2) * e ^ 2) * (A * M ^ 5 * c ^ 3) +
      (6 + (21/2) * e + (-9/2) * e ^ 2) * (A * M ^ 5 * c ^ 2 * a) +
      (7 + (13/2) * e + (-9/2) * e ^ 2) * (A * M ^ 5 * c ^ 2 * b) +
      (3 + 9 * e + (-3) * e ^ 2) * (A * M ^ 5 * c * a ^ 2) +
      (8 + 10 * e + (-6) * e ^ 2) * (A * M ^ 5 * c * a * b) +
      (3 + 9 * e + (-3) * e ^ 2) * (A * M ^ 5 * c * b ^ 2) +
      ((5/2) * e + (-1/2) * e ^ 2) * (A * M ^ 5 * a ^ 3) +
      (1 + (7/2) * e + (-3/2) * e ^ 2) * (A * M ^ 5 * a ^ 2 * b) +
      ((15/2) * e + (-3/2) * e ^ 2) * (A * M ^ 5 * a * b ^ 2) +
      ((-1) + (13/2) * e + (-1/2) * e ^ 2) * (A * M ^ 5 * b ^ 3) +
      ((5/2) + 7 * e + (-5/2) * e ^ 2) * (A * M ^ 4 * c ^ 4) +
      (12 + (63/2) * e + (-21/2) * e ^ 2) * (A * M ^ 4 * c ^ 3 * a) +
      (8 + (35/2) * e + (-15/2) * e ^ 2) * (A * M ^ 4 * c ^ 3 * b) +
      ((21/2) + 39 * e + (-21/2) * e ^ 2) * (A * M ^ 4 * c ^ 2 * a ^ 2) +
      (28 + (99/2) * e + (-45/2) * e ^ 2) * (A * M ^ 4 * c ^ 2 * a * b) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator1Chunk5 : List DimensionTerm := [
  (![8, (37/2), (-15/2), 0], ![1, 4, 2, 0, 2], ![128, 189, 211, 214, 215]),
  (![1, (29/2), (-5/2), 0], ![1, 4, 1, 3, 0], ![129, 191, 212, 216, 217]),
  (![15, (61/2), (-27/2), 0], ![1, 4, 1, 2, 1], ![130, 192, 213, 217, 218]),
  (![15, (61/2), (-27/2), 0], ![1, 4, 1, 1, 2], ![131, 194, 214, 218, 219]),
  (![1, (29/2), (-5/2), 0], ![1, 4, 1, 0, 3], ![132, 196, 215, 219, 220]),
  (![1, (3/2), (-3/2), 0], ![1, 4, 0, 3, 1], ![133, 199, 217, 221, 222]),
  (![(5/2), (3/2), (-3), 0], ![1, 4, 0, 2, 2], ![134, 201, 218, 222, 223]),
  (![(-3), (33/2), (-3/2), 0], ![1, 4, 0, 1, 3], ![135, 203, 219, 223, 224]),
  (![(-3/2), (13/2), 0, 0], ![1, 4, 0, 0, 4], ![136, 205, 220, 224, 225]),
  (![6, 21, (-6), 0], ![1, 3, 4, 1, 0], ![138, 207, 226, 227, 228]),
  (![12, 51, (-12), 0], ![1, 3, 3, 2, 0], ![140, 209, 227, 229, 230]),
  (![25, 46, (-19), 0], ![1, 3, 3, 1, 1], ![141, 210, 228, 230, 231]),
  (![3, (57/2), (-9/2), 0], ![1, 3, 2, 3, 0], ![143, 212, 229, 232, 233]),
  (![38, (131/2), (-53/2), 0], ![1, 3, 2, 2, 1], ![144, 213, 230, 233, 234]),
  (![27, 33, (-19), 0], ![1, 3, 2, 1, 2], ![145, 214, 231, 234, 235]),
  (![9, 13, (-6), 0], ![1, 3, 1, 3, 1], ![147, 217, 233, 236, 237]),
  (![20, 10, (-14), 0], ![1, 3, 1, 2, 2], ![148, 218, 234, 237, 238]),
  (![9, 13, (-6), 0], ![1, 3, 1, 1, 3], ![149, 219, 235, 238, 239]),
  (![0, (-6), (-1), 0], ![1, 3, 0, 3, 2], ![151, 222, 237, 240, 241]),
  (![(-4), 1, (-1), 0], ![1, 3, 0, 2, 3], ![152, 223, 238, 241, 242])
]

private theorem xNumerator1Chunk5_ok :
    (xNumerator1Chunk5.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk5 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk5 e (gz A0 M0 c0 a0 b0) =
      (8 + (37/2) * e + (-15/2) * e ^ 2) * (A * M ^ 4 * c ^ 2 * b ^ 2) +
      (1 + (29/2) * e + (-5/2) * e ^ 2) * (A * M ^ 4 * c * a ^ 3) +
      (15 + (61/2) * e + (-27/2) * e ^ 2) * (A * M ^ 4 * c * a ^ 2 * b) +
      (15 + (61/2) * e + (-27/2) * e ^ 2) * (A * M ^ 4 * c * a * b ^ 2) +
      (1 + (29/2) * e + (-5/2) * e ^ 2) * (A * M ^ 4 * c * b ^ 3) +
      (1 + (3/2) * e + (-3/2) * e ^ 2) * (A * M ^ 4 * a ^ 3 * b) +
      ((5/2) + (3/2) * e + (-3) * e ^ 2) * (A * M ^ 4 * a ^ 2 * b ^ 2) +
      ((-3) + (33/2) * e + (-3/2) * e ^ 2) * (A * M ^ 4 * a * b ^ 3) +
      ((-3/2) + (13/2) * e) * (A * M ^ 4 * b ^ 4) +
      (6 + 21 * e + (-6) * e ^ 2) * (A * M ^ 3 * c ^ 4 * a) +
      (12 + 51 * e + (-12) * e ^ 2) * (A * M ^ 3 * c ^ 3 * a ^ 2) +
      (25 + 46 * e + (-19) * e ^ 2) * (A * M ^ 3 * c ^ 3 * a * b) +
      (3 + (57/2) * e + (-9/2) * e ^ 2) * (A * M ^ 3 * c ^ 2 * a ^ 3) +
      (38 + (131/2) * e + (-53/2) * e ^ 2) * (A * M ^ 3 * c ^ 2 * a ^ 2 * b) +
      (27 + 33 * e + (-19) * e ^ 2) * (A * M ^ 3 * c ^ 2 * a * b ^ 2) +
      (9 + 13 * e + (-6) * e ^ 2) * (A * M ^ 3 * c * a ^ 3 * b) +
      (20 + 10 * e + (-14) * e ^ 2) * (A * M ^ 3 * c * a ^ 2 * b ^ 2) +
      (9 + 13 * e + (-6) * e ^ 2) * (A * M ^ 3 * c * a * b ^ 3) +
      ((-6) * e + (-1) * e ^ 2) * (A * M ^ 3 * a ^ 3 * b ^ 2) +
      ((-4) + 1 * e + (-1) * e ^ 2) * (A * M ^ 3 * a ^ 2 * b ^ 3) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk5, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator1Chunk6 : List DimensionTerm := [
  (![(-3), 9, 0, 0], ![1, 3, 0, 1, 4], ![153, 224, 239, 242, 243]),
  (![(9/2), 21, (-9/2), 0], ![1, 2, 4, 2, 0], ![156, 227, 244, 245, 246]),
  (![3, (47/2), (-7/2), 0], ![1, 2, 3, 3, 0], ![158, 229, 245, 247, 248]),
  (![25, (79/2), (-29/2), 0], ![1, 2, 3, 2, 1], ![159, 230, 246, 248, 249]),
  (![16, (45/2), (-15/2), 0], ![1, 2, 2, 3, 1], ![161, 233, 248, 250, 251]),
  (![(47/2), (29/2), (-13), 0], ![1, 2, 2, 2, 2], ![162, 234, 249, 251, 252]),
  (![4, (-7), (-3), 0], ![1, 2, 1, 3, 2], ![164, 237, 251, 253, 254]),
  (![4, (-7), (-3), 0], ![1, 2, 1, 2, 3], ![165, 238, 252, 254, 255]),
  (![(-3), (-5), 0, 0], ![1, 2, 0, 3, 3], ![167, 241, 254, 256, 257]),
  (![(-5), 3, 0, 0], ![1, 2, 0, 2, 4], ![168, 242, 255, 257, 258]),
  (![1, 7, (-1), 0], ![1, 1, 4, 3, 0], ![171, 245, 259, 260, 261]),
  (![8, 11, (-3), 0], ![1, 1, 3, 3, 1], ![173, 248, 261, 262, 263]),
  (![5, 0, (-2), 0], ![1, 1, 2, 3, 2], ![175, 251, 263, 264, 265]),
  (![(-4), (-4), 0, 0], ![1, 1, 1, 3, 3], ![177, 254, 265, 266, 267]),
  (![(-2), 0, 0, 0], ![1, 1, 0, 3, 4], ![179, 257, 267, 268, 269]),
  (![(1/2), 2, (-1/2), 0], ![0, 5, 4, 0, 0], ![182, 270, 271, 272, 273]),
  (![1, (15/2), (-3/2), 0], ![0, 5, 3, 1, 0], ![183, 274, 272, 275, 276]),
  (![2, (7/2), (-3/2), 0], ![0, 5, 3, 0, 1], ![184, 277, 273, 276, 278]),
  (![0, (21/2), (-3/2), 0], ![0, 5, 2, 2, 0], ![186, 279, 275, 280, 281]),
  (![3, 9, (-3), 0], ![0, 5, 2, 1, 1], ![187, 282, 276, 281, 283])
]

private theorem xNumerator1Chunk6_ok :
    (xNumerator1Chunk6.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk6 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk6 e (gz A0 M0 c0 a0 b0) =
      ((-3) + 9 * e) * (A * M ^ 3 * a * b ^ 4) +
      ((9/2) + 21 * e + (-9/2) * e ^ 2) * (A * M ^ 2 * c ^ 4 * a ^ 2) +
      (3 + (47/2) * e + (-7/2) * e ^ 2) * (A * M ^ 2 * c ^ 3 * a ^ 3) +
      (25 + (79/2) * e + (-29/2) * e ^ 2) * (A * M ^ 2 * c ^ 3 * a ^ 2 * b) +
      (16 + (45/2) * e + (-15/2) * e ^ 2) * (A * M ^ 2 * c ^ 2 * a ^ 3 * b) +
      ((47/2) + (29/2) * e + (-13) * e ^ 2) * (A * M ^ 2 * c ^ 2 * a ^ 2 * b ^ 2) +
      (4 + (-7) * e + (-3) * e ^ 2) * (A * M ^ 2 * c * a ^ 3 * b ^ 2) +
      (4 + (-7) * e + (-3) * e ^ 2) * (A * M ^ 2 * c * a ^ 2 * b ^ 3) +
      ((-3) + (-5) * e) * (A * M ^ 2 * a ^ 3 * b ^ 3) +
      ((-5) + 3 * e) * (A * M ^ 2 * a ^ 2 * b ^ 4) +
      (1 + 7 * e + (-1) * e ^ 2) * (A * M * c ^ 4 * a ^ 3) +
      (8 + 11 * e + (-3) * e ^ 2) * (A * M * c ^ 3 * a ^ 3 * b) +
      (5 + (-2) * e ^ 2) * (A * M * c ^ 2 * a ^ 3 * b ^ 2) +
      ((-4) + (-4) * e) * (A * M * c * a ^ 3 * b ^ 3) +
      ((-2)) * (A * M * a ^ 3 * b ^ 4) +
      ((1/2) + 2 * e + (-1/2) * e ^ 2) * (M ^ 5 * c ^ 4) +
      (1 + (15/2) * e + (-3/2) * e ^ 2) * (M ^ 5 * c ^ 3 * a) +
      (2 + (7/2) * e + (-3/2) * e ^ 2) * (M ^ 5 * c ^ 3 * b) +
      ((21/2) * e + (-3/2) * e ^ 2) * (M ^ 5 * c ^ 2 * a ^ 2) +
      (3 + 9 * e + (-3) * e ^ 2) * (M ^ 5 * c ^ 2 * a * b) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk6, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator1Chunk7 : List DimensionTerm := [
  (![2, (5/2), (-3/2), 0], ![0, 5, 2, 0, 2], ![189, 284, 278, 283, 285]),
  (![(-1), (13/2), (-1/2), 0], ![0, 5, 1, 3, 0], ![191, 286, 280, 287, 288]),
  (![0, (15/2), (-3/2), 0], ![0, 5, 1, 2, 1], ![192, 289, 281, 288, 290]),
  (![1, (7/2), (-3/2), 0], ![0, 5, 1, 1, 2], ![194, 291, 283, 290, 292]),
  (![0, (5/2), (-1/2), 0], ![0, 5, 1, 0, 3], ![196, 293, 285, 292, 294]),
  (![(-1/2), (3/2), 0, 0], ![0, 5, 0, 4, 0], ![198, 295, 287, 296, 297]),
  (![(-1), 2, 0, 0], ![0, 5, 0, 3, 1], ![199, 298, 288, 297, 299]),
  (![(-1), 1, 0, 0], ![0, 5, 0, 2, 2], ![201, 300, 290, 299, 301]),
  (![(-1), 2, 0, 0], ![0, 5, 0, 1, 3], ![203, 302, 292, 301, 303]),
  (![(-1/2), (3/2), 0, 0], ![0, 5, 0, 0, 4], ![205, 304, 294, 303, 305]),
  (![(3/2), 8, (-3/2), 0], ![0, 4, 4, 1, 0], ![207, 272, 306, 307, 308]),
  (![(3/2), (45/2), (-3), 0], ![0, 4, 3, 2, 0], ![209, 275, 307, 309, 310]),
  (![6, (29/2), (-9/2), 0], ![0, 4, 3, 1, 1], ![210, 276, 308, 310, 311]),
  (![(-3/2), 21, (-3/2), 0], ![0, 4, 2, 3, 0], ![212, 280, 309, 312, 313]),
  (![(9/2), (57/2), (-6), 0], ![0, 4, 2, 2, 1], ![213, 281, 310, 313, 314]),
  (![7, (11/2), (-9/2), 0], ![0, 4, 2, 1, 2], ![214, 283, 311, 314, 315]),
  (![(-3/2), (13/2), 0, 0], ![0, 4, 1, 4, 0], ![216, 287, 312, 316, 317]),
  (![(-3), (33/2), (-3/2), 0], ![0, 4, 1, 3, 1], ![217, 288, 313, 317, 318]),
  (![(5/2), (3/2), (-3), 0], ![0, 4, 1, 2, 2], ![218, 290, 314, 318, 319]),
  (![1, (3/2), (-3/2), 0], ![0, 4, 1, 1, 3], ![219, 292, 315, 319, 320])
]

private theorem xNumerator1Chunk7_ok :
    (xNumerator1Chunk7.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk7 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk7 e (gz A0 M0 c0 a0 b0) =
      (2 + (5/2) * e + (-3/2) * e ^ 2) * (M ^ 5 * c ^ 2 * b ^ 2) +
      ((-1) + (13/2) * e + (-1/2) * e ^ 2) * (M ^ 5 * c * a ^ 3) +
      ((15/2) * e + (-3/2) * e ^ 2) * (M ^ 5 * c * a ^ 2 * b) +
      (1 + (7/2) * e + (-3/2) * e ^ 2) * (M ^ 5 * c * a * b ^ 2) +
      ((5/2) * e + (-1/2) * e ^ 2) * (M ^ 5 * c * b ^ 3) +
      ((-1/2) + (3/2) * e) * (M ^ 5 * a ^ 4) +
      ((-1) + 2 * e) * (M ^ 5 * a ^ 3 * b) +
      ((-1) + 1 * e) * (M ^ 5 * a ^ 2 * b ^ 2) +
      ((-1) + 2 * e) * (M ^ 5 * a * b ^ 3) +
      ((-1/2) + (3/2) * e) * (M ^ 5 * b ^ 4) +
      ((3/2) + 8 * e + (-3/2) * e ^ 2) * (M ^ 4 * c ^ 4 * a) +
      ((3/2) + (45/2) * e + (-3) * e ^ 2) * (M ^ 4 * c ^ 3 * a ^ 2) +
      (6 + (29/2) * e + (-9/2) * e ^ 2) * (M ^ 4 * c ^ 3 * a * b) +
      ((-3/2) + 21 * e + (-3/2) * e ^ 2) * (M ^ 4 * c ^ 2 * a ^ 3) +
      ((9/2) + (57/2) * e + (-6) * e ^ 2) * (M ^ 4 * c ^ 2 * a ^ 2 * b) +
      (7 + (11/2) * e + (-9/2) * e ^ 2) * (M ^ 4 * c ^ 2 * a * b ^ 2) +
      ((-3/2) + (13/2) * e) * (M ^ 4 * c * a ^ 4) +
      ((-3) + (33/2) * e + (-3/2) * e ^ 2) * (M ^ 4 * c * a ^ 3 * b) +
      ((5/2) + (3/2) * e + (-3) * e ^ 2) * (M ^ 4 * c * a ^ 2 * b ^ 2) +
      (1 + (3/2) * e + (-3/2) * e ^ 2) * (M ^ 4 * c * a * b ^ 3) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk7, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator1Chunk8 : List DimensionTerm := [
  (![(-3/2), (5/2), 0, 0], ![0, 4, 0, 4, 1], ![221, 297, 317, 321, 322]),
  (![(-3/2), (-5/2), 0, 0], ![0, 4, 0, 3, 2], ![222, 299, 318, 322, 323]),
  (![(-3/2), (-5/2), 0, 0], ![0, 4, 0, 2, 3], ![223, 301, 319, 323, 324]),
  (![(-3/2), (5/2), 0, 0], ![0, 4, 0, 1, 4], ![224, 303, 320, 324, 325]),
  (![(3/2), 12, (-3/2), 0], ![0, 3, 4, 2, 0], ![227, 307, 326, 327, 328]),
  (![0, (45/2), (-3/2), 0], ![0, 3, 3, 3, 0], ![229, 309, 327, 329, 330]),
  (![6, (45/2), (-9/2), 0], ![0, 3, 3, 2, 1], ![230, 310, 328, 330, 331]),
  (![(-3/2), (21/2), 0, 0], ![0, 3, 2, 4, 0], ![232, 312, 329, 332, 333]),
  (![0, 30, (-3), 0], ![0, 3, 2, 3, 1], ![233, 313, 330, 333, 334]),
  (![(11/2), (11/2), (-4), 0], ![0, 3, 2, 2, 2], ![234, 314, 331, 334, 335]),
  (![(-3), 9, 0, 0], ![0, 3, 1, 4, 1], ![236, 317, 333, 336, 337]),
  (![(-4), 1, (-1), 0], ![0, 3, 1, 3, 2], ![237, 318, 334, 337, 338]),
  (![0, (-6), (-1), 0], ![0, 3, 1, 2, 3], ![238, 319, 335, 338, 339]),
  (![(-3), 1, 0, 0], ![0, 3, 0, 4, 2], ![240, 322, 337, 340, 341]),
  (![(-2), (-6), 0, 0], ![0, 3, 0, 3, 3], ![241, 323, 338, 341, 342]),
  (![(-3), 1, 0, 0], ![0, 3, 0, 2, 4], ![242, 324, 339, 342, 343]),
  (![(1/2), 8, (-1/2), 0], ![0, 2, 4, 3, 0], ![245, 327, 344, 345, 346]),
  (![(-1/2), (15/2), 0, 0], ![0, 2, 3, 4, 0], ![247, 329, 345, 347, 348]),
  (![2, (31/2), (-3/2), 0], ![0, 2, 3, 3, 1], ![248, 330, 346, 348, 349]),
  (![(-3/2), (21/2), 0, 0], ![0, 2, 2, 4, 1], ![250, 333, 348, 350, 351])
]

private theorem xNumerator1Chunk8_ok :
    (xNumerator1Chunk8.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk8 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk8 e (gz A0 M0 c0 a0 b0) =
      ((-3/2) + (5/2) * e) * (M ^ 4 * a ^ 4 * b) +
      ((-3/2) + (-5/2) * e) * (M ^ 4 * a ^ 3 * b ^ 2) +
      ((-3/2) + (-5/2) * e) * (M ^ 4 * a ^ 2 * b ^ 3) +
      ((-3/2) + (5/2) * e) * (M ^ 4 * a * b ^ 4) +
      ((3/2) + 12 * e + (-3/2) * e ^ 2) * (M ^ 3 * c ^ 4 * a ^ 2) +
      ((45/2) * e + (-3/2) * e ^ 2) * (M ^ 3 * c ^ 3 * a ^ 3) +
      (6 + (45/2) * e + (-9/2) * e ^ 2) * (M ^ 3 * c ^ 3 * a ^ 2 * b) +
      ((-3/2) + (21/2) * e) * (M ^ 3 * c ^ 2 * a ^ 4) +
      (30 * e + (-3) * e ^ 2) * (M ^ 3 * c ^ 2 * a ^ 3 * b) +
      ((11/2) + (11/2) * e + (-4) * e ^ 2) * (M ^ 3 * c ^ 2 * a ^ 2 * b ^ 2) +
      ((-3) + 9 * e) * (M ^ 3 * c * a ^ 4 * b) +
      ((-4) + 1 * e + (-1) * e ^ 2) * (M ^ 3 * c * a ^ 3 * b ^ 2) +
      ((-6) * e + (-1) * e ^ 2) * (M ^ 3 * c * a ^ 2 * b ^ 3) +
      ((-3) + 1 * e) * (M ^ 3 * a ^ 4 * b ^ 2) +
      ((-2) + (-6) * e) * (M ^ 3 * a ^ 3 * b ^ 3) +
      ((-3) + 1 * e) * (M ^ 3 * a ^ 2 * b ^ 4) +
      ((1/2) + 8 * e + (-1/2) * e ^ 2) * (M ^ 2 * c ^ 4 * a ^ 3) +
      ((-1/2) + (15/2) * e) * (M ^ 2 * c ^ 3 * a ^ 4) +
      (2 + (31/2) * e + (-3/2) * e ^ 2) * (M ^ 2 * c ^ 3 * a ^ 3 * b) +
      ((-3/2) + (21/2) * e) * (M ^ 2 * c ^ 2 * a ^ 4 * b) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk8, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

private def xNumerator1Chunk9 : List DimensionTerm := [
  (![(-3/2), (9/2), (-1), 0], ![0, 2, 2, 3, 2], ![251, 334, 349, 351, 352]),
  (![(-5), 3, 0, 0], ![0, 2, 1, 4, 2], ![253, 337, 351, 353, 354]),
  (![(-3), (-5), 0, 0], ![0, 2, 1, 3, 3], ![254, 338, 352, 354, 355]),
  (![(-2), 0, 0, 0], ![0, 2, 0, 4, 3], ![256, 341, 354, 356, 357]),
  (![(-2), 0, 0, 0], ![0, 2, 0, 3, 4], ![257, 342, 355, 357, 358]),
  (![0, 2, 0, 0], ![0, 1, 4, 4, 0], ![260, 345, 359, 360, 361]),
  (![0, 4, 0, 0], ![0, 1, 3, 4, 1], ![262, 348, 361, 362, 363]),
  (![(-2), 2, 0, 0], ![0, 1, 2, 4, 2], ![264, 351, 363, 364, 365]),
  (![(-2), 0, 0, 0], ![0, 1, 1, 4, 3], ![266, 354, 365, 366, 367])
]

private theorem xNumerator1Chunk9_ok :
    (xNumerator1Chunk9.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by decide +kernel

private theorem eval_xNumerator1Chunk9 (e A M c a b : ℂ) (A0 M0 c0 a0 b0 : ℝ)
    (h : (A0 : ℂ) = A ∧ (M0 : ℂ) = M ∧ (c0 : ℂ) = c ∧
      (a0 : ℂ) = a ∧ (b0 : ℂ) = b) :
    evalDimensionTerms xNumerator1Chunk9 e (gz A0 M0 c0 a0 b0) =
      ((-3/2) + (9/2) * e + (-1) * e ^ 2) * (M ^ 2 * c ^ 2 * a ^ 3 * b ^ 2) +
      ((-5) + 3 * e) * (M ^ 2 * c * a ^ 4 * b ^ 2) +
      ((-3) + (-5) * e) * (M ^ 2 * c * a ^ 3 * b ^ 3) +
      ((-2)) * (M ^ 2 * a ^ 4 * b ^ 3) +
      ((-2)) * (M ^ 2 * a ^ 3 * b ^ 4) +
      (2 * e) * (M * c ^ 4 * a ^ 4) +
      (4 * e) * (M * c ^ 3 * a ^ 4 * b) +
      ((-2) + 2 * e) * (M * c ^ 2 * a ^ 4 * b ^ 2) +
      ((-2)) * (M * c * a ^ 4 * b ^ 3) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [evalDimensionTerms, xNumerator1Chunk9, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_four, Fin.prod_univ_five, gz, Matrix.cons_val]
  norm_num
  ring

/-- The monomial expansion grouped by the simplex exponents. -/
def xNumeratorTerms1 :
    List DimensionTerm :=
    xNumerator1Chunk0 ++
    xNumerator1Chunk1 ++
    xNumerator1Chunk2 ++
    xNumerator1Chunk3 ++
    xNumerator1Chunk4 ++
    xNumerator1Chunk5 ++
    xNumerator1Chunk6 ++
    xNumerator1Chunk7 ++
    xNumerator1Chunk8 ++
    xNumerator1Chunk9

theorem xNumeratorTerms1_ok :
    (xNumeratorTerms1.map dimensionTermBound).all
      (termOK 1000000 900000 2 xNumeratorCerts1) = true := by
  simp only [xNumeratorTerms1, List.map_append, List.all_append,
    xNumerator1Chunk0_ok,
    xNumerator1Chunk1_ok,
    xNumerator1Chunk2_ok,
    xNumerator1Chunk3_ok,
    xNumerator1Chunk4_ok,
    xNumerator1Chunk5_ok,
    xNumerator1Chunk6_ok,
    xNumerator1Chunk7_ok,
    xNumerator1Chunk8_ok,
    xNumerator1Chunk9_ok, Bool.and_self]

theorem eval_xNumeratorTerms1 (d : ℂ) (A M c a b : ℝ) :
    evalDimensionTerms xNumeratorTerms1 ((4 - d) / 2) (gz A M c a b) =
      M * gPsi1d d A (M / 2) M c a b := by
  simp only [xNumeratorTerms1, evalDimensionTerms_append,
    eval_xNumerator1Chunk0 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator1Chunk1 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator1Chunk2 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator1Chunk3 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator1Chunk4 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator1Chunk5 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator1Chunk6 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator1Chunk7 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator1Chunk8 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    eval_xNumerator1Chunk9 _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩]
  simp only [gPsi1d, psiT1d, gXan, gXbn, gXU, Matrix.cons_val]
  push_cast
  generalize (4 - d) / 2 = e
  ring

private theorem xNumerator1Chunk0_labels :
    xNumerator1Chunk0.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

private theorem xNumerator1Chunk1_labels :
    xNumerator1Chunk1.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

private theorem xNumerator1Chunk2_labels :
    xNumerator1Chunk2.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

private theorem xNumerator1Chunk3_labels :
    xNumerator1Chunk3.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

private theorem xNumerator1Chunk4_labels :
    xNumerator1Chunk4.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

private theorem xNumerator1Chunk5_labels :
    xNumerator1Chunk5.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

private theorem xNumerator1Chunk6_labels :
    xNumerator1Chunk6.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

private theorem xNumerator1Chunk7_labels :
    xNumerator1Chunk7.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

private theorem xNumerator1Chunk8_labels :
    xNumerator1Chunk8.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

private theorem xNumerator1Chunk9_labels :
    xNumerator1Chunk9.all (fun t => crossedLabelOK 2 t.2.1) = true := by decide +kernel

theorem xNumeratorTerms1_labels :
    xNumeratorTerms1.all (fun t => crossedLabelOK 2 t.2.1) = true := by
  simp only [xNumeratorTerms1, List.all_append,
    xNumerator1Chunk0_labels,
    xNumerator1Chunk1_labels,
    xNumerator1Chunk2_labels,
    xNumerator1Chunk3_labels,
    xNumerator1Chunk4_labels,
    xNumerator1Chunk5_labels,
    xNumerator1Chunk6_labels,
    xNumerator1Chunk7_labels,
    xNumerator1Chunk8_labels,
    xNumerator1Chunk9_labels, Bool.and_self]

end QED.DimReg.CrossedBridge
