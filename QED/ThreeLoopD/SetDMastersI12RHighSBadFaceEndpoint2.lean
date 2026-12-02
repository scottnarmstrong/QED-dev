/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFacePrimitive2
public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceEndpoint
import QED.Polylog.HPLValuesTrailing
import QED.Polylog.HPLValues3
import QED.Polylog.HPLLowWeight
import QED.Polylog.LiHalf

/-!
# Set (d), master I₁₂: endpoint values of the order-2 face primitive

The simple pole residues are polynomials in the elementary logarithms.
The regular terms are evaluated by endpoint shuffle and the weight
tables in `QED/Polylog`.
-/

public section

open Set Real Filter QED.Polylog QED.Polylog.HPL
open scoped Topology

namespace QED.ThreeLoopD

open Letter

private def i12HSBadFaceLeftPole2 : List I12HSBadFacePoleTerm := [
  ⟨3, 1, 1, 1, 0⟩,
  ⟨3, 1, 0, 2, 0⟩,
  ⟨(-9 / 2), 0, 2, 1, 0⟩,
  ⟨(-9 / 2), 0, 1, 2, 0⟩,
  ⟨3, 0, 1, 1, 1⟩,
  ⟨6, 0, 1, 1, 0⟩,
  ⟨3, 0, 0, 2, 1⟩,
  ⟨6, 0, 0, 2, 0⟩]

private def i12HSBadFaceRightPole2 : List I12HSBadFacePoleTerm := [
  ⟨-24, 1, 1, 0, 1⟩,
  ⟨24, 1, 1, 0, 0⟩,
  ⟨24, 1, 0, 1, 1⟩,
  ⟨-24, 1, 0, 1, 0⟩,
  ⟨-6, 0, 2, 0, 1⟩,
  ⟨6, 0, 2, 0, 0⟩,
  ⟨-12, 0, 1, 1, 1⟩,
  ⟨12, 0, 1, 1, 0⟩,
  ⟨-18, 0, 1, 0, 2⟩,
  ⟨48, 0, 1, 0, 1⟩,
  ⟨-48, 0, 1, 0, 0⟩,
  ⟨18, 0, 0, 2, 1⟩,
  ⟨-18, 0, 0, 2, 0⟩,
  ⟨18, 0, 0, 1, 2⟩,
  ⟨-48, 0, 0, 1, 1⟩,
  ⟨48, 0, 0, 1, 0⟩]

private theorem i12HSBadFaceLeftPole2_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadLeftSingular i12HSBadFacePrimitive2Terms) x =
      i12HSBadHplEval (i12HSBadFaceLeftPole2.flatMap (·.terms false)) x := by
  apply i12HSBadHplEval_eq_of_normal 0 0 0 _ _ ?_ ?_ ?_ hx
  · decide +kernel
  · decide +kernel
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

private theorem i12HSBadFaceRightPole2_eval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadRightSingular i12HSBadFacePrimitive2Terms) x =
      i12HSBadHplEval (i12HSBadFaceRightPole2.flatMap (·.terms true)) x := by
  apply i12HSBadHplEval_eq_of_normal 0 1 0 _ _ ?_ ?_ ?_ hx
  · decide +kernel
  · decide +kernel
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

/-- Left endpoint of the order-2 face primitive. -/
theorem tendsto_i12HSBadFacePrimitive2_left :
    Tendsto (i12HSBadHplEval i12HSBadFacePrimitive2Terms) (𝓝[>] 0)
      (𝓝 (6 * log 2 ^ 2 - 48 * log 2)) := by
  apply i12HSBad_left_endpoint _ i12HSBadFaceLeftPole2
  · decide +kernel
  · exact fun _ hx => i12HSBadFaceLeftPole2_eval hx
  · intro x
    simp [i12HSBadHplLeftReg, i12HSBadLeftRegular, i12HSBadFacePrimitive2Terms,
      I12HSBadHplTerm.leftPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant, AllZero]
    ring

/-- Right endpoint of the order-2 face primitive. -/
theorem tendsto_i12HSBadFacePrimitive2_right :
    Tendsto (i12HSBadHplEval i12HSBadFacePrimitive2Terms) (𝓝[<] 1)
      (𝓝 (- log 2 ^ 4 + 3 * log 2 ^ 3 - 2 * log 2 ^ 2 * π ^ 2 - 12 * log 2 ^ 2 + (11 / 4) * log
      2 * π ^ 2 + 18 * log 2 * zeta3 - 36 * log 2 + (1 / 4) * π ^ 4 - (11 / 2) * π ^ 2 - (9 / 4)
      * zeta3 + 24)) := by
  apply i12HSBad_right_endpoint _ i12HSBadFaceRightPole2
  · decide +kernel
  · exact fun _ hx => i12HSBadFaceRightPole2_eval hx
  · intro x hx
    simp [i12HSBadHplRightReg, i12HSBadRightRegular, i12HSBadFacePrimitive2Terms,
      I12HSBadHplTerm.rightPoly, I12HSBadHplTerm.scalar, I12HSBadHplTerm.constant,
      i12HSBadHplRightPoly, regExpandWord, splitOnes, regExpand, insertOne,
      shuffle, shuffleAux, evalExp,
      i12HSBadFaceRightPole2, I12HSBadFacePoleTerm.linear, i12HSBadFacePoleLinear,
      hpl_negOne_at_one, hpl_negOne_negOne_at_one, hpl_negOne_negOne_one_at_one,
      hpl_negOne_negOne_one_one_at_one, hpl_negOne_one_at_one, hpl_negOne_one_negOne_at_one,
      hpl_negOne_one_negOne_one_at_one, hpl_negOne_one_one_at_one,
      hpl_negOne_one_one_negOne_at_one, hpl_negOne_one_one_one_at_one,
      hpl_negOne_one_one_zero_at_one, hpl_negOne_one_zero_at_one,
      hpl_negOne_one_zero_one_at_one, hpl_negOne_zero_at_one, hpl_negOne_zero_one_at_one,
      hpl_negOne_zero_one_one_at_one, hpl_zero_at_one, hpl_zero_negOne_at_one,
      hpl_zero_negOne_negOne_at_one, hpl_zero_negOne_negOne_one_at_one,
      hpl_zero_negOne_one_at_one, hpl_zero_negOne_one_negOne_at_one,
      hpl_zero_negOne_one_one_at_one, hpl_zero_negOne_one_zero_at_one,
      hpl_zero_negOne_zero_at_one, hpl_zero_negOne_zero_one_at_one, hpl_zero_one_at_one,
      hpl_zero_one_negOne_at_one, hpl_zero_one_negOne_negOne_at_one,
      hpl_zero_one_negOne_one_at_one, hpl_zero_one_negOne_zero_at_one, hpl_zero_one_one_at_one,
      hpl_zero_one_one_negOne_at_one, hpl_zero_one_one_one_at_one, hpl_zero_one_one_zero_at_one,
      hpl_zero_one_zero_at_one, hpl_zero_one_zero_negOne_at_one, hpl_zero_one_zero_one_at_one,
      hpl_zero_one_zero_zero_at_one, hpl_zero_zero_at_one, hpl_zero_zero_negOne_at_one,
      hpl_zero_zero_negOne_one_at_one, hpl_zero_zero_one_at_one,
      hpl_zero_zero_one_negOne_at_one, hpl_zero_zero_one_one_at_one,
      hpl_zero_zero_one_zero_at_one, hpl_zero_zero_zero_one_at_one,
      hpl_one hx]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm, Li_three_one_half]
    ring

end QED.ThreeLoopD
