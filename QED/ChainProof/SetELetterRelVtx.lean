/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterRel
import QED.ChainProof.SetEVtxMerge
import Mathlib.Tactic.LinearCombination

/-!
# Relation 2 of the letters: the vertex blocks

The four relations of `SetELetterRel` between the vertex blocks of the three-loop families and
those of `j₂`, from the values in `SetEVtxMerge`, and their consequence in the mean.
-/

public section

open QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj

/-- **The crossed vertex block of `j₂`** is `aP + cP + aQ`. -/
theorem relVtxA : RelVtxA := by
  intro d h4 _ x y hx hy
  simp only [vtxDamp, Complex.ofReal_re, vtx_j2a h4 hx hy]
  push_cast
  ring

/-- **The rainbow vertex block of `j₂`** is `2 dP + 4 bP`. -/
theorem relVtxB : RelVtxB := by
  intro d h4 _ x y hx hy
  simp only [vtxDamp, Complex.ofReal_re, vtx_j2b h4 hx hy]
  push_cast
  ring

/-- The block `Q` of f3a is the block `P` with the photons exchanged. -/
theorem relVtxQ : RelVtxQ := by
  intro d _ _ x y _ _
  simp only [vtxDamp, vtx_aQ, add_comm y x]

/-- The block `P` of f3g is that of f3b. -/
theorem relVtxG : RelVtxG := by
  intro d _ _ x y _ _
  simp only [vtxDamp, vtx_gP]

/-- **The vertex blocks of the three-loop families add up to those of `j₂`**, in the mean. -/
theorem vtxSum_eq_vtxJ : ForPh₂ fun d x y => vtxSum d x y + vtxSum d y x =
    2 * vtxDamp j2aPq j2aPCert.value d x y + vtxDamp j2bPq j2bPCert.value d x y +
      (2 * vtxDamp j2aPq j2aPCert.value d y x + vtxDamp j2bPq j2bPCert.value d y x) :=
  vtxSum_eq relVtxA relVtxB relVtxQ relVtxG

end QED.ChainProof.SetECrossMaj
