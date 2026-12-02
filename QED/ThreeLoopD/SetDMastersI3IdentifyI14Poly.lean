/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Wire

/-!
# The polynomial of the I₁₄ face

The two massive and two massless parameters are listed in that order.
The determinant factor of the polynomial comes from the two pairs in
`QED/ThreeLoopD/SetDCertFamily.lean`.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.Algebra.IBPCert

namespace QED.ThreeLoopD

/-- The active coordinates of the two-mass vacuum with a bubble. -/
def i14ActiveEmb : Fin 4 ↪ Fin 9 where
  toFun := ![5, 6, 1, 2]
  inj' := by
    have H : Function.Injective (![5, 6, 1, 2] : Fin 4 → Fin 9) := by
      decide +kernel
    exact H

theorem i14ActiveEmb_ne_last (i : Fin 4) : i14ActiveEmb i ≠ 8 := by
  fin_cases i <;> decide +kernel

theorem i14ActiveEmb_label (j : Fin 9) :
    j ∈ Set.range i14ActiveEmb ↔ 0 < toVec 9 SetDCertI3.sdM14.1 j := by
  fin_cases j <;> decide +kernel

theorem i14Label_active (i : Fin 4) : toVec 9 SetDCertI3.sdM14.1 (i14ActiveEmb i) = 1 := by
  fin_cases i <;> decide +kernel

/-- The determinant times the linear mass factor on the I₁₄ face. -/
def i14ActivePoly (x : Fin 4 → ℝ) : ℝ :=
  (1 + x 0 + x 1) * (x 0 * x 1 * (x 2 + x 3) + (x 0 + x 1) * x 2 * x 3)

theorem i14ActivePoly_eq (x : Fin 4 → ℝ) :
    lpPoly.eval (mellinZeroExtend i14ActiveEmb x) = i14ActivePoly x := by
  let y := mellinZeroExtend i14ActiveEmb x
  have he : SetDCertFull.facePointForLabel8 SetDCertI3.sdM14.1 y = y := by
    funext j
    unfold SetDCertFull.facePointForLabel8
    split_ifs with h
    · rfl
    · exact (mellinZeroExtend_off i14ActiveEmb x (mt (i14ActiveEmb_label j).mp h)).symm
  have h := SetDCertFull.eval_retainFace8Terms SetDCertI3.sdM14.1 lpPolyLit y
  rw [he] at h
  have hr : SetDCertFull.retainFace8Terms SetDCertI3.sdM14.1 lpPolyLit =
      [([0,0,1,0,0,1,1,0,0],1), ([0,0,1,0,0,1,2,0,0],1),
        ([0,0,1,0,0,2,1,0,0],1), ([0,1,0,0,0,1,1,0,0],1),
        ([0,1,0,0,0,1,2,0,0],1), ([0,1,0,0,0,2,1,0,0],1),
        ([0,1,1,0,0,0,1,0,0],1), ([0,1,1,0,0,0,2,0,0],1),
        ([0,1,1,0,0,1,0,0,0],1), ([0,1,1,0,0,1,1,0,0],2),
        ([0,1,1,0,0,2,0,0,0],1)] := by
    decide +kernel
  rw [lpPoly_eq_lit, ← h, hr]
  have h0 : y 5 = x 0 := mellinZeroExtend_apply i14ActiveEmb x 0
  have h1 : y 6 = x 1 := mellinZeroExtend_apply i14ActiveEmb x 1
  have h2 : y 1 = x 2 := mellinZeroExtend_apply i14ActiveEmb x 2
  have h3 : y 2 = x 3 := mellinZeroExtend_apply i14ActiveEmb x 3
  simp only [NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly, h0, h1, h2, h3]
  ring

theorem i14ActivePoly_pos (x : Fin 4 → ℝ) (hx : x ∈ posOrthant 4) : 0 < i14ActivePoly x := by
  have hp := mem_posOrthant.mp hx
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  unfold i14ActivePoly
  positivity

end QED.ThreeLoopD
