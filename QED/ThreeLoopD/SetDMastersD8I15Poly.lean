/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Wire

public import QED.DimReg.ThreeLoopVal8D8I15Sector
public import QED.ThreeLoopD.SetDMastersD8I15Family

/-!
# The active polynomial for I₁₅

The factorization in `QED/ThreeLoopD/SetDMastersD8I15Family.lean`
is the checked active face, with the tadpole in the last position.
-/

public section

open MeasureTheory MvPolynomial QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.Algebra.IBPCert

namespace QED.ThreeLoopD

open SetDCertFull

theorem d8I15Emb_ne_last (i : Fin 4) : d8I15Emb i ≠ 8 := by
  fin_cases i <;> decide +kernel

theorem d8I15Emb_label (j : Fin 9) :
    j ∈ Set.range d8I15Emb ↔ 0 < toVec 9 sdM15.1 j := by
  fin_cases j <;> decide +kernel

theorem d8I15Label_active (i : Fin 4) : toVec 9 sdM15.1 (d8I15Emb i) = 1 := by
  fin_cases i <;> decide +kernel

theorem d8I15Poly_eval (x : Fin 4 → ℝ) :
    lpPoly.eval (mellinZeroExtend d8I15Emb x) = d8I15Poly.eval x := by
  let y := mellinZeroExtend d8I15Emb x
  have he : facePointForLabel8 sdM15.1 y = y := by
    funext j
    unfold facePointForLabel8
    split_ifs with h
    · rfl
    · exact (mellinZeroExtend_off d8I15Emb x (mt (d8I15Emb_label j).mp h)).symm
  have h := eval_retainFace8Terms sdM15.1 lpPolyLit y
  rw [he] at h
  have hr : retainFace8Terms sdM15.1 lpPolyLit =
      [([0,0,0,0,1,1,1,0,0],1), ([0,0,0,0,1,1,2,0,0],1), ([0,0,0,0,1,2,1,0,0],1),
        ([0,0,0,0,2,1,1,0,0],1), ([0,0,0,1,1,0,1,0,0],1), ([0,0,0,1,1,0,2,0,0],1),
        ([0,0,0,1,1,1,0,0,0],1), ([0,0,0,1,1,1,1,0,0],2), ([0,0,0,1,1,2,0,0,0],1),
        ([0,0,0,1,2,0,1,0,0],1), ([0,0,0,1,2,1,0,0,0],1), ([0,0,0,2,1,0,1,0,0],1),
        ([0,0,0,2,1,1,0,0,0],1)] := by
    decide +kernel
  rw [lpPoly_eq_lit, ← h, hr]
  have h0 : y 5 = x 0 := mellinZeroExtend_apply d8I15Emb x 0
  have h1 : y 6 = x 1 := mellinZeroExtend_apply d8I15Emb x 1
  have h2 : y 3 = x 2 := mellinZeroExtend_apply d8I15Emb x 2
  have h3 : y 4 = x 3 := mellinZeroExtend_apply d8I15Emb x 3
  simp only [d8I15Poly, NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [h0, h1, h2, h3]
  ring

theorem d8I15Poly_pos (x : Fin 4 → ℝ) (hx : x ∈ posOrthant 4) : 0 < d8I15Poly.eval x :=
  NPoly.eval_pos_of_mem (t := ([1, 1, 0, 1], 1)) (by decide +kernel) (by decide) hx

theorem d8I15Family_lpPoly_eq :
    d8I15Family.lpPoly = fun x => d8I15Poly.eval x := by
  funext x
  rw [FeynmanFamily.lpPoly, map_add, d8I15Family_evalU, d8I15Family_evalF]
  simp only [d8I15Poly, NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num
  ring

end QED.ThreeLoopD
