/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Wire

public import QED.DimReg.ThreeLoopVal8D8I5Sector
public import QED.ThreeLoopD.SetDMastersD8I5Family

/-!
# The active polynomial for I5

The active coordinates are ordered as `[1, 2, 3, 4, 5, 6]`.
-/

public section

open MeasureTheory MvPolynomial QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.Algebra.IBPCert

namespace QED.ThreeLoopD

open SetDCertFull

theorem d8I5Emb_ne_last (i : Fin 6) : d8I5Emb i ≠ 8 := by
  fin_cases i <;> decide +kernel

theorem d8I5Emb_label (j : Fin 9) :
    j ∈ Set.range d8I5Emb ↔ 0 < toVec 9 sdM5.1 j := by
  fin_cases j <;> decide +kernel

theorem d8I5Label_active (i : Fin 6) : toVec 9 sdM5.1 (d8I5Emb i) = 1 := by
  fin_cases i <;> decide +kernel

theorem d8I5Poly_eval (x : Fin 6 → ℝ) :
    lpPoly.eval (mellinZeroExtend d8I5Emb x) = d8I5Poly.eval x := by
  let y := mellinZeroExtend d8I5Emb x
  have he : facePointForLabel8 sdM5.1 y = y := by
    funext j
    unfold facePointForLabel8
    split_ifs with h
    · rfl
    · exact (mellinZeroExtend_off d8I5Emb x (mt (d8I5Emb_label j).mp h)).symm
  have h := eval_retainFace8Terms sdM5.1 lpPolyLit y
  rw [he] at h
  have hr : retainFace8Terms sdM5.1 lpPolyLit =
      [([0,0,0,0,1,1,1,0,0],1), ([0,0,0,0,1,1,2,0,0],1), ([0,0,0,0,1,2,1,0,0],1),
        ([0,0,0,0,2,1,1,0,0],1), ([0,0,0,1,1,0,1,0,0],1), ([0,0,0,1,1,0,2,0,0],1),
        ([0,0,0,1,1,1,0,0,0],1), ([0,0,0,1,1,1,1,0,0],2), ([0,0,0,1,1,2,0,0,0],1),
        ([0,0,0,1,2,0,1,0,0],1), ([0,0,0,1,2,1,0,0,0],1), ([0,0,0,2,1,0,1,0,0],1),
        ([0,0,0,2,1,1,0,0,0],1), ([0,0,1,0,0,1,1,0,0],1), ([0,0,1,0,0,1,2,0,0],1),
        ([0,0,1,0,0,2,1,0,0],1), ([0,0,1,1,0,0,1,0,0],1), ([0,0,1,1,0,0,2,0,0],1),
        ([0,0,1,1,0,1,0,0,0],1), ([0,0,1,1,0,1,1,0,0],2), ([0,0,1,1,0,2,0,0,0],1),
        ([0,0,1,2,0,0,1,0,0],1), ([0,0,1,2,0,1,0,0,0],1), ([0,1,0,0,0,1,1,0,0],1),
        ([0,1,0,0,0,1,2,0,0],1), ([0,1,0,0,0,2,1,0,0],1), ([0,1,0,0,1,0,1,0,0],1),
        ([0,1,0,0,1,0,2,0,0],1), ([0,1,0,0,1,1,0,0,0],1), ([0,1,0,0,1,1,1,0,0],2),
        ([0,1,0,0,1,2,0,0,0],1), ([0,1,0,0,2,0,1,0,0],1), ([0,1,0,0,2,1,0,0,0],1),
        ([0,1,0,1,0,0,1,0,0],1), ([0,1,0,1,0,0,2,0,0],1), ([0,1,0,1,0,1,0,0,0],1),
        ([0,1,0,1,0,1,1,0,0],2), ([0,1,0,1,0,2,0,0,0],1), ([0,1,0,1,1,0,1,0,0],2),
        ([0,1,0,1,1,1,0,0,0],2), ([0,1,0,2,0,0,1,0,0],1), ([0,1,0,2,0,1,0,0,0],1),
        ([0,1,1,0,0,0,1,0,0],1), ([0,1,1,0,0,0,2,0,0],1), ([0,1,1,0,0,1,0,0,0],1),
        ([0,1,1,0,0,1,1,0,0],2), ([0,1,1,0,0,2,0,0,0],1)] := by
    decide +kernel
  rw [lpPoly_eq_lit, ← h, hr]
  have h0 : y 1 = x 0 := mellinZeroExtend_apply d8I5Emb x 0
  have h1 : y 2 = x 1 := mellinZeroExtend_apply d8I5Emb x 1
  have h2 : y 3 = x 2 := mellinZeroExtend_apply d8I5Emb x 2
  have h3 : y 4 = x 3 := mellinZeroExtend_apply d8I5Emb x 3
  have h4 : y 5 = x 4 := mellinZeroExtend_apply d8I5Emb x 4
  have h5 : y 6 = x 5 := mellinZeroExtend_apply d8I5Emb x 5
  simp only [d8I5Poly, NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [h0, h1, h2, h3, h4, h5]

theorem d8I5Poly_pos (x : Fin 6 → ℝ) (hx : x ∈ posOrthant 6) : 0 < d8I5Poly.eval x :=
  NPoly.eval_pos_of_mem (t := ([0, 0, 0, 1, 1, 1], 1)) (by decide +kernel) (by decide) hx

theorem d8I5Family_lpPoly_eq :
    d8I5Family.lpPoly = fun x => d8I5Poly.eval x := by
  funext x
  rw [FeynmanFamily.lpPoly, map_add, d8I5Family_evalU, d8I5Family_evalF]
  unfold d8I5U
  simp only [d8I5Poly, NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num
  ring

end QED.ThreeLoopD
