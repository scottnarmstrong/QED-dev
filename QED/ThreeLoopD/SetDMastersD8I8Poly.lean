/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Wire

public import QED.DimReg.ThreeLoopVal8D8I8Sector
public import QED.ThreeLoopD.SetDMastersD8BubbleFamily

/-!
# The active polynomial for I8

The active coordinates are ordered as `[3, 6, 4, 7, 5]`.
-/

public section

open MeasureTheory MvPolynomial QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.Algebra.IBPCert

namespace QED.ThreeLoopD

open SetDCertFull

theorem d8I8Emb_ne_last (i : Fin 5) : d8I8Emb i ≠ 8 := by
  fin_cases i <;> decide +kernel

theorem d8I8Emb_label (j : Fin 9) :
    j ∈ Set.range d8I8Emb ↔ 0 < toVec 9 sdM8.1 j := by
  fin_cases j <;> decide +kernel

theorem d8I8Label_active (i : Fin 5) : toVec 9 sdM8.1 (d8I8Emb i) = 1 := by
  fin_cases i <;> decide +kernel

theorem d8I8Poly_eval (x : Fin 5 → ℝ) :
    lpPoly.eval (mellinZeroExtend d8I8Emb x) = d8I8Poly.eval x := by
  let y := mellinZeroExtend d8I8Emb x
  have he : facePointForLabel8 sdM8.1 y = y := by
    funext j
    unfold facePointForLabel8
    split_ifs with h
    · rfl
    · exact (mellinZeroExtend_off d8I8Emb x (mt (d8I8Emb_label j).mp h)).symm
  have h := eval_retainFace8Terms sdM8.1 lpPolyLit y
  rw [he] at h
  have hr : retainFace8Terms sdM8.1 lpPolyLit =
      [([0,0,0,0,0,1,1,1,0],1), ([0,0,0,0,0,1,1,2,0],1), ([0,0,0,0,0,1,2,1,0],1),
        ([0,0,0,0,0,2,1,1,0],1), ([0,0,0,0,1,0,1,1,0],1), ([0,0,0,0,1,0,1,2,0],1),
        ([0,0,0,0,1,0,2,1,0],1), ([0,0,0,0,1,1,1,0,0],1), ([0,0,0,0,1,1,1,1,0],2),
        ([0,0,0,0,1,1,2,0,0],1), ([0,0,0,0,1,2,1,0,0],1), ([0,0,0,0,2,0,1,1,0],1),
        ([0,0,0,0,2,1,1,0,0],1), ([0,0,0,1,0,0,1,1,0],1), ([0,0,0,1,0,0,1,2,0],1),
        ([0,0,0,1,0,0,2,1,0],1), ([0,0,0,1,0,1,0,1,0],1), ([0,0,0,1,0,1,0,2,0],1),
        ([0,0,0,1,0,1,1,1,0],2), ([0,0,0,1,0,2,0,1,0],1), ([0,0,0,1,1,0,0,1,0],1),
        ([0,0,0,1,1,0,0,2,0],1), ([0,0,0,1,1,0,1,0,0],1), ([0,0,0,1,1,0,1,1,0],4),
        ([0,0,0,1,1,0,2,0,0],1), ([0,0,0,1,1,1,0,0,0],1), ([0,0,0,1,1,1,0,1,0],2),
        ([0,0,0,1,1,1,1,0,0],2), ([0,0,0,1,1,2,0,0,0],1), ([0,0,0,1,2,0,0,1,0],1),
        ([0,0,0,1,2,0,1,0,0],1), ([0,0,0,1,2,1,0,0,0],1), ([0,0,0,2,0,0,1,1,0],1),
        ([0,0,0,2,0,1,0,1,0],1), ([0,0,0,2,1,0,0,1,0],1), ([0,0,0,2,1,0,1,0,0],1),
        ([0,0,0,2,1,1,0,0,0],1)] := by
    decide +kernel
  rw [lpPoly_eq_lit, ← h, hr]
  have h0 : y 3 = x 0 := mellinZeroExtend_apply d8I8Emb x 0
  have h1 : y 6 = x 1 := mellinZeroExtend_apply d8I8Emb x 1
  have h2 : y 4 = x 2 := mellinZeroExtend_apply d8I8Emb x 2
  have h3 : y 7 = x 3 := mellinZeroExtend_apply d8I8Emb x 3
  have h4 : y 5 = x 4 := mellinZeroExtend_apply d8I8Emb x 4
  simp only [d8I8Poly, NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [h0, h1, h2, h3, h4]
  ring

theorem d8I8Poly_pos (x : Fin 5 → ℝ) (hx : x ∈ posOrthant 5) : 0 < d8I8Poly.eval x :=
  NPoly.eval_pos_of_mem (t := ([0, 1, 0, 1, 1], 1)) (by decide +kernel) (by decide) hx

theorem d8I8Family_lpPoly_eq :
    (d8BubbleFamily true).lpPoly = fun x => d8I8Poly.eval x := by
  funext x
  rw [FeynmanFamily.lpPoly, map_add, d8BubbleFamily_evalU, d8BubbleFamily_evalF]
  unfold d8BubbleU
  simp only [d8I8Poly, NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num
  ring

end QED.ThreeLoopD
