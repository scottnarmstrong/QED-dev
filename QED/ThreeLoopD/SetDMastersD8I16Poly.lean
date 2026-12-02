/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Wire

/-!
# The active polynomial for I₁₆

In the order tadpole, on-shell electron and two photons, the active
Lee–Pomeransky polynomial is affine in each photon parameter.
-/

@[expose] public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.Algebra.IBPCert

namespace QED.ThreeLoopD

open SetDCertFull

/-- The active coordinates for the tadpole and the on-shell graph with a massless bubble. -/
def d8I16Emb : Fin 4 ↪ Fin 9 where
  toFun := ![5, 3, 2, 1]
  inj' := by decide +kernel

theorem d8I16Emb_ne_last (i : Fin 4) : d8I16Emb i ≠ 8 := by
  fin_cases i <;> decide +kernel

theorem d8I16Emb_label (j : Fin 9) :
    j ∈ Set.range d8I16Emb ↔ 0 < toVec 9 sdM16.1 j := by
  fin_cases j <;> decide +kernel

theorem d8I16Label_active (i : Fin 4) : toVec 9 sdM16.1 (d8I16Emb i) = 1 := by
  fin_cases i <;> decide +kernel

/-- The active I₁₆ polynomial, with the tadpole parameter factored out. -/
def d8I16Poly (x : Fin 4 → ℝ) : ℝ :=
  x 0 * (x 1 * (1 + x 0 + x 1) * (x 2 + x 3) + (1 + x 0) * x 2 * x 3)

theorem d8I16Poly_eq (x : Fin 4 → ℝ) :
    lpPoly.eval (mellinZeroExtend d8I16Emb x) = d8I16Poly x := by
  let y := mellinZeroExtend d8I16Emb x
  have he : facePointForLabel8 sdM16.1 y = y := by
    funext j
    unfold facePointForLabel8
    split_ifs with h
    · rfl
    · exact (mellinZeroExtend_off d8I16Emb x (mt (d8I16Emb_label j).mp h)).symm
  have h := eval_retainFace8Terms sdM16.1 lpPolyLit y
  rw [he] at h
  have hr : retainFace8Terms sdM16.1 lpPolyLit =
      [([0,0,1,1,0,1,0,0,0],1), ([0,0,1,1,0,2,0,0,0],1),
        ([0,0,1,2,0,1,0,0,0],1), ([0,1,0,1,0,1,0,0,0],1),
        ([0,1,0,1,0,2,0,0,0],1), ([0,1,0,2,0,1,0,0,0],1),
        ([0,1,1,0,0,1,0,0,0],1), ([0,1,1,0,0,2,0,0,0],1)] := by
    decide +kernel
  rw [lpPoly_eq_lit, ← h, hr]
  have h0 : y 5 = x 0 := mellinZeroExtend_apply d8I16Emb x 0
  have h1 : y 3 = x 1 := mellinZeroExtend_apply d8I16Emb x 1
  have h2 : y 2 = x 2 := mellinZeroExtend_apply d8I16Emb x 2
  have h3 : y 1 = x 3 := mellinZeroExtend_apply d8I16Emb x 3
  simp only [NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly, h0, h1, h2, h3]
  ring

theorem d8I16Poly_pos (x : Fin 4 → ℝ) (hx : x ∈ posOrthant 4) : 0 < d8I16Poly x := by
  have p := mem_posOrthant.mp hx
  have h0 := p 0
  have h1 := p 1
  have h2 := p 2
  have h3 := p 3
  unfold d8I16Poly
  positivity

end QED.ThreeLoopD
