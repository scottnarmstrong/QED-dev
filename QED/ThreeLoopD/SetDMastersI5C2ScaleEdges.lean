/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleFactors

/-!
# Factorizations of the differences between the moving poles

Each entry gives a logarithmic derivative as a sum over radial factors.
The separate equations certify the factorizations before differentiation.
-/

public section

open Set

namespace QED.ThreeLoopD.I5C2Pole

/-- The factor list for the difference between the two poles. -/
@[expose] def scaleEdgeTerms : I5C2Pole → I5C2Pole → List (I5C2ScaleLetter × ℤ)
  | .zero, .aboveOne | .aboveOne, .zero =>
    [(.one, -1), (.negOne, -1)]
  | .zero, .negInv | .negInv, .zero =>
    [(.zero, -2)]
  | .zero, .negSubInv | .negSubInv, .zero =>
    [(.one, 1), (.negOne, 1), (.zero, -2)]
  | .zero, .posImag | .posImag, .zero =>
    [(.zero, -1)]
  | .zero, .negImag | .negImag, .zero =>
    [(.zero, -1)]
  | .one, .aboveOne | .aboveOne, .one =>
    [(.zero, 2), (.one, -1), (.negOne, -1)]
  | .one, .negInv | .negInv, .one =>
    [(.posI, 1), (.negI, 1), (.zero, -2)]
  | .one, .negSubInv | .negSubInv, .one =>
    [(.zero, -2)]
  | .one, .posImag | .posImag, .one =>
    [(.posI, 1), (.zero, -1)]
  | .one, .negImag | .negImag, .one =>
    [(.negI, 1), (.zero, -1)]
  | .aboveOne, .negInv | .negInv, .aboveOne =>
    [(.one, -1), (.negOne, -1), (.zero, -2)]
  | .aboveOne, .negSubInv | .negSubInv, .aboveOne =>
    [(.quadPos, 1), (.quadNeg, 1), (.one, -1), (.negOne, -1), (.zero, -2)]
  | .aboveOne, .posImag | .posImag, .aboveOne =>
    [(.quadPos, 1), (.one, -1), (.zero, -1), (.negOne, -1)]
  | .aboveOne, .negImag | .negImag, .aboveOne =>
    [(.quadNeg, 1), (.one, -1), (.zero, -1), (.negOne, -1)]
  | .negInv, .posImag | .posImag, .negInv =>
    [(.posI, 1), (.zero, -2)]
  | .negInv, .negImag | .negImag, .negInv =>
    [(.negI, 1), (.zero, -2)]
  | .negSubInv, .posImag | .posImag, .negSubInv =>
    [(.quadPos, 1), (.zero, -2)]
  | .negSubInv, .negImag | .negImag, .negSubInv =>
    [(.quadNeg, 1), (.zero, -2)]
  | .posImag, .negImag | .negImag, .posImag =>
    [(.zero, -1)]
  | _, _ => []

private theorem scaleEdgeTerms_symm (a b : I5C2Pole) :
    scaleEdgeTerms a b = scaleEdgeTerms b a := by
  cases a <;> cases b <;> rfl

private theorem scaleEdge_zero_one {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .zero .one = scaleKernelSum (scaleEdgeTerms .zero .one) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .zero .one) (-1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]

private theorem scaleEdge_zero_aboveOne {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .zero .aboveOne = scaleKernelSum (scaleEdgeTerms .zero .aboveOne) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .zero .aboveOne) (1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf

private theorem scaleEdge_zero_negInv {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .zero .negInv = scaleKernelSum (scaleEdgeTerms .zero .negInv) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .zero .negInv) (1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]

private theorem scaleEdge_zero_negSubInv {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .zero .negSubInv = scaleKernelSum (scaleEdgeTerms .zero .negSubInv) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .zero .negSubInv) (-1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf

private theorem scaleEdge_zero_posImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .zero .posImag = scaleKernelSum (scaleEdgeTerms .zero .posImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .zero .posImag) (-Complex.I)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]

private theorem scaleEdge_zero_negImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .zero .negImag = scaleKernelSum (scaleEdgeTerms .zero .negImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .zero .negImag) (Complex.I)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]

private theorem scaleEdge_one_aboveOne {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .one .aboveOne = scaleKernelSum (scaleEdgeTerms .one .aboveOne) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .one .aboveOne) (1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf

private theorem scaleEdge_one_negInv {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .one .negInv = scaleKernelSum (scaleEdgeTerms .one .negInv) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .one .negInv) (1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem scaleEdge_one_negSubInv {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .one .negSubInv = scaleKernelSum (scaleEdgeTerms .one .negSubInv) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .one .negSubInv) (1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf

private theorem scaleEdge_one_posImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .one .posImag = scaleKernelSum (scaleEdgeTerms .one .posImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .one .posImag) (1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]

private theorem scaleEdge_one_negImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .one .negImag = scaleKernelSum (scaleEdgeTerms .one .negImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .one .negImag) (1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]

private theorem scaleEdge_aboveOne_negInv {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .aboveOne .negInv = scaleKernelSum (scaleEdgeTerms .aboveOne .negInv) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .aboveOne .negInv) (-1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf

private theorem scaleEdge_aboveOne_negSubInv {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .aboveOne .negSubInv = scaleKernelSum (scaleEdgeTerms .aboveOne .negSubInv) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .aboveOne .negSubInv) (-1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem scaleEdge_aboveOne_posImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .aboveOne .posImag = scaleKernelSum (scaleEdgeTerms .aboveOne .posImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .aboveOne .posImag) (-Complex.I)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem scaleEdge_aboveOne_negImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .aboveOne .negImag = scaleKernelSum (scaleEdgeTerms .aboveOne .negImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .aboveOne .negImag) (Complex.I)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem scaleEdge_negInv_negSubInv {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .negInv .negSubInv = scaleKernelSum (scaleEdgeTerms .negInv .negSubInv) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .negInv .negSubInv) (-1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf

private theorem scaleEdge_negInv_posImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .negInv .posImag = scaleKernelSum (scaleEdgeTerms .negInv .posImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .negInv .posImag) (-Complex.I)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem scaleEdge_negInv_negImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .negInv .negImag = scaleKernelSum (scaleEdgeTerms .negInv .negImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .negInv .negImag) (Complex.I)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem scaleEdge_negSubInv_posImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .negSubInv .posImag = scaleKernelSum (scaleEdgeTerms .negSubInv .posImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .negSubInv .posImag) (1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf

private theorem scaleEdge_negSubInv_negImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .negSubInv .negImag = scaleKernelSum (scaleEdgeTerms .negSubInv .negImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .negSubInv .negImag) (1)
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf

private theorem scaleEdge_posImag_negImag {s : ℝ} (hs : s ∈ Ioo 0 1) :
    edge s .posImag .negImag = scaleKernelSum (scaleEdgeTerms .posImag .negImag) s := by
  apply i5C2Pole.edge_eq_scaleKernelSum_of_factorization hs (by decide)
    (scaleEdgeTerms .posImag .negImag) ((2 * Complex.I))
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have h1 : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    exact_mod_cast h.ne'
  have hp := I5C2ScaleLetter.scaleFactor_ne_zero .one ht
  have hm := I5C2ScaleLetter.scaleFactor_ne_zero .negOne ht
  simp only [I5C2ScaleLetter.factor] at hp hm
  norm_num [scaleFactorProduct, scaleEdgeTerms, position, I5C2ScaleLetter.factor]
  field_simp [h0, h1, hp, hm]
  ring_nf

/-- The edge logarithmic derivative expanded in the radial kernels. -/
theorem edge_eq_scaleKernelSum {s : ℝ} (hs : s ∈ Ioo 0 1) (a b : I5C2Pole) :
    edge s a b = scaleKernelSum (scaleEdgeTerms a b) s := by
  cases a <;> cases b
  case zero.zero => simp [edge, scaleKernelSum, scaleEdgeTerms]
  case zero.one => exact scaleEdge_zero_one hs
  case zero.aboveOne => exact scaleEdge_zero_aboveOne hs
  case zero.negInv => exact scaleEdge_zero_negInv hs
  case zero.negSubInv => exact scaleEdge_zero_negSubInv hs
  case zero.posImag => exact scaleEdge_zero_posImag hs
  case zero.negImag => exact scaleEdge_zero_negImag hs
  case one.zero => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_zero_one hs
  case one.one => simp [edge, scaleKernelSum, scaleEdgeTerms]
  case one.aboveOne => exact scaleEdge_one_aboveOne hs
  case one.negInv => exact scaleEdge_one_negInv hs
  case one.negSubInv => exact scaleEdge_one_negSubInv hs
  case one.posImag => exact scaleEdge_one_posImag hs
  case one.negImag => exact scaleEdge_one_negImag hs
  case aboveOne.zero => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_zero_aboveOne hs
  case aboveOne.one => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_one_aboveOne hs
  case aboveOne.aboveOne => simp [edge, scaleKernelSum, scaleEdgeTerms]
  case aboveOne.negInv => exact scaleEdge_aboveOne_negInv hs
  case aboveOne.negSubInv => exact scaleEdge_aboveOne_negSubInv hs
  case aboveOne.posImag => exact scaleEdge_aboveOne_posImag hs
  case aboveOne.negImag => exact scaleEdge_aboveOne_negImag hs
  case negInv.zero => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_zero_negInv hs
  case negInv.one => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_one_negInv hs
  case negInv.aboveOne => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_aboveOne_negInv hs
  case negInv.negInv => simp [edge, scaleKernelSum, scaleEdgeTerms]
  case negInv.negSubInv => exact scaleEdge_negInv_negSubInv hs
  case negInv.posImag => exact scaleEdge_negInv_posImag hs
  case negInv.negImag => exact scaleEdge_negInv_negImag hs
  case negSubInv.zero => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_zero_negSubInv hs
  case negSubInv.one => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_one_negSubInv hs
  case negSubInv.aboveOne =>
    rw [edge_symm, scaleEdgeTerms_symm]
    exact scaleEdge_aboveOne_negSubInv hs
  case negSubInv.negInv => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_negInv_negSubInv hs
  case negSubInv.negSubInv => simp [edge, scaleKernelSum, scaleEdgeTerms]
  case negSubInv.posImag => exact scaleEdge_negSubInv_posImag hs
  case negSubInv.negImag => exact scaleEdge_negSubInv_negImag hs
  case posImag.zero => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_zero_posImag hs
  case posImag.one => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_one_posImag hs
  case posImag.aboveOne => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_aboveOne_posImag hs
  case posImag.negInv => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_negInv_posImag hs
  case posImag.negSubInv =>
    rw [edge_symm, scaleEdgeTerms_symm]
    exact scaleEdge_negSubInv_posImag hs
  case posImag.posImag => simp [edge, scaleKernelSum, scaleEdgeTerms]
  case posImag.negImag => exact scaleEdge_posImag_negImag hs
  case negImag.zero => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_zero_negImag hs
  case negImag.one => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_one_negImag hs
  case negImag.aboveOne => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_aboveOne_negImag hs
  case negImag.negInv => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_negInv_negImag hs
  case negImag.negSubInv =>
    rw [edge_symm, scaleEdgeTerms_symm]
    exact scaleEdge_negSubInv_negImag hs
  case negImag.posImag => rw [edge_symm, scaleEdgeTerms_symm]; exact scaleEdge_posImag_negImag hs
  case negImag.negImag => simp [edge, scaleKernelSum, scaleEdgeTerms]

end QED.ThreeLoopD.I5C2Pole
