/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleWord
public import QED.ThreeLoopE.SetEMastersI1ScaleMomentForm
public import QED.ThreeLoopE.SetEMastersI1ScaleResidues

/-!
# Word expansions of outside photon moments

Separate the nonconstant and constant affine logarithms. The outside
photon roots are negative and all denominators come from the certified
scale alphabet.
-/

public section

open Set Real
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- Positive intercepts at a positive physical scale. -/
theorem i1ScaleIntercept_pos {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {s : ℝ} (hs : 0 < s) {i : Fin 14} (hi : i ≠ 8) :
    0 < (i1LastAffine (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) i).1 :=
  i1LastAffine_intercept_pos (i1ScalePoint_pos hw hs 0) (i1ScalePoint_pos hw hs 1)
    (i1ScalePoint_pos hw hs 2) (i1ScalePoint_pos hw hs 3) (i1ScalePoint_pos hw hs 4) i hi

/-- Positive slopes at a positive physical scale, except the constant affine form. -/
theorem i1ScaleSlope_pos {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {s : ℝ} (hs : 0 < s) {i : Fin 14} (hi : i ≠ 5) :
    0 < (i1LastAffine (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) i).2 :=
  i1LastAffine_slope_pos (i1ScalePoint_pos hw hs 0) (i1ScalePoint_pos hw hs 1)
    (i1ScalePoint_pos hw hs 2) (i1ScalePoint_pos hw hs 3) (i1ScalePoint_pos hw hs 4) i hi

/-- The argument polynomials can be evaluated as either the source rows or table products. -/
theorem i1ScaleDilogAtoms_at {u v : ℝ} (hd : u^2-v^2 ≠ 0) (s w : ℝ) (row : I1ScaleCrossRow) :
    let (A,B,C) := i1ScaleDilogAtoms row
    let y := i1ScaleUnitPoint s w u v
    let (j,i) := i1ScaleCrossIndices row
    i1ScaleAtomProduct y A = i1ScaleAffineCross y j i ∧
      i1ScaleAtomProduct y B = (i1LastAffine y j).1*(i1LastAffine y i).2 ∧
      i1ScaleAtomProduct y C = (i1LastAffine y i).1*(i1LastAffine y j).2 := by
  have H := i1ScaleDilogProducts_eval hd s w row
  simpa only [i1ScaleDilogProducts, i1ScaleSourceRow_eval hd] using H

private theorem i1ScaleOutsideLogData {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {l u b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Ioo l u)
    (hD : ∀ s ∈ Ioo l u, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2))
    (i j : Fin 14) (hi : i ≠ 8) (hj : j ≠ 8) (hj' : j ≠ 5) :
    let S := i1ScaleRootSet (w 0) (w 1) (w 2)
    let Y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
    let x (s : ℝ) := (i1LastAffine (Y s) j).1/(i1LastAffine (Y s) j).2
    i1RadialWordOn S (Ioo l u) b 1 (fun s => log (i1LastAffine (Y s) i).1) ∧
      i1RadialWordOn S (Ioo l u) b 1 (fun s => log (x s)) ∧
        i1RadialRationalOn S (Ioo l u) (fun s => (x s)⁻¹) := by
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  let Y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
  have ha (k : Fin 14) (hk : k ≠ 8) :
      i1ScaleAtomProduct (Y b) (i1ScaleInterceptAtoms k) ≠ 0 := by
    rw [← i1ScaleIntercept_atoms]
    exact (i1ScaleIntercept_pos hw (hl.trans_lt hb.1) hk).ne'
  have hs : i1ScaleAtomProduct (Y b) (i1ScaleSlopeAtoms j) ≠ 0 := by
    rw [← i1ScaleSlope_atoms]
    exact (i1ScaleSlope_pos hw (hl.trans_lt hb.1) hj').ne'
  refine ⟨(i1ScaleSourceLog_wordOn hd (w 0) hb hD _ (ha i hi)).congr ?_,
    (i1ScaleSourceLogQuot_wordOn hd (w 0) hb hD _ _ (ha j hj) hs).congr ?_, ?_⟩
  · intro s _
    dsimp only
    rw [← i1ScaleIntercept_atoms]
  · intro s _
    dsimp only
    rw [← i1ScaleIntercept_atoms, ← i1ScaleSlope_atoms]
  · exact ((i1ScaleSlope_rationalOn hd (w 0) j (Ioo l u)).1.mul
      (i1ScaleIntercept_rationalOn hd (w 0) j (Ioo l u)).2).congr (fun s _ => by
        dsimp only
        rw [inv_div, div_eq_mul_inv])

/-- The contribution of a constant affine logarithm at an outside root. -/
theorem i1ScaleConstantMoment_wordOn {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {l u b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Ioo l u)
    (hD : ∀ s ∈ Ioo l u, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2))
    (j : Fin 14) (hj : j ≠ 8) (hj' : j ≠ 5) (p q : ℝ → ℝ)
    (hp : i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) p)
    (hq : i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) q) :
    i1RadialWordOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) b 2
      (fun s => i1LastPoleMoment 0
        (i1LastAffine (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) 5).1
        (i1ScalePhotonRoot (w 0) (w 1) (w 2) j s) (p s) (q s)) := by
  obtain ⟨hlogS,hlogX,hXi⟩ := i1ScaleOutsideLogData hw hl hb hD 5 j (by decide) hj hj'
  have hh a ha hx := hD a hx ha
  have H := (i1RadialWordOn.rational_mul hp (i1RadialWordOn.mul_short hb hh hlogS hlogX).neg).add
    (i1RadialWordOn.rational_mul (hq.mul hXi) (hlogS.weaken (by decide)))
  apply H.congr
  intro s _
  dsimp only [i1ScalePhotonRoot]
  rw [neg_div, i1LastPoleMoment_zero_slope]
  ring

/-- Outside moments with nonzero affine slope use a finite expansion of weight at most two. -/
theorem i1ScaleOutsideMoment_wordOn {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {l u b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Ioo l u)
    (hD : ∀ s ∈ Ioo l u, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2))
    (row : I1ScaleCrossRow) (hj : (i1ScaleCrossIndices row).1 ≠ 8)
    (hi : (i1ScaleCrossIndices row).2 ≠ 8) (hs : (i1ScaleCrossIndices row).2 ≠ 5)
    (ht : (i1ScaleCrossIndices row).1 ≠ 5) (p q : ℝ → ℝ)
    (hp : i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) p)
    (hq : i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) q) :
    let (j,i) := i1ScaleCrossIndices row
    let Y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
    i1RadialWordOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) b 2
      (fun s => i1LastPoleMoment (i1LastAffine (Y s) i).2 (i1LastAffine (Y s) i).1
        (i1ScalePhotonRoot (w 0) (w 1) (w 2) j s) (p s) (q s)) := by
  let j := (i1ScaleCrossIndices row).1
  let i := (i1ScaleCrossIndices row).2
  let Y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
  let a := (i1ScaleDilogAtoms row).1
  let c := (i1ScaleDilogAtoms row).2.2
  let d := (i1ScaleDilogAtoms row).2.1
  let A (s : ℝ) := i1ScaleAtomProduct (Y s) a
  let B (s : ℝ) := i1ScaleAtomProduct (Y s) d
  let C (s : ℝ) := i1ScaleAtomProduct (Y s) c
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  have hh z hz hx := hD z hx hz
  have he (s : ℝ) : A s = i1ScaleAffineCross (Y s) j i ∧
      B s = (i1LastAffine (Y s) j).1*(i1LastAffine (Y s) i).2 ∧
      C s = (i1LastAffine (Y s) i).1*(i1LastAffine (Y s) j).2 :=
    i1ScaleDilogAtoms_at hd s (w 0) row
  have hAn (s : ℝ) (h : s ∈ Ioo l u) : A s ≠ 0 := by
    have H := i1ScaleDilogProducts_cross_ne hw (hD s h) row
    change i1ScaleAffineProduct (i1ScaleSourceRow _ _ _ a) s ≠ 0 at H
    simpa only [i1ScaleSourceRow_eval hd] using H
  have hB : B b ≠ 0 := by
    rw [(he b).2.1]
    exact (mul_pos (i1ScaleIntercept_pos hw (hl.trans_lt hb.1) hj)
      (i1ScaleSlope_pos hw (hl.trans_lt hb.1) hs)).ne'
  have hC : C b ≠ 0 := by
    rw [(he b).2.2]
    exact (mul_pos (i1ScaleIntercept_pos hw (hl.trans_lt hb.1) hi)
      (i1ScaleSlope_pos hw (hl.trans_lt hb.1) ht)).ne'
  have hp0 : i1ScaleAtomProduct (Y b) (i1ScaleSlopeAtoms i) ≠ 0 := by
    rw [← i1ScaleSlope_atoms]
    exact (i1ScaleSlope_pos hw (hl.trans_lt hb.1) hs).ne'
  obtain ⟨hlogS,hlogX,hXi⟩ := i1ScaleOutsideLogData hw hl hb hD i j hi hj ht
  have hlogP := (i1ScaleSourceLog_wordOn hd (w 0) hb hD _ hp0).congr
    (fun s _ => congrArg log (i1ScaleSlope_atoms (Y s) i).symm)
  have hlogC := i1ScaleSourceLogQuot_wordOn hd (w 0) hb hD c d hC hB
  have hBA := ((i1ScaleAtomProduct_rationalOn hd (w 0) d (Ioo l u)).1.mul
      (i1ScaleAtomProduct_rationalOn hd (w 0) a (Ioo l u)).2).congr
    (g := fun s => B s / A s) (fun s _ => by simp only [A,B,Y,div_eq_mul_inv])
  obtain ⟨hAr,hBr,hCr⟩ := i1ScaleDilogProductRoots (w 0) (w 1) (w 2) row
  have hLi := (i1ScaleDilogExpansion_wordOn b _ _ _ hAr hBr hCr
    (D := Ioo l u)).congr (i1ScaleOutsideDilog_eq_expansion hw hl hb hD row hj hi hs ht).symm
  have hLi' : i1RadialWordOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) b 2
      (fun s => dilogI (A s/B s)) := by
    apply hLi.congr
    intro s h
    dsimp only
    change dilogI (1-(i1LastAffine (Y s) i).1/((i1LastAffine (Y s) i).2 *
      ((i1LastAffine (Y s) j).1/(i1LastAffine (Y s) j).2))) = dilogI (A s/B s)
    rw [(he s).1, (he s).2.1]
    unfold i1ScaleAffineCross
    have H := i1ScaleDilog_outsideArgument
      (c := (i1LastAffine (Y s) i).1) (b := (i1LastAffine (Y s) j).2)
      (i1ScaleIntercept_pos hw (hl.trans_lt h.1) hj).ne'
      (i1ScaleSlope_pos hw (hl.trans_lt h.1) hs).ne'
    rw [neg_div, neg_neg] at H
    exact congrArg dilogI H
  have hP := (i1RadialWordOn.mul_short hb hh hlogP hlogX).neg.sub
    (i1RadialWordOn.const_mul (1/2) (i1RadialWordOn.mul_short hb hh hlogX hlogX))
  have hQ := hlogS.sub (i1RadialWordOn.rational_mul hBA hlogC)
  have H := (i1RadialWordOn.rational_mul hp (hP.sub hLi')).add
    (i1RadialWordOn.rational_mul (hq.mul hXi) (hQ.weaken (by decide)))
  apply H.congr
  intro s h
  have has : 0 < (i1LastAffine (Y s) j).1 := i1ScaleIntercept_pos hw (hl.trans_lt h.1) hj
  have hbs : 0 < (i1LastAffine (Y s) j).2 := i1ScaleSlope_pos hw (hl.trans_lt h.1) ht
  have hcs : 0 < (i1LastAffine (Y s) i).1 := i1ScaleIntercept_pos hw (hl.trans_lt h.1) hi
  have hds : 0 < (i1LastAffine (Y s) i).2 := i1ScaleSlope_pos hw (hl.trans_lt h.1) hs
  have hAs : (i1LastAffine (Y s) j).1 * (i1LastAffine (Y s) i).2 -
      (i1LastAffine (Y s) i).1*(i1LastAffine (Y s) j).2 ≠ 0 := by
    simpa only [(he s).1, i1ScaleAffineCross] using hAn s h
  let x := (i1LastAffine (Y s) j).1 / (i1LastAffine (Y s) j).2
  change p s * (-(log (i1LastAffine (Y s) i).2*log x) - 1/2*(log x*log x) -
      dilogI (A s/B s)) + q s*x⁻¹*(log (i1LastAffine (Y s) i).1-B s/A s*log (C s/B s)) =
    i1LastPoleMoment (i1LastAffine (Y s) i).2 (i1LastAffine (Y s) i).1
      (-(i1LastAffine (Y s) j).1/(i1LastAffine (Y s) j).2) (p s) (q s)
  rw [i1ScaleOutsideMoment_normal has hbs hcs hds hAs, (he s).1, (he s).2.1, (he s).2.2,
    i1ScaleAffineCross]
  ring

end QED.ThreeLoopE
