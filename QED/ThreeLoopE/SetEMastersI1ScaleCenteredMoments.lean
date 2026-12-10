/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleOutsideMoments

/-!
# Word expansion of the centered photon moment

The centered dilogarithm has the reciprocal argument, while its log
factors use the signed complement and the quotient of the two slopes
by the crossing.
-/

public section

open Set Real
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

private theorem i1ScaleAtomMul_value (y : Fin 8 → ℝ) (P Q : ℝ × List (Fin 30)) :
    i1ScaleAtomProduct y (i1ScaleAtomMul P Q) = i1ScaleAtomProduct y P*i1ScaleAtomProduct y Q := by
  simp only [i1ScaleAtomMul, i1ScaleAtomProduct, List.map_append, List.prod_append]
  ring

private theorem i1ScaleCenterIntercept_ne {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {s : ℝ} (hs : s ∉ i1ScaleRootSet (w 0) (w 1) (w 2)) :
    (i1LastAffine (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) 8).1 ≠ 0 := by
  let y := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
  rw [i1ScaleIntercept_atoms]
  change (-1 : ℝ)*(i1ScaleAtom y 9*(i1ScaleAtom y 22*1)) ≠ 0
  rw [mul_one, neg_one_mul, neg_ne_zero]
  exact mul_ne_zero (i1ScaleAtom_ne_zero_of_notMem hw hs 9)
    (i1ScaleAtom_ne_zero_of_notMem hw hs 22)

/-- The centered moment is a finite rational word expansion of weight at most two. -/
theorem i1ScaleCenteredMoment_wordOn {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {l u b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Ioo l u)
    (hD : ∀ s ∈ Ioo l u, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2))
    (row : I1ScaleCrossRow) (k : Fin 4)
    (hj : (i1ScaleCrossIndices row).1 = 8) (hi : (i1ScaleCrossIndices row).2 = i1LastEdgeIndex k)
    (p q : ℝ → ℝ)
    (hp : i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) p)
    (hq : i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) q) :
    let i := i1LastEdgeIndex k
    let Y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
    i1RadialWordOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) b 2
      (fun s => i1LastCenteredMoment (i1LastAffine (Y s) i).2 (i1LastAffine (Y s) i).1
        (i1LastEdgeRoot (Y s) 0) (p s) (q s)) := by
  let i := i1LastEdgeIndex k
  let Y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
  let a := (i1ScaleDilogAtoms row).1
  let d := (i1ScaleDilogAtoms row).2.1
  let c := (i1ScaleDilogAtoms row).2.2
  let c' := (-c.1,c.2)
  let pK := i1ScaleAtomMul (-1,[]) (i1ScaleAtomMul (i1ScaleSlopeAtoms i) (i1ScaleSlopeAtoms 8))
  let A (s : ℝ) := i1ScaleAtomProduct (Y s) a
  let B (s : ℝ) := i1ScaleAtomProduct (Y s) d
  let C (s : ℝ) := i1ScaleAtomProduct (Y s) c
  let K (s : ℝ) := i1ScaleAtomProduct (Y s) pK / A s
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  have hh z hz hx := hD z hx hz
  have hi5 : i ≠ 5 := by fin_cases k <;> decide
  have hi8 : i ≠ 8 := by fin_cases k <;> decide
  have hAe (s : ℝ) : A s = i1ScaleAffineCross (Y s) 8 i := by
    have H := (i1ScaleDilogAtoms_at hd s (w 0) row).1
    change A s = i1ScaleAffineCross (Y s) (i1ScaleCrossIndices row).1
      (i1ScaleCrossIndices row).2 at H
    rwa [hj,hi] at H
  have hBe (s : ℝ) : B s = (i1LastAffine (Y s) 8).1*(i1LastAffine (Y s) i).2 := by
    have H := (i1ScaleDilogAtoms_at hd s (w 0) row).2.1
    change B s = (i1LastAffine (Y s) (i1ScaleCrossIndices row).1).1 *
      (i1LastAffine (Y s) (i1ScaleCrossIndices row).2).2 at H
    rwa [hj,hi] at H
  have hCe (s : ℝ) : C s = (i1LastAffine (Y s) i).1*(i1LastAffine (Y s) 8).2 := by
    have H := (i1ScaleDilogAtoms_at hd s (w 0) row).2.2
    change C s = (i1LastAffine (Y s) (i1ScaleCrossIndices row).2).1 *
      (i1LastAffine (Y s) (i1ScaleCrossIndices row).1).2 at H
    rwa [hj,hi] at H
  have hAn (s : ℝ) (h : s ∈ Ioo l u) : A s ≠ 0 := by
    have H := i1ScaleDilogProducts_cross_ne hw (hD s h) row
    change i1ScaleAffineProduct (i1ScaleSourceRow _ _ _ a) s ≠ 0 at H
    simpa only [i1ScaleSourceRow_eval hd] using H
  have hKe (s : ℝ) : i1ScaleAtomProduct (Y s) pK =
      -((i1LastAffine (Y s) i).2*(i1LastAffine (Y s) 8).2) := by
    unfold pK
    rw [i1ScaleAtomMul_value, i1ScaleAtomMul_value, ← i1ScaleSlope_atoms, ← i1ScaleSlope_atoms]
    simp [i1ScaleAtomProduct]
  have hKn : i1ScaleAtomProduct (Y b) pK ≠ 0 := by
    rw [hKe]
    exact neg_ne_zero.mpr (mul_pos (i1ScaleSlope_pos hw (hl.trans_lt hb.1) hi5)
      (i1ScaleSlope_pos hw (hl.trans_lt hb.1) (by decide : (8 : Fin 14) ≠ 5))).ne'
  have hCneg (s : ℝ) : i1ScaleAtomProduct (Y s) c' = -C s := by
    simp only [C,c',i1ScaleAtomProduct,neg_mul]
  have hCn : i1ScaleAtomProduct (Y b) c' ≠ 0 := by
    rw [hCneg, hCe]
    exact neg_ne_zero.mpr (mul_pos (i1ScaleIntercept_pos hw (hl.trans_lt hb.1) hi8)
      (i1ScaleSlope_pos hw (hl.trans_lt hb.1) (by decide : (8 : Fin 14) ≠ 5))).ne'
  have hlogK : i1RadialWordOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) b 1
      (fun s => log (K s)) := i1ScaleSourceLogQuot_wordOn hd (w 0) hb hD pK a hKn (hAn b hb)
  have hlogC := (i1ScaleSourceLogQuot_wordOn hd (w 0) hb hD c' a hCn (hAn b hb)).congr
    (g := fun s => log (-C s/A s)) (fun s _ => by
      change log (i1ScaleAtomProduct (Y s) c'/A s) = _
      rw [hCneg])
  have hK := ((i1ScaleAtomProduct_rationalOn hd (w 0) pK (Ioo l u)).1.mul
    (i1ScaleAtomProduct_rationalOn hd (w 0) a (Ioo l u)).2).congr
    (g := K) (fun s _ => by simp only [K,A,Y,div_eq_mul_inv])
  have hAB := ((i1ScaleAtomProduct_rationalOn hd (w 0) a (Ioo l u)).1.mul
    (i1ScaleAtomProduct_rationalOn hd (w 0) d (Ioo l u)).2).congr
    (g := fun s => A s/B s) (fun s _ => by simp only [A,B,Y,div_eq_mul_inv])
  have hF := (i1RadialRationalOn.add hD (i1RadialRationalOn.constant 1) hAB.neg).congr
    (g := fun s => 1-A s/B s) (fun s _ => by simp only [sub_eq_add_neg])
  obtain ⟨hAr,hBr,hCr⟩ := i1ScaleDilogProductRoots (w 0) (w 1) (w 2) row
  let R := (i1ScaleDilogProducts (w 0) (w 1) (w 2) row).2.2
  have hCr' : ∀ r ∈ (i1ScaleMonicRow (-R.1,R.2)).2, r ∈ i1ScaleRootSet (w 0) (w 1) (w 2) := hCr
  have hLi := (i1ScaleDilogExpansion_wordOn b _ _ _ hBr hAr hCr' (D := Ioo l u)).congr
    (i1ScaleCenteredDilog_eq_expansion hw hl hb hD row k hj hi).symm
  have hLi' : i1RadialWordOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) b 2
      (fun s => dilogI (B s/A s)) := by
    apply hLi.congr
    intro s h
    have hr : i1LastEdgeRoot (Y s) 0 = -(i1LastAffine (Y s) 8).1/(i1LastAffine (Y s) 8).2 := rfl
    dsimp only
    rw [hr, i1ScaleDilog_centerArgument
      (i1ScaleSlope_pos hw (hl.trans_lt h.1) (by decide : (8 : Fin 14) ≠ 5)).ne', hBe, hAe]
    rfl
  have hP := (i1RadialWordOn.rational (i1RadialRationalOn.constant (π^2/6))).add
    (i1RadialWordOn.const_mul (1/2) (i1RadialWordOn.mul_short hb hh hlogK hlogK))
  have hQ := (i1RadialWordOn.rational_mul hF hlogC).sub hlogK
  have H := (i1RadialWordOn.rational_mul hp (hP.add hLi')).add
    (i1RadialWordOn.rational_mul (hq.mul hK) (hQ.weaken (by decide)))
  apply H.congr
  intro s h
  have hs := hl.trans_lt h.1
  have ha := i1ScaleCenterIntercept_ne hw (hD s h)
  have hbs : (i1LastAffine (Y s) 8).2 ≠ 0 :=
    (i1ScaleSlope_pos hw hs (by decide : (8 : Fin 14) ≠ 5)).ne'
  have hds : (i1LastAffine (Y s) i).2 ≠ 0 := (i1ScaleSlope_pos hw hs hi5).ne'
  have hAs : (i1LastAffine (Y s) 8).1*(i1LastAffine (Y s) i).2 -
      (i1LastAffine (Y s) i).1*(i1LastAffine (Y s) 8).2 ≠ 0 := by
    simpa only [hAe,i1ScaleAffineCross] using hAn s h
  have hr : i1LastEdgeRoot (Y s) 0 = -(i1LastAffine (Y s) 8).1/(i1LastAffine (Y s) 8).2 := rfl
  dsimp only
  change p s * (π^2/6 + 1/2*(log (K s)*log (K s)) + dilogI (B s/A s)) +
      (q s*K s)*((1-A s/B s)*log (-C s/A s)-log (K s)) =
    i1LastCenteredMoment (i1LastAffine (Y s) i).2 (i1LastAffine (Y s) i).1
      (i1LastEdgeRoot (Y s) 0) (p s) (q s)
  rw [hr, i1ScaleCenteredMoment_normal ha hbs hds hAs]
  unfold K
  rw [hKe, hAe, hBe, hCe, i1ScaleAffineCross]
  ring

end QED.ThreeLoopE
