/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleResidues

/-!
# The physical radial residue coefficients

Lift the two kinds of photon polynomials to the ring of rational scale
coefficients. The complete lists of inverse gaps use the first nine
entries of the certified crossing table.
-/

public section

open Set Polynomial

namespace QED.ThreeLoopE

private def i1ScaleEdgeCols : Fin 2 → Fin 14 := ![8,9]

private def i1ScaleWeightCols (j : Fin 4) : Fin 3 → Fin 14 :=
  ![9,(i1LastFactorIndex j).1,(i1LastFactorIndex j).2]

private theorem i1ScaleEdgeCols_eval (w u v : ℝ) (s : ℝ) (i : Fin 2) :
    i1ScalePhotonRoot w u v (i1ScaleEdgeCols i) s =
      i1LastEdgeRoot (i1ScaleUnitPoint s w u v) i := by
  fin_cases i <;> rfl

private theorem i1ScaleWeightCols_eval (w u v : ℝ) (s : ℝ) (j : Fin 4) (i : Fin 3) :
    i1ScalePhotonRoot w u v (i1ScaleWeightCols j i) s =
      i1LastWeightRoot (i1ScaleUnitPoint s w u v) j i := by
  fin_cases j <;> fin_cases i <;> rfl

private theorem i1ScaleSlopeAtoms_const_ne (i : Fin 14) (hi : i ≠ 5) :
    (i1ScaleSlopeAtoms i).1 ≠ 0 := by
  fin_cases i <;> norm_num [i1ScaleSlopeAtoms] at *

private theorem i1ScaleWeight_slope_ne {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {s : ℝ} (hs : s ∉ i1ScaleRootSet (w 0) (w 1) (w 2)) {i : Fin 14} (hi : i ≠ 5) :
    (i1LastAffine (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) i).2 ≠ 0 := by
  rw [i1ScaleSlope_atoms]
  refine mul_ne_zero (i1ScaleSlopeAtoms_const_ne i hi) (List.prod_ne_zero ?_)
  intro h
  obtain ⟨j,_,hj⟩ := List.mem_map.mp h
  exact i1ScaleAtom_ne_zero_of_notMem hw hs j hj

private theorem i1ScaleGap_from_table {ι : Type*}
    (cols : ι → Fin 14) {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    (D : Set ℝ) (hD : ∀ s ∈ D, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2))
    (hcol : ∀ i, cols i ≠ 5) (i j : ι)
    (row : Fin 12) (h : i1ScaleCross0Index row = (cols i,cols j) ∨
      i1ScaleCross0Index row = (cols j,cols i)) :
    i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) D
      (fun s => (i1ScalePhotonRoot (w 0) (w 1) (w 2) (cols i) s -
        i1ScalePhotonRoot (w 0) (w 1) (w 2) (cols j) s)⁻¹) := by
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  let a := i1ScalePhotonRoot (w 0) (w 1) (w 2)
  have H := i1ScalePhotonGapInv_rationalOn hd (w 0) (Sum.inl row) D
  change (∀ s ∈ D,
    (i1LastAffine (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) (i1ScaleCross0Index row).1).2 ≠ 0 ∧
    (i1LastAffine (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) (i1ScaleCross0Index row).2).2 ≠ 0) →
    i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) D
      (fun s => (a (i1ScaleCross0Index row).1 s-a (i1ScaleCross0Index row).2 s)⁻¹) at H
  rcases h with h | h
  · rw [h] at H
    exact H fun s hs => ⟨i1ScaleWeight_slope_ne hw (hD s hs) (hcol i),
      i1ScaleWeight_slope_ne hw (hD s hs) (hcol j)⟩
  · rw [h] at H
    apply (H (fun s hs => ⟨i1ScaleWeight_slope_ne hw (hD s hs) (hcol j),
      i1ScaleWeight_slope_ne hw (hD s hs) (hcol i)⟩)).neg.congr
    intro s _
    change -((a (cols j) s-a (cols i) s)⁻¹) = (a (cols i) s-a (cols j) s)⁻¹
    rw [neg_inv, neg_sub]

private theorem i1ScaleEdgeGapRow (i j : Fin 2) (h : j ≠ i) :
    ∃ row : Fin 12, i1ScaleCross0Index row = (i1ScaleEdgeCols i,i1ScaleEdgeCols j) ∨
      i1ScaleCross0Index row = (i1ScaleEdgeCols j,i1ScaleEdgeCols i) := by
  fin_cases i <;> fin_cases j <;> (try contradiction) <;> decide +kernel

private theorem i1ScaleWeightGapRow (j : Fin 4) (i k : Fin 3) (h : k ≠ i) :
    ∃ row : Fin 12, i1ScaleCross0Index row = (i1ScaleWeightCols j i,i1ScaleWeightCols j k) ∨
      i1ScaleCross0Index row = (i1ScaleWeightCols j k,i1ScaleWeightCols j i) := by
  fin_cases j <;> fin_cases i <;> fin_cases k <;> (try contradiction) <;> decide +kernel

private theorem i1ScalePhysicalPolynomials {w : Fin 3 → ℝ} (hd : w 1^2-w 2^2 ≠ 0)
    (D : Set ℝ) (hD : ∀ s ∈ D, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2)) :
    let R := i1RadialRationalRing (i1ScaleRootSet (w 0) (w 1) (w 2)) D hD
    ∃ P : R[X], ∃ W : Fin 4 → R[X],
      (∀ s, P.map (i1ScaleRingEval R s) = i1LastEdgePoly (i1ScaleUnitPoint s (w 0) (w 1) (w 2))) ∧
      ∀ j s, (W j).map (i1ScaleRingEval R s) =
        i1LastWeightPoly (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) j := by
  let S := i1ScaleRootSet (w 0) (w 1) (w 2)
  let R := i1RadialRationalRing S D hD
  let Y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
  let A (i : Fin 14) : R := ⟨fun s => (i1LastAffine (Y s) i).1,
    (i1ScaleIntercept_rationalOn hd (w 0) i D).1⟩
  let B (i : Fin 14) : R := ⟨fun s => (i1LastAffine (Y s) i).2,
    (i1ScaleSlope_rationalOn hd (w 0) i D).1⟩
  let B' (i : Fin 14) : R := ⟨fun s => ((i1LastAffine (Y s) i).2)⁻¹,
    (i1ScaleSlope_rationalOn hd (w 0) i D).2⟩
  let L (i : Fin 14) : R[X] := C (B i)*X+C (A i)
  let c (r : ℝ) : R := ⟨fun _ => r, i1RadialRationalOn.constant r⟩
  let den (i j : Fin 14) : R := c ((2 : ℝ)⁻¹)*(B' i)^2*(B' j)^2
  have hL (s : ℝ) (i : Fin 14) : (L i).map (i1ScaleRingEval R s) = i1LastPoly (Y s) i := by
    simp only [L, Polynomial.map_add, Polynomial.map_mul, map_C, map_X]
    rfl
  have hden (s : ℝ) (i j : Fin 14) :
      i1ScaleRingEval R s (den i j) =
        (2*(i1LastAffine (Y s) i).2^2*(i1LastAffine (Y s) j).2^2)⁻¹ := by
    simp only [den, map_mul, map_pow, mul_inv, ← inv_pow]
    rfl
  refine ⟨C (den 9 8) * (L 1*L 8 + L 0*L 9),
    fun j =>
      let k := (i1LastFactorIndex j).1
      let l := (i1LastFactorIndex j).2
      let d := L k * L l
      let a := L (i1LastRawIndex j)
      C (den 9 k * (B' l)^2) *
        (C (c (-2)) * L 1 * a * d +
          (L 10 * L 11)*a^2 + C (c (2*i1LastExtra j))*(L 9)^2*d),
    ?_, ?_⟩
  · intro s
    change (C (den 9 8) * (L 1*L 8 + L 0*L 9)).map (i1ScaleRingEval R s) = i1LastEdgePoly (Y s)
    simp only [Polynomial.map_mul, map_C, Polynomial.map_add, hden, hL, i1LastEdgePoly]
  · intro j s
    change Polynomial.map (i1ScaleRingEval R s) _ = i1LastWeightPoly (Y s) j
    have he (r : ℝ) : i1ScaleRingEval R s (c r) = r := rfl
    have hb (i : Fin 14) : i1ScaleRingEval R s (B' i) = ((i1LastAffine (Y s) i).2)⁻¹ := rfl
    have hQ (k l : Fin 14) : i1ScaleRingEval R s (den 9 k * (B' l)^2) =
        (2*(i1LastAffine (Y s) 9).2^2*(i1LastAffine (Y s) k).2^2*(i1LastAffine (Y s) l).2^2)⁻¹ := by
      simp only [map_mul, map_pow, hden, hb, mul_inv, ← inv_pow]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_add, Polynomial.map_pow, hQ, hL,
      he, i1LastWeightPoly]

/-- Every physical residue coefficient is rational in the certified alphabet. -/
theorem i1ScalePhysicalResidues_rationalOn {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    (D : Set ℝ) (hD : ∀ s ∈ D, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2)) :
    let S := i1ScaleRootSet (w 0) (w 1) (w 2)
    let Y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
    (∀ i : Fin 2, i1RadialRationalOn S D
      (fun s => i1SimplePole (i1LastEdgeRoot (Y s)) (i1LastEdgePoly (Y s)) i) ∧
      i1RadialRationalOn S D
        (fun s => i1DoublePole (i1LastEdgeRoot (Y s)) (i1LastEdgePoly (Y s)) i)) ∧
    ∀ j : Fin 4, ∀ i : Fin 3, i1RadialRationalOn S D
      (fun s => i1SimplePole (i1LastWeightRoot (Y s) j) (i1LastWeightPoly (Y s) j) i) ∧
      i1RadialRationalOn S D
        (fun s => i1DoublePole (i1LastWeightRoot (Y s) j) (i1LastWeightPoly (Y s) j) i) := by
  let S := i1ScaleRootSet (w 0) (w 1) (w 2)
  let R := i1RadialRationalRing S D hD
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  let r (i : Fin 14) : R := ⟨i1ScalePhotonRoot (w 0) (w 1) (w 2) i,
    i1ScalePhotonRoot_rationalOn hd (w 0) i D⟩
  obtain ⟨P,W,hP,hW⟩ := i1ScalePhysicalPolynomials hd D hD
  refine ⟨fun i => ?_, fun j i => ?_⟩
  · have H := i1ScaleResidues_of_polynomials hD (fun i => r (i1ScaleEdgeCols i)) i P
      (fun j hj => by
        obtain ⟨row,hr⟩ := i1ScaleEdgeGapRow i j hj
        exact i1ScaleGap_from_table i1ScaleEdgeCols hw D hD (by
          intro k
          fin_cases k <;> decide) i j row hr)
    have hroots s : (fun t => (r (i1ScaleEdgeCols t)).val s) =
        i1LastEdgeRoot (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) :=
      funext (i1ScaleEdgeCols_eval (w 0) (w 1) (w 2) s)
    simpa only [hP,hroots] using H
  · have H := i1ScaleResidues_of_polynomials hD (fun i => r (i1ScaleWeightCols j i)) i (W j)
      (fun k hk => by
        obtain ⟨row,hr⟩ := i1ScaleWeightGapRow j i k hk
        exact i1ScaleGap_from_table (i1ScaleWeightCols j) hw D hD (by
          intro k
          fin_cases j <;> fin_cases k <;> decide) i k row hr)
    have hroots s : (fun t => (r (i1ScaleWeightCols j t)).val s) =
        i1LastWeightRoot (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) j :=
      funext (i1ScaleWeightCols_eval (w 0) (w 1) (w 2) s j)
    simpa only [hW,hroots] using H

end QED.ThreeLoopE
