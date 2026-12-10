/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleArguments

/-!
# Physical photon dilogarithms as iterated logarithms

Use the factored arguments on the two open intervals of the radial scale.
Both the centered and outside moments give words of length at most two.
-/

public section

open Set Real
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The five electron coordinates on the chart are positive at positive scale. -/
theorem i1ScalePoint_pos {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {s : ℝ} (hs : 0 < s) (i : Fin 5) :
    0 < i1ScaleUnitPoint s (w 0) (w 1) (w 2) (Fin.castLE (by decide : 5 ≤ 8) i) := by
  let r := (w 0^2-w 2^2)/(w 1^2-w 2^2)
  have H : 0 < w 0 ∧ w 1^2 ≠ w 2^2 ∧ 0 < (1 : ℝ) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      w 1 ∈ Ioo (-1 : ℝ) 1 ∧ w 2 ∈ Ioo (-1 : ℝ) 1 := hw
  obtain ⟨_,_,_,⟨hr,hr'⟩,⟨hu,hu'⟩,⟨hv,hv'⟩⟩ := H
  have H0 : 0 < 1-r := sub_pos.mpr hr'
  have H1 : 0 < 1+w 1 := by linarith
  have H2 : 0 < 1-w 1 := by linarith
  have H3 : 0 < 1+w 2 := by linarith
  have H4 : 0 < 1-w 2 := by linarith
  have he (j : Fin 5) :
      i1ScaleUnitPoint s (w 0) (w 1) (w 2) (Fin.castLE (by decide : 5 ≤ 8) j) =
        ![s*r*(1+w 1)/2, s*(1-r)*(1+w 2)/2, 1, s*r*(1-w 1)/2, s*(1-r)*(1-w 2)/2] j := by
    fin_cases j <;> rfl
  rw [he]
  fin_cases i <;> simp <;> positivity

private theorem i1ScaleCross_constant_ne (row : I1ScaleCrossRow) :
    (i1ScaleCrossAtoms row).1 ≠ 0 := by
  rcases row with r | r
  · fin_cases r <;> norm_num [i1ScaleCrossAtoms, i1ScaleCross0Atoms]
  rcases r with r | r
  · fin_cases r <;> norm_num [i1ScaleCrossAtoms, i1ScaleCross1Atoms]
  rcases r with r | r
  · fin_cases r <;> norm_num [i1ScaleCrossAtoms, i1ScaleCross2Atoms]
  · fin_cases r
    norm_num [i1ScaleCrossAtoms, i1ScaleCross3Atoms]

/-- The crossing defining a factored quotient is nonzero away from the radial alphabet. -/
theorem i1ScaleDilogProducts_cross_ne {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {b : ℝ} (hb : b ∉ i1ScaleRootSet (w 0) (w 1) (w 2)) (row : I1ScaleCrossRow) :
    i1ScaleAffineProduct (i1ScaleDilogProducts (w 0) (w 1) (w 2) row).1 b ≠ 0 := by
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  change i1ScaleAffineProduct (i1ScaleSourceRow (w 0) (w 1) (w 2) (i1ScaleCrossAtoms row)) b ≠ 0
  rw [i1ScaleSourceRow_eval hd]
  refine mul_ne_zero (i1ScaleCross_constant_ne row) (List.prod_ne_zero ?_)
  intro hp
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hp
  exact i1ScaleAtom_ne_zero_of_notMem hw hb i hi

private theorem i1ScaleQuotientRoot_avoids {w : Fin 3 → ℝ} {D : Set ℝ}
    (hD : ∀ s ∈ D, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2))
    (p q : ℝ × List (Fin 30)) (j : ℝ × List (ℝ × ℝ))
    (hj : j.2 = (i1ScaleSourceRow (w 0) (w 1) (w 2) p).2) :
    ∀ i, i1ScaleQuotientRoot j (i1ScaleSourceRow (w 0) (w 1) (w 2) q) i ∉ D := by
  intro i hi
  apply hD _ hi
  rcases i with i | i
  · have H : (i1ScaleMonicRow j).2 =
        (i1ScaleMonicRow (i1ScaleSourceRow (w 0) (w 1) (w 2) p)).2 := by
      simp only [i1ScaleMonicRow, hj]
    change (i1ScaleMonicRow j).2[i.1] ∈ i1ScaleRootSet (w 0) (w 1) (w 2)
    apply i1ScaleSourceRow_roots _ _ _ p
    rw [← H]
    exact List.getElem_mem _
  · apply i1ScaleSourceRow_roots _ _ _ q
    exact List.getElem_mem _

/-- Two-letter expansion of a factored quotient dilogarithm at base point `b`. -/
@[expose] noncomputable def i1ScaleDilogExpansion (b : ℝ) (A B C : ℝ × List (ℝ × ℝ))
    (s : ℝ) : ℝ :=
  let v := i1ScaleAffineProduct A b / i1ScaleAffineProduct B b
  dilogI v - ∑ i, i1ScaleQuotientSign i *
    (log (1-v) * i1RadialHyperlog b [i1ScaleQuotientRoot A B i] s +
      ∑ j, i1ScaleQuotientSign j *
        i1RadialHyperlog b [i1ScaleQuotientRoot A B i, i1ScaleQuotientRoot C B j] s)

/-- Outside moments with nonzero slope use the crossing over the corresponding slope product. -/
theorem i1ScaleOutsideDilog_eq_expansion {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {l u b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Ioo l u)
    (hD : ∀ s ∈ Ioo l u, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2))
    (row : I1ScaleCrossRow) (hj : (i1ScaleCrossIndices row).1 ≠ 8)
    (hi : (i1ScaleCrossIndices row).2 ≠ 8) (hs : (i1ScaleCrossIndices row).2 ≠ 5)
    (ht : (i1ScaleCrossIndices row).1 ≠ 5) :
    let (A,B,C) := i1ScaleDilogProducts (w 0) (w 1) (w 2) row
    let (j,i) := i1ScaleCrossIndices row
    (Ioo l u).EqOn
      (fun s =>
        let y := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
        dilogI (1 - (i1LastAffine y i).1 /
          ((i1LastAffine y i).2 * ((i1LastAffine y j).1 / (i1LastAffine y j).2))))
      (i1ScaleDilogExpansion b A B C) := by
  let A := (i1ScaleDilogProducts (w 0) (w 1) (w 2) row).1
  let B := (i1ScaleDilogProducts (w 0) (w 1) (w 2) row).2.1
  let C := (i1ScaleDilogProducts (w 0) (w 1) (w 2) row).2.2
  let i := (i1ScaleCrossIndices row).2
  let j := (i1ScaleCrossIndices row).1
  let y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  have he (s : ℝ) := i1ScaleDilogProducts_eval hd s (w 0) row
  have hpos (s : ℝ) (h : s ∈ Ioo l u) :=
    i1ScalePoint_pos hw (hl.trans_lt h.1)
  have hI (s : ℝ) (h : s ∈ Ioo l u) (k : Fin 14) (hk : k ≠ 8) :
      0 < (i1LastAffine (y s) k).1 :=
    i1LastAffine_intercept_pos (hpos s h 0) (hpos s h 1) (hpos s h 2) (hpos s h 3)
      (hpos s h 4) k hk
  have hS (s : ℝ) (h : s ∈ Ioo l u) (k : Fin 14) (hk : k ≠ 5) :
      0 < (i1LastAffine (y s) k).2 :=
    i1LastAffine_slope_pos (hpos s h 0) (hpos s h 1) (hpos s h 2) (hpos s h 3)
      (hpos s h 4) k hk
  have harg (s : ℝ) (h : s ∈ Ioo l u) :
      1 - (i1LastAffine (y s) i).1 /
        ((i1LastAffine (y s) i).2 * ((i1LastAffine (y s) j).1 / (i1LastAffine (y s) j).2)) =
        i1ScaleAffineProduct A s / i1ScaleAffineProduct B s := by
    rw [(he s).1, (he s).2.1]
    unfold i1ScaleAffineCross
    have H := i1ScaleDilog_outsideArgument
      (c := (i1LastAffine (y s) i).1) (b := (i1LastAffine (y s) j).2)
      (hI s h j hj).ne' (hS s h i hs).ne'
    simpa only [neg_div, neg_neg] using H
  have hB : i1ScaleAffineProduct B b ≠ 0 := by
    rw [(he b).2.1]
    exact (mul_pos (hI b hb j hj) (hS b hb i hs)).ne'
  have hC : i1ScaleAffineProduct C b ≠ 0 := by
    rw [(he b).2.2]
    exact (mul_pos (hI b hb i hi) (hS b hb j ht)).ne'
  have hr := i1ScaleQuotientRoot_avoids hD (i1ScaleDilogAtoms row).1
    (i1ScaleDilogAtoms row).2.1 A rfl
  have hs' := i1ScaleQuotientRoot_avoids hD (i1ScaleDilogAtoms row).2.2
    (i1ScaleDilogAtoms row).2.1 C rfl
  have h1 (s : ℝ) (h : s ∈ Ioo l u) :
      i1ScaleAffineProduct A s / i1ScaleAffineProduct B s < 1 := by
    rw [← harg s h]
    exact sub_lt_self _ (div_pos (hI s h i hi)
      (mul_pos (hS s h i hs) (div_pos (hI s h j hj) (hS s h j ht))))
  have hcomp (s : ℝ) :
      i1ScaleAffineProduct C s = i1ScaleAffineProduct B s-i1ScaleAffineProduct A s := by
    rw [(he s).1, (he s).2.1, (he s).2.2]
    unfold i1ScaleAffineCross
    ring
  have H := i1ScaleAffineProduct_dilog_div hb A B C
    (i1ScaleDilogProducts_cross_ne hw (hD b hb) row) hB hC hr hs' h1 (fun s _ => hcomp s)
  change (Ioo l u).EqOn (fun s => dilogI (1 - (i1LastAffine (y s) i).1 /
    ((i1LastAffine (y s) i).2 * ((i1LastAffine (y s) j).1 / (i1LastAffine (y s) j).2))))
    (i1ScaleDilogExpansion b A B C)
  intro s h
  dsimp only
  rw [harg s h]
  exact H h


/-- The centered moment uses the reciprocal quotient and its signed complement. -/
theorem i1ScaleCenteredDilog_eq_expansion {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {l u b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Ioo l u)
    (hD : ∀ s ∈ Ioo l u, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2))
    (row : I1ScaleCrossRow) (k : Fin 4)
    (hj : (i1ScaleCrossIndices row).1 = 8) (hi : (i1ScaleCrossIndices row).2 = i1LastEdgeIndex k) :
    let (A,B,C) := i1ScaleDilogProducts (w 0) (w 1) (w 2) row
    (Ioo l u).EqOn
      (fun s =>
        let y := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
        let r := i1LastEdgeRoot y 0
        let p := (i1LastAffine y (i1LastEdgeIndex k)).2
        let q := (i1LastAffine y (i1LastEdgeIndex k)).1
        dilogI (p/(q+p*r)*r))
      (i1ScaleDilogExpansion b B A (-C.1,C.2)) := by
  let A := (i1ScaleDilogProducts (w 0) (w 1) (w 2) row).1
  let B := (i1ScaleDilogProducts (w 0) (w 1) (w 2) row).2.1
  let C := (i1ScaleDilogProducts (w 0) (w 1) (w 2) row).2.2
  let N := (-C.1,C.2)
  let i := i1LastEdgeIndex k
  let y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
  have hd : w 1^2-w 2^2 ≠ 0 := sub_ne_zero.mpr hw.2.1
  have he (s : ℝ) := i1ScaleDilogProducts_eval hd s (w 0) row
  have hpos (s : ℝ) (h : s ∈ Ioo l u) :=
    i1ScalePoint_pos hw (hl.trans_lt h.1)
  have hip : i ≠ 5 ∧ i ≠ 8 := by
    fin_cases k <;> decide
  have hbs (s : ℝ) (h : s ∈ Ioo l u) : 0 < (i1LastAffine (y s) 8).2 :=
    i1LastAffine_slope_pos (hpos s h 0) (hpos s h 1) (hpos s h 2) (hpos s h 3)
      (hpos s h 4) _ (by decide)
  have hps (s : ℝ) (h : s ∈ Ioo l u) : 0 < (i1LastAffine (y s) i).2 :=
    i1LastAffine_slope_pos (hpos s h 0) (hpos s h 1) (hpos s h 2) (hpos s h 3)
      (hpos s h 4) _ hip.1
  have hqs (s : ℝ) (h : s ∈ Ioo l u) : 0 < (i1LastAffine (y s) i).1 :=
    i1LastAffine_intercept_pos (hpos s h 0) (hpos s h 1) (hpos s h 2) (hpos s h 3)
      (hpos s h 4) _ hip.2
  have hLs (s : ℝ) (h : s ∈ Ioo l u) :
      0 < (i1LastAffine (y s) i).1 + (i1LastAffine (y s) i).2*i1LastEdgeRoot (y s) 0 := by
    have H := i1LastEdge_atRoot_pos (hpos s h 0) (hpos s h 1) (hpos s h 2)
      (hpos s h 3) (hpos s h 4) k
    unfold i1LastValue i1AffineAt at H
    exact add_comm ((i1LastAffine (y s) i).2 * i1LastEdgeRoot (y s) 0)
      (i1LastAffine (y s) i).1 ▸ H
  have hR (s : ℝ) :
      i1LastEdgeRoot (y s) 0 = -(i1LastAffine (y s) 8).1/(i1LastAffine (y s) 8).2 := rfl
  have hAeval (s : ℝ) :
      i1ScaleAffineProduct A s = i1ScaleAffineCross (y s) 8 i := by
    rw [(he s).1, hj, hi]
  have hBeval (s : ℝ) : i1ScaleAffineProduct B s =
      (i1LastAffine (y s) 8).1 * (i1LastAffine (y s) i).2 := by
    rw [(he s).2.1, hj, hi]
  have hCeval (s : ℝ) : i1ScaleAffineProduct C s =
      (i1LastAffine (y s) i).1 * (i1LastAffine (y s) 8).2 := by
    rw [(he s).2.2, hj, hi]
  have hNeg (s : ℝ) : i1ScaleAffineProduct N s = -i1ScaleAffineProduct C s := by
    simp only [N, i1ScaleAffineProduct, neg_mul]
  have hApos (s : ℝ) (h : s ∈ Ioo l u) : i1ScaleAffineProduct A s < 0 := by
    have H : i1ScaleAffineProduct A s = -((i1LastAffine (y s) i).1 +
        (i1LastAffine (y s) i).2*i1LastEdgeRoot (y s) 0) * (i1LastAffine (y s) 8).2 := by
      rw [hAeval, hR, i1ScaleAffineCross]
      field_simp [(hbs s h).ne']
      ring
    rw [H]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hLs s h)) (hbs s h)
  have hB : i1ScaleAffineProduct B b ≠ 0 := by
    have H : (i1LastAffine (y b) 8).1 = -(y b 2)*i1ScaleAtom (y b) 22 := by
      change (-y b 0)*y b 2*y b 4 + y b 1*y b 2*y b 3 =
        -(y b 2)*(y b 0*y b 4 - y b 1*y b 3)
      ring
    rw [hBeval b, H]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hpos b hb 2).ne')
      (i1ScaleAtom_ne_zero_of_notMem hw (hD b hb) 22)) (hps b hb).ne'
  have hN : i1ScaleAffineProduct N b ≠ 0 := by
    rw [hNeg, hCeval]
    exact neg_ne_zero.mpr (mul_pos (hqs b hb) (hbs b hb)).ne'
  have hr := i1ScaleQuotientRoot_avoids hD (i1ScaleDilogAtoms row).2.1
    (i1ScaleDilogAtoms row).1 B rfl
  have hs := i1ScaleQuotientRoot_avoids hD (i1ScaleDilogAtoms row).2.2
    (i1ScaleDilogAtoms row).1 N rfl
  have hcomp (s : ℝ) : i1ScaleAffineProduct N s =
      i1ScaleAffineProduct A s - i1ScaleAffineProduct B s := by
    rw [hNeg, hAeval, hBeval, hCeval, i1ScaleAffineCross]
    ring
  have h1 (s : ℝ) (h : s ∈ Ioo l u) :
      i1ScaleAffineProduct B s / i1ScaleAffineProduct A s < 1 := by
    apply sub_pos.mp
    have heq : 1 - i1ScaleAffineProduct B s / i1ScaleAffineProduct A s =
        i1ScaleAffineProduct N s / i1ScaleAffineProduct A s := by
      rw [hcomp, sub_div, div_self (hApos s h).ne]
    rw [heq, hNeg, hCeval]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos (hqs s h) (hbs s h))) (hApos s h)
  have H := i1ScaleAffineProduct_dilog_div hb B A N hB (hApos b hb).ne hN hr hs h1
    (fun s _ => hcomp s)
  change (Ioo l u).EqOn (fun s => dilogI ((i1LastAffine (y s) i).2 /
    ((i1LastAffine (y s) i).1 + (i1LastAffine (y s) i).2*i1LastEdgeRoot (y s) 0) *
    i1LastEdgeRoot (y s) 0)) (i1ScaleDilogExpansion b B A N)
  intro s h
  have HA := H h
  dsimp only at HA ⊢
  rw [hBeval, hAeval, i1ScaleAffineCross] at HA
  rw [hR, i1ScaleDilog_centerArgument (hbs s h).ne']
  exact HA

end QED.ThreeLoopE
