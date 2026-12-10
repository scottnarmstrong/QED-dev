/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleCenteredMoments
public import QED.ThreeLoopE.SetEMastersI1ScaleWeight

/-!
# Local integration of the physical scale density

Every term of the grouped photon endpoint belongs to the same finite
alphabet. The radial recurrence gives a primitive of word length at
most three on each interval which avoids the exceptional scale.
-/

public section

open Set Polynomial
open scoped BigOperators

namespace QED.ThreeLoopE

private def i1ScalePhysicalTailIndex (j : Fin 4) (k : Fin 3) : Fin 14 :=
  ![9,(i1LastFactorIndex j).1,(i1LastFactorIndex j).2] k

private theorem i1ScalePhysicalTailIndex_eval (w u v s : ℝ) (j : Fin 4) (k : Fin 3) :
    i1ScalePhotonRoot w u v (i1ScalePhysicalTailIndex j k) s =
      i1LastWeightRoot (i1ScaleUnitPoint s w u v) j k := by
  fin_cases j <;> fin_cases k <;> rfl

private theorem i1ScalePhysicalCenterRow (i : Fin 4) :
    ∃ row : I1ScaleCrossRow, i1ScaleCrossIndices row = (8,i1LastEdgeIndex i) := by
  fin_cases i <;> decide +kernel

private theorem i1ScalePhysicalTopRow (i : Fin 4) :
    i1LastRawIndex i = 5 ∨
      ∃ row : I1ScaleCrossRow, i1ScaleCrossIndices row = (9,i1LastRawIndex i) := by
  fin_cases i <;> decide +kernel

private theorem i1ScalePhysicalTailRow (j : Fin 4) (k : Fin 3) (hk : k ≠ 0) (i : Fin 3) :
    i1LastLogIndex j i = 5 ∨
      ∃ row : I1ScaleCrossRow,
        i1ScaleCrossIndices row = (i1ScalePhysicalTailIndex j k,i1LastLogIndex j i) := by
  fin_cases j <;> fin_cases k <;> fin_cases i <;> (try contradiction) <;> decide +kernel

private theorem i1ScaleAnyOutside_wordOn {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {l u b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Ioo l u)
    (hD : ∀ s ∈ Ioo l u, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2))
    (i j : Fin 14) (hi : i ≠ 8) (hj : j ≠ 8) (hj' : j ≠ 5)
    (hrow : i = 5 ∨ ∃ row : I1ScaleCrossRow, i1ScaleCrossIndices row = (j,i))
    (p q : ℝ → ℝ)
    (hp : i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) p)
    (hq : i1RadialRationalOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) q) :
    i1RadialWordOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) b 2
      (fun s =>
        let y := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
        i1LastPoleMoment (i1LastAffine y i).2 (i1LastAffine y i).1
          (i1ScalePhotonRoot (w 0) (w 1) (w 2) j s) (p s) (q s)) := by
  by_cases h : i = 5
  · subst i
    simpa only [i1LastAffine_five_slope] using
      i1ScaleConstantMoment_wordOn hw hl hb hD j hj hj' p q hp hq
  · obtain ⟨row,hr⟩ := hrow.resolve_left h
    have hi0 : (i1ScaleCrossIndices row).1 ≠ 8 := hr ▸ hj
    have hi1 : (i1ScaleCrossIndices row).2 ≠ 8 := hr ▸ hi
    have hi2 : (i1ScaleCrossIndices row).2 ≠ 5 := hr ▸ h
    have hi3 : (i1ScaleCrossIndices row).1 ≠ 5 := hr ▸ hj'
    have H := i1ScaleOutsideMoment_wordOn hw hl hb hD row hi0 hi1 hi2 hi3 p q hp hq
    simpa only [hr] using H

/-- The full last-photon endpoint on a fixed radial shape has a weight-two word expansion. -/
theorem i1ScaleGrouped_wordOn {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {l u b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Ioo l u)
    (hD : ∀ s ∈ Ioo l u, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2)) :
    i1RadialWordOn (i1ScaleRootSet (w 0) (w 1) (w 2)) (Ioo l u) b 2
      (fun s => i1LastPhotonGrouped (i1ScaleUnitPoint s (w 0) (w 1) (w 2))) := by
  let S := i1ScaleRootSet (w 0) (w 1) (w 2)
  let Y (s : ℝ) := i1ScaleUnitPoint s (w 0) (w 1) (w 2)
  let R (s : ℝ) := i1LastEdgeRoot (Y s)
  let P (s : ℝ) := i1LastEdgePoly (Y s)
  let p (i : Fin 2) (s : ℝ) := i1SimplePole (R s) (P s) i
  let q (i : Fin 2) (s : ℝ) := i1DoublePole (R s) (P s) i
  obtain ⟨he,ht⟩ := i1ScalePhysicalResidues_rationalOn hw (Ioo l u) hD
  have hc (i : Fin 4) :
      i1RadialWordOn S (Ioo l u) b 2
        (fun s => i1LastCenteredMoment (i1LastEdgeSlope (Y s) i) (i1LastEdgeOffset (Y s) i)
          (R s 0) (p 0 s) (q 0 s)) := by
    obtain ⟨row,hr⟩ := i1ScalePhysicalCenterRow i
    exact i1ScaleCenteredMoment_wordOn hw hl hb hD row i (congrArg Prod.fst hr)
      (congrArg Prod.snd hr) (p 0) (q 0) (he 0).1 (he 0).2
  have hm (i : Fin 4) :
      i1RadialWordOn S (Ioo l u) b 2
        (fun s => i1LastPoleMoment (i1LastAffine (Y s) (i1LastRawIndex i)).2
          (i1LastAffine (Y s) (i1LastRawIndex i)).1 (R s 1) (p 1 s) (q 1 s)) := by
    have H := i1ScaleAnyOutside_wordOn hw hl hb hD (i1LastRawIndex i) 9
      (by fin_cases i <;> decide) (by decide) (by decide) (i1ScalePhysicalTopRow i)
      (p 1) (q 1) (he 1).1 (he 1).2
    exact H
  have hw' (j : Fin 4) (k : Fin 3) (hk : k ≠ 0) (i : Fin 3) :
      i1RadialWordOn S (Ioo l u) b 2
        (fun s =>
          let L := i1LastAffine (Y s) (i1LastLogIndex j i)
          let W := i1LastWeightRoot (Y s) j
          let Q := i1LastWeightPoly (Y s) j
          i1LastPoleMoment L.2 L.1 (W k) (i1SimplePole W Q k) (i1DoublePole W Q k)) := by
    have ha : i1LastLogIndex j i ≠ 8 := by fin_cases i <;> fin_cases j <;> decide
    have hb' : i1ScalePhysicalTailIndex j k ≠ 8 := by fin_cases j <;> fin_cases k <;> decide
    have hc' : i1ScalePhysicalTailIndex j k ≠ 5 := by fin_cases j <;> fin_cases k <;> decide
    apply (i1ScaleAnyOutside_wordOn hw hl hb hD _ _ ha hb' hc' (i1ScalePhysicalTailRow j k hk i)
      _ _ (ht j k).1 (ht j k).2).congr
    intro s _
    dsimp only
    rw [i1ScalePhysicalTailIndex_eval]
  unfold i1LastPhotonGrouped
  refine (i1RadialWordOn.sum Finset.univ _ fun i _ =>
    i1RadialWordOn.const_mul (i1LastEdgeSigns i) ((hc i).add (hm i))).add ?_
  refine i1RadialWordOn.sum Finset.univ _ fun j _ => i1RadialWordOn.const_mul (i1LastTermSigns j) ?_
  refine i1RadialWordOn.sum Finset.univ _ fun i _ => i1RadialWordOn.const_mul (i1LastLogSigns i) ?_
  exact (hw' j 1 (by decide) i).add (hw' j 2 (by decide) i)

private theorem i1ScaleDensity_factor (s : ℝ) (w : Fin 3 → ℝ) :
    i1SquareRadialDensity (Fin.cons s w) =
      (s^3*(i1SquareFractionJacobian (Fin.cons 1 w)*
        i1PairRadialJacobian (i1SquareFractionMap (Fin.cons 1 w)))) *
        i1LastPhotonGrouped (i1ScaleUnitPoint s (w 0) (w 1) (w 2)) := by
  have h (t : ℝ) : (Fin.cons t w : Fin 4 → ℝ) = ![t,w 0,w 1,w 2] := by
    funext j
    fin_cases j <;> rfl
  rw [h s, h 1]
  unfold i1SquareRadialDensity i1ScaleUnitPoint
  simp [i1SquareFractionJacobian, i1PairRadialJacobian, i1SquareFractionMap, i1SquareFraction]
  ring

/-- The physical radial slice has a weight-three primitive on every pole-free interval. -/
theorem exists_i1ScaleRadialPrimitive {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {l u b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Ioo l u)
    (hD : ∀ s ∈ Ioo l u, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2)) :
    let S := i1ScaleRootSet (w 0) (w 1) (w 2)
    ∃ B : List I1RadialWord,
      (∀ a ∈ B, a.letters.length ≤ 3 ∧ ∀ r ∈ a.letters, r ∈ S) ∧
        ∀ x ∈ Ioo l u, HasDerivAt (i1RadialWordSum S b B)
          (i1SquareRadialDensity (Fin.cons x w)) x := by
  let S := i1ScaleRootSet (w 0) (w 1) (w 2)
  let κ := i1SquareFractionJacobian (Fin.cons 1 w)*i1PairRadialJacobian
    (i1SquareFractionMap (Fin.cons 1 w))
  have hr : i1RadialRationalOn S (Ioo l u) (fun s => s^3*κ) :=
    (i1RadialRationalOn.polynomial (S := S) (D := Ioo l u) (X^3*C κ)).congr (by
      intro s _
      simp only [eval_mul, eval_pow, eval_X, eval_C])
  obtain ⟨W,hW,he⟩ := (i1RadialWordOn.rational_mul hr
    (i1ScaleGrouped_wordOn hw hl hb hD)).congr (fun s _ => (i1ScaleDensity_factor s w).symm)
  obtain ⟨B,hB,hDer⟩ := exists_i1RadialWordSumPrimitive S hl hb
    (fun s hs hm => hD s hm hs) W 2 hW
  refine ⟨B,hB,fun x hx => ?_⟩
  have H : i1SquareRadialDensity (Fin.cons x w) = i1RadialWordSum S b W x := he hx
  rw [H]
  exact hDer x hx

end QED.ThreeLoopE
