/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperSecondUnits
public import QED.ThreeLoopE.SetEMastersI1UpperLaurentMoment
public import QED.ThreeLoopE.SetEMastersI1FourShape
import QED.ThreeLoopE.SetEMastersI1BoundaryFactor

/-!
# Outside models at the second-large-pair endpoint

The affine table determines the polynomial in the endpoint logarithm
and the finite value of the remaining dilogarithm.
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

/-- Laurent order of the intercept. -/
@[expose] def i1SecondInterceptOrder (i : Fin 14) : ℤ := -(↑(i1UpperSecondAffineOrder i).1)

/-- Laurent order of the slope. -/
@[expose] def i1SecondSlopeOrder (i : Fin 14) : ℤ := -(↑(i1UpperSecondAffineOrder i).2)

/-- The outside moment model at one negative pole. -/
@[expose] noncomputable def i1SecondOutsideModel (p q u t : ℝ) (r i : Fin 14) : ℝ :=
  let V := i1SecondLargePhotonLead p q u
  let R := (V r).1/(V r).2
  let n := i1SecondInterceptOrder i
  let m := i1SecondSlopeOrder i
  let k := i1SecondInterceptOrder r-i1SecondSlopeOrder r
  let LS := i1BoundaryLogModel n (V i).1 t
  let LB := i1BoundaryLogModel m (V i).2 t
  let LR := i1BoundaryLogModel k R t
  if i=5 then -LS*LR else if n=m+k then
    -LB*LR-LR^2/2-i1DilogRatioValue ((V i).1/((V i).2*R))
  else
    -LS*LR+(i1BoundaryLogModel (n-m) ((V i).1/(V i).2) t)^2/2+π^2/6

private theorem i1SecondLarge_unit_intercept_pos {p q u : ℝ} (hp : p ∈ Ioo 0 1)
    (hq : q ∈ Ioo 0 1) (hu : 0 < u) {i : Fin 14} (hi : i ≠ 8) :
    0 < (i1SecondLargePhotonUnit p q u 0 i).1 := by
  have hp₁ := sub_pos.mpr hp.2
  have hq₁ := sub_pos.mpr hq.2
  have hq₀ := hq.1
  rw [i1SecondLargePhotonUnit_zero]
  fin_cases i
  all_goals first
    | exact (hi rfl).elim
    | norm_num [i1SecondLargePhotonLead]
      try positivity

/-- The nonconstant slopes have strictly positive normalized limits. -/
theorem i1SecondLarge_unit_slope_pos {p q u : ℝ} (hp : p ∈ Ioo 0 1)
    (hq : q ∈ Ioo 0 1) (hu : 0 < u) {i : Fin 14} (hi : i ≠ 5) :
    0 < (i1SecondLargePhotonUnit p q u 0 i).2 := by
  have hp₀ := hp.1
  have hp₁ := sub_pos.mpr hp.2
  have hq₁ := sub_pos.mpr hq.2
  rw [i1SecondLargePhotonUnit_zero]
  fin_cases i
  all_goals first
    | exact (hi rfl).elim
    | norm_num [i1SecondLargePhotonLead]
      try positivity
  all_goals exact hq.2

/-- The pole magnitude has order equal to the difference of the two affine orders. -/
theorem i1SecondLargePhotonRoot_eq {p q u t : ℝ} (ht : 0 < t) (r : Fin 14) :
    let V := i1SecondLargePhotonUnit p q u t r
    let k := i1SecondInterceptOrder r-i1SecondSlopeOrder r
    i1FourPhotonRoot (i1FractionPairs p q u (1/t)) r =
      -(t^k*(V.1/V.2)) := by
  unfold i1FourPhotonRoot
  rw [i1SecondLargePhotonAffine_eq ht.ne', neg_div]
  dsimp only [Prod.fst,Prod.snd]
  rw [i1BoundaryMonomial_div ht]
  rfl

/-- The physical outside moment differs from its leading model by a term tending to zero. -/
theorem tendsto_i1SecondLargeOutsideError {p q : ℝ} {u : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hu : DifferentiableAt ℝ u 0)
    (hu₀ : 0 < u 0) {r i : Fin 14} (hr₅ : r ≠ 5) (hr₈ : r ≠ 8) (hi₈ : i ≠ 8)
    (hord : i1SecondInterceptOrder i ≤
      i1SecondSlopeOrder i+(i1SecondInterceptOrder r-i1SecondSlopeOrder r)) :
    Tendsto (fun t => i1FourPhotonAtPole (i1FractionPairs p q (u t) (1/t)) r i 1 0 -
      i1SecondOutsideModel p q (u 0) t r i) (𝓝[>] 0) (𝓝 0) := by
  let V (j : Fin 14) (t : ℝ) := i1SecondLargePhotonUnit p q (u t) t j
  let S (j : Fin 14) (t : ℝ) := (V j t).1
  let B (j : Fin 14) (t : ℝ) := (V j t).2
  let R (t : ℝ) := S r t/B r t
  let n := i1SecondInterceptOrder i
  let m := i1SecondSlopeOrder i
  let k := i1SecondInterceptOrder r-i1SecondSlopeOrder r
  have hs (j : Fin 14) : DifferentiableAt ℝ (S j) 0 :=
    differentiableAt_i1SecondLargePhotonUnit_intercept hu j
  have hb (j : Fin 14) : DifferentiableAt ℝ (B j) 0 :=
    differentiableAt_i1SecondLargePhotonUnit_slope hu j
  have hS (j : Fin 14) (hj : j ≠ 8) : 0 < S j 0 :=
    i1SecondLarge_unit_intercept_pos hp hq hu₀ hj
  have hB (j : Fin 14) (hj : j ≠ 5) : 0 < B j 0 :=
    i1SecondLarge_unit_slope_pos hp hq hu₀ hj
  have hR : DifferentiableAt ℝ R 0 := (hs r).div (hb r) (hB r hr₅).ne'
  have hR₀ : 0 < R 0 := div_pos (hS r hr₈) (hB r hr₅)
  have he {t : ℝ} (ht : 0 < t) :
      i1FourPhotonAtPole (i1FractionPairs p q (u t) (1/t)) r i 1 0 =
        i1LastPoleMoment (t^m*B i t) (t^n*S i t) (-(t^k*R t)) 1 0 := by
    simp only [i1FourPhotonAtPole,hr₈,ite_false,i1SecondLargePhotonAffine_eq ht.ne',
      i1SecondLargePhotonRoot_eq ht]
    rfl
  have hS₀ (j : Fin 14) : S j 0 = (i1SecondLargePhotonLead p q (u 0) j).1 :=
    congrArg Prod.fst (i1SecondLargePhotonUnit_zero p q (u 0) j)
  have hB₀ (j : Fin 14) : B j 0 = (i1SecondLargePhotonLead p q (u 0) j).2 :=
    congrArg Prod.snd (i1SecondLargePhotonUnit_zero p q (u 0) j)
  have hR₁ : R 0 = (i1SecondLargePhotonLead p q (u 0) r).1 /
      (i1SecondLargePhotonLead p q (u 0) r).2 := by unfold R; rw [hS₀,hB₀]
  by_cases hi₅ : i=5
  · have H := tendsto_i1LaurentConstantMoment n k (hs i) hR (hS i hi₈) hR₀
    rw [hS₀,hR₁] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
    rw [he (show 0 < t from ht)]
    have hb' : B i t = 0 := by rw [hi₅]; rfl
    rw [hb',mul_zero]
    simp only [i1SecondOutsideModel,hi₅,ite_true,sub_neg_eq_add,neg_mul]
    rw [show n = i1SecondInterceptOrder 5 from congrArg i1SecondInterceptOrder hi₅]
  · by_cases h : n=m+k
    · have H := tendsto_i1LaurentOutsideDirect m n k (hb i) (hs i) hR
        (hB i hi₅) (hS i hi₈) hR₀ h
      rw [hS₀,hB₀,hR₁] at H
      refine H.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
      rw [he (show 0 < t from ht)]
      unfold i1SecondOutsideModel
      dsimp only
      rw [ite_eq_right hi₅,ite_eq_left h]
      ring
    · let d := m+k-n
      have hd : 0 < d := sub_pos.mpr (lt_of_le_of_ne hord h)
      have hN : m+k=n+(d.toNat : ℤ) := by rw [Int.toNat_of_nonneg hd.le]; unfold d; omega
      have hd' : 0 < d.toNat := by omega
      have H := tendsto_i1LaurentOutsideReciprocal m n k d.toNat (hb i) (hs i) hR
        (hB i hi₅) (hS i hi₈) hR₀ hd' hN
      rw [hS₀,hB₀,hR₁] at H
      refine H.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
      rw [he (show 0 < t from ht)]
      unfold i1SecondOutsideModel
      dsimp only
      rw [ite_eq_right hi₅,ite_eq_right h]
      ring

end QED.ThreeLoopE
