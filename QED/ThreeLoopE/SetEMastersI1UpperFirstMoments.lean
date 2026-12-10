/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperFirstUnits
public import QED.ThreeLoopE.SetEMastersI1BoundaryMoments
public import QED.ThreeLoopE.SetEMastersI1FourShape

/-!
# Outside moments at the first-large-pair endpoint

The negative poles approach a common nonzero value. The leading
logarithmic polynomial comes from the order of the slope of each row.
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

private theorem i1FirstLargeSlopeLead_pos {p q v : ℝ} (hp : p ∈ Ioo 0 1)
    (hq : q ∈ Ioo 0 1) (hv : 0 < v) {i : Fin 14} (hi : i ≠ 5) :
    0 < i1FirstLargeSlopeLead p q v i := by
  have hp₁ := sub_pos.mpr hp.2
  have hq₁ := sub_pos.mpr hq.2
  have hp₀ := hp.1
  fin_cases i
  all_goals first
    | exact (hi rfl).elim
    | norm_num [i1FirstLargeSlopeLead]
      try positivity
  all_goals exact hp.2

/-- At a regular negative pole, remove the slope's endpoint logarithmic polynomial. -/
theorem tendsto_i1FirstLargeOutsideMoment {p q : ℝ} {v : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hv : DifferentiableAt ℝ v 0)
    (hv₀ : 0 < v 0) {r i : Fin 14} (hr₅ : r ≠ 5) (hr₈ : r ≠ 8)
    (hi₅ : i ≠ 5) (hi₈ : i ≠ 8) :
    let Z := 1+v 0
    let m : ℤ := -(↑(i1UpperFirstAffineOrder i).1)
    let B := i1FirstLargeSlopeLead p q (v 0) i
    Tendsto (fun t => i1FourPhotonAtPole (i1FractionPairs p q (1/t) (v t)) r i 1 0 +
      i1BoundaryLogModel m B t*log Z+log Z^2/2) (𝓝[>] 0) (𝓝 0) := by
  let Z := 1+v 0
  let m : ℤ := -(↑(i1UpperFirstAffineOrder i).1)
  let S (j : Fin 14) (t : ℝ) := (i1FirstLargePhotonUnit p q (v t) t j).1
  let B (j : Fin 14) (t : ℝ) := (i1FirstLargePhotonUnit p q (v t) t j).2
  let R (t : ℝ) := S r t/B r t
  have hb (j : Fin 14) : B j 0 = i1FirstLargeSlopeLead p q (v 0) j :=
    congrArg Prod.snd (i1FirstLargePhotonUnit_zero p q (v 0) j)
  have hs {j : Fin 14} (hj₅ : j ≠ 5) (hj₈ : j ≠ 8) : S j 0 = Z*B j 0 := by
    have H := congrArg Prod.fst (i1FirstLargePhotonUnit_zero p q (v 0) j)
    simpa only [S, hb, Z, hj₅, hj₈, ite_false] using H
  have hbp {j : Fin 14} (hj : j ≠ 5) : 0 < B j 0 := by
    rw [hb]
    exact i1FirstLargeSlopeLead_pos hp hq hv₀ hj
  have hbd (j : Fin 14) : DifferentiableAt ℝ (B j) 0 :=
    differentiableAt_i1FirstLargePhotonUnit_slope hv j
  have hsd (j : Fin 14) : DifferentiableAt ℝ (S j) 0 :=
    differentiableAt_i1FirstLargePhotonUnit_intercept hv j
  have hR : DifferentiableAt ℝ R 0 := (hsd r).div (hbd r) (hbp hr₅).ne'
  have hR₀ : R 0 = Z := by
    change S r 0/B r 0 = Z
    rw [hs hr₅ hr₈, mul_div_cancel_right₀ _ (hbp hr₅).ne']
  have hRp : 0 < R 0 := hR₀ ▸ add_pos zero_lt_one hv₀
  have hS₀ : S i 0 = B i 0*R 0 := by rw [hs hi₅ hi₈, hR₀, mul_comm]
  have H := tendsto_i1BoundaryOutsideUnit m (hbd i) (hsd i).continuousAt hR
    (hbp hi₅) hRp hS₀
  rw [hR₀, hb] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
  have ht' : 0 < t := ht
  have hi := i1FirstLargePhotonAffine_eq ht'.ne' (p := p) (q := q) (v := v t) i
  have hroot := i1FirstLargePhotonAffine_eq ht'.ne' (p := p) (q := q) (v := v t) r
  have E : i1FourPhotonRoot (i1FractionPairs p q (1/t) (v t)) r = -R t := by
    unfold i1FourPhotonRoot
    rw [hroot, neg_div, mul_div_mul_left _ _ (zpow_ne_zero _ ht'.ne')]
  simp only [i1FourPhotonAtPole, hr₈, ite_false, hi, E]
  rfl

end QED.ThreeLoopE
