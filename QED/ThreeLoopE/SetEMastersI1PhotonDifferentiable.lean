/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ShapeDerivative
import QED.ThreeLoopE.SetEMastersI1BoundaryMoments

/-!
# Differentiability in the electron parameters

The grouped moments are differentiable as functions of the full
electron point. Their directional derivatives therefore depend only
on the tangent vector of the chosen chart.
-/

public section

open Real Filter Topology
open QED.TwoLoop.UnitXClose (dilogI hasDerivAt_dilogI)

namespace QED.ThreeLoopE

private theorem i1PhotonIntercept_diff {y : Fin 8 → ℝ} (i : Fin 14) :
    DifferentiableAt ℝ (fun x : Fin 8 → ℝ => (i1LastAffine x i).1) y := by
  fin_cases i <;> norm_num [i1LastAffine] <;> fun_prop

private theorem i1PhotonSlope_diff {y : Fin 8 → ℝ} (i : Fin 14) :
    DifferentiableAt ℝ (fun x : Fin 8 → ℝ => (i1LastAffine x i).2) y := by
  fin_cases i <;> norm_num [i1LastAffine] <;> fun_prop

private theorem i1PhotonRowMoment_diff {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    {r : Fin 14} {row : Fin 4} (hr : (r = 8 ∧ row = 0) ∨ (r ≠ 8 ∧ r ≠ 5)) :
    DifferentiableAt ℝ (fun x => i1FourPhotonRowMoment x r row 1 0) y := by
  unfold i1FourPhotonRowMoment
  refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.const_mul ?_ _
  let i := i1FourPhotonLogIndex row j
  let S (x : Fin 8 → ℝ) := (i1LastAffine x i).1
  let B (x : Fin 8 → ℝ) := (i1LastAffine x i).2
  have hS : DifferentiableAt ℝ S y := i1PhotonIntercept_diff i
  have hB : DifferentiableAt ℝ B y := i1PhotonSlope_diff i
  have hs : 0 < S y := (i1FourPhotonLogCoeff_pos h0 h1 h2 h3 h4 row j).1
  have hRoot {r : Fin 14} (h : r ≠ 5) :
      DifferentiableAt ℝ (fun x => i1FourPhotonRoot x r) y := by
    have hN : DifferentiableAt ℝ (fun x : Fin 8 → ℝ => -(i1LastAffine x r).1) y :=
      (i1PhotonIntercept_diff r).neg
    change DifferentiableAt ℝ (fun x => -(i1LastAffine x r).1/(i1LastAffine x r).2) y
    simp only [div_eq_mul_inv]
    exact hN.mul ((i1PhotonSlope_diff r).inv (i1LastAffine_slope_pos h0 h1 h2 h3 h4 r h).ne')
  rcases hr with ⟨rfl,rfl⟩ | ⟨hr,hr'⟩
  · have hb : 0 < B y := i1LastAffine_slope_pos h0 h1 h2 h3 h4 i
      (by fin_cases j <;> decide)
    let R (x : Fin 8 → ℝ) := i1FourPhotonRoot x 8
    let j' : Fin 4 := ![0,3,1,2] j
    have H : i = i1LastEdgeIndex j' := by fin_cases j <;> rfl
    have hc : 0 < S y+B y*R y := by
      change 0 < (i1LastAffine y i).1+(i1LastAffine y i).2*R y
      rw [H]
      have h := i1LastEdge_atRoot_pos h0 h1 h2 h3 h4 j'
      have hR' : R y = i1LastEdgeRoot y 0 := rfl
      simpa only [hR',i1LastValue,i1AffineAt,add_comm] using h
    let k (x : Fin 8 → ℝ) := B x/(S x+B x*R x)
    have hR : DifferentiableAt ℝ R y := hRoot (by decide)
    have hk : DifferentiableAt ℝ k y := by
      unfold k
      simp only [div_eq_mul_inv]
      exact hB.mul ((hS.add (hB.mul hR)).inv hc.ne')
    have harg : R y*k y < 1 := by
      change R y*(B y/(S y+B y*R y)) < 1
      rw [← mul_div_assoc,div_lt_one hc]
      linarith
    have hD := (hasDerivAt_dilogI harg).differentiableAt.comp y (hR.mul hk)
    have hL := (((hk.log (div_pos hb hc).ne').pow 2).const_mul (1/2 : ℝ))
    change DifferentiableAt ℝ (fun x => i1FourPhotonAtPole x 8 i 1 0) y
    refine ((hL.const_add (π^2/6)).add hD).congr_of_eventuallyEq ?_
    filter_upwards with x
    simp only [i1FourPhotonAtPole,eq_self,ite_true,i1LastCenteredMoment,i1ThirdCenteredOne,
      one_mul,zero_mul,add_zero,sub_neg_eq_add,mul_neg,neg_neg]
    change π^2/6+log (k x)^2/2+dilogI (k x*R x) =
      π^2/6+(1/2)*log (k x)^2+dilogI (R x*k x)
    rw [mul_comm (k x) (R x)]
    ring
  · let R (x : Fin 8 → ℝ) := -i1FourPhotonRoot x r
    have hR : DifferentiableAt ℝ R y := (hRoot hr').neg
    have hp : 0 < R y := neg_pos.mpr (i1FourPhotonRoot_neg h0 h1 h2 h3 h4 hr hr')
    have hE (x : Fin 8 → ℝ) : -R x = i1FourPhotonRoot x r := neg_neg _
    change DifferentiableAt ℝ (fun x => i1FourPhotonAtPole x r i 1 0) y
    unfold i1FourPhotonAtPole
    simp only [hr,ite_false,← hE]
    by_cases h : i = 5
    · have hB' (x : Fin 8 → ℝ) : (i1LastAffine x i).2 = 0 := by rw [h]; rfl
      simp only [hB']
      refine (((hS.log hs.ne').mul (hR.log hp.ne')).neg).congr_of_eventuallyEq ?_
      filter_upwards with x
      simp [i1LastPoleMoment,S]
    · have hb : 0 < B y := i1LastAffine_slope_pos h0 h1 h2 h3 h4 i h
      let v (x : Fin 8 → ℝ) := S x/(B x*R x)
      have hv : DifferentiableAt ℝ v y := by
        unfold v
        simp only [div_eq_mul_inv]
        exact hS.mul ((hB.mul hR).inv (mul_pos hb hp).ne')
      have harg : 1-v y < 1 := sub_lt_self _ (div_pos hs (mul_pos hb hp))
      have hc : DifferentiableAt ℝ (fun _ : Fin 8 → ℝ => (1 : ℝ)) y :=
        differentiableAt_const 1
      have hv' : DifferentiableAt ℝ (fun x => 1-v x) y := hc.sub hv
      have hD := (hasDerivAt_dilogI harg).differentiableAt.comp y hv'
      have hL := (((hR.log hp.ne').pow 2).const_mul (1/2 : ℝ))
      have hM := (hB.log hb.ne').mul (hR.log hp.ne')
      refine ((hM.add hL).add hD).neg.congr_of_eventuallyEq ?_
      filter_upwards [hB.continuousAt.eventually_ne hb.ne',
        hR.continuousAt.eventually_ne hp.ne'] with x hx hx'
      symm
      rw [i1LastPoleMoment_direct_simple hx hx']
      change -(log (B x)*log (R x)+(1/2)*log (R x)^2+dilogI (1-v x)) = _
      unfold v
      ring

/-- The two simple groups are differentiable with respect to the full electron point. -/
theorem differentiableAt_i1FourPhotonG {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (j : Fin 2) : DifferentiableAt ℝ (fun x => i1FourPhotonG x j) y := by
  have C : DifferentiableAt ℝ (fun x => i1FourPhotonRowMoment x 8 0 1 0) y :=
    i1PhotonRowMoment_diff h0 h1 h2 h3 h4 (Or.inl ⟨rfl,rfl⟩)
  have D {r : Fin 14} (hr : r ≠ 8) (hs : r ≠ 5) (k : Fin 4) :
      DifferentiableAt ℝ (fun x => i1FourPhotonRowMoment x r k 1 0) y :=
    i1PhotonRowMoment_diff h0 h1 h2 h3 h4 (Or.inr ⟨hr,hs⟩)
  have H := C.sub (D (r := 9) (by decide) (by decide) 1)
  have R₁ (k : Fin 4) := D (r := 11) (by decide) (by decide) k
  have R₂ (k : Fin 4) := D (r := 10) (by decide) (by decide) k
  fin_cases j
  · exact H.add (((D (r := 12) (by decide) (by decide) 2).add (R₁ 1)).sub (R₁ 0)
      |>.sub (R₁ 2))
  · exact H.add (((D (r := 13) (by decide) (by decide) 3).add (R₂ 1)).sub (R₂ 0)
      |>.sub (R₂ 3))

end QED.ThreeLoopE
