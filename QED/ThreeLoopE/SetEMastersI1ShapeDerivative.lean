/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourShape
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differentiability of the grouped simple photon moments

All root and argument functions are smooth on the positive electron
chart. The centered dilogarithm formula is valid even when its photon
root crosses zero.
-/

public section

open Real Filter Topology Set
open scoped ContDiff
open QED.TwoLoop.UnitXClose (dilogI hasDerivAt_dilogI continuousOn_dilogKer)

namespace QED.ThreeLoopE

private theorem i1LastIntercept_contDiff {Y : ℝ → Fin 8 → ℝ} {t : ℝ}
    (hY : ∀ i, ContDiffAt ℝ 1 (fun x => Y x i) t) (i : Fin 14) :
    ContDiffAt ℝ 1 (fun x => (i1LastAffine (Y x) i).1) t := by
  unfold i1LastAffine
  fin_cases i <;> norm_num <;> fun_prop (disch := exact hY _)

private theorem i1LastSlope_contDiff {Y : ℝ → Fin 8 → ℝ} {t : ℝ}
    (hY : ∀ i, ContDiffAt ℝ 1 (fun x => Y x i) t) (i : Fin 14) :
    ContDiffAt ℝ 1 (fun x => (i1LastAffine (Y x) i).2) t := by
  unfold i1LastAffine
  fin_cases i <;> norm_num <;> fun_prop (disch := exact hY _)

private theorem contDiffAt_i1Dilog {x : ℝ} (hx : x < 1) : ContDiffAt ℝ 1 dilogI x := by
  have H : ContDiffOn ℝ 1 dilogI (Iio (1 : ℝ)) := by
    rw [show (1 : ℕ∞ω) = 0+1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun y hy => (hasDerivAt_dilogI hy).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · rw [contDiffOn_zero]
      exact continuousOn_dilogKer.neg.congr fun y hy => (hasDerivAt_dilogI hy).deriv
  exact H.contDiffAt (Iio_mem_nhds hx)

private theorem i1FourPhotonRoot_contDiff {Y : ℝ → Fin 8 → ℝ} {t : ℝ}
    (hY : ∀ i, ContDiffAt ℝ 1 (fun x => Y x i) t) {r : Fin 14}
    (hr : (i1LastAffine (Y t) r).2 ≠ 0) :
    ContDiffAt ℝ 1 (fun x => i1FourPhotonRoot (Y x) r) t :=
  ((i1LastIntercept_contDiff hY r).neg).div (i1LastSlope_contDiff hY r) hr

private theorem i1FourPhotonRowMoment_contDiff {Y : ℝ → Fin 8 → ℝ} {t : ℝ}
    (hY : ∀ i, ContDiffAt ℝ 1 (fun x => Y x i) t)
    (h0 : 0 < Y t 0) (h1 : 0 < Y t 1) (h2 : 0 < Y t 2) (h3 : 0 < Y t 3) (h4 : 0 < Y t 4)
    {r : Fin 14} {row : Fin 4} (hr : (r = 8 ∧ row = 0) ∨ (r ≠ 8 ∧ r ≠ 5)) :
    ContDiffAt ℝ 1 (fun x => i1FourPhotonRowMoment (Y x) r row 1 0) t := by
  unfold i1FourPhotonRowMoment
  refine ContDiffAt.sum fun j _ => contDiffAt_const.mul ?_
  let i := i1FourPhotonLogIndex row j
  let S (x : ℝ) := (i1LastAffine (Y x) i).1
  let B (x : ℝ) := (i1LastAffine (Y x) i).2
  have hS : ContDiffAt ℝ 1 S t := i1LastIntercept_contDiff hY i
  have hB : ContDiffAt ℝ 1 B t := i1LastSlope_contDiff hY i
  have hSig : 0 < S t := (i1FourPhotonLogCoeff_pos h0 h1 h2 h3 h4 row j).1
  rcases hr with ⟨rfl,rfl⟩ | ⟨hr,hr'⟩
  · have hb : 0 < B t := i1LastAffine_slope_pos h0 h1 h2 h3 h4 i
      (by fin_cases j <;> decide)
    have hR := i1FourPhotonRoot_contDiff hY (r := 8)
      (i1LastAffine_slope_pos h0 h1 h2 h3 h4 8 (by decide)).ne'
    let R (x : ℝ) := i1FourPhotonRoot (Y x) 8
    let j' : Fin 4 := ![0,3,1,2] j
    have H : i = i1LastEdgeIndex j' := by fin_cases j <;> rfl
    have hC : 0 < S t+B t*R t := by
      change 0 < (i1LastAffine (Y t) i).1 + (i1LastAffine (Y t) i).2*R t
      rw [H]
      have h := i1LastEdge_atRoot_pos h0 h1 h2 h3 h4 j'
      have hR' : R t = i1LastEdgeRoot (Y t) 0 := rfl
      simpa only [hR', i1LastValue,i1AffineAt,add_comm] using h
    change ContDiffAt ℝ 1 (fun x => i1FourPhotonAtPole (Y x) 8 i 1 0) t
    unfold i1FourPhotonAtPole
    simp only [ite_true, eq_self]
    let k (x : ℝ) := B x/(S x+B x*R x)
    have hK : ContDiffAt ℝ 1 k t := hB.div (hS.add (hB.mul hR)) hC.ne'
    have hKpos : 0 < k t := div_pos hb hC
    have hg : R t*k t < 1 := by
      change R t*(B t/(S t+B t*R t)) < 1
      rw [← mul_div_assoc, div_lt_one hC]
      linarith
    have hD := (contDiffAt_i1Dilog hg).comp t (hR.mul hK)
    have hL := ((hK.log hKpos.ne').pow 2).div_const 2
    have hc : ContDiffAt ℝ 1 (fun _ : ℝ => π^2/6) t := contDiffAt_const
    refine ((hc.add hL).add hD).congr_of_eventuallyEq ?_
    filter_upwards with x
    simp only [Function.comp_apply, i1LastCenteredMoment, i1ThirdCenteredOne,
      sub_neg_eq_add, zero_mul, one_mul, add_zero, mul_neg, neg_neg]
    change π^2/6+log (k x)^2/2+dilogI (k x*R x) =
      π^2/6+log (k x)^2/2+dilogI (R x*k x)
    rw [mul_comm (k x) (R x)]
  · let R (x : ℝ) := -i1FourPhotonRoot (Y x) r
    have hR : ContDiffAt ℝ 1 R t :=
      (i1FourPhotonRoot_contDiff hY (r := r)
        (i1LastAffine_slope_pos h0 h1 h2 h3 h4 r hr').ne').neg
    have hRpos : 0 < R t := neg_pos.mpr (i1FourPhotonRoot_neg h0 h1 h2 h3 h4 hr hr')
    have hE (x : ℝ) : -R x = i1FourPhotonRoot (Y x) r := neg_neg _
    change ContDiffAt ℝ 1 (fun x => i1FourPhotonAtPole (Y x) r i 1 0) t
    unfold i1FourPhotonAtPole
    simp only [hr,ite_false,← hE]
    by_cases h : i = 5
    · have hB' (x : ℝ) : (i1LastAffine (Y x) i).2 = 0 := by rw [h]; rfl
      simp only [hB']
      have h := ((hS.log hSig.ne').mul (hR.log hRpos.ne')).neg
      refine h.congr_of_eventuallyEq ?_
      filter_upwards with x
      simp [i1LastPoleMoment, S]
    · have hb : 0 < B t := i1LastAffine_slope_pos h0 h1 h2 h3 h4 i h
      let v (x : ℝ) := S x/(B x*R x)
      have hv : ContDiffAt ℝ 1 v t := hS.div (hB.mul hR) (mul_pos hb hRpos).ne'
      have harg : 1-v t < 1 := sub_lt_self _ (div_pos hSig (mul_pos hb hRpos))
      have hD := (contDiffAt_i1Dilog harg).comp t (contDiffAt_const.sub hv)
      have hL := ((hR.log hRpos.ne').pow 2).div_const 2
      have hM := (hB.log hb.ne').mul (hR.log hRpos.ne')
      refine ((hM.add hL).add hD).neg.congr_of_eventuallyEq ?_
      filter_upwards [hB.continuousAt.eventually_ne hb.ne',
        hR.continuousAt.eventually_ne hRpos.ne'] with x hx hx'
      have he : -((S x+B x*(-R x))/(B x*R x)) = 1-v x := by
        unfold v
        field_simp [hx,hx']
        ring
      change i1LastPoleMoment (B x) (S x) (-R x) 1 0 = _
      simp only [Function.comp_apply, i1LastPoleMoment, i1ThirdReciprocalPrim, hx,
        ite_false, neg_neg, one_mul, zero_mul, add_zero, zero_sub, he]

/-- Each of the two shape functions is continuously differentiable along a smooth positive chart. -/
theorem contDiffAt_i1FourPhotonG {Y : ℝ → Fin 8 → ℝ} {t : ℝ}
    (hY : ∀ i, ContDiffAt ℝ 1 (fun x => Y x i) t)
    (h0 : 0 < Y t 0) (h1 : 0 < Y t 1) (h2 : 0 < Y t 2) (h3 : 0 < Y t 3) (h4 : 0 < Y t 4)
    (j : Fin 2) : ContDiffAt ℝ 1 (fun x => i1FourPhotonG (Y x) j) t := by
  have C : ContDiffAt ℝ 1 (fun x => i1FourPhotonRowMoment (Y x) 8 0 1 0) t :=
    i1FourPhotonRowMoment_contDiff hY h0 h1 h2 h3 h4 (Or.inl ⟨rfl,rfl⟩)
  have D {r : Fin 14} (hr : r ≠ 8) (hs : r ≠ 5) (k : Fin 4) :
      ContDiffAt ℝ 1 (fun x => i1FourPhotonRowMoment (Y x) r k 1 0) t :=
    i1FourPhotonRowMoment_contDiff hY h0 h1 h2 h3 h4 (Or.inr ⟨hr,hs⟩)
  have hG : ContDiffAt ℝ 1 (fun x => i1FourPhotonG0 (Y x)) t :=
    C.sub (D (r := 9) (by decide) (by decide) 1)
  have R₁ (k : Fin 4) := D (r := 11) (by decide) (by decide) k
  have R₂ (k : Fin 4) := D (r := 10) (by decide) (by decide) k
  fin_cases j
  · exact hG.add (((D (r := 12) (by decide) (by decide) 2).add (R₁ 1)).sub (R₁ 0)
      |>.sub (R₁ 2))
  · exact hG.add (((D (r := 13) (by decide) (by decide) 3).add (R₂ 1)).sub (R₂ 0)
      |>.sub (R₂ 3))

end QED.ThreeLoopE
