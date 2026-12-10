/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdAlphabet

/-!
# Shape derivatives of the simple pole moments

The logarithmic kernel in the derivative of the real dilogarithm is
continuous at zero. This also handles a coincidence between a negative
pole and a root of a logarithm argument.
-/

public section

open Real Filter Topology
open QED.TwoLoop.UnitXClose (dilogI dilogKer hasDerivAt_dilogI)

namespace QED.ThreeLoopE

/-- Derivative of the simple photon moment with a constant last-photon logarithm. -/
theorem hasDerivAt_i1LastPoleMoment_constant {A : ℝ} {S R : ℝ → ℝ} {S' R' : ℝ}
    (hS : HasDerivAt S S' A) (hR : HasDerivAt R R' A)
    (hs : 0 < S A) (hr : 0 < R A) :
    HasDerivAt (fun t => i1LastPoleMoment 0 (S t) (-R t) 1 0)
      (-(S'/S A)*log (R A)-log (S A)*(R'/R A)) A := by
  refine (((hS.log hs.ne').mul (hR.log hr.ne')).neg.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards with t
    simp [i1LastPoleMoment]

private theorem i1LastPoleMoment_simple_eq {B S R : ℝ} (hb : B ≠ 0) (hr : R ≠ 0) :
    i1LastPoleMoment B S (-R) 1 0 =
      -(log B * log R + log R^2/2 + dilogI (1-S/(B*R))) := by
  have E : -((S+B*(-R))/(B*R)) = 1-S/(B*R) := by
    field_simp [hb,hr]
    ring
  simp only [i1LastPoleMoment, hb, ite_false, zero_mul, one_mul, add_zero, zero_sub, neg_neg,
    i1ThirdReciprocalPrim, E]

/-- At a positive logarithm slope the simple outside moment differentiates to logarithms. -/
theorem hasDerivAt_i1LastPoleMoment_simple {A : ℝ} {B S R : ℝ → ℝ} {B' S' R' : ℝ}
    (hB : HasDerivAt B B' A) (hS : HasDerivAt S S' A) (hR : HasDerivAt R R' A)
    (hb : 0 < B A) (hs : 0 < S A) (hr : 0 < R A) :
    let V := (S'*(B A*R A)-S A*(B'*R A+B A*R'))/(B A*R A)^2
    HasDerivAt (fun t => i1LastPoleMoment (B t) (S t) (-R t) 1 0)
      (-(B'/B A)*log (R A)-(log (B A)+log (R A))*(R'/R A) -
        dilogKer (1-S A/(B A*R A))*V) A := by
  have hBR : 0 < B A*R A := mul_pos hb hr
  have hV := (hS.fun_div (hB.mul hR) hBR.ne').const_sub 1
  have harg : 1-S A/(B A*R A) < 1 := sub_lt_self _ (div_pos hs hBR)
  have hD := (hasDerivAt_dilogI harg).comp A hV
  have h₁ := (hB.log hb.ne').mul (hR.log hr.ne')
  have h₂ := ((hR.log hr.ne').pow 2).div_const 2
  refine (((h₁.add h₂).add hD).neg.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.mul_apply]
    ring
  · filter_upwards [hB.continuousAt.eventually_ne hb.ne',
      hR.continuousAt.eventually_ne hr.ne'] with t ht ht'
    exact i1LastPoleMoment_simple_eq ht ht'

private theorem i1LastCenteredMoment_simple_eq (B S r : ℝ) :
    let k := B/(S+B*r)
    i1LastCenteredMoment B S r 1 0 = π^2/6+log k^2/2+dilogI (r*k) := by
  simp only [i1LastCenteredMoment, i1ThirdCenteredOne, one_mul, zero_mul,
    add_zero, sub_neg_eq_add]
  ring

/-- The centered simple moment differentiates on either side of the zero of the root. -/
theorem hasDerivAt_i1LastCenteredMoment_simple {A : ℝ} {B S r : ℝ → ℝ}
    {B' S' r' : ℝ} (hB : HasDerivAt B B' A) (hS : HasDerivAt S S' A)
    (hR : HasDerivAt r r' A) (hb : 0 < B A) (hs : 0 < S A)
    (hC : 0 < S A+B A*r A) :
    let k := B A/(S A+B A*r A)
    let e := (B'*(S A+B A*r A)-B A*(S'+(B'*r A+B A*r')))/(S A+B A*r A)^2
    HasDerivAt (fun t => i1LastCenteredMoment (B t) (S t) (r t) 1 0)
      (log k*e/k-dilogKer (r A*k)*(r'*k+r A*e)) A := by
  let k (t : ℝ) := B t/(S t+B t*r t)
  have hk : 0 < k A := div_pos hb hC
  have harg : r A*k A < 1 := by
    change r A*(B A/(S A+B A*r A)) < 1
    rw [← mul_div_assoc, div_lt_one hC]
    nlinarith
  let e := (B'*(S A+B A*r A)-B A*(S'+(B'*r A+B A*r')))/(S A+B A*r A)^2
  have hK : HasDerivAt k e A := hB.fun_div (hS.add (hB.mul hR)) hC.ne'
  change HasDerivAt _ (log (k A)*e/k A-dilogKer (r A*k A)*(r'*k A+r A*e)) A
  have h₁ := ((hK.log hk.ne').pow 2).div_const 2
  have h₂ := (hasDerivAt_dilogI harg).comp A (hR.mul hK)
  refine ((h₁.const_add (π^2/6)).add h₂ |>.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards with t
    exact i1LastCenteredMoment_simple_eq (B t) (S t) (r t)

end QED.ThreeLoopE
