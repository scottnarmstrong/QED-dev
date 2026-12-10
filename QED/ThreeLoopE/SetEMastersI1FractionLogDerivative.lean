/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1MomentDerivative

/-!
# Logarithmic formulas for the differentiated photon moments

Away from coincidences the derivatives have only real logarithms.
The formulas with the continuous kernel also apply at coincidences.
-/

public section

open Real
open QED.TwoLoop.UnitXClose (dilogKer)

namespace QED.ThreeLoopE

/-- Logarithmic form of the outside-moment derivative off the coincidence locus. -/
theorem hasDerivAt_i1LastPoleMoment_log {A : ℝ} {B S R : ℝ → ℝ} {B' S' R' : ℝ}
    (hB : HasDerivAt B B' A) (hS : HasDerivAt S S' A) (hR : HasDerivAt R R' A)
    (hb : 0 < B A) (hs : 0 < S A) (hr : 0 < R A)
    (hv : 1 - S A/(B A*R A) ≠ 0) :
    let v := S A/(B A*R A)
    let e := (S'*(B A*R A)-S A*(B'*R A+B A*R'))/(B A*R A)^2
    HasDerivAt (fun t => i1LastPoleMoment (B t) (S t) (-R t) 1 0)
      (-(B'/B A)*log (R A)-(R'/R A)*log (B A*R A)-e/(1-v)*log v) A := by
  refine (hasDerivAt_i1LastPoleMoment_simple hB hS hR hb hs hr).congr_deriv ?_
  rw [dilogKer, ite_eq_right hv, Real.log_mul hb.ne' hr.ne']
  have E : 1 - (1 - S A/(B A*R A)) = S A/(B A*R A) := by ring
  rw [E]
  ring

/-- Logarithmic form of the centered-moment derivative off the zero root. -/
theorem hasDerivAt_i1LastCenteredMoment_log {A : ℝ} {B S r : ℝ → ℝ} {B' S' r' : ℝ}
    (hB : HasDerivAt B B' A) (hS : HasDerivAt S S' A) (hr : HasDerivAt r r' A)
    (hb : 0 < B A) (hs : 0 < S A) (hc : 0 < S A+B A*r A) (hr₀ : r A ≠ 0) :
    let h := B A/(S A+B A*r A)
    let e := (B'*(S A+B A*r A)-B A*(S'+(B'*r A+B A*r')))/(S A+B A*r A)^2
    HasDerivAt (fun t => i1LastCenteredMoment (B t) (S t) (r t) 1 0)
      (e/h*log h-(r'*h+r A*e)/(r A*h)*log (1-r A*h)) A := by
  refine (hasDerivAt_i1LastCenteredMoment_simple hB hS hr hb hs hc).congr_deriv ?_
  rw [dilogKer, ite_eq_right (mul_ne_zero hr₀ (div_pos hb hc).ne')]
  ring

end QED.ThreeLoopE
