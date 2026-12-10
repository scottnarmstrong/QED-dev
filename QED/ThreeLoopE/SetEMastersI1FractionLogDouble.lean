/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1MomentForm

/-!
# Logarithmic formulas for the double photon moments

The exact divided-difference formulas also identify the
coefficients of the separate logarithms away from collisions.
-/

public section

open Real

namespace QED.ThreeLoopE

private theorem i1DoubleLog_logSlope {x : ℝ} (hx : x ≠ 0) :
    i1LogSlope x = log (1+x)/x := by
  rw [i1LogSlope,dslope_of_ne _ hx]
  simp [slope_def_field]

/-- At a positive outside pole magnitude and a noncoincident log zero. -/
theorem i1LastPoleMoment_double_log {B S R : ℝ} (hb : 0 < B) (hs : 0 < S) (hr : 0 < R)
    (hv : S/(B*R)-1 ≠ 0) :
    i1LastPoleMoment B S (-R) 0 1 =
      log S/R+log (S/(B*R))/(R*(S/(B*R)-1)) := by
  rw [i1LastPoleMoment_eq_ratio hb hs hr, i1DoubleLog_logSlope hv]
  simp only [zero_mul,one_mul,zero_add]
  rw [show 1+(S/(B*R)-1) = S/(B*R) by ring,add_div,div_div,
    mul_comm (S/(B*R)-1) R]

/-- At a centered pole away from zero the divided difference is a logarithm. -/
theorem i1LastCenteredMoment_double_log {B S r : ℝ}
    (h : r*(B/(S+B*r)) ≠ 0) :
    let k := B/(S+B*r)
    let g := r*k
    i1LastCenteredMoment B S r 0 1 = -k*log k-k*(1-g)*log (1-g)/g := by
  rw [i1LastCenteredMoment_eq_ratio]
  simp only [zero_mul,one_mul,zero_add]
  let k := B/(S+B*r)
  let g := r*k
  change k*(i1LogSlope (-(k*r))+log (1-k*r)-log k) =
    -k*log k-k*(1-g)*log (1-g)/g
  rw [mul_comm k r]
  change k*(i1LogSlope (-g)+log (1-g)-log k) = _
  have hg : g ≠ 0 := h
  rw [i1DoubleLog_logSlope (neg_ne_zero.mpr hg)]
  change k*(log (1+ -g)/(-g)+log (1-g)-log k) =
    -k*log k-k*(1-g)*log (1-g)/g
  rw [← sub_eq_add_neg]
  field_simp [hg]
  ring

end QED.ThreeLoopE
