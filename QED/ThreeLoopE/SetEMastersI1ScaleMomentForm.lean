/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleArguments
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Separate rational and word factors in the physical moments

The centered and outside moments use the same crossing polynomial with
different quotients. The logarithmic divided difference becomes a log
times a rational crossing coefficient on the pole-free scale interval.
-/

public section

open Real
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

private theorem i1ScaleMomentSlope_ne {t : ℝ} (ht : t ≠ 0) :
    i1LogSlope t = log (1+t)/t := by
  rw [i1LogSlope, dslope_of_ne _ ht]
  simp [slope_def_field]

/-- At a noncoincident negative root all rational factors and real word factors separate. -/
theorem i1ScaleOutsideMoment_normal {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hA : a*d-c*b ≠ 0) (p q : ℝ) :
    i1LastPoleMoment d c (-a/b) p q =
      let x := a/b
      let A := a*d-c*b
      let B := a*d
      let C := c*b
      p * (-log d*log x - log x^2/2 - dilogI (A/B)) +
        q/x * (log c - (B/A)*log (C/B)) := by
  let x := a/b
  let A := a*d-c*b
  let B := a*d
  let C := c*b
  change i1LastPoleMoment d c (-a/b) p q = _
  rw [neg_div, i1LastPoleMoment_eq_ratio hd hc (div_pos ha hb)]
  change p * (-log d*log x - log x^2/2 - dilogI (1-c/(d*x))) +
      q*(log c+i1LogSlope (c/(d*x)-1))/x = _
  have hx : c/(d*x) = C/B := by
    simp only [x,C,B,div_eq_mul_inv,mul_inv,inv_inv]
    ring
  have hB := (mul_pos ha hd).ne'
  have hu : C/B-1 = -A/B := by
    change (c*b)/(a*d)-1 = -(a*d-c*b)/(a*d)
    rw [neg_sub, sub_div, div_self hB]
  rw [hx, hu, i1ScaleMomentSlope_ne (div_ne_zero (neg_ne_zero.mpr hA) hB)]
  have he : 1+(-A/B) = C/B := by rw [← hu]; ring
  have harg : 1-C/B = A/B := by rw [← neg_sub, hu, neg_div, neg_neg]
  rw [he, harg]
  change p * (-log d*log x-log x^2/2-dilogI (A/B)) + q*(log c+log (C/B)/(-A/B))/x =
    p * (-log d*log x-log x^2/2-dilogI (A/B)) + q/x*(log c-(B/A)*log (C/B))
  have H : log (C/B)/(-A/B) = -(B/A)*log (C/B) := by
    simp only [div_eq_mul_inv, mul_inv, ← neg_inv, inv_inv]
    ring
  rw [H]
  ring

/-- At the center the analogous separated form uses the reciprocal crossing ratio. -/
theorem i1ScaleCenteredMoment_normal {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hA : a*d-c*b ≠ 0) (p q : ℝ) :
    i1LastCenteredMoment d c (-a/b) p q =
      let A := a*d-c*b
      let B := a*d
      let C := c*b
      let k := -(d*b)/A
      p * (π^2/6 + log k^2/2 + dilogI (B/A)) +
        q*k * ((1-A/B)*log (-C/A)-log k) := by
  let A := a*d-c*b
  let B := a*d
  let C := c*b
  let r := -a/b
  let k := -(d*b)/A
  have hk : d/(c+d*r) = k := by
    have H : c+d*r = -A/b := by
      unfold r A
      field_simp [hb]
      ring
    rw [H]
    unfold k
    simp only [div_eq_mul_inv, mul_inv, ← neg_inv, inv_inv]
    ring
  have hr : k*r = B/A := by
    rw [← hk]
    exact i1ScaleDilog_centerArgument hb
  have hB : B ≠ 0 := mul_ne_zero ha hd
  rw [i1LastCenteredMoment_eq_ratio]
  change p*(π^2/6+log (d/(c+d*r))^2/2+dilogI (d/(c+d*r)*r)) +
       q*(d/(c+d*r))*(i1LogSlope (-(d/(c+d*r)*r)) + log (1-d/(c+d*r)*r) -
        log (d/(c+d*r))) = _
  rw [hk, hr, i1ScaleMomentSlope_ne (neg_ne_zero.mpr (div_ne_zero hB hA))]
  have he : 1+-(B/A) = -C/A := by
    rw [← sub_eq_add_neg]
    exact i1ScaleDilog_centerComplement hA
  rw [he, i1ScaleDilog_centerComplement hA]
  change p * (π^2/6+log k^2/2+dilogI (B/A)) +
      q*k * (log (-C/A)/(-(B/A))+log (-C/A)-log k) =
    p * (π^2/6+log k^2/2+dilogI (B/A)) + q*k*((1-A/B)*log (-C/A)-log k)
  have H : log (-C/A)/(-(B/A)) = -(A/B)*log (-C/A) := by
    simp only [div_eq_mul_inv, mul_inv, ← neg_inv, inv_inv]
    ring
  rw [H]
  ring

end QED.ThreeLoopE
