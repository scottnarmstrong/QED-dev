/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.UnitXCloseDilog

/-!
# Real primitives of affine logarithms at simple poles

The real continuation across the dilogarithm cut gives one formula
on every open interval avoiding the logarithm zero and the pole.
-/

public section

open Real Filter Topology
open QED.TwoLoop.UnitXClose (dilogI dilogKer hasDerivAt_dilogI)

namespace QED.ThreeLoopE

/-- Real dilogarithm across the cut, with its finite value at one. -/
@[expose] noncomputable def i1RealCutDilog (x : ℝ) : ℝ :=
  if x < 1 then dilogI x else if x = 1 then π^2/6 else
    π^2/6-log x*log (1-x)-dilogI (1-x)

/-- The derivative agrees on both sides of the real cut. -/
theorem hasDerivAt_i1RealCutDilog {x : ℝ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    HasDerivAt i1RealCutDilog (-(log (1-x)/x)) x := by
  rcases lt_or_gt_of_ne hx₁ with hx | hx
  · have H := hasDerivAt_dilogI hx
    rw [dilogKer,ite_eq_right hx₀] at H
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [i1RealCutDilog,hy]
  · have hid := hasDerivAt_id' x
    have H := hid.const_sub 1
    have hy₀ : (1-x) ≠ 0 := sub_ne_zero.mpr hx₁.symm
    have hD := (hasDerivAt_dilogI (show 1-x < 1 by linarith)).comp x H
    have h := ((((hid.log hx₀).mul (H.log hy₀)).const_sub (π^2/6)).sub hD)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [dilogKer,hy₀]
      ring
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp [i1RealCutDilog,not_lt_of_ge hy.le,hy.ne',Function.comp_apply]

/-- Primitive of the ratio of one affine logarithm and one linear pole. -/
@[expose] noncomputable def i1AffineLogPolePrimitive (a b x : ℝ) : ℝ :=
  if a = b then (log (x-b))^2/2 else
    log (b-a)*log (x-b)-i1RealCutDilog (-(x-b)/(b-a))

/-- The simple-pole primitive works away from both singular points. -/
theorem hasDerivAt_i1AffineLogPolePrimitive {a b x : ℝ} (ha : x ≠ a) (hb : x ≠ b) :
    HasDerivAt (i1AffineLogPolePrimitive a b) (log (x-a)/(x-b)) x := by
  have H := (hasDerivAt_id' x).sub_const b
  have hB := sub_ne_zero.mpr hb
  by_cases hab : a = b
  · subst a
    have h := ((H.log hB).pow 2).div_const 2
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · ring
    · filter_upwards with y
      simp [i1AffineLogPolePrimitive]
  · have hba := sub_ne_zero.mpr (Ne.symm hab)
    let r := -(x-b)/(b-a)
    have hR : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hB) hba
    have E : 1-r = (x-a)/(b-a) := by
      unfold r
      field_simp [hba]
      ring
    have hR₁ : r ≠ 1 := by
      intro h
      rw [h,sub_self] at E
      exact div_ne_zero (sub_ne_zero.mpr ha) hba E.symm
    have hd := (hasDerivAt_i1RealCutDilog hR hR₁).comp x (H.neg.div_const (b-a))
    have h := ((H.log hB).const_mul (log (b-a))).sub hd
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [E,log_div (sub_ne_zero.mpr ha) hba]
      unfold r
      field_simp [hba,hB]
      ring
    · filter_upwards with y
      simp [i1AffineLogPolePrimitive,hab,Function.comp_apply]

end QED.ThreeLoopE
