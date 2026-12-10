/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1BoundaryLogs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Derivatives after subtracting endpoint logarithms

Subtracting the leading logarithmic polynomial cancels the inverse
scale singularity. The remaining quotients are difference quotients
of smooth logarithms at the endpoint.
-/

public section

open Real Filter Set Topology

namespace QED.ThreeLoopE

private theorem hasDerivAt_i1BoundaryLogLaurent {f : ℝ → ℝ} {f' t : ℝ}
    (m : ℤ) (ht : 0 < t) (hf : HasDerivAt f f' t) (hft : 0 < f t) :
    HasDerivAt (fun x => log (x^m*f x)) ((m : ℝ)/t+f'/f t) t := by
  have H := (((Real.hasDerivAt_log ht.ne').const_mul (m : ℝ)).add (hf.log hft.ne'))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [Ioi_mem_nhds ht, hf.continuousAt.eventually_ne hft.ne'] with x hx hx'
    have hxp : 0 < x := hx
    rw [log_mul (zpow_ne_zero _ hxp.ne') hx', log_zpow]
    rfl

/-- Derivative of the remainder of a logarithmic product after subtracting its endpoint model. -/
theorem hasDerivAt_i1BoundaryLogProduct_sub_model
    {f g : ℝ → ℝ} {f' g' t : ℝ} (m n : ℤ) (ht : 0 < t)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hft : 0 < f t) (hgt : 0 < g t) :
    HasDerivAt
      (fun x => log (x^m*f x)*log (x^n*g x) -
        i1BoundaryLogModel m (f 0) x*i1BoundaryLogModel n (g 0) x)
      ((m : ℝ)*((log (g t)-log (g 0))/t)+(n : ℝ)*((log (f t)-log (f 0))/t) +
        (f'/f t)*log (t^n*g t)+(g'/g t)*log (t^m*f t)) t := by
  have hF := hasDerivAt_i1BoundaryLogLaurent m ht hf hft
  have hG := hasDerivAt_i1BoundaryLogLaurent n ht hg hgt
  have hLog := Real.hasDerivAt_log ht.ne'
  have hM := (hLog.const_mul (m : ℝ)).add_const (log (f 0))
  have hN := (hLog.const_mul (n : ℝ)).add_const (log (g 0))
  apply ((hF.mul hG).sub (hM.mul hN)).congr_deriv
  rw [log_mul (zpow_ne_zero _ ht.ne') hft.ne',log_mul (zpow_ne_zero _ ht.ne') hgt.ne']
  simp only [log_zpow]
  ring

end QED.ThreeLoopE
