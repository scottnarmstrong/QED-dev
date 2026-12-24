/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.Convergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The product majorant on the eight-dimensional orthant

The product of the functions `exp (-|log x| / 32) / x` is integrable over the positive orthant.
-/

public section

open MeasureTheory Set
open QED.DimReg (posOrthant)

namespace QED.ChainProof.SetDModel

/-- The one-dimensional majorant. -/
@[expose] noncomputable def domTail (x : ℝ) : ℝ := Real.exp (-(1 / 32) * |Real.log x|) / x

private theorem tail_integrable : IntegrableOn domTail (Ioi 0) := by
  have hm : Measurable domTail := by unfold domTail; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show (-1 : ℝ) < 1 / 32 - 1 by norm_num)).1
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioc
    change x ^ (1 / 32 - 1 : ℝ) = _
    rw [domTail, abs_of_nonpos (Real.log_nonpos hx.1.le hx.2), Real.rpow_sub_one hx.1.ne',
      Real.rpow_def_of_pos hx.1]
    congr 2
    ring
  · have h := integrableOn_Ioi_rpow_of_lt (show (-(1 / 32) - 1 : ℝ) < -1 by norm_num)
      (zero_lt_one' ℝ)
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := zero_lt_one.trans hx
    change x ^ (-(1 / 32) - 1 : ℝ) = _
    rw [domTail, abs_of_nonneg (Real.log_nonneg (le_of_lt hx)), Real.rpow_sub_one hx0.ne',
      Real.rpow_def_of_pos hx0]
    congr 2
    ring

/-- The product majorant is integrable. -/
theorem domTail_prod_integrable (N : ℕ) :
    IntegrableOn (fun x : Fin N → ℝ => ∏ i, domTail (x i)) (posOrthant N) := by
  have h : (volume : Measure (Fin N → ℝ)).restrict (posOrthant N) =
      Measure.pi fun _ => (volume : Measure ℝ).restrict (Ioi 0) := by
    rw [posOrthant, volume_pi, Measure.restrict_pi_pi]
  rw [IntegrableOn, h]
  exact Integrable.fintype_prod fun _ => tail_integrable

end QED.ChainProof.SetDModel
