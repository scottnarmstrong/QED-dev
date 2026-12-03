/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeZFiber
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Affine scale expressions for logarithmic moments

Integration by parts expresses the product of shifted logarithms
using the two elementary logarithm primitives and a reciprocal
moment. This form uses the same moving letters as the scale integral.
-/

public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

private theorem i6_affine_xlogx (x : ℝ) :
    x * log x = i6LinearLogPrim x + x := by
  unfold i6LinearLogPrim
  ring

/-- The nonreciprocal part of the mixed logarithm primitive. -/
@[expose] noncomputable def i6AffineCross (a b z : ℝ) : ℝ :=
  (z + b) * log (z + b) * log (z + a) -
    i6LinearLogPrim (z + a) - i6LinearLogPrim (z + b)

/-- A mixed moment uses only elementary logarithms and one reciprocal moment. -/
theorem i6_integral_affineCross {a b h : ℝ} (hb : 0 ≤ b) (hba : b < a) (hh : 0 < h) :
    i6ZLogPairMoment a b h = i6AffineCross a b h - i6AffineCross a b 0 +
      (a - b) * ∫ z in Ioo (0 : ℝ) h, log (z + b) / (z + a) := by
  have ha := hb.trans_lt hba
  let f (z : ℝ) := log (z + a) * log (z + b)
  let g (z : ℝ) := log (z + b) / (z + a)
  have hf : IntegrableOn f (Ioo 0 h) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le).1
      (i6_linearLogPair_integrable ha.le hb hh)
  have hg : IntegrableOn g (Ioo 0 h) :=
    (i6_integral_linearLogDiv hb ha hh).1.1.mono_set Ioo_subset_Ioc_self
  have hc : ContinuousOn (i6AffineCross a b) (Icc 0 h) := by
    have H (c : ℝ) : Continuous (fun z : ℝ => z + c) := continuous_id.add continuous_const
    have L : ContinuousOn (fun z : ℝ => log (z + a)) (Icc 0 h) :=
      (H a).continuousOn.log (fun z hz => (add_pos_of_nonneg_of_pos hz.1 ha).ne')
    have Q (c : ℝ) : Continuous (fun z : ℝ => (z + c) * log (z + c)) :=
      continuous_mul_log.comp (H c)
    have R (c : ℝ) : Continuous (fun z : ℝ => i6LinearLogPrim (z + c)) := by
      convert (Q c).sub (H c) using 1
      funext z
      change i6LinearLogPrim (z + c) = (z + c) * log (z + c) - (z + c)
      rw [i6_affine_xlogx]
      ring
    exact (((Q b).continuousOn.mul L).sub (R a).continuousOn).sub (R b).continuousOn
  have hd (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) h) :
      HasDerivAt (i6AffineCross a b) (f z - (a - b) * g z) z := by
    have za : 0 < z + a := add_pos hz.1 ha
    have zb : 0 < z + b := add_pos_of_pos_of_nonneg hz.1 hb
    have ha' := (hasDerivAt_id' z).add_const a
    have hb' := (hasDerivAt_id' z).add_const b
    have la := ha'.log za.ne'
    have lb := hb'.log zb.ne'
    unfold i6AffineCross
    refine ((((hb'.fun_mul lb).fun_mul la).sub
      ((i6_linearLogPrim_hasDerivAt za).comp z ha')).sub
      ((i6_linearLogPrim_hasDerivAt zb).comp z hb')).congr_deriv ?_
    unfold f g
    field_simp
    ring
  have hi : IntervalIntegrable (fun z => f z - (a - b) * g z) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le).2 (hf.sub (hg.const_mul _))
  have ee : (∫ z in Ioo (0 : ℝ) h, f z - (a - b) * g z) =
      i6AffineCross a b h - i6AffineCross a b 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hc hd hi]
  have es := integral_sub hf (hg.const_mul (a - b))
  rw [es, integral_const_mul] at ee
  have ep := i6_integral_linearLogPair_of_lt hb hba hh
  unfold i6ZLogPairMoment
  rw [ite_eq_right hba.ne', ite_eq_left hba]
  change i6LinearLogPairPrim (a - b) (h + b) - i6LinearLogPairPrim (a - b) b = _
  rw [← ep]
  change (∫ z in Ioo (0 : ℝ) h, f z) =
    i6AffineCross a b h - i6AffineCross a b 0 + (a - b) * ∫ z in Ioo (0 : ℝ) h, g z
  linarith only [ee]

end QED.ThreeLoopE
