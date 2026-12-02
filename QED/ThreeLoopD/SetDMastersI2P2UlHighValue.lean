/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighSimplex
public import QED.ThreeLoopD.SetDMastersI2P2UlHighKernel
import QED.ThreeLoopD.SetDMastersI2P2UlHighLeft
import QED.ThreeLoopD.SetDMastersI2P2UlHighRight
import QED.ThreeLoopD.SetDMastersI2P2UlLogPair
import QED.Polylog.ParamHPL

/-!
# Value of the high branch of the mixed moment

Integrate the three angular moments of the rationalized kernel.
The signed transport supplies integrability of the scalar kernel.
Its HPL primitive gives the high-branch value from its two endpoint limits.
-/

public section

open Set Real MeasureTheory QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

private theorem i2P2Ul_high_g_logs {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo t 1) :
    i2P2Ul_high_g t z =
      (2*log (1-t)-log t)+log (z-0)-log (z-t)-log (z-t⁻¹) := by
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hz0 := ht0.trans hz.1
  have hzt := sub_pos.mpr hz.1
  have htinv := (one_lt_inv₀ ht0).2 ht.2
  have e : 1-t*z = t*(t⁻¹-z) := by field_simp [ht0.ne']
  have hp := sub_pos.mpr (hz.2.trans htinv)
  unfold i2P2Ul_high_g
  rw [e, log_div (by positivity) (by positivity), log_mul (pow_ne_zero 2 ht1.ne') hz0.ne',
    log_mul hzt.ne' (mul_ne_zero ht0.ne' hp.ne'), log_mul ht0.ne' hp.ne', log_pow,
    show log (t⁻¹-z) = log (z-t⁻¹) by rw [← log_neg_eq_log (z-t⁻¹),neg_sub], sub_zero]
  push_cast
  ring

private theorem i2P2Ul_high_affine_lint (a t : ℝ) :
    IntervalIntegrable (fun z => log (z-a)) volume t 1 := by
  simpa only [sub_add_cancel] using
    (intervalIntegral.intervalIntegrable_log' (a := t-a) (b := 1-a)).comp_sub_right a

private theorem integrableOn_i2P2Ul_high_g {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (i2P2Ul_high_g t) (Ioo t 1) := by
  apply (integrableOn_congr_fun (fun _ hz => i2P2Ul_high_g_logs ht hz) measurableSet_Ioo).2
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le).1
  exact (((intervalIntegrable_const (c := 2*log (1-t)-log t)).add
    (i2P2Ul_high_affine_lint 0 t)).sub (i2P2Ul_high_affine_lint t t)).sub
      (i2P2Ul_high_affine_lint t⁻¹ t)

private theorem integrableOn_i2P2Ul_high_g_affine {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    IntegrableOn (fun z => i2P2Ul_high_g t z*log (z-a)) (Ioo t 1) := by
  have h := ((((i2P2Ul_high_affine_lint a t).const_mul (2*log (1-t)-log t)).add
    (intervalIntegrable_i2P2Ul_log_pair 0 a t 1)).sub
      (intervalIntegrable_i2P2Ul_log_pair t a t 1)).sub
      (intervalIntegrable_i2P2Ul_log_pair t⁻¹ a t 1)
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le).1 h).congr_fun
    (fun z hz => ?_) measurableSet_Ioo
  rw [i2P2Ul_high_g_logs ht hz]
  ring

private theorem integrableOn_i2P2Ul_high_g_sq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun z => i2P2Ul_high_g t z^2) (Ioo t 1) := by
  let g := i2P2Ul_high_g t
  have h : IntegrableOn (fun z => (2*log (1-t)-log t)*g z+
      g z*log (z-0)-g z*log (z-t)-g z*log (z-t⁻¹)) (Ioo t 1) :=
    ((((integrableOn_i2P2Ul_high_g ht).const_mul (2*log (1-t)-log t)).add
    (integrableOn_i2P2Ul_high_g_affine ht 0)).sub
      (integrableOn_i2P2Ul_high_g_affine ht t)).sub
      (integrableOn_i2P2Ul_high_g_affine ht t⁻¹)
  refine h.congr_fun (fun z hz => ?_) measurableSet_Ioo
  change (2*log (1-t)-log t)*g z+g z*log (z-0)-g z*log (z-t)-g z*log (z-t⁻¹) = g z^2
  have he : g z = _ := i2P2Ul_high_g_logs ht hz
  conv_rhs =>
    rw [pow_two]
    arg 2
    rw [he]
  ring

private theorem integrableOn_i2P2Ul_high_g_log {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun z => i2P2Ul_high_g t z*(log z-4*log (1-z))) (Ioo t 1) := by
  have h := (integrableOn_i2P2Ul_high_g_affine ht 0).sub
    ((integrableOn_i2P2Ul_high_g_affine ht 1).const_mul 4)
  refine h.congr_fun (fun z _ => ?_) measurableSet_Ioo
  have e : log (z-1) = log (1-z) := by rw [← log_neg_eq_log (z-1),neg_sub]
  dsimp only [Pi.sub_apply]
  rw [sub_zero,e]
  ring

private theorem integral_i2P2Ul_high_slice {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ z in Ioo (0:ℝ) 1, i2P2Ul_transformed i2P2Ul_highUAvg (t,z)) =
      i2P2Ul_highKernel t := by
  let f (z : ℝ) := i2P2Ul_highJac t*i2P2Ul_highUAvg (i2P2Ul_lambda t/i2P2Ul_lambda z,z)
  have he : (fun z => i2P2Ul_transformed i2P2Ul_highUAvg (t,z)) = (Ioi t).indicator f := by
    funext z
    by_cases hz : t < z
    · rw [i2P2Ul_transformed, indicator_of_mem (show z ∈ Ioi t from hz)]
      exact ite_eq_left hz
    · rw [i2P2Ul_transformed, indicator_of_notMem (show z ∉ Ioi t from hz)]
      exact ite_eq_right hz
  have hset : Ioo (0:ℝ) 1 ∩ Ioi t = Ioo t 1 := by
    ext z
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ht.1.trans h.1,h.2⟩,h.1⟩⟩
  rw [he,setIntegral_indicator measurableSet_Ioi,hset,integral_const_mul]
  let g := i2P2Ul_high_g t
  let c := 2*log (1-t)-log t
  let A := log t^2/2*(2*c+2)+i2P2Ul_highD t
  let B := log t^2/2
  let C := -(log t^2/4)
  let L (z : ℝ) := log z-4*log (1-z)
  have e (z : ℝ) (hz : z ∈ Ioo t 1) :
      i2P2Ul_highUAvg (i2P2Ul_lambda t/i2P2Ul_lambda z,z) =
        A*g z+B*(g z*L z)+C*g z^2 := by
    rw [i2P2Ul_highUAvg_eq ht hz]
    dsimp only [g,A,B,C,L,c]
    ring
  have i0 : IntegrableOn (fun z => A*g z) (Ioo t 1) :=
    (integrableOn_i2P2Ul_high_g ht).const_mul A
  have i1 : IntegrableOn (fun z => B*(g z*L z)) (Ioo t 1) :=
    (integrableOn_i2P2Ul_high_g_log ht).const_mul B
  have i2 : IntegrableOn (fun z => C*g z^2) (Ioo t 1) :=
    (integrableOn_i2P2Ul_high_g_sq ht).const_mul C
  have e0 := integral_i2P2Ul_high_g ht
  have e1 := integral_i2P2Ul_high_g_log ht
  have e2 := integral_i2P2Ul_high_g_sq ht
  rw [intervalIntegral.integral_of_le ht.2.le,integral_Ioc_eq_integral_Ioo] at e0 e1 e2
  change (∫ z in Ioo t 1, g z) = _ at e0
  change (∫ z in Ioo t 1, g z*L z) = _ at e1
  change (∫ z in Ioo t 1, g z^2) = _ at e2
  have i01 : IntegrableOn (fun z => A*g z+B*(g z*L z)) (Ioo t 1) := i0.add i1
  rw [setIntegral_congr_fun measurableSet_Ioo e, integral_add i01 i2,
    integral_add i0 i1, integral_const_mul, integral_const_mul, integral_const_mul,e0,e1,e2]
  unfold i2P2Ul_highJac i2P2Ul_highKernel
  dsimp only [A,B,C,c,i2P2Ul_highD]
  rw [show 2*t*(1-t) = 2*(t*(1-t)) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem integrableOn_i2P2Ul_highKernel : IntegrableOn i2P2Ul_highKernel (Ioo 0 1) := by
  refine integrable_i2P2Ul_transformed_highUAvg.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht
  exact integral_i2P2Ul_high_slice ht

/-- Exact evaluation of the high branch of the mixed moment. -/
theorem integral_i2P2Ul_highMarginal :
    (∫ q in Ioi (0:ℝ), i2P2Ul_highMarginal q) =
      13*zeta5-3/2*π^2*zeta3+17/72*π^4+4*π^2*log 2-19/6*π^2-7*zeta3 := by
  rw [integral_i2P2Ul_highMarginal_eq_transformed,
    integral_prod _ integrable_i2P2Ul_transformed_highUAvg]
  trans (∫ t in Ioo (0:ℝ) 1, i2P2Ul_highKernel t)
  · exact setIntegral_congr_fun measurableSet_Ioo fun t ht => integral_i2P2Ul_high_slice ht
  rw [ParamHPL.setIntegral_Ioo_deriv zero_lt_one (fun _ ht => hasDerivAt_i2P2Ul_highPrim ht)
    integrableOn_i2P2Ul_highKernel (tendsto_i2P2Ul_highPrim_zero _ _)
      tendsto_i2P2Ul_highPrim_one]
  ring

end QED.ThreeLoopD
