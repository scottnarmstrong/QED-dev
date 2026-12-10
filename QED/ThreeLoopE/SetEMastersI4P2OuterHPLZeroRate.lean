/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCalculus
import QED.Polylog.HPLLowWeight
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.Calculus.LHopital

/-!
# Set (e), master I₄: the first-order harmonic terms at zero

The reciprocal coefficients of the quadratic primitive need the
first-order expansions of a few short words. The derivative recursion
and l'Hôpital's rule evaluate their remainders.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

private theorem i4_ratio_zero_of_deriv {f df : ℝ → ℝ} {a : ℝ}
    (hd : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt f (df x) x)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) (hdf : Tendsto df (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 a) :=
  HasDerivAt.lhopital_zero_nhdsGT hd (Eventually.of_forall hasDerivAt_id')
    (Eventually.of_forall fun _ => one_ne_zero) hf
    (tendsto_id.mono_left nhdsWithin_le_nhds) (by simpa only [div_one] using hdf)

private theorem i4_hpl_kernel_chart {e : Letter} (he : e ≠ zero) :
    ∃ c : ℝ, e.kernel = fun x => (1 - c * x)⁻¹ := by
  cases e
  · exact (he rfl).elim
  · exact ⟨1, by funext x; simp [kernel_one]⟩
  · exact ⟨-1, by funext x; simp [kernel_negOne]⟩

private theorem i4_hpl_kernel_zero_limit {e : Letter} (he : e ≠ zero) :
    Tendsto e.kernel (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨c, hc⟩ := i4_hpl_kernel_chart he
  rw [hc]
  have h : ContinuousAt (fun x : ℝ => (1 - c * x)⁻¹) 0 :=
    by fun_prop (disch := norm_num)
  simpa only [mul_zero, sub_zero, inv_one] using h.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private theorem i4_kernel_log_difference_zero {e : Letter} (he : e ≠ zero) :
    Tendsto (fun x => (e.kernel x - 1) * log x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc⟩ := i4_hpl_kernel_chart he
  have h := (i4_hpl_kernel_zero_limit he).const_mul c |>.mul tendsto_mul_log_zero
  rw [mul_zero] at h
  have hN : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 - c * x ≠ 0 := by
    have hC : ContinuousAt (fun x : ℝ => 1 - c * x) 0 := by fun_prop
    exact (hC.eventually_ne (by norm_num)).filter_mono nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [hN] with x hx
  rw [hc]
  field_simp [hx]
  ring

theorem i4_tendsto_hpl_short_ratio {e : Letter} (he : e ≠ zero) :
    Tendsto (fun x => hpl [e] x / x) (𝓝[>] 0) (𝓝 1) := by
  refine i4_ratio_zero_of_deriv (df := e.kernel) ?_ (tendsto_hpl_zero (by simp [he]))
    (i4_hpl_kernel_zero_limit he)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  simpa only [hpl_nil, mul_one] using hasDerivAt_hpl_cons e [] hx

theorem i4_tendsto_hpl_mixed_tail_ratio {e : Letter} {w : List Letter} (he : e ≠ zero)
    (hw : ¬AllZero w) : Tendsto (fun x => hpl (e :: w) x / x) (𝓝[>] 0) (𝓝 0) := by
  refine i4_ratio_zero_of_deriv (df := fun x => e.kernel x * hpl w x) ?_
    (tendsto_hpl_zero (by simp [he])) ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact hasDerivAt_hpl_cons e w hx
  · simpa only [mul_zero] using (i4_hpl_kernel_zero_limit he).mul (tendsto_hpl_zero hw)

theorem i4_tendsto_hpl_zero_mixed_tail_ratio {e : Letter} {w : List Letter} (he : e ≠ zero)
    (hw : ¬AllZero w) : Tendsto (fun x => hpl (zero :: e :: w) x / x) (𝓝[>] 0) (𝓝 0) := by
  refine i4_ratio_zero_of_deriv (df := fun x => hpl (e :: w) x / x) ?_
    (tendsto_hpl_zero (by simp [he])) (i4_tendsto_hpl_mixed_tail_ratio he hw)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact (hasDerivAt_hpl_cons zero (e :: w) hx).congr_deriv (by rw [kernel_zero, div_eq_mul_inv,
    mul_comm])

private theorem i4_hasDerivAt_x_log_sub {x : ℝ} (hx : x ≠ 0) (c : ℝ) :
    HasDerivAt (fun t => t * (log t - c)) (log x - (c - 1)) x := by
  refine ((hasDerivAt_id' x).mul ((hasDerivAt_log hx).sub_const c)).congr_deriv ?_
  field_simp [hx]
  ring

private theorem i4_tendsto_x_log_sub (c : ℝ) :
    Tendsto (fun x => x * (log x - c)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have H := tendsto_mul_log_zero.sub (h.mul_const c)
  rw [zero_mul, sub_zero] at H
  exact H.congr fun x => (mul_sub x (log x) c).symm

theorem i4_tendsto_hpl_log_ratio {e : Letter} (he : e ≠ zero) :
    Tendsto (fun x => hpl [e, zero] x / x - (log x - 1)) (𝓝[>] 0) (𝓝 0) := by
  have hD : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      HasDerivAt (fun x => hpl [e, zero] x - x * (log x - 1))
        ((e.kernel x - 1) * log x) x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    refine ((hasDerivAt_hpl_cons e [zero] hx).sub (i4_hasDerivAt_x_log_sub hx.1.ne' 1))
      |>.congr_deriv ?_
    simp only [hpl_zero]
    ring
  have hF := (tendsto_hpl_zero (w := [e, zero]) (by simp [he])).sub
    (i4_tendsto_x_log_sub 1)
  have h := i4_ratio_zero_of_deriv hD (by simpa only [sub_zero] using hF)
    (i4_kernel_log_difference_zero he)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  field_simp [hx.ne']

theorem i4_tendsto_hpl_zero_log_ratio {e : Letter} (he : e ≠ zero) :
    Tendsto (fun x => hpl [zero, e, zero] x / x - (log x - 2)) (𝓝[>] 0) (𝓝 0) := by
  have hD : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      HasDerivAt (fun x => hpl [zero, e, zero] x - x * (log x - 2))
        (hpl [e, zero] x / x - (log x - 1)) x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    refine ((hasDerivAt_hpl_cons zero [e, zero] hx).sub (i4_hasDerivAt_x_log_sub hx.1.ne' 2))
      |>.congr_deriv ?_
    simp only [kernel_zero, div_eq_mul_inv]
    ring
  have hF := (tendsto_hpl_zero (w := [zero, e, zero]) (by simp [he])).sub
    (i4_tendsto_x_log_sub 2)
  have h := i4_ratio_zero_of_deriv hD (by simpa only [sub_zero] using hF)
    (i4_tendsto_hpl_log_ratio he)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  field_simp [hx.ne']

end QED.ThreeLoopE

end
