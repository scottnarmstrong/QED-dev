/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibSigma
import QED.Polylog.ExtraIntegrals

/-!
# Removing the dilogarithm from the innermost integral of the I7 fiber

Integration by parts replaces the dilogarithm by its value at `g = 0` and by a product of `L` with
simple poles. The derivative of the primitive is nonnegative, so its integrability is automatic.
What remains of the innermost integrand is quadratic in logarithms with linear arguments.
-/

public section

open MeasureTheory Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

/-- The innermost integrand after the integration by parts, without the common prefactor. -/
@[expose] noncomputable def i7FibRest (s a z g : ℝ) : ℝ :=
  ((1 + g) ^ 2)⁻¹ * (i7FibH s a z g * i7FibL s a z g - i7FibLogQ s a z g * i7FibL s a z g -
      2 * i7FibL s a z g ^ 2 + 2 * i7FibL s a z g) -
    i7FibL s a z g * (1 / (1 - i7FibU₁ s a z) * ((g + i7FibU₁ s a z)⁻¹ - (g + 1)⁻¹) +
      1 / (1 - i7FibU₂ s a z) * ((g + i7FibU₂ s a z)⁻¹ - (g + 1)⁻¹))

variable {s a z : ℝ}

theorem i7FibU₁_lt_one (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) : i7FibU₁ s a z < 1 := by
  rw [i7FibU₁, div_lt_one (by positivity)]
  nlinarith [mul_pos ha hz, mul_pos hs hz, mul_pos (mul_pos ha hs) hz]

theorem i7FibU₂_lt_one (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) : i7FibU₂ s a z < 1 := by
  rw [i7FibU₂, div_lt_one (by positivity)]
  nlinarith [mul_pos ha hz]

private noncomputable def i7FibPrim (s a z g : ℝ) : ℝ := -((1 + g)⁻¹ * Li₂ (i7FibQ s a z g))

private noncomputable def i7FibPrim' (s a z g : ℝ) : ℝ :=
  ((1 + g) ^ 2)⁻¹ * Li₂ (i7FibQ s a z g) + (1 + g)⁻¹ * (i7FibL s a z g *
    (1 / (g + i7FibU₁ s a z) + 1 / (g + i7FibU₂ s a z) - 2 / (g + 1)))

private theorem i7Fib_prim_deriv (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 < g) :
    HasDerivAt (i7FibPrim s a z) (i7FibPrim' s a z g) g := by
  have n : (1 : ℝ) + g ≠ 0 := by positivity
  refine ((((hasDerivAt_id' g).const_add 1).inv n).mul
    (i7Fib_hasDerivAt_Li₂_q hs ha hz hg)).neg.congr_deriv ?_
  unfold i7FibPrim'
  simp only [Pi.inv_apply]
  field_simp
  ring

private theorem i7Fib_L_nonneg (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ i7FibL s a z g := by
  have hq := i7Fib_q_mem hs ha hz hg
  rw [← i7Fib_log_one_sub_q hs ha hz hg]
  exact neg_nonneg.2 (log_nonpos (by linarith [hq.2]) (by linarith [hq.1]))

private theorem i7Fib_Li₂_mem (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 ≤ g) :
    Li₂ (i7FibQ s a z g) ∈ Icc 0 (Li₂ 1) := by
  have hq := i7Fib_q_mem hs ha hz hg
  have h1 : i7FibQ s a z g ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hq.1], hq.2.le⟩
  refine ⟨?_, monotoneOn_Li₂ h1 (by simp) hq.2.le⟩
  have := monotoneOn_Li₂ (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by simp) h1 hq.1.le
  rwa [Li₂_zero] at this

private theorem i7Fib_prim_nonneg (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 < g) :
    0 ≤ i7FibPrim' s a z g := by
  have p1 := i7FibU₁_pos hs ha hz
  have p2 := i7FibU₂_pos hs ha hz
  have h1 : 1 / (g + 1) ≤ 1 / (g + i7FibU₁ s a z) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [i7FibU₁_lt_one hs ha hz])
  have h2 : 1 / (g + 1) ≤ 1 / (g + i7FibU₂ s a z) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [i7FibU₂_lt_one hs ha hz])
  have h3 : 0 ≤ 1 / (g + i7FibU₁ s a z) + 1 / (g + i7FibU₂ s a z) - 2 / (g + 1) := by
    have : 2 / (g + 1) = 1 / (g + 1) + 1 / (g + 1) := by ring
    linarith
  have h4 := (i7Fib_Li₂_mem hs ha hz hg.le).1
  have h5 := i7Fib_L_nonneg hs ha hz hg.le
  unfold i7FibPrim'
  positivity

private theorem i7Fib_prim_zero (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    ContinuousWithinAt (i7FibPrim s a z) (Ici 0) 0 := by
  have p1 := i7FibU₁_pos hs ha hz
  have p2 := i7FibU₂_pos hs ha hz
  have hq : ContinuousAt (i7FibQ s a z) 0 := by
    unfold i7FibQ
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have hm := i7Fib_q_mem hs ha hz le_rfl
  have hL := (hasDerivAt_Li₂' hm).continuousAt
  have hi : ContinuousAt (fun g : ℝ => (1 + g)⁻¹) 0 :=
    ContinuousAt.inv₀ (by fun_prop) (by simp)
  exact ((hi.mul (ContinuousAt.comp hL hq)).neg).continuousWithinAt

private theorem i7Fib_prim_top (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    Tendsto (i7FibPrim s a z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun g : ℝ => (1 + g)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 : Tendsto (fun g => (1 + g)⁻¹ * Li₂ (i7FibQ s a z g)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun g : ℝ => (1 + g)⁻¹ * Li₂ 1) atTop (𝓝 0) := by
      have h := h1.mul_const (Li₂ 1)
      rwa [zero_mul] at h
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_ge_atTop 0] with g hg
      have := (i7Fib_Li₂_mem hs ha hz hg).1
      positivity
    · filter_upwards [eventually_ge_atTop 0] with g hg
      exact mul_le_mul_of_nonneg_left (i7Fib_Li₂_mem hs ha hz hg).2 (by positivity)
  have h := h2.neg
  rwa [neg_zero] at h

private theorem i7Fib_prim_integral (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    IntegrableOn (i7FibPrim' s a z) (Ioi 0) ∧
      ∫ g in Ioi (0 : ℝ), i7FibPrim' s a z g = Li₂ (i7FibQ₀ s a z) := by
  have h0 := i7Fib_prim_zero hs ha hz
  have hd : ∀ g ∈ Ioi (0 : ℝ), HasDerivAt (i7FibPrim s a z) (i7FibPrim' s a z g) g :=
    fun g hg => i7Fib_prim_deriv hs ha hz hg
  have hn : ∀ g ∈ Ioi (0 : ℝ), 0 ≤ i7FibPrim' s a z g := fun g hg => i7Fib_prim_nonneg hs ha hz hg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg h0 hd hn (i7Fib_prim_top hs ha hz), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg h0 hd hn (i7Fib_prim_top hs ha hz)]
  simp [i7FibPrim, i7FibQ]

/-- The integrand without its dilogarithm. -/
private theorem i7Fib_density_sub (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 < g) :
    i7FibDensity s a z g =
      (1 + z) / a ^ 2 * (i7FibPrim' s a z g + i7FibRest s a z g) := by
  have p1 := i7FibU₁_pos hs ha hz
  have p2 := i7FibU₂_pos hs ha hz
  have k (u : ℝ) (hu : 0 < u) (h1 : u < 1) :
      1 / (1 - u) * ((g + u)⁻¹ - (g + 1)⁻¹) = (1 + g)⁻¹ * (1 / (g + u)) := by
    have : 1 - u ≠ 0 := (sub_pos.2 h1).ne'
    field_simp
    ring
  rw [i7Fib_density_eq hs ha hz hg, i7FibRest, k _ p1 (i7FibU₁_lt_one hs ha hz),
    k _ p2 (i7FibU₂_lt_one hs ha hz), i7FibPrim']
  field_simp
  ring

/-- **Integration by parts in the innermost integral.** The remaining integrand is absolutely
integrable, and the dilogarithm contributes its value at `g = 0`. -/
theorem i7Fib_integral_density (hs : 0 < s) (ha : 0 < a) (hz : 0 < z)
    (hi : IntegrableOn (i7FibDensity s a z) (Ioi 0)) :
    IntegrableOn (i7FibRest s a z) (Ioi 0) ∧ ∫ g in Ioi (0 : ℝ), i7FibDensity s a z g =
      (1 + z) / a ^ 2 * (Li₂ (i7FibQ₀ s a z) + ∫ g in Ioi (0 : ℝ), i7FibRest s a z g) := by
  obtain ⟨h1, h2⟩ := i7Fib_prim_integral hs ha hz
  have hc : (1 + z) / a ^ 2 ≠ 0 := by positivity
  have hr : IntegrableOn (i7FibRest s a z) (Ioi 0) := by
    refine IntegrableOn.congr_fun (Integrable.sub (hi.const_mul ((1 + z) / a ^ 2)⁻¹) h1)
      (fun g hg => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    rw [i7Fib_density_sub hs ha hz hg, inv_mul_cancel_left₀ hc, add_sub_cancel_left]
  refine ⟨hr, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun g hg => i7Fib_density_sub hs ha hz hg,
    integral_const_mul, integral_add h1 hr, h2]

end QED.ThreeLoopE
