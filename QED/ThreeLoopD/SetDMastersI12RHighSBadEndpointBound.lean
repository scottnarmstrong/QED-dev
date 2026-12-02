/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import QED.Polylog.HPLCalculus

/-!
# Set (d), master I₁₂: endpoint remainder estimates

A power bound on the derivative of a remainder integrates to a power
bound on the remainder itself. Positive powers also dominate the
finite logarithmic polynomials in the endpoint calculation.
-/

public section

open Real Set Filter
open scoped Topology

namespace QED.ThreeLoopD

/-- A derivative bounded by an integrable power and a zero endpoint limit bound a remainder. -/
theorem i12HSBad_rpow_error_of_deriv {f d : ℝ → ℝ} {a C T : ℝ} (ha : 0 < a)
    (hd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt f (d t) t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) T, |d t| ≤ C * t ^ (a - 1))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    |f t| ≤ (C / a) * t ^ a := by
  let g : ℝ → ℝ := fun x => C / a * x ^ a
  have hg (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) T) :
      HasDerivAt g (C * x ^ (a - 1)) x := by
    refine ((hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := a)).const_mul (C / a)).congr_deriv ?_
    field_simp [ha.ne']
  have hL : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ a) 0 :=
      continuousAt_rpow_const 0 a (Or.inr ha.le)
    have h := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul (C / a)
    simpa only [zero_rpow ha.ne', mul_zero, g] using h
  have aux {F D : ℝ → ℝ} (hD : ∀ x ∈ Ioo (0 : ℝ) T, HasDerivAt F (D x) x)
      (hs : ∀ x ∈ Ioo (0 : ℝ) T, 0 ≤ D x) (hZ : Tendsto F (𝓝[>] 0) (𝓝 0)) :
      0 ≤ F t := by
    have hm : MonotoneOn F (Ioo (0 : ℝ) T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
      · rw [interior_Ioo]
        exact fun x hx => (hD x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Ioo]
        exact fun x hx => (hD x hx).deriv.symm ▸ hs x hx
    apply le_of_tendsto hZ
    filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx
    exact hm ⟨hx.1, hx.2.trans ht.2⟩ ht hx.2.le
  have h₁ := aux (F := fun x => g x - f x) (fun x hx => (hg x hx).sub (hd x hx))
    (fun x hx => sub_nonneg.mpr ((le_abs_self _).trans (hb x hx))) (by simpa using hL.sub h0)
  have h₂ := aux (F := fun x => g x + f x) (fun x hx => (hg x hx).add (hd x hx))
    (fun x hx => by linarith [(neg_le_of_abs_le (hb x hx))]) (by simpa using hL.add h0)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A positive power times any nonnegative integral power of the logarithm tends to zero. -/
theorem i12HSBad_tendsto_rpow_mul_logpow (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Tendsto (fun t : ℝ => t ^ a * log t ^ n) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := QED.Polylog.HPL.abs_log_pow_le n (δ := a / 2) (by linarith)
  have ht := continuousAt_rpow_const 0 (a / 2) (Or.inr (by linarith))
  have hl := (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul C
  have hL : Tendsto (fun t : ℝ => C * t ^ (a / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow (by linarith : a / 2 ≠ 0), mul_zero] using hl
  refine squeeze_zero_norm' ?_ hL
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (rpow_nonneg ht.1.le _)]
  calc
    _ ≤ t ^ a * (C * t ^ (-(a / 2))) :=
      mul_le_mul_of_nonneg_left (h t ⟨ht.1, ht.2.le⟩) (rpow_nonneg ht.1.le _)
    _ = _ := by
      rw [mul_left_comm, ← rpow_add ht.1]
      congr 2
      ring

end QED.ThreeLoopD
