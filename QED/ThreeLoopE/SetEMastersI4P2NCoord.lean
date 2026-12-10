/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2TauValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Set (e), master I₄: an affine coordinate for the remaining section integral

Write `N = c + (1 - a) τ` and `b = 1 - a - c`. The open support is
`ac < N(a+c)`. On it the section is just the intersection of `(0,1)`
with `(1-N/c,N/a)`. The photon ratio is `(N-ac)/(N+b)` and the offset is
`log (N(N-ac))`.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

/-- The quadratic section kernel in the affine coordinate `N`. -/
noncomputable def i4P2NClosed (a c N : ℝ) : ℝ :=
  if a * c < N * (a + c) then
    ((N + (1 - a - c)) * (N - a * c) * N)⁻¹ *
      i4P2SectionValue (log (N * (N - a * c))) ((N - a * c) / (N + (1 - a - c)))
        (max 0 (1 - N / c)) (min 1 (N / a))
  else 0

/-- Interior support and the positive affine denominators. -/
theorem i4P2N_pos {a c N : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) (hN : a * c < N * (a + c)) :
    0 < N ∧ 0 < N - a * c ∧ 0 < N + (1 - a - c) := by
  have hn := pos_of_mul_pos_left ((mul_pos ha hc).trans hN) (add_nonneg ha.le hc.le)
  exact ⟨hn, sub_pos.mpr (hN.trans (mul_lt_of_lt_one_right hn hac)), by linarith⟩

/-- The Jacobian-weighted affine kernel at the original chart point. -/
theorem i4P2TauClosed_eq_n_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) (τ : ℝ) :
    i4P2TauClosed a c τ = (1 - a) * i4P2NClosed a c (c + (1 - a) * τ) := by
  let k := 1 - a
  let N := c + k * τ
  let b := 1 - a - c
  have hk : 0 < k := by dsimp [k]; linarith
  have es : N * (a + c) - a * c = k * (a + c) * τ + c ^ 2 := by dsimp [N]; ring
  have eA : N + b = k * (1 + τ) := by dsimp [N, b, k]; ring
  have eB : N - a * c = k * (c + τ) := by dsimp [N, k]; ring
  have elo : 1 - N / c = -(k * τ / c) := by
    dsimp [N]
    field_simp
    ring
  have eL : (if 0 ≤ τ then 0 else -(k * τ / c)) = max 0 (1 - N / c) := by
    rw [elo]
    by_cases h : 0 ≤ τ
    · rw [ite_eq_left h, max_eq_left]
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg hk.le h) hc.le)
    · rw [ite_eq_right h, max_eq_right]
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hk.le (le_of_not_ge h)) hc.le)
  have eH : (if 0 < a - c - k * τ then N / a else 1) = min 1 (N / a) := by
    by_cases h : 0 < a - c - k * τ
    · rw [ite_eq_left h, min_eq_right ((div_le_one ha).mpr (by dsimp [N]; linarith))]
    · rw [ite_eq_right h, min_eq_left ((one_le_div ha).mpr (by dsimp [N]; linarith))]
  unfold i4P2TauClosed i4P2NClosed
  change (if 0 < k * (a + c) * τ + c ^ 2 then
    ((1 + τ) * (c + τ) * k * N)⁻¹ *
      i4P2SectionValue (log (k * N * (c + τ))) ((c + τ) / (1 + τ))
        (if 0 ≤ τ then 0 else -(k * τ / c))
        (if 0 < a - c - k * τ then N / a else 1) else 0) =
    k * (if a * c < N * (a + c) then
      ((N + b) * (N - a * c) * N)⁻¹ *
        i4P2SectionValue (log (N * (N - a * c))) ((N - a * c) / (N + b))
          (max 0 (1 - N / c)) (min 1 (N / a)) else 0)
  simp only [← es, sub_pos] at eH ⊢
  by_cases hn : a * c < N * (a + c)
  · obtain ⟨hN, hB, hA⟩ := i4P2N_pos ha hc hac hn
    have hτ : 0 < 1 + τ := pos_of_mul_pos_right (eA ▸ hA) hk.le
    have hcτ : 0 < c + τ := pos_of_mul_pos_right (eB ▸ hB) hk.le
    have eR : (N - a * c) / (N + b) = (c + τ) / (1 + τ) := by
      rw [eA, eB, mul_div_mul_left _ _ hk.ne']
    have eLog : N * (N - a * c) = k * N * (c + τ) := by rw [eB]; ring
    rw [ite_eq_left hn, ite_eq_left hn, eL, eH, eR, eLog, eA, eB, ← mul_assoc]
    congr 1
    field_simp
  · rw [ite_eq_right hn, ite_eq_right hn, mul_zero]

/-- Integrating the closed kernel in the new affine coordinate. -/
theorem i4P2_integral_n_closed {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) :
    (∫ τ, i4P2TauClosed a c τ) = ∫ N, i4P2NClosed a c N := by
  have hk : 0 < 1 - a := by linarith
  simp_rw [i4P2TauClosed_eq_n_mul ha hc hac]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun x => i4P2NClosed a c (c + x)),
    abs_of_pos (inv_pos.mpr hk), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  exact integral_add_left_eq_self (i4P2NClosed a c) c

/-- The affine kernel integrated on the positive electron-parameter triangle. -/
theorem i4P2_NClosed :
    IntegrableOn (fun q : ℝ × ℝ =>
      ∫ N, i4P2NClosed q.1 (1 - q.1 - q.2) N) i4STri ∧
    iteratedDeriv 2 i4PInt 0 =
      ((∫ q in i4STri, ∫ N, i4P2NClosed q.1 (1 - q.1 - q.2) N : ℝ) : ℂ) := by
  obtain ⟨_, hI, hE⟩ := i4P2_TauClosed
  have he : (fun q : ℝ × ℝ => ∫ τ, i4P2TauClosed q.1 (1 - q.1 - q.2) τ) =ᵐ[
      volume.restrict i4STri] fun q => ∫ N, i4P2NClosed q.1 (1 - q.1 - q.2) N := by
    filter_upwards [ae_restrict_mem measurableSet_i4STri] with q hq
    obtain ⟨ha, hb, hab⟩ := hq
    exact i4P2_integral_n_closed ha (by linarith) (by linarith)
  exact ⟨hI.congr_fun_ae he, hE.trans (congrArg Complex.ofReal (integral_congr_ae he))⟩

end QED.ThreeLoopE

end
