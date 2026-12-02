/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLRegular
public import QED.ThreeLoopD.SetDMastersI12RHighSBadEndpointBound
import QED.Polylog.ExtraIntegrals
import QED.Polylog.HPLLowWeight

/-!
# Set (d), master I₁₂: right-endpoint regularization of HPLs

Subtracting the endpoint value of an HPL with a nonsingular first
letter gives a square-root error. This error permits replacement of
the regular coefficients in the shuffle expansion even in the
presence of a finite power of the logarithm.
-/

public section

open Set Real Filter
open scoped Topology

namespace QED.ThreeLoopD

open QED.Polylog QED.Polylog.HPL Letter

/-- A positive-power error still vanishes when multiplied by a log power. -/
theorem i12HSBad_weighted_of_power_bound {f : ℝ → ℝ} {a C T : ℝ}
    (ha : 0 < a) (hT : 0 < T) (k : ℕ)
    (hb : ∀ t ∈ Ioo (0 : ℝ) T, |f t| ≤ C * t ^ a) :
    Tendsto (fun t => (-log t) ^ k * f t) (𝓝[>] 0) (𝓝 0) := by
  have ht := (i12HSBad_tendsto_rpow_mul_logpow a ha k).norm.const_mul C
  have h0 : Tendsto (fun t : ℝ => C * ‖t ^ a * log t ^ k‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using ht
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  simp only [norm_mul, norm_pow, norm_neg, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  calc
    _ ≤ |log t| ^ k * (C * t ^ a) := mul_le_mul_of_nonneg_left (hb t ht) (by positivity)
    _ = _ := by ring

/-- A regular first letter gives a square-root rate at the right endpoint. -/
theorem i12HSBad_hpl_right_error (w : List Letter) (hw : w.head? ≠ some one) :
    ∃ C ≥ 0, ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      |hpl w (1 - t) - hpl w 1| ≤ C * t ^ (1 / 2 : ℝ) := by
  cases w with
  | nil => exact ⟨0, le_rfl, fun t _ => by simp⟩
  | cons a w =>
    have ha : a ≠ one := by simpa using hw
    obtain ⟨C, hC, hCw⟩ := abs_hpl_le_one_sub_rpow w (ε := 1 / 2) (by norm_num)
    have hpos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : 1 - t ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h0 : Tendsto (fun t => hpl (a :: w) (1 - t) - hpl (a :: w) 1) (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self, Function.comp_apply] using
        ((tendsto_hpl_one ha w).comp tendsto_one_sub_nhdsGT_zero).sub_const (hpl (a :: w) 1)
    have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
        HasDerivAt (fun t => hpl (a :: w) (1 - t) - hpl (a :: w) 1)
          (-(a.kernel (1 - t) * hpl w (1 - t))) t := by
      simpa only [Function.comp_apply, mul_neg_one] using
        ((hasDerivAt_hpl_cons a w (hpos t ht)).comp t ((hasDerivAt_id' t).const_sub 1)).sub_const
          (hpl (a :: w) 1)
    have hb (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
        |-(a.kernel (1 - t) * hpl w (1 - t))| ≤ (2 * C) * t ^ ((1 / 2 : ℝ) - 1) := by
      have hk : |a.kernel (1 - t)| ≤ 2 := by
        cases a with
        | one => exact (ha rfl).elim
        | zero =>
          rw [kernel_zero, abs_of_nonneg (by positivity [(hpos t ht).1])]
          rw [← one_div]
          exact (div_le_iff₀ (hpos t ht).1).2 (by linarith [ht.2])
        | negOne =>
          have hp : 0 < 1 + (1 - t) := by linarith [ht.2]
          rw [kernel_negOne, abs_of_nonneg (inv_nonneg.mpr hp.le)]
          rw [← one_div]
          exact (div_le_iff₀ hp).2 (by linarith [ht.2])
      have hw := hCw (1 - t) ⟨by linarith [ht.2], (hpos t ht).2⟩
      rw [sub_sub_cancel] at hw
      rw [abs_neg, abs_mul, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, mul_assoc]
      exact mul_le_mul hk hw (abs_nonneg _) (by norm_num)
    exact ⟨2 * C / (1 / 2 : ℝ), by positivity, fun t ht =>
      i12HSBad_rpow_error_of_deriv (by norm_num) hd hb h0 ht⟩

/-- The HPL obtained by freezing the coefficients in the right-endpoint shuffle expansion. -/
@[expose] noncomputable def i12HSBadHplRightPoly (w : List Letter) (x : ℝ) : ℝ :=
  evalExp (hpl [one] x) (hpl · 1) (regExpandWord w)

/-- The difference between the HPL and its right-endpoint polynomial tends to zero. -/
theorem i12HSBad_hpl_right_poly_error (w : List Letter) :
    Tendsto (fun x => hpl w x - i12HSBadHplRightPoly w x) (𝓝[<] 1) (𝓝 0) := by
  have h (u : List Letter) (hu : u.head? ≠ some one) (k : ℕ) :
      Tendsto (fun x => hpl [one] x ^ k * (hpl u x - hpl u 1)) (𝓝[<] 1) (𝓝 0) := by
    obtain ⟨C, -, hC⟩ := i12HSBad_hpl_right_error u hu
    have H := (i12HSBad_weighted_of_power_bound (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) k hC).comp tendsto_one_sub_nhdsLT_one
    apply H.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    dsimp only [Function.comp_apply]
    rw [sub_sub_cancel, hpl_one hx]
  have hL : Tendsto (fun x =>
      ((regExpandWord w).map fun t =>
        (t.1 : ℝ) * (hpl [one] x ^ t.2.1 * (hpl t.2.2 x - hpl t.2.2 1))).sum)
      (𝓝[<] 1) (𝓝 0) := by
    have hz (L : List (ℚ × ℕ × List Letter)) : (L.map (fun _ => (0 : ℝ))).sum = 0 := by
      induction L <;> simp [*]
    rw [← hz (regExpandWord w)]
    exact tendsto_list_sum (regExpandWord w) fun t ht => by
      simpa only [mul_zero] using
        (h t.2.2 (head_ne_one_of_mem_regExpandWord w ht) t.2.1).const_mul (t.1 : ℝ)
  apply hL.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [hpl_eq_regExpand w hx, i12HSBadHplRightPoly]
  generalize regExpandWord w = L
  induction L with
  | nil => simp [evalExp]
  | cons t ts ih =>
    simp only [evalExp, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

end QED.ThreeLoopD
