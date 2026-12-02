/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

/-!
# Set (d), master I₁₂: determining analytic coefficients on the positive ray

If an analytic function has a finite polynomial estimate for positive
real regulators, each coefficient in that estimate is its Taylor
coefficient at zero.
-/

public section

open Set Filter Complex
open scoped Topology

namespace QED.ThreeLoopD

private theorem i12HSBad_polynomial_unique (n : ℕ) {a b : ℕ → ℂ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
      ‖∑ j ∈ Finset.range n, (e : ℂ) ^ j * (a j - b j)‖ ≤ C * e ^ n) :
    ∀ j < n, a j = b j := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := h
    let d := a n - b n
    have hs (e : ℝ) :
        (∑ j ∈ Finset.range (n + 1), (e : ℂ) ^ j * (a j - b j)) =
          (∑ j ∈ Finset.range n, (e : ℂ) ^ j * (a j - b j)) + (e : ℂ) ^ n * d :=
      Finset.sum_range_succ _ _
    have hl := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)
    have hlow : ∀ j < n, a j = b j := ih ⟨C + ‖d‖, by positivity, by
      filter_upwards [h, hl] with e he he₁
      rw [hs] at he
      let S := ∑ j ∈ Finset.range n, (e : ℂ) ^ j * (a j - b j)
      change ‖S‖ ≤ _
      calc
        ‖S‖ = ‖(S + (e : ℂ) ^ n * d) - (e : ℂ) ^ n * d‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖S + (e : ℂ) ^ n * d‖ + ‖(e : ℂ) ^ n * d‖ := norm_sub_le _ _
        _ ≤ C * e ^ (n + 1) + e ^ n * ‖d‖ := by
          rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg he₁.1.le]
          exact add_le_add_left he _
        _ ≤ (C + ‖d‖) * e ^ n := by
          rw [pow_succ, add_mul, mul_comm ‖d‖]
          rw [← mul_assoc]
          exact add_le_add_left (mul_le_of_le_one_right (by positivity [he₁.1]) he₁.2.le) _⟩
    have hu : ∀ᶠ e : ℝ in 𝓝[>] 0, ‖d‖ ≤ C * e := by
      filter_upwards [h, hl] with e he he₁
      rw [hs, Finset.sum_eq_zero (fun j hj => by
        rw [hlow j (Finset.mem_range.mp hj), sub_self, mul_zero]), zero_add,
        norm_mul, norm_pow, norm_real, Real.norm_of_nonneg he₁.1.le, pow_succ] at he
      apply le_of_mul_le_mul_left _ (pow_pos he₁.1 n)
      calc
        e ^ n * ‖d‖ ≤ C * (e ^ n * e) := he
        _ = e ^ n * (C * e) := by ring
    have hlim : Tendsto (fun e : ℝ => C * e) (𝓝[>] 0) (𝓝 0) := by
      have hh : ContinuousAt (fun e : ℝ => C * e) 0 := by fun_prop
      simpa only [mul_zero] using hh.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hd : d = 0 := norm_le_zero_iff.mp (ge_of_tendsto hlim hu)
    intro j hj
    by_cases hjn : j < n
    · exact hlow j hjn
    · have hje : j = n := by omega
      exact hje.symm ▸ sub_eq_zero.mp hd

/-- A positive-ray estimate uniquely identifies the Taylor coefficients. -/
theorem i12HSBad_taylor_of_positive_bound {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (n : ℕ) (a : ℕ → ℂ) (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
      ‖f (e : ℂ) - ∑ j ∈ Finset.range n, (e : ℂ) ^ j * a j‖ ≤ C * e ^ n) :
    ∀ j < n, iteratedDeriv j f 0 = (j.factorial : ℂ) * a j := by
  let b (j : ℕ) := iteratedDeriv j f 0 / (j.factorial : ℂ)
  obtain ⟨R, hR, hEq⟩ := hf.exists_eventuallyEq_sum_add_pow_mul n
  obtain ⟨C, hC, h⟩ := h
  have ht : Tendsto (fun e : ℝ => (e : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ofReal_zero] using (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hb : ∀ᶠ e : ℝ in 𝓝[>] 0, ‖R (e : ℂ)‖ ≤ ‖R 0‖ + 1 := by
    have hlim := (hR.continuousAt.tendsto.comp ht).norm
    exact (hlim.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ he => le_of_lt he
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hm : ∀ j < n, b j = a j := i12HSBad_polynomial_unique n ⟨C + (‖R 0‖ + 1),
    by positivity, by
      filter_upwards [h, ht.eventually hEq, hb, hpos] with e he heq hb hp
      have hEq' : f (e : ℂ) =
          (∑ j ∈ Finset.range n, (e : ℂ) ^ j * b j) + (e : ℂ) ^ n * R (e : ℂ) := by
        simpa only [smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, b] using heq
      rw [hEq'] at he
      simp only [mul_sub]
      calc
        _ = ‖((∑ j ∈ Finset.range n, (e : ℂ) ^ j * b j) +
              (e : ℂ) ^ n * R (e : ℂ) - ∑ j ∈ Finset.range n, (e : ℂ) ^ j * a j) -
                (e : ℂ) ^ n * R (e : ℂ)‖ := by
          congr 1
          rw [Finset.sum_sub_distrib]
          ring
        _ ≤ _ := (norm_sub_le _ _).trans (by
          rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hp.le, add_mul,
            mul_comm (‖R 0‖ + 1)]
          exact add_le_add he (mul_le_mul_of_nonneg_left hb (pow_nonneg hp.le _)))⟩
  intro j hj
  rw [← hm j hj]
  dsimp only [b]
  have hn : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hn]

end QED.ThreeLoopD
