/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplRight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (d), master I₁₂: endpoint limits of the logarithmic residues

Each pole residue of the face primitive is a polynomial in the
three elementary logarithms. After shifting the finite logarithms
by their endpoint values, only their linear terms can contribute.
-/

public section

open Set Real Filter
open scoped Topology

namespace QED.ThreeLoopD

private theorem i12HSBad_log_linear_bound {c t : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    |log (1 - c * t) + c * t| ≤ 2 * t ^ 2 := by
  have hp := mul_nonneg hc ht.1.le
  have hp₁ : c * t ≤ t := mul_le_of_le_one_left ht.1.le hc₁
  have hs : |c * t| < 1 := by rw [abs_of_nonneg hp]; linarith [ht.2]
  have h := Real.abs_log_sub_add_sum_range_le hs 1
  simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one] at h
  rw [add_comm, abs_of_nonneg hp] at h
  have hd : 1 - c * t ≥ 1 / 2 := by linarith [ht.2]
  change |log (1 - c * t) + c * t| ≤ (c * t) ^ 2 / (1 - c * t) at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1 - c * t)).2 ?_)
  have hq := pow_le_pow_left₀ hp hp₁ 2
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 / 2 - c * t by linarith)]

private theorem i12HSBad_log_bound {c t : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    |log (1 - c * t)| ≤ 2 * t := by
  have hp := mul_nonneg hc ht.1.le
  have hp₁ : c * t ≤ t := mul_le_of_le_one_left ht.1.le hc₁
  have hq := i12HSBad_log_linear_bound hc hc₁ ht
  calc
    _ ≤ |log (1 - c * t) + c * t| + |c * t| := by
      convert abs_sub (log (1 - c * t) + c * t) (c * t) using 1
      rw [add_sub_cancel_right]
    _ ≤ 2 * t := by
      rw [abs_of_nonneg hp]
      linarith [mul_nonneg (show 0 ≤ 1 - 2 * t by linarith [ht.2]) ht.1.le]

private theorem i12HSBad_pole_monomial_bound {f g : ℝ} {i j : ℕ} (h : 2 ≤ i + j)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) (hf : |f| ≤ 2 * t) (hg : |g| ≤ 2 * t) :
    |f ^ i * g ^ j / t| ≤ (2 : ℝ) ^ (i + j) * t := by
  have ht₁ : t ≤ 1 := by linarith [ht.2]
  rw [abs_div, abs_of_pos ht.1, abs_mul, abs_pow, abs_pow]
  apply (div_le_iff₀ ht.1).2
  calc
    _ ≤ (2 * t) ^ i * (2 * t) ^ j :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hf _)
        (pow_le_pow_left₀ (abs_nonneg _) hg _) (by positivity) (by positivity [ht.1])
    _ = (2 : ℝ) ^ (i + j) * t ^ (i + j) := by rw [← pow_add, mul_pow]
    _ ≤ _ := by
      simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.1.le ht₁ h) (by positivity : 0 ≤ (2 : ℝ) ^ (i + j))

/-- The left pole monomials have at least two factors vanishing at zero. -/
theorem i12HSBad_face_left_pole_monomial (i j k : ℕ) (h : 2 ≤ i + j) :
    Tendsto (fun t =>
      log t ^ k * (log (1 + t) ^ i * (-log (1 - t)) ^ j / t)) (𝓝[>] 0) (𝓝 0) := by
  have H := i12HSBad_weighted_of_power_bound (a := 1) (T := 1 / 2) (C := 2 ^ (i + j))
    (f := fun t => log (1 + t) ^ i * (-log (1 - t)) ^ j / t)
    (by norm_num) (by norm_num) k
    (fun t ht => by
      rw [Real.rpow_one]
      have hB : |log (1 + t)| ≤ 2 * t := by
        rw [abs_of_nonneg (log_nonneg (by linarith [ht.1]))]
        linarith [ht.1, log_le_sub_one_of_pos (show 0 < 1 + t by linarith [ht.1])]
      have hD : |-log (1 - t)| ≤ 2 * t := by
        simpa only [abs_neg, one_mul] using
          i12HSBad_log_bound (c := 1) zero_le_one le_rfl ht
      exact i12HSBad_pole_monomial_bound h ht hB hD)
  have hc := H.const_mul ((-1 : ℝ) ^ k)
  rw [mul_zero] at hc
  apply hc.congr
  intro t
  rw [← mul_assoc, ← mul_pow]
  simp

/-- Linear coefficient of a normalized monomial of the two regular logarithms. -/
@[expose] noncomputable def i12HSBadFacePoleLinear (c d : ℝ) (i j : ℕ) : ℝ :=
  if i = 1 ∧ j = 0 then -c else if i = 0 ∧ j = 1 then -d else 0

/-- After division by the distance to the endpoint, the higher-order
logarithmic monomials vanish and the two linear ones have explicit limits. -/
theorem i12HSBad_face_right_pole_monomial {c d : ℝ}
    (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hd : 0 ≤ d) (hd₁ : d ≤ 1) (i j k : ℕ)
    (h : 0 < i + j) :
    Tendsto (fun t => (-log t) ^ k *
      (log (1 - c * t) ^ i * log (1 - d * t) ^ j / t -
        i12HSBadFacePoleLinear c d i j)) (𝓝[>] 0) (𝓝 0) := by
  have hs (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) {t : ℝ}
      (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : |log (1 - a * t) / t + a| ≤ 2 * t := by
    rw [show log (1 - a * t) / t + a = (log (1 - a * t) + a * t) / t by
      field_simp [ht.1.ne']]
    rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
    simpa only [pow_two, mul_assoc] using i12HSBad_log_linear_bound ha ha₁ ht
  by_cases h₁ : i + j = 1
  · have hh : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [pow_one, pow_zero, mul_one, i12HSBadFacePoleLinear, and_self, ite_true,
        sub_neg_eq_add]
      exact i12HSBad_weighted_of_power_bound (a := 1) (T := 1 / 2) (C := 2)
        (by norm_num) (by norm_num) k fun t ht => by simpa using hs c hc hc₁ ht
    · simp only [pow_one, pow_zero, one_mul, i12HSBadFacePoleLinear, Nat.zero_ne_one,
        false_and, ite_false, and_self, ite_true, sub_neg_eq_add]
      exact i12HSBad_weighted_of_power_bound (a := 1) (T := 1 / 2) (C := 2)
        (by norm_num) (by norm_num) k fun t ht => by simpa using hs d hd hd₁ ht
  · have ha : ¬(i = 1 ∧ j = 0) := by omega
    have hb : ¬(i = 0 ∧ j = 1) := by omega
    simp only [i12HSBadFacePoleLinear, ha, hb, ite_false, sub_zero]
    exact i12HSBad_weighted_of_power_bound (a := 1) (T := 1 / 2) (C := 2 ^ (i + j))
      (by norm_num) (by norm_num) k fun t ht => by
        rw [Real.rpow_one]
        exact i12HSBad_pole_monomial_bound (by omega) ht
          (i12HSBad_log_bound hc hc₁ ht) (i12HSBad_log_bound hd hd₁ ht)

end QED.ThreeLoopD
