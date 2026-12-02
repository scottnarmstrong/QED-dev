/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! # Exponential majorants for sector powers -/

public section

namespace QED.ChainProof.SetDWard

/-- Multiplying bounds written in logarithmic coordinates adds their orders. -/
theorem sd_prod_exp_le {ι : Type*} (L : List ι) (f C h : ι → ℝ)
    (hC : ∀ i, 0 ≤ C i) (h0 : ∀ i ∈ L, 0 ≤ f i)
    (hle : ∀ i ∈ L, f i ≤ C i * Real.exp (h i)) :
    (L.map f).prod ≤ (L.map C).prod * Real.exp ((L.map h).sum) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    have hprod : 0 ≤ (L.map C).prod := List.prod_nonneg fun c hc => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      exact hC j
    calc
      _ ≤ (C i * Real.exp (h i)) * ((L.map C).prod * Real.exp ((L.map h).sum)) :=
        mul_le_mul (hle i (by simp))
          (ih (fun j hj => h0 j (List.mem_cons_of_mem _ hj))
            (fun j hj => hle j (List.mem_cons_of_mem _ hj)))
          (List.prod_nonneg fun c hc => by
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
            exact h0 j (List.mem_cons_of_mem _ hj))
          (mul_nonneg (hC i) (Real.exp_pos _).le)
      _ = _ := by ring

/-- Taking square roots halves the order of a positive exponential. -/
theorem sd_sqrt_exp_le {t C h : ℝ} (hC : 0 ≤ C) (ht : t ≤ C * Real.exp h) :
    Real.sqrt t ≤ Real.sqrt C * Real.exp (h / 2) := by
  have he : Real.sqrt (Real.exp h) = Real.exp (h / 2) := calc
    _ = Real.sqrt (Real.exp (h / 2) ^ 2) := by
      rw [pow_two, ← Real.exp_add, add_halves]
    _ = _ := Real.sqrt_sq (Real.exp_pos _).le
  exact (Real.sqrt_le_sqrt ht).trans_eq (by rw [Real.sqrt_mul hC, he])

/-- Divide an exponential upper estimate by two positive exponential lower
estimates with natural powers. -/
theorem sd_exp_div_pow_mul_pow_le {num U F CN CU CF h u f : ℝ}
    (hCN : 0 ≤ CN) (hCU : 0 < CU) (hCF : 0 < CF)
    (hn : num ≤ CN * Real.exp h) (hU : CU * Real.exp (-u) ≤ U)
    (hF : CF * Real.exp (-f) ≤ F) (a b : ℕ) :
    num / (U ^ a * F ^ b) ≤
      (CN / (CU ^ a * CF ^ b)) * Real.exp (h + (a : ℝ) * u + (b : ℝ) * f) := by
  have hu0 : 0 < CU * Real.exp (-u) := mul_pos hCU (Real.exp_pos _)
  have hf0 : 0 < CF * Real.exp (-f) := mul_pos hCF (Real.exp_pos _)
  have hden := mul_pos (pow_pos hu0 a) (pow_pos hf0 b)
  calc
    _ ≤ (CN * Real.exp h) / (U ^ a * F ^ b) :=
      div_le_div_of_nonneg_right hn
        (mul_nonneg (pow_nonneg (hu0.le.trans hU) _) (pow_nonneg (hf0.le.trans hF) _))
    _ ≤ (CN * Real.exp h) / ((CU * Real.exp (-u)) ^ a * (CF * Real.exp (-f)) ^ b) := by
      exact div_le_div_of_nonneg_left (mul_nonneg hCN (Real.exp_pos _).le) hden
        (mul_le_mul (pow_le_pow_left₀ hu0.le hU a) (pow_le_pow_left₀ hf0.le hF b)
          (pow_nonneg hf0.le _) (pow_nonneg (hu0.le.trans hU) _))
    _ = _ := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        Real.exp_add, Real.exp_add, mul_neg, mul_neg, Real.exp_neg, Real.exp_neg]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring

end QED.ChainProof.SetDWard

end
