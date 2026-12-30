/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.DecimalSum
import Mathlib.Data.Rat.Cast.Order

/-! # High precision bounds on the elementary constants -/

@[expose] public section

open Real Finset
open scoped Topology

namespace QED.Polylog

/-- The common integer scale for the series evaluations. -/
def decimalScale : ℤ := 10 ^ 116

/-- A rational interval encloses a real number when its endpoints bound that number. -/
def DecimalContains (lo hi : ℚ) (x : ℝ) : Prop := (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)

theorem DecimalContains.weaken {lo hi lo' hi' : ℚ} {x : ℝ}
    (h : DecimalContains lo hi x) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    DecimalContains lo' hi' x :=
  ⟨(Rat.cast_le.mpr hl).trans h.1, h.2.trans (Rat.cast_le.mpr hh)⟩

/-- The integer numerator in the power series of the half-argument polylogarithm. -/
def halfNum (_ : ℕ) : ℤ := 1

/-- The integer denominator in the power series of the half-argument polylogarithm. -/
def halfDen (k i : ℕ) : ℤ := 2 ^ (i + 1) * (i + 1 : ℤ) ^ k

/-- Scaled partial sum for the polylogarithm at one half. -/
def halfSum (k n : ℕ) : ℤ := scaledSum decimalScale halfNum (halfDen k) n

/-- The partial sum plus the geometric tail bounds the half-argument polylogarithm. -/
theorem half_interval (k n : ℕ) :
    DecimalContains (halfSum k n / (decimalScale : ℚ))
      ((halfSum k n + (n : ℤ)) / (decimalScale : ℚ) + 1 / (2 : ℚ) ^ n)
      (Li k (1 / 2)) := by
  have h := scaledSum_div_bounds decimalScale halfNum (halfDen k) n
    (by norm_num [decimalScale]) (fun i => by unfold halfDen; positivity)
  have hp := Li_mem_partial k n (x := 1 / 2) (by norm_num) (by norm_num)
  have hs : (∑ i ∈ range n, (halfNum i : ℝ) / (halfDen k i : ℤ)) =
      ∑ i ∈ range n, (1 / 2 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) ^ k := by
    apply sum_congr rfl
    intro i _
    push_cast [halfNum, halfDen]
    rw [div_pow, one_pow, div_div]
  rw [hs] at h
  have ht : (1 / 2 : ℝ) ^ (n + 1) / (((n : ℝ) + 1) ^ k * (1 - 1 / 2)) ≤
      1 / (2 : ℝ) ^ n := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ k := by positivity
    have hone : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      _ = (1 / (2 : ℝ) ^ n) / ((n : ℝ) + 1) ^ k := by
        rw [pow_succ, div_pow, one_pow]
        field_simp
        ring
      _ ≤ _ := div_le_self (by positivity) hone
  unfold DecimalContains
  push_cast
  change (halfSum k n : ℝ) / decimalScale ≤ _ ∧ _ ≤ _
  exact ⟨h.1.trans hp.1, hp.2.trans (add_le_add h.2 ht)⟩

/-- The integer numerator of an arctangent term at a reciprocal integer. -/
def atanNum (i : ℕ) : ℤ := (-1) ^ i

/-- The integer denominator of an arctangent term at a reciprocal integer. -/
def atanDen (d i : ℕ) : ℤ := (d : ℤ) ^ (2 * i + 1) * (2 * (i : ℤ) + 1)

/-- Scaled partial sum of the arctangent power series. -/
def atanSum (d n : ℕ) : ℤ := scaledSum decimalScale atanNum (atanDen d) n

/-- Even and odd partial sums enclose the arctangent of an inverse integer. -/
theorem atan_interval (d n : ℕ) (hd : 1 < d) :
    DecimalContains (atanSum d (2 * n) / (decimalScale : ℚ))
      ((atanSum d (2 * n + 1) + (2 * n + 1 : ℕ)) / (decimalScale : ℚ))
      (arctan (d : ℝ)⁻¹) := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hx : ‖(d : ℝ)⁻¹‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hd'
  have hseries := Real.hasSum_arctan hx
  let f : ℕ → ℝ := fun i => (d : ℝ)⁻¹ ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
  have hf : Antitone f := by
    intro i j hij
    dsimp [f]
    apply div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one (by positivity) (le_of_lt (inv_lt_one_of_one_lt₀ hd')) (by omega)
    · gcongr
  have ht : Filter.Tendsto (fun m => ∑ i ∈ range m, (-1 : ℝ) ^ i * f i)
      Filter.atTop (𝓝 (arctan (d : ℝ)⁻¹)) := by
    convert hseries.tendsto_sum_nat using 1
    ext m
    apply sum_congr rfl
    intro i _
    simp [f, mul_div_assoc, Nat.cast_add, Nat.cast_mul]
  have hb (m : ℕ) := scaledSum_div_bounds decimalScale atanNum (atanDen d) m
    (by norm_num [decimalScale]) (fun i => by
      have : (0 : ℤ) < d := by exact_mod_cast (show 0 < d by omega)
      unfold atanDen; positivity)
  have he (m : ℕ) : (∑ i ∈ range m, (atanNum i : ℝ) / (atanDen d i : ℤ)) =
      ∑ i ∈ range m, (-1 : ℝ) ^ i * f i := by
    apply sum_congr rfl
    intro i _
    push_cast [atanNum, atanDen]
    simp [f, inv_pow, div_eq_mul_inv, mul_comm]
  have hl := hb (2 * n)
  have hh := hb (2 * n + 1)
  rw [he] at hl hh
  unfold DecimalContains
  push_cast
  change (atanSum d (2 * n) : ℝ) / decimalScale ≤ _ ∧ _ ≤ _
  exact ⟨hl.1.trans (hf.alternating_series_le_tendsto ht n),
    (hf.tendsto_le_alternating_series ht n).trans (by push_cast at hh; exact hh.2)⟩

end QED.Polylog
