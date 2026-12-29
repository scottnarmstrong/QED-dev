/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Bounded
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Relations in lanes

Several relations of polynomials in two variables, with the same coefficients, stand beside each
other in one integer: the relation `t` begins at the power `h t` of the second variable. If the
value of the sum is a multiple of a number that is at least as large as the whole box, then all the
relations hold.
-/

@[expose] public section

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 co ev)

namespace QED.Algebra.RatCert

/-- Multiplication by `y ^ n` keeps the coefficient bound and raises the degree in `y` by `n`. -/
theorem Bd.pyPow {f : Pol2} {B s t : ℕ} (h : Bd f B s t) (n : ℕ) :
    Bd (RowCert.py ^ n * f) B s (t + n) := by
  simpa using Fac.py.pow n h

/-- Lanes do not overlap. -/
theorem co_lanes {R : ℕ → Pol2} {B s h : ℕ} (hR : ∀ t, Bd (R t) B s h) (i : ℕ) {j : ℕ} (hj : j < h)
    (n t : ℕ) : co (∑ u ∈ range n, RowCert.py ^ (h * u) * R u) i (j + h * t) =
      if t < n then co (R t) i j else 0 := by
  have hpow (m : ℕ) (f : Pol2) (k : ℕ) :
      co (RowCert.py ^ m * f) i k = if m ≤ k then co f i (k - m) else 0 := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, RowCert.co_py_mul]
      split_ifs with h1 h2 h2
      · omega
      · rfl
      · rw [ih, ite_eq_left (by omega)]; congr 1; omega
      · rw [ih, ite_eq_right (by omega)]
  have hsum (S : Finset ℕ) (F : ℕ → Pol2) (k : ℕ) :
      co (∑ u ∈ S, F u) i k = ∑ u ∈ S, co (F u) i k := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [RowCert.co_zero]
    | insert a S ha ih => rw [sum_insert ha, sum_insert ha, RowCert.co_add, ih]
  rw [hsum]
  have h1 (u : ℕ) :
      co (RowCert.py ^ (h * u) * R u) i (j + h * t) = if u = t then co (R t) i j else 0 := by
    rw [hpow]
    rcases lt_trichotomy u t with h2 | rfl | h2
    · have h3 : h * u + h ≤ h * t := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
      rw [ite_eq_left (by omega), ite_eq_right h2.ne]
      exact (hR u).degy _ _ (by omega)
    · rw [ite_eq_left (by omega), ite_eq_left rfl]; congr 1; omega
    · have h3 : h * t + h ≤ h * u := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
      rw [ite_eq_right (by omega), ite_eq_right h2.ne']
  simp only [h1, sum_ite_eq', mem_range]

/-- A polynomial with small coefficients is zero if its value is a multiple of a large number. -/
theorem eq_zero_of_eq_mul {f : Pol2} {B w s t : ℕ} (h : Bd f B s t) (hB : 2 * B < 2 ^ w) {b k : ℤ}
    (hb : 2 ^ (w * s * t) ≤ b) (h0 : ev ((2 : ℤ) ^ w) (2 ^ (w * s)) f = b * k) : f = 0 := by
  have hB' : 2 * (B : ℤ) ≤ 2 ^ w - 1 := by
    have : 2 * (B : ℤ) < 2 ^ w := by exact_mod_cast hB
    omega
  have h1 (j : ℕ) := digits (b := 2 ^ w) (by positivity) (fun i => co f i j) s
    fun i _ => by have := h.abs i j; omega
  have h2 := digits (b := 2 ^ (w * s)) (by positivity)
    (fun j => ∑ i ∈ range s, co f i j * ((2 : ℤ) ^ w) ^ i) t fun j _ => by
      have := (h1 j).1
      rwa [← pow_mul] at this
  have h3 := ev_eq_sum ((2 : ℤ) ^ w) (2 ^ (w * s)) h
  simp only [Int.cast_id] at h3
  rw [h3] at h0
  have h4 : k = 0 := by
    by_contra hk
    have h5 := h2.1
    rw [h0, abs_mul, ← pow_mul] at h5
    have h6 : 1 ≤ |k| := Int.one_le_abs hk
    have h7 : (0 : ℤ) < 2 ^ (w * s * t) := by positivity
    have h8 : b ≤ |b| * |k| := (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg b) h6)
    omega
  rw [h4, mul_zero] at h0
  ext j i
  change co f i j = 0
  by_cases hj : j < t
  · by_cases hi : i < s
    · exact (h1 j).2 (h2.2 h0 j hj) i hi
    · exact h.degx i j (not_lt.1 hi)
  · exact h.degy i j (not_lt.1 hj)

/-- **Relations in lanes.** `c l` are the coefficients with norms `q l`, `N l t` the values in the
lane `t`. -/
theorem lanes_eq_zero {τ : Type*} (S : Finset τ) {c : τ → Pol2} {q : τ → ℕ} {N : τ → ℕ → Pol2}
    {H w nz nh zm em ts dz de : ℕ} (hc : ∀ l ∈ S, Fac (c l) (q l) dz de)
    (hN : ∀ l ∈ S, ∀ t, Bd (N l t) H zm em)
    (hq : 2 * ((∑ l ∈ S, q l) * H) < 2 ^ w) (hz : zm + dz ≤ nz) (he : em + de ≤ nh) {b k : ℤ}
    (hb : 2 ^ (w * nz * nh * ts) ≤ b)
    (h0 : ∑ l ∈ S, ev ((2 : ℤ) ^ w) (2 ^ (w * nz)) (c l) *
      ∑ t ∈ range ts, ev ((2 : ℤ) ^ w) (2 ^ (w * nz)) (N l t) * 2 ^ (w * nz * nh * t) = b * k) :
    ∀ t < ts, ∑ l ∈ S, c l * N l t = 0 := by
  have hR (t : ℕ) : Bd (∑ l ∈ S, c l * N l t) ((∑ l ∈ S, q l) * H) nz nh := by
    rw [sum_mul]
    exact Bd.sum S fun l hl => (hc l hl (hN l hl t)).mono le_rfl hz he
  rcases Nat.eq_zero_or_pos nh with h0' | hpos
  · intro t _
    ext j i
    change co (∑ l ∈ S, c l * N l t) i j = 0
    exact (hR t).degy i j (h0' ▸ Nat.zero_le j)
  have hL : Bd (∑ t ∈ range ts, RowCert.py ^ (nh * t) * ∑ l ∈ S, c l * N l t)
      ((∑ l ∈ S, q l) * H) nz (nh * ts) := by
    refine ⟨fun i j => ?_, fun i j hi => ?_, fun i j hj => ?_⟩
    all_goals
      have h1 := co_lanes hR i (Nat.mod_lt j hpos) ts (j / nh)
      rw [Nat.mod_add_div] at h1
      rw [h1]
    · split_ifs
      · exact (hR _).abs _ _
      · rw [abs_zero]; exact Int.natCast_nonneg _
    · split_ifs
      · exact (hR _).degx _ _ hi
      · rfl
    · rw [ite_eq_right]
      rw [not_lt, Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
      exact hj
  have h1 := eq_zero_of_eq_mul hL hq (b := b) (by rw [← mul_assoc]; exact hb) (k := k) (by
    rw [← h0, map_sum]
    simp only [map_mul, map_pow, map_sum, RowCert.ev_py, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun t _ => ?_
    rw [← pow_mul, ← mul_assoc (w * nz)]
    ring)
  intro t ht
  ext j i
  change co (∑ l ∈ S, c l * N l t) i j = 0
  by_cases hj : j < nh
  · have h2 := co_lanes hR i hj ts t
    rw [h1, ite_eq_left ht] at h2
    exact h2.symm.trans (RowCert.co_zero _ _)
  · exact (hR t).degy i j (not_lt.1 hj)

end QED.Algebra.RatCert

end
