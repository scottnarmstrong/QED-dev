/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Packed

/-!
# Soundness of truncated multiplication

The truncated product has the residue and coefficient bound computed by the grid.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.P2

open Polynomial
open QED.Algebra.RowCert (Pol2 co ev py)
open QED.Algebra.RatCert (Bd Fac)
open QED.Algebra.RatCert.Replay
open Finset

/-- Expand in the h variable and extract the z coefficient in each term. -/
private theorem p2_co_mul (u v : Pol2) (i j : ℕ) :
    co (u * v) i j =
      ∑ p ∈ antidiagonal j, (u.coeff p.1 * v.coeff p.2).coeff i := by
  rw [co, Polynomial.coeff_mul, finsetSum_coeff]

/-- The first z length bounds the number of possibly nonzero terms in one strip product. -/
private theorem p2_strip_abs_left {u v : Pol2} {A B a b q : ℕ}
    (hu : Bd u A a q) (hv : Bd v B b q) (i r s : ℕ) :
    |(u.coeff r * v.coeff s).coeff i| ≤ (a : ℤ) * (A : ℤ) * (B : ℤ) := by
  let f (k : ℕ) := co u k r * co v (i - k) s
  have hcoeff : (u.coeff r * v.coeff s).coeff i = ∑ k ∈ range (i + 1), f k := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  have hcut : ∑ k ∈ range (min (i + 1) a), f k = ∑ k ∈ range (i + 1), f k := by
    refine sum_subset (range_mono (min_le_left _ _)) fun k hk hout => ?_
    have hki := mem_range.mp hk
    have hka : a ≤ k := by
      by_contra h
      exact hout (mem_range.mpr (lt_min hki (by omega)))
    simp only [f, hu.degx k r hka, zero_mul]
  calc
    |(u.coeff r * v.coeff s).coeff i| =
        |∑ k ∈ range (min (i + 1) a), f k| := by rw [hcoeff, ← hcut]
    _ ≤ ∑ k ∈ range (min (i + 1) a), |f k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range (min (i + 1) a), (A : ℤ) * (B : ℤ) := by
      refine sum_le_sum fun k _ => ?_
      rw [show f k = co u k r * co v (i - k) s from rfl, abs_mul]
      exact mul_le_mul (hu.abs k r) (hv.abs (i - k) s) (abs_nonneg _) (Int.natCast_nonneg _)
    _ = (↑(min (i + 1) a) : ℤ) * ((A : ℤ) * (B : ℤ)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (a : ℤ) * (A : ℤ) * (B : ℤ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right (i + 1) a)
        (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

private theorem p2_co_mul_abs {u v : Pol2} {A B a b q : ℕ}
    (hu : Bd u A a q) (hv : Bd v B b q) (i j : ℕ) (hj : j < q) :
    |co (u * v) i j| ≤ ((q * min a b * A * B : ℕ) : ℤ) := by
  have hstrip (r s : ℕ) :
      |(u.coeff r * v.coeff s).coeff i| ≤ (↑(min a b) : ℤ) * (A : ℤ) * (B : ℤ) := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      exact p2_strip_abs_left hu hv i r s
    · rw [min_eq_right hba, mul_comm (u.coeff r), mul_assoc, mul_comm (A : ℤ), ← mul_assoc]
      exact p2_strip_abs_left hv hu i s r
  let C : ℤ := (↑(min a b) : ℤ) * (A : ℤ) * (B : ℤ)
  rw [p2_co_mul]
  calc
    _ ≤ ∑ p ∈ antidiagonal j, |(u.coeff p.1 * v.coeff p.2).coeff i| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ antidiagonal j, C := sum_le_sum fun p _ => hstrip p.1 p.2
    _ = (↑(j + 1 : ℕ) : ℤ) * C := by
      rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    _ ≤ ((q * min a b * A * B : ℕ) : ℤ) := by
      have hn : (0 : ℤ) ≤ C := by dsimp [C]; positivity
      have hcount : (↑(j + 1 : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast hj
      simpa only [C, Nat.cast_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hcount hn

private theorem p2_co_mul_z_eq_zero {u v : Pol2} {A B a b q : ℕ}
    (hu : Bd u A a q) (hv : Bd v B b q) (i j : ℕ) (hi : a + b - 1 ≤ i) :
    co (u * v) i j = 0 := by
  rw [p2_co_mul]
  refine sum_eq_zero fun p _ => ?_
  rw [Polynomial.coeff_mul]
  refine sum_eq_zero fun k hk => ?_
  have hk' : k.1 + k.2 = i := Finset.mem_antidiagonal.mp hk
  change co u k.1 p.1 * co v k.2 p.2 = 0
  -- If either z length is zero, that input has no in-range coefficients.
  by_cases ha : a ≤ k.1
  · rw [hu.degx _ _ ha, zero_mul]
  · rw [hv.degx _ _ (show b ≤ k.2 by omega), mul_zero]

/-- The residue product reads the polynomial product through the first q strips. -/
theorem mul_reads {g : Grid} {a b : Code} {x y : Pol2} (ha : Reads g a x)
    (hb : Reads g b y) : Reads g (Code.mul g a b) (x * y) := by
  intro hq h
  obtain ⟨haok, hbok⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨u, hu, bu, eu⟩ := ha hq haok
  obtain ⟨v, hv, bv, ev'⟩ := hb hq hbok
  refine low_reads (t := u * v) (dvd_mul_sub_mul hu hv) ?_ ?_ ?_ hq h
  · have hprod := dvd_mul_sub_mul eu ev'
    simpa only [Code.mul, Grid.eval, map_mul, Nat.cast_mul, sub_add_sub_cancel] using
      dvd_add hprod (g.low_dvd (a.x * b.x))
  · exact p2_co_mul_abs bu bv
  · exact fun i j _ hi => p2_co_mul_z_eq_zero bu bv i j hi

end QED.FourLoop.GroupV.Path.FormC.P2

end
