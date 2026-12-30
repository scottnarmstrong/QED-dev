/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Packed
import QED.Algebra.RatCert.LowestTerm
import Mathlib.Algebra.Ring.GeomSum

/-!
# Soundness of packed equality

Equality of bounded packed residues implies polynomial congruence at the grid depth.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.P4

open Polynomial
open QED.Algebra.RowCert (Pol2 co ev py)
open QED.Algebra.RatCert (Bd Fac)
open QED.Algebra.RatCert.Replay
open Finset

/-- Divisibility by one base per digit forces every sufficiently small signed digit to vanish. -/
private theorem signed_eq_zero_of_dvd {b : ℤ} (hb : 0 < b) {n : ℕ} {c : ℕ → ℤ}
    (hc : ∀ i < n, |c i| < b) (hd : b ^ n ∣ ∑ i ∈ range n, c i * b ^ i) :
    ∀ i < n, c i = 0 := by
  induction n generalizing c with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    have hsum : ∑ i ∈ range (n + 1), c i * b ^ i =
        c 0 + b * ∑ i ∈ range n, c (i + 1) * b ^ i := by
      rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by rw [pow_succ]; ac_rfl
    rw [hsum, pow_succ'] at hd
    have htail : b ∣ b * ∑ i ∈ range n, c (i + 1) * b ^ i := dvd_mul_right _ _
    have hfirst : c 0 = 0 := Int.eq_zero_of_abs_lt_dvd
      ((dvd_add_left htail).mp ((dvd_mul_right b (b ^ n)).trans hd)) (hc 0 n.succ_pos)
    rw [hfirst, zero_add] at hd
    intro i hi
    cases i with
    | zero => exact hfirst
    | succ i =>
      exact ih (fun k hk => hc (k + 1) (Nat.succ_lt_succ hk))
        ((mul_dvd_mul_iff_left hb.ne').mp hd) i (Nat.lt_of_succ_lt_succ hi)

/-- Digit bounds add with their place weights to at most one less than the next place. -/
private theorem abs_signed_sum_lt {b : ℤ} (hb : 0 < b) {n : ℕ} {c : ℕ → ℤ}
    (hc : ∀ i < n, |c i| < b) : |∑ i ∈ range n, c i * b ^ i| < b ^ n := by
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  calc
    ∑ i ∈ range n, |c i * b ^ i| ≤ ∑ i ∈ range n, b ^ i * (b - 1) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := hc i (mem_range.mp hi)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hb.le i), mul_comm (|c i|)]
      exact mul_le_mul_of_nonneg_left (by omega) (pow_nonneg hb.le i)
    _ = b ^ n - 1 := by rw [← sum_mul, geom_sum_mul]
    _ < b ^ n := by omega

/-- Evaluate a strip using all `n` places, including any trailing zero coefficients. -/
private theorem eval_strip_eq_sum (p : ℤ[X]) (b : ℤ) {n : ℕ} (hn : 0 < n)
    (hz : ∀ i, n ≤ i → p.coeff i = 0) :
    p.eval b = ∑ i ∈ range n, p.coeff i * b ^ i := by
  apply eval_eq_sum_range'
  by_cases hp : p = 0
  · simpa [hp] using hn
  · exact (natDegree_lt_iff_degree_lt hp).mpr ((degree_lt_iff_coeff_zero p n).mpr hz)

theorem equal_sound {g : Grid} {a b : Code} {x y : Pol2} (ha : Reads g a x)
    (hb : Reads g b y) (e : g.equal a b = true) : py ^ g.q ∣ x - y := by
  simp only [Grid.equal, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at e
  obtain ⟨_, hn, hq, hoka, hokb, hz, hB, hlow⟩ := e
  rw [show Nat.shiftLeft 1 g.w = 2 ^ g.w from Nat.one_shiftLeft _] at hB
  obtain ⟨u, hu, bu, eu⟩ := ha hq hoka
  obtain ⟨v, hv, bv, evalV⟩ := hb hq hokb
  -- Compare signed evaluations through the low residues of the unsigned codes.
  have huLow : (g.modulus : ℤ) ∣ g.eval u - (g.low a.x : ℤ) := by
    simpa only [sub_add_sub_cancel] using dvd_add eu (g.low_dvd a.x)
  have hvLow : (g.modulus : ℤ) ∣ g.eval v - (g.low b.x : ℤ) := by
    simpa only [sub_add_sub_cancel] using dvd_add evalV (g.low_dvd b.x)
  have huvEval : (g.modulus : ℤ) ∣ g.eval u - g.eval v := by
    simpa only [hlow, sub_sub_sub_cancel_right] using dvd_sub huLow hvLow

  let base : ℤ := 2 ^ g.w
  let lane : ℤ := 2 ^ (g.w * g.n)
  let strip (j : ℕ) : ℤ[X] := (u - v).coeff j
  have hbase : 0 < base := by dsimp [base]; positivity
  have hlane : lane = base ^ g.n := by simp only [lane, base, pow_mul]
  have hmod : (g.modulus : ℤ) = lane ^ g.q := by
    rw [Grid.modulus, show Nat.shiftLeft 1 g.size = 2 ^ g.size from Nat.one_shiftLeft _]
    simp only [Grid.size, Nat.cast_pow, Nat.cast_ofNat, lane, pow_mul]
  have hco (i j : ℕ) : (strip j).coeff i = co u i j - co v i j := by
    simp [strip, co]
  have habs (i j : ℕ) : |(strip j).coeff i| < base := by
    have hB' : ((a.B + b.B : ℕ) : ℤ) < base := by dsimp [base]; exact_mod_cast hB
    rw [hco]
    refine (abs_sub _ _).trans_lt ((add_le_add (bu.abs i j) (bv.abs i j)).trans_lt ?_)
    simpa only [Nat.cast_add] using hB'
  have hsupp (i j : ℕ) (hi : g.n ≤ i) : (strip j).coeff i = 0 := by
    have hzi := hz.trans hi
    rw [hco, bu.degx i j ((le_max_left _ _).trans hzi),
      bv.degx i j ((le_max_right _ _).trans hzi), sub_self]
  have hstrip (j : ℕ) : (strip j).eval base =
      ∑ i ∈ range g.n, (strip j).coeff i * base ^ i :=
    eval_strip_eq_sum (strip j) base hn (fun i hi => hsupp i j hi)
  have hsmall (j : ℕ) : |(strip j).eval base| < lane := by
    rw [hlane, hstrip]
    exact abs_signed_sum_lt hbase (fun i _ => habs i j)

  -- The omitted h powers vanish modulo one lane per retained strip.
  rw [hmod] at huvEval
  change lane ^ g.q ∣ ev base lane u - ev base lane v at huvEval
  rw [← map_sub] at huvEval
  have hsum : lane ^ g.q ∣ ∑ j ∈ range g.q, (strip j).eval base * lane ^ j :=
    (dvd_sub_right huvEval).mp (Algebra.RatCert.pow_dvd_ev_sub (u - v) base lane g.q)
  have hlanePos : 0 < lane := by rw [hlane]; exact pow_pos hbase _
  have hzero : ∀ j < g.q, (strip j).eval base = 0 :=
    signed_eq_zero_of_dvd hlanePos (fun j _ => hsmall j) hsum
  have huv : py ^ g.q ∣ u - v := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have hjzero := hzero j hj
    rw [hstrip] at hjzero
    have hdigits : ∀ i < g.n, (strip j).coeff i = 0 :=
      signed_eq_zero_of_dvd hbase (fun i _ => habs i j) (hjzero ▸ dvd_zero _)
    ext i
    rw [coeff_zero]
    change (strip j).coeff i = 0
    by_cases hi : i < g.n
    · exact hdigits i hi
    · exact hsupp i j (le_of_not_gt hi)
  simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using dvd_sub (dvd_add hu huv) hv

end QED.FourLoop.GroupV.Path.FormC.P4

end
