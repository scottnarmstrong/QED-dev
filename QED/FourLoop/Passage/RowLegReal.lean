/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegPoly
public import QED.FourLoop.Passage.RowSingular
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The functions of a leg

In the variable `z` of the leg, a multiple of `x` minus the centre or, on the last leg, of `1 / x`,
the function `i` of the row is a sum over the powers `t` of the logarithm

  `√|z| ^ s * log |z| ^ t / z ^ a * u z`

with polynomials `u` (`LegData.val`). At the regular end of the leg, where `|z| = 1`, the factor is
rational: the logarithm vanishes. `sum_resPol` expresses the polynomials of the residual by
these functions and their derivatives.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset

noncomputable section

/-! ### The factors -/

/-- The factor in front of a polynomial. -/
def fac (s a t : ℕ) (z : ℝ) : ℝ := √|z| ^ s * Real.log |z| ^ t / z ^ a

theorem fac_zero (z : ℝ) : fac 0 0 0 z = 1 := by simp [fac]

theorem hasDerivAt_fac (s a t : ℕ) {z : ℝ} (hy : z ≠ 0) : HasDerivAt (fac s a t)
    ((((s : ℝ) / 2 - a) * fac s a t z + t * fac s a (t - 1) z) / z) z := by
  have h1 (z : ℝ) (hy : z ≠ 0) :
      fac s a t z = Real.exp (s * (Real.log z / 2)) * Real.log z ^ t / z ^ a := by
    rw [fac, Real.log_abs, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (abs_pos.2 hy), Real.log_abs,
      ← Real.exp_nat_mul]
    congr 4
    ring
  have h2 : fac s a (t - 1) z =
      Real.exp (s * (Real.log z / 2)) * Real.log z ^ (t - 1) / z ^ a := by
    rw [fac, Real.log_abs, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (abs_pos.2 hy), Real.log_abs,
      ← Real.exp_nat_mul]
    congr 4
    ring
  have h3 := Real.hasDerivAt_log hy
  have h4 := (((h3.div_const 2).const_mul (s : ℝ)).exp.mul (h3.pow t)).div (hasDerivAt_pow a z)
    (pow_ne_zero a hy)
  refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_ne.mem_nhds hy] with z hz using h1 z hz
  · rw [h1 z hy, h2]
    have h5 : (a : ℝ) * z ^ (a - 1) = a * z ^ a / z := by
      rcases a with _ | a
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; field_simp
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [h5]
    field_simp
    ring

/-! ### The functions -/

/-- The function `i` of the leg, for the order `n`, in the variable of the leg. -/
def LegData.val (L : LegData) (s a i n : ℕ) (z : ℝ) : ℝ :=
  ∑ t ∈ range L.es.length, fac s a t z * aeval z (L.u i t n)

/-- The derivative of `LegData.val`. -/
def LegData.val' (L : LegData) (s a i n : ℕ) (z : ℝ) : ℝ :=
  ∑ t ∈ range L.es.length,
    ((((s : ℝ) / 2 - a) * fac s a t z + t * fac s a (t - 1) z) / z * aeval z (L.u i t n) +
      fac s a t z * aeval z (derivative (L.u i t n)))

/-- The point is not the centre, or there is no factor in front of the polynomials. -/
def Off (s a T : ℕ) (z : ℝ) : Prop := z ≠ 0 ∨ s = 0 ∧ a = 0 ∧ T ≤ 1

theorem LegData.hasDerivAt_val (L : LegData) {s a : ℕ} (i n : ℕ) {z : ℝ}
    (hy : Off s a L.es.length z) :
    HasDerivAt (L.val s a i n) (L.val' s a i n z) z := by
  refine HasDerivAt.fun_sum fun t ht => ?_
  have h1 := (L.u i t n).hasDerivAt_aeval z
  refine HasDerivAt.mul ?_ h1
  rcases hy with hy | ⟨rfl, rfl, hT⟩
  · exact hasDerivAt_fac s a t hy
  · obtain rfl : t = 0 := by have := mem_range.1 ht; omega
    have h3 : fac 0 0 0 = fun _ => (1 : ℝ) := funext fac_zero
    simpa [h3] using hasDerivAt_const z (1 : ℝ)

/-- The derivative in the form in which it occurs in the residual. -/
theorem LegData.mul_val' (L : LegData) {s a : ℕ} (i n : ℕ) {z : ℝ}
    (hy : Off s a L.es.length z) (hs : 2 * L.s = L.h * (s - 2 * a)) :
    L.h * (z * L.val' s a i n z) = ∑ t ∈ range L.es.length, fac s a t z *
      (L.s * aeval z (L.u i t n) + L.h * (z * aeval z (derivative (L.u i t n))) +
        L.h * ((t + 1) * aeval z (L.u i (t + 1) n))) := by
  have h1 : ∑ t ∈ range L.es.length, fac s a t z *
      (L.h * ((t + 1) * aeval z (L.u i (t + 1) n))) =
        ∑ t ∈ range L.es.length, L.h * (t * fac s a (t - 1) z * aeval z (L.u i t n)) := by
    have h2 := sum_range_succ' (fun t => (L.h : ℝ) * (t * fac s a (t - 1) z *
      aeval z (L.u i t n))) L.es.length
    rw [sum_range_succ, L.u_eq_zero (.inl le_rfl)] at h2
    simp only [map_zero, mul_zero, add_zero, Nat.cast_zero, zero_mul, Nat.add_sub_cancel] at h2
    rw [h2]
    refine sum_congr rfl fun t _ => ?_
    push_cast; ring
  simp only [mul_add, sum_add_distrib] at h1 ⊢
  rw [h1, LegData.val', mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hs' : (L.s : ℝ) = L.h * ((s : ℝ) / 2 - a) := by
    have : (2 * L.s : ℝ) = L.h * (s - 2 * a) := by exact_mod_cast hs
    linear_combination this / 2
  rcases hy with hy | ⟨rfl, rfl, hT⟩
  · rw [hs']; field_simp; ring
  · obtain rfl : t = 0 := by have := mem_range.1 ht; omega
    rw [hs']; simp; ring

/-- **The polynomials of the residual**, with the factors, in terms of the functions of the leg. -/
theorem sum_resPol {L : LegData} {G : Geo} {s a : ℕ} {j b : ℕ} {C : Col} {z : ℝ}
    (hy : Off s a L.es.length z) (hs : 2 * L.s = L.h * (s - 2 * a)) (hGh : G.h = L.h)
    (hGs : G.s = L.s) :
    ∑ t ∈ range L.es.length, fac s a t z * aeval z (resPol G L.wide L.u C j t b) =
      ∑ n ∈ range C.e.length,
        (G.A * (L.h * (z * L.val' s a j (b + n) z) + L.h * (L.U.get j).a * L.val s a j (b + n) z)
            * aeval z (G.e L.wide j (C.e.getD n [])) +
          aeval z G.BT * L.val s a j (b + n) z *
            aeval z (G.e' L.wide j (C.e.getD n []))) +
        aeval z G.BE * (C.ent.map fun p => ∑ n ∈ range p.2.length,
          L.val s a p.1 (b + n) z * aeval z (G.m L.wide p.1 j (p.2.getD n []))).sum := by
  have h1 : ∀ l : List (ℕ × List (List ℤ)), ∑ t ∈ range L.es.length, fac s a t z *
      aeval z (l.map fun p => ∑ n ∈ range p.2.length, L.u p.1 t (b + n) *
        (G.BE * G.m L.wide p.1 j (p.2.getD n []))).sum =
      aeval z G.BE * (l.map fun p => ∑ n ∈ range p.2.length,
          L.val s a p.1 (b + n) z * aeval z (G.m L.wide p.1 j (p.2.getD n []))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, map_add, mul_add, sum_add_distrib]
      rw [ih]
      congr 1
      simp only [map_sum, mul_sum, LegData.val, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => sum_congr rfl fun t _ => ?_
      simp only [map_mul]
      ring
  simp only [resPol, map_add, mul_add, sum_add_distrib, h1]
  congr 1
  simp only [← sum_add_distrib, ← mul_add, ← map_add]
  simp only [map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [L.mul_val' j (b + n) hy hs, LegData.val]
  simp only [mul_add, add_mul, mul_sum, sum_mul]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [hGh, hGs, wide_a]
  simp only [map_add, map_sub, map_mul, aeval_X, eq_intCast, map_intCast]
  push_cast
  ring

/-! ### The bound -/

/-- A polynomial with small coefficients, the first ones of which vanish. -/
theorem abs_aeval_le {p : ℤ[X]} {κ n : ℕ} {B z : ℝ} (h : ∀ k, |(p.coeff k : ℝ)| ≤ B)
    (h0 : ∀ k, k < κ ∨ κ + n ≤ k → p.coeff k = 0) (hz : |z| ≤ 1) :
    |aeval z p| ≤ n * B * |z| ^ κ := by
  have h1 : p.natDegree < κ + n + 1 := by
    by_contra h1
    have h2 := h0 p.natDegree (.inr (by omega))
    have h3 : p = 0 := leadingCoeff_eq_zero.1 h2
    rw [h3] at h1
    simp at h1
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  rw [aeval_eq_sum_range' h1, sum_range_succ, h0 _ (.inr le_rfl), zero_smul, add_zero,
    range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le κ) (Nat.le_add_right κ n),
    sum_eq_zero fun k hk => by rw [h0 k (.inl (mem_Ico.1 hk).2), zero_smul], zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * |z| ^ κ) fun k hk => ?_).trans
    (by simp [mul_assoc]))
  rw [zsmul_eq_mul, abs_mul, abs_pow]
  exact mul_le_mul (h k) (pow_le_pow_of_le_one (abs_nonneg _) hz (mem_Ico.1 hk).1)
    (by positivity) hB

/-- The sum of the errors of all powers of the logarithm. -/
theorem LegOk.abs_sum_le {L : LegData} {G : Geo} {C : Col} {j b s a : ℕ} {z : ℝ}
    (h : LegOk L G C j) (hb : b < (L.U.get j).o) (hz : |z| ≤ 1) :
    |∑ t ∈ range L.es.length, fac s a t z * aeval z (resPol G L.wide L.u C j t b)| ≤
      ∑ t ∈ range L.es.length, |fac s a t z| * (L.n * 2 ^ (L.es.getD t (0, 0)).2 *
        |z| ^ ((L.es.getD t (0, 0)).1 + (L.U.get j).k.getD b 0)) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := h.coeff t (mem_range.1 ht) b hb
  rw [getD_of_lt _ _ (mem_range.1 ht)]
  exact abs_aeval_le (fun k => by exact_mod_cast (h1 k).1) (fun k => (h1 k).2) hz

end

end QED.FourLoop.Passage.Leg
