/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The change of the last block

`ovLast d T z = T ^ (-d / 2) exp (-T z²) z ((d - 2) z - 2)` is the dependence of the leading part
on the last block. When the two parameters of the block are shifted by `s₀` and `s₃`, the sum `T`
and the fraction `z` change. `ov_change` bounds the change by the sum of the values of
`ovLastB` at the two ends; `ovLastB` contains a positive power of the size `s₀ + s₃` of the shift.
The bound is uniform for `d` in the unit ball around `4`. It does not depend on the family.
-/

public section

namespace QED.ThreeLoopE.SetEOv

/-- The dependence of the leading part on the last block. -/
@[expose] noncomputable def ovLast (d : ℂ) (T z : ℝ) : ℂ :=
  (T : ℂ) ^ (-d / 2) * (Real.exp (-(T * z ^ 2)) : ℂ) * ((z : ℂ) * ((d - 2) * z - 2))

/-- The gain from a shift of size `δ`. -/
@[expose] noncomputable def ovGain (δ T z : ℝ) : ℝ :=
  z ^ (3 / 4 : ℝ) * (δ / T) ^ (1 / 4 : ℝ) + δ / T + z * (δ * z) ^ (1 / 4 : ℝ) +
    z * (δ ^ 2 / T) ^ (1 / 4 : ℝ)

/-- The bound at one end. -/
@[expose] noncomputable def ovLastB (d : ℂ) (δ T z : ℝ) : ℝ :=
  T ^ (-d.re / 2) * Real.exp (-(T * z ^ 2)) * ovGain δ T z

section

variable {d : ℂ} (hd : ‖d - 4‖ ≤ 1)
include hd

private theorem re_mem : 3 ≤ d.re ∧ d.re ≤ 5 := by
  have := (Complex.abs_re_le_norm (d - 4)).trans hd
  have := abs_le.1 this
  simp only [Complex.sub_re, Complex.re_ofNat] at this
  constructor <;> linarith

private theorem norm_d : ‖d - 2‖ ≤ 3 ∧ ‖d‖ ≤ 5 := by
  constructor
  · calc ‖d - 2‖ = ‖(d - 4) + 2‖ := by congr 1; ring
      _ ≤ ‖d - 4‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_ofNat]; linarith
  · calc ‖d‖ = ‖(d - 4) + 4‖ := by congr 1; ring
      _ ≤ ‖d - 4‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_ofNat]; linarith

private theorem norm_l {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    ‖(z : ℂ) * ((d - 2) * z - 2)‖ ≤ 5 * z := by
  have hz : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg z0]
  have h1 : ‖(d - 2) * z - 2‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hz, Complex.norm_ofNat]
    nlinarith [(norm_d hd).1, norm_nonneg (d - 2)]
  rw [norm_mul, hz]
  nlinarith

private theorem norm_l_sub {z w : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    ‖(z : ℂ) * ((d - 2) * z - 2) - (w : ℂ) * ((d - 2) * w - 2)‖ ≤ 8 * |z - w| := by
  have e : (z : ℂ) * ((d - 2) * z - 2) - (w : ℂ) * ((d - 2) * w - 2) =
      ((z - w : ℝ) : ℂ) * ((d - 2) * ((z + w : ℝ) : ℂ) - 2) := by push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_ofNat]
  nlinarith [(norm_d hd).1, norm_nonneg (d - 2)]

omit hd in
private theorem norm_pow {T : ℝ} (hT : 0 < T) : ‖(T : ℂ) ^ (-d / 2)‖ = T ^ (-d.re / 2) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hT]; congr 1; simp

theorem ovLast_norm {T z : ℝ} (hT : 0 < T) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    ‖ovLast d T z‖ ≤ 5 * (T ^ (-d.re / 2) * Real.exp (-(T * z ^ 2)) * z) := by
  rw [ovLast, norm_mul, norm_mul, norm_pow hT, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have := mul_le_mul_of_nonneg_left (norm_l hd z0 z1)
    (mul_nonneg (Real.rpow_nonneg hT.le (-d.re / 2)) (Real.exp_pos (-(T * z ^ 2))).le)
  linarith

/-- The change of the power. -/
private theorem pow_change {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (h2 : T ≤ 2 * A) :
    ‖(T : ℂ) ^ (-d / 2) - (A : ℂ) ^ (-d / 2)‖ ≤ 5000 * (T ^ (-d.re / 2) * ((T - A) / T)) := by
  have hT : 0 < T := hA.trans_le hAT
  set ρ := Real.log (T / A) with hρ
  have q1 : 1 ≤ T / A := (one_le_div hA).2 hAT
  have ρ0 : 0 ≤ ρ := Real.log_nonneg q1
  have ρ1 : ρ ≤ (T - A) / A := by
    have := Real.log_le_sub_one_of_pos (div_pos hT hA)
    rw [sub_div, div_self hA.ne']; exact this
  have ρ2 : (T - A) / A ≤ 1 := by rw [div_le_one hA]; linarith
  have e : (A : ℂ) ^ (-d / 2) = (T : ℂ) ^ (-d / 2) * Complex.exp (d / 2 * ρ) := by
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    rw [Complex.cpow_def_of_ne_zero hT', Complex.cpow_def_of_ne_zero hA', ← Complex.exp_add]
    congr 1
    rw [hρ, Real.log_div hT.ne' hA.ne']
    push_cast [Complex.ofReal_log hT.le, Complex.ofReal_log hA.le]
    ring
  have n1 : ‖d / 2 * (ρ : ℂ)‖ ≤ 5 / 2 * ρ := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ρ0, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith [(norm_d hd).2]) ρ0
  have n2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (d / 2 * (ρ : ℂ)) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one] at n2
  have n3 : Real.exp ‖d / 2 * (ρ : ℂ)‖ ≤ 27 := by
    refine (Real.exp_le_exp.2 (n1.trans (by linarith : _ ≤ (3 : ℕ) * (1 : ℝ)))).trans ?_
    rw [Real.exp_nat_mul]
    have := Real.exp_one_lt_d9
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith : Real.exp 1 ≤ 3) 3).trans
      (by norm_num)
  have n4 : ‖Complex.exp (d / 2 * (ρ : ℂ)) - 1‖ ≤ 5 / 2 * ρ * 27 :=
    n2.trans (mul_le_mul n1 n3 (Real.exp_pos _).le (by positivity))
  have n5 : (T - A) / A ≤ 2 * ((T - A) / T) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hA hT]
    nlinarith [sub_nonneg.2 hAT]
  have p0 := Real.rpow_nonneg hT.le (-d.re / 2)
  have t0 : 0 ≤ (T - A) / T := div_nonneg (sub_nonneg.2 hAT) hT.le
  rw [e, show ∀ x y : ℂ, x - x * y = -(x * (y - 1)) from fun x y => by ring, norm_neg, norm_mul,
    norm_pow hT, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ p0
  linarith

end

/-- The change of the exponential. -/
private theorem exp_change (a b : ℝ) :
    |Real.exp (-a) - Real.exp (-b)| ≤ (Real.exp (-a) + Real.exp (-b)) * min 1 |a - b| := by
  have key : ∀ x y : ℝ, x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤
      (Real.exp (-x) + Real.exp (-y)) * min 1 |x - y| := fun x y h => by
    have hx := Real.exp_pos (-x); have hy := Real.exp_pos (-y)
    have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonpos (sub_nonpos.2 h)]
    have h2 : Real.exp (-x) * (1 + (x - y)) ≤ Real.exp (-y) := by
      have : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - y)]) hx.le
    rcases le_total 1 (-(x - y)) with h3 | h3
    · rw [min_eq_left h3]; linarith
    · rw [min_eq_right h3]; nlinarith
  rcases le_total a b with h | h
  · exact key a b h
  · rw [abs_sub_comm, abs_sub_comm a b, add_comm]; exact key b a h

private theorem min_le_rpow {x : ℝ} (hx : 0 ≤ x) : min 1 x ≤ x ^ (1 / 4 : ℝ) := by
  rcases le_total 1 x with h | h
  · exact (min_le_left _ _).trans (Real.one_le_rpow h (by norm_num))
  · refine (min_le_right _ _).trans ?_
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' hx h (by norm_num) (by norm_num)

private theorem rpow_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) + y ^ (1 / 4 : ℝ) :=
  Real.rpow_add_le_add_rpow hx hy (by norm_num) (by norm_num)

private theorem rpow_two_mul {x : ℝ} (hx : 0 ≤ x) :
    (2 * x) ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
  rw [two_mul]; exact (rpow_add_le hx hx).trans (le_of_eq (two_mul _).symm)

private theorem quarter {z : ℝ} (hz : 0 < z) : z = z ^ (3 / 4 : ℝ) * z ^ (1 / 4 : ℝ) := by
  rw [← Real.rpow_add hz]; norm_num

/-- For a large shift the gain is not needed. -/
private theorem gain_large {δ T z : ℝ} (hT : 0 < T) (h : T ≤ 2 * δ) (z0 : 0 < z) (z1 : z ≤ 1) :
    z ≤ 2 * ovGain δ T z := by
  have hδ : 0 < δ := by linarith
  have h1 : (1 : ℝ) ≤ 2 * (δ / T) := by rw [← mul_div_assoc, one_le_div hT]; exact h
  have h2 := Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h3 := h2.trans (rpow_two_mul (div_pos hδ hT).le)
  have h4 : z ≤ z ^ (3 / 4 : ℝ) := by
    calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge z0 z1 (by norm_num)
  have h5 := Real.rpow_pos_of_pos z0 (3 / 4)
  have h6 : 0 ≤ δ / T + z * (δ * z) ^ (1 / 4 : ℝ) + z * (δ ^ 2 / T) ^ (1 / 4 : ℝ) := by positivity
  unfold ovGain
  nlinarith

/-- **The change of the last block under a shift.** -/
theorem ov_change {d : ℂ} (hd : ‖d - 4‖ ≤ 1) {a₀ a₃ s₀ s₃ : ℝ} (h0 : 0 < a₀) (h3 : 0 < a₃)
    (hs0 : 0 < s₀) (hs3 : 0 < s₃) {A T z w : ℝ} (hA : A = a₀ + a₃)
    (hT : T = (a₀ + s₀) + (a₃ + s₃)) (hz : z = (a₃ + s₃) / T) (hw : w = a₃ / A) :
    ‖ovLast d T z - ovLast d A w‖ ≤
      30000 * (ovLastB d (s₀ + s₃) T z + ovLastB d (s₀ + s₃) A w) := by
  have A0 : 0 < A := by rw [hA]; positivity
  have T0 : 0 < T := by rw [hT]; positivity
  set δ := s₀ + s₃ with hδ
  have δ0 : 0 < δ := by positivity
  have hTA : T = A + δ := by rw [hT, hA, hδ]; ring
  have z0 : 0 < z := by rw [hz]; positivity
  have w0 : 0 < w := by rw [hw]; positivity
  have z1 : z ≤ 1 := by rw [hz, div_le_one T0, hT]; linarith
  have w1 : w ≤ 1 := by rw [hw, div_le_one A0, hA]; linarith
  obtain ⟨r3, r5⟩ := re_mem hd
  have g0 : ∀ {S x : ℝ}, 0 < S → 0 < x → 0 ≤ ovGain δ S x := fun hS hx => by
    unfold ovGain; positivity
  have PT := Real.rpow_pos_of_pos T0 (-d.re / 2)
  have PA := Real.rpow_pos_of_pos A0 (-d.re / 2)
  have ET := Real.exp_pos (-(T * z ^ 2))
  have EA := Real.exp_pos (-(A * w ^ 2))
  have gT := g0 T0 z0
  have gA := g0 A0 w0
  rcases le_total A δ with hc | hc
  · -- a large shift
    have b1 := ovLast_norm hd T0 z0.le z1
    have b2 := ovLast_norm hd A0 w0.le w1
    have c1 := mul_le_mul_of_nonneg_left (gain_large (δ := δ) T0 (by linarith) z0 z1)
      (mul_pos PT ET).le
    have c2 := mul_le_mul_of_nonneg_left (gain_large (δ := δ) A0 (by linarith) w0 w1)
      (mul_pos PA EA).le
    have d1 := mul_nonneg (mul_pos PT ET).le gT
    have d2 := mul_nonneg (mul_pos PA EA).le gA
    refine (norm_sub_le _ _).trans ?_
    unfold ovLastB
    linarith
  -- a small shift
  have hAT : A ≤ T := by linarith
  have h2 : T ≤ 2 * A := by linarith
  have eT : T * z = a₃ + s₃ := by rw [hz]; field_simp
  have eA : A * w = a₃ := by rw [hw]; field_simp
  have dT : δ / T ≤ δ / A := div_le_div_of_nonneg_left δ0.le A0 hAT
  have dT0 : 0 < δ / T := by positivity
  have dA0 : 0 < δ / A := by positivity
  -- the change of the fraction
  have zw : |z - w| ≤ δ / T := by
    have e : z - w = (s₃ - δ * w) / T := by
      rw [eq_div_iff T0.ne', sub_mul, mul_comm z T, eT]
      have : w * T = a₃ + w * δ := by rw [hTA, mul_add, mul_comm w A, eA]
      rw [this]; ring
    rw [e, abs_div, abs_of_pos T0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) T0.le
    · nlinarith
    · nlinarith [mul_pos δ0 w0]
  have zw' := abs_le.1 zw
  -- the change of the exponent
  have ab : |T * z ^ 2 - A * w ^ 2| ≤ δ * (z + w) := by
    have e : T * z ^ 2 - A * w ^ 2 = s₃ * z + A * w * (z - w) := by
      linear_combination z * eT - z * eA
    have k : |A * w * (z - w)| ≤ δ * w := by
      rw [abs_mul, abs_of_pos (mul_pos A0 w0)]
      calc A * w * |z - w| ≤ A * w * (δ / T) :=
            mul_le_mul_of_nonneg_left zw (mul_pos A0 w0).le
        _ = δ * w * (A / T) := by ring
        _ ≤ δ * w * 1 := mul_le_mul_of_nonneg_left ((div_le_one T0).2 hAT) (by positivity)
        _ = _ := mul_one _
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (mul_pos hs3 z0), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) z0.le) k
  have quart : ∀ {S x y : ℝ}, 0 < S → 0 < x → 0 < y → y ≤ x + δ / S →
      min 1 |T * z ^ 2 - A * w ^ 2| ≤ min 1 (δ * (x + y)) → min 1 |T * z ^ 2 - A * w ^ 2| ≤
        2 * (δ * x) ^ (1 / 4 : ℝ) + (δ ^ 2 / S) ^ (1 / 4 : ℝ) := fun {S x y} hS hx hy hyx hm => by
    refine hm.trans ((min_le_rpow (by positivity)).trans ?_)
    have : δ * (x + y) ≤ 2 * (δ * x) + δ ^ 2 / S := by
      have := mul_le_mul_of_nonneg_left hyx δ0.le
      calc δ * (x + y) = δ * x + δ * y := by ring
        _ ≤ δ * x + δ * (x + δ / S) := by linarith
        _ = _ := by ring
    refine (Real.rpow_le_rpow (by positivity) this (by norm_num)).trans ?_
    exact (rpow_add_le (by positivity) (by positivity)).trans
      (add_le_add (rpow_two_mul (by positivity)) le_rfl)
  have qT := quart T0 z0 w0 (by linarith) (min_le_min le_rfl ab)
  have qA := quart A0 w0 z0 (by linarith) (min_le_min le_rfl (by rw [add_comm w z]; exact ab))
  set M := min 1 |T * z ^ 2 - A * w ^ 2| with hM
  have M0 : 0 ≤ M := le_min zero_le_one (abs_nonneg _)
  have M1 : M ≤ 1 := min_le_left _ _
  have zT : z * M ≤ 2 * ovGain δ T z := by
    have a1 : 0 ≤ z ^ (3 / 4 : ℝ) * (δ / T) ^ (1 / 4 : ℝ) + δ / T := by positivity
    have a2 : 0 ≤ z * (δ ^ 2 / T) ^ (1 / 4 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left qT z0.le
    unfold ovGain; linarith
  have zA : z * M ≤ 2 * ovGain δ A w := by
    have a1 : 0 ≤ w ^ (3 / 4 : ℝ) * (δ / A) ^ (1 / 4 : ℝ) := by positivity
    have a2 : 0 ≤ w * (δ ^ 2 / A) ^ (1 / 4 : ℝ) := by positivity
    have a3 : z * M ≤ w * M + δ / A := by nlinarith
    have := mul_le_mul_of_nonneg_left qA w0.le
    unfold ovGain; linarith
  have gT2 : δ / T ≤ ovGain δ T z := by
    have a1 : 0 ≤ z ^ (3 / 4 : ℝ) * (δ / T) ^ (1 / 4 : ℝ) := by positivity
    have a2 : 0 ≤ z * (δ * z) ^ (1 / 4 : ℝ) + z * (δ ^ 2 / T) ^ (1 / 4 : ℝ) := by positivity
    unfold ovGain; linarith
  have gA2 : δ / A ≤ ovGain δ A w := by
    have a1 : 0 ≤ w ^ (3 / 4 : ℝ) * (δ / A) ^ (1 / 4 : ℝ) := by positivity
    have a2 : 0 ≤ w * (δ * w) ^ (1 / 4 : ℝ) + w * (δ ^ 2 / A) ^ (1 / 4 : ℝ) := by positivity
    unfold ovGain; linarith
  -- the powers at the two ends
  have pAT : A ^ (-d.re / 2) ≤ 8 * T ^ (-d.re / 2) := by
    have k1 : (2 * A) ^ (-d.re / 2) ≤ T ^ (-d.re / 2) :=
      Real.rpow_le_rpow_of_nonpos T0 h2 (by linarith)
    rw [Real.mul_rpow (by norm_num) A0.le] at k1
    have k2 : (2 : ℝ) ^ (-(3 : ℝ)) ≤ 2 ^ (-d.re / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] at k2
    have k3 := mul_le_mul_of_nonneg_right k2 PA.le
    linarith
  -- the three terms
  have e : ovLast d T z - ovLast d A w =
      ((T : ℂ) ^ (-d / 2) - (A : ℂ) ^ (-d / 2)) * (Real.exp (-(T * z ^ 2)) : ℂ) *
        ((z : ℂ) * ((d - 2) * z - 2)) +
      ((A : ℂ) ^ (-d / 2) * ((Real.exp (-(T * z ^ 2)) - Real.exp (-(A * w ^ 2)) : ℝ) : ℂ) *
        ((z : ℂ) * ((d - 2) * z - 2)) +
      (A : ℂ) ^ (-d / 2) * (Real.exp (-(A * w ^ 2)) : ℂ) *
        ((z : ℂ) * ((d - 2) * z - 2) - (w : ℂ) * ((d - 2) * w - 2))) := by
    unfold ovLast; push_cast; ring
  have lz := norm_l hd z0.le z1
  have t1 : ‖((T : ℂ) ^ (-d / 2) - (A : ℂ) ^ (-d / 2)) * (Real.exp (-(T * z ^ 2)) : ℂ) *
      ((z : ℂ) * ((d - 2) * z - 2))‖ ≤ 25000 * ovLastB d δ T z := by
    have k := pow_change hd A0 hAT h2
    rw [show T - A = δ by linarith] at k
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ET.le]
    calc _ ≤ 5000 * (T ^ (-d.re / 2) * (δ / T)) * Real.exp (-(T * z ^ 2)) * 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_right k ET.le) (lz.trans (by linarith))
            (norm_nonneg _) (by positivity)
      _ = 25000 * (T ^ (-d.re / 2) * Real.exp (-(T * z ^ 2)) * (δ / T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gT2 (mul_pos PT ET).le)
          (by norm_num)
  have t2 : ‖(A : ℂ) ^ (-d / 2) *
      ((Real.exp (-(T * z ^ 2)) - Real.exp (-(A * w ^ 2)) : ℝ) : ℂ) *
        ((z : ℂ) * ((d - 2) * z - 2))‖ ≤ 80 * ovLastB d δ T z + 10 * ovLastB d δ A w := by
    rw [norm_mul, norm_mul, norm_pow A0, Complex.norm_real, Real.norm_eq_abs]
    have k := exp_change (T * z ^ 2) (A * w ^ 2)
    rw [← hM] at k
    calc _ ≤ A ^ (-d.re / 2) * ((Real.exp (-(T * z ^ 2)) + Real.exp (-(A * w ^ 2))) * M) *
          (5 * z) := mul_le_mul (mul_le_mul_of_nonneg_left k PA.le) lz (norm_nonneg _)
            (by positivity)
      _ = 5 * (A ^ (-d.re / 2) * Real.exp (-(T * z ^ 2)) * (z * M)) +
          5 * (A ^ (-d.re / 2) * Real.exp (-(A * w ^ 2)) * (z * M)) := by ring
      _ ≤ 5 * (8 * T ^ (-d.re / 2) * Real.exp (-(T * z ^ 2)) * (2 * ovGain δ T z)) +
          5 * (A ^ (-d.re / 2) * Real.exp (-(A * w ^ 2)) * (2 * ovGain δ A w)) := by
        gcongr
      _ = _ := by unfold ovLastB; ring
  have t3 : ‖(A : ℂ) ^ (-d / 2) * (Real.exp (-(A * w ^ 2)) : ℂ) *
      ((z : ℂ) * ((d - 2) * z - 2) - (w : ℂ) * ((d - 2) * w - 2))‖ ≤ 8 * ovLastB d δ A w := by
    rw [norm_mul, norm_mul, norm_pow A0, Complex.norm_real, Real.norm_of_nonneg EA.le]
    calc _ ≤ A ^ (-d.re / 2) * Real.exp (-(A * w ^ 2)) * (8 * ovGain δ A w) :=
          mul_le_mul_of_nonneg_left ((norm_l_sub hd z0.le z1 w0.le w1).trans (by linarith))
            (mul_pos PA EA).le
      _ = _ := by unfold ovLastB; ring
  have o1 : 0 ≤ ovLastB d δ T z := mul_nonneg (mul_pos PT ET).le gT
  have o2 : 0 ≤ ovLastB d δ A w := mul_nonneg (mul_pos PA EA).le gA
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add t1 ((norm_add_le _ _).trans
    (add_le_add t2 t3))).trans ?_)
  linarith

end QED.ThreeLoopE.SetEOv
