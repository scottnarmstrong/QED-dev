/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jSharpBlock
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-block estimates for the change of damping

The block `{2, 5}` has parameters `a, e`, with `V = a + e` and the shift `D = a e / V` of line `4`;
the block `{1, 4}` has parameters `p, q` or `p, q + D`. Since `D ≤ p + q + D`, a power of
`(p + q + D) / D` may be inserted. This moves the singularity from one block to the other.

* `jsTwo_u`: numerators `u v ^ 2`, change of the damping of `{2, 5}`, shifted line `4`.
* `jsTwo_v`: numerators `v ^ 3 (1 - x) ^ 2`, change of both dampings, shifted line `4`.
* `jsTwo_d`: numerators `u v ^ 2`, change of the damping of `{1, 4}`, difference between the shifted
  and the unshifted line `4`.
* `jsOne_u`, `jsOne_x`, `jsOne_w`: the single blocks of the products at unshifted line `4`.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE.SetEF3j

/-- The norm of the power of a block, near dimension four. -/
theorem jsPow_le {x : ℝ} (hx : 0 < x) {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) :
    ‖(x : ℂ) ^ (-d / 2)‖ ≤ x⁻¹ ^ 2 * jdTwo x := by
  have h1 := (Complex.abs_re_le_norm (d - 4)).trans hd
  rw [Complex.sub_re, Complex.re_ofNat] at h1
  obtain ⟨l, r⟩ := abs_le.1 h1
  have e : (-d / 2).re = -2 + (4 - d.re) / 2 := by simp; ring
  have e2 : x⁻¹ ^ 2 = x ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hx.le, Real.rpow_two, inv_pow]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, e, Real.rpow_add hx, e2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le _)
  have p1 := Real.rpow_pos_of_pos hx (1 / 100); have p2 := Real.rpow_pos_of_pos hx (-(1 / 100))
  unfold jdTwo
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hx h (show -(1 / 100) ≤ (4 - d.re) / 2 by linarith)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (show (4 - d.re) / 2 ≤ 1 / 100 by linarith)
    linarith

/-- The powers of the block `{2, 5}` after the insertion of a gate. -/
private theorem collect {V x x' : ℝ} (hV : 0 < V) (hx : 0 < x) (hx' : 0 < x') (i j : ℕ)
    (σ κ : ℝ) : V * x * V⁻¹ ^ i * x' ^ j * V ^ σ * (V * x * x') ^ (-κ) =
      V ^ (1 - i + σ - κ) * x ^ (1 - κ) * x' ^ (j - κ) := by
  have np {r : ℝ} (hr : 0 < r) (n : ℕ) : r ^ n = Real.exp (Real.log r * n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr]
  have id' {r : ℝ} (hr : 0 < r) : r = Real.exp (Real.log r) := (Real.exp_log hr).symm
  have pp : 0 < V * x * x' := by positivity
  rw [np (inv_pos.2 hV), np hx', Real.rpow_def_of_pos pp, Real.log_mul (mul_pos hV hx).ne' hx'.ne',
    Real.log_mul hV.ne' hx.ne', id' (mul_pos hV hx), Real.log_mul hV.ne' hx.ne', Real.log_inv]
  simp only [Real.rpow_def_of_pos hV, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx',
    ← Real.exp_add]
  congr 1; ring

private theorem powW {W : ℝ} (hW : 0 < W) (n : ℕ) (σ : ℝ) :
    W ^ 2 * W⁻¹ ^ n * W ^ σ = W ^ (2 - n + σ) := by
  rw [← Real.rpow_natCast W⁻¹, Real.inv_rpow hW.le, ← Real.rpow_neg hW.le, ← Real.rpow_two,
    ← Real.rpow_add hW, ← Real.rpow_add hW]
  congr 1

variable {a e p q : ℝ}

/-! ### The unshifted line -/

theorem jsOne_u (ha : 0 < a) (he : 0 < e) : e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a + e)⁻¹ *
    |Real.exp (-a) - Real.exp (-(e ^ 2 / (a + e)))| ≤ jsB a e := by
  have hV := add_pos ha he
  have t0 := jdTwo_nonneg hV
  have x0 := div_pos he hV; have x0' := div_pos ha hV
  have c := collect hV x0 x0' 3 0 (1 / 4) 0
  rw [mul_div_cancel₀ _ hV.ne', neg_zero, Real.rpow_zero, mul_one, pow_zero, mul_one] at c
  refine le_trans ?_ (jsB_core ha he (e := 1) (e' := 0) (by norm_num) (by norm_num))
  calc _ ≤ e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a + e)⁻¹ * ((a + e) ^ (1 / 4 : ℝ) * jsX a e) :=
        mul_le_mul_of_nonneg_left (jsGain ha he (by norm_num) (by norm_num)) (by positivity)
    _ = jdTwo (a + e) * (e * (a + e)⁻¹ ^ 3 * (a + e) ^ (1 / 4 : ℝ) * jsX a e) := by ring
    _ = _ := by rw [c]; norm_num

theorem jsOne_x (ha : 0 < a) (he : 0 < e) : e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (e / (a + e)) *
    Real.exp (-(e ^ 2 / (a + e))) ≤ jsB a e := by
  refine le_trans (le_of_eq ?_) (jsB_one ha he)
  have := (add_pos ha he).ne'
  field_simp

theorem jsOne_w (hp : 0 < p) (hq : 0 < q) : q ^ 2 * ((p + q)⁻¹ ^ 2 * jdTwo (p + q)) *
    (p + q)⁻¹ ^ 2 * |Real.exp (-p) - Real.exp (-(q ^ 2 / (p + q)))| ≤ jsB p q := by
  have hW := add_pos hp hq
  have t0 := jdTwo_nonneg hW
  have c := powW hW 4 (1 / 4)
  refine le_trans ?_ (jsB_core hp hq (e := 0) (e' := 0) (by norm_num) (by norm_num))
  have hq' : q ^ 2 ≤ (p + q) ^ 2 := by gcongr; linarith
  calc _ ≤ (p + q) ^ 2 * ((p + q)⁻¹ ^ 2 * jdTwo (p + q)) * (p + q)⁻¹ ^ 2 *
        ((p + q) ^ (1 / 4 : ℝ) * jsX p q) := by
        gcongr; exact jsGain hp hq (by norm_num) (by norm_num)
    _ = jdTwo (p + q) * ((p + q) ^ 2 * (p + q)⁻¹ ^ 4 * (p + q) ^ (1 / 4 : ℝ) * jsX p q) := by ring
    _ = _ := by rw [c]; norm_num

/-! ### The shifted line -/

/-- The gate and the bound of the shifted block. -/
private theorem shifted (ha : 0 < a) (he : 0 < e) (hp : 0 < p) (hq : 0 < q) (n : ℕ) {σ κ : ℝ}
    (h0 : 0 ≤ κ) (h : 2 - (n : ℝ) + (σ + κ) = -(7 / 4)) {F G : ℝ} (hF : 0 ≤ F)
    (hG : G ≤ (p + (q + a * e / (a + e))) ^ σ * jsX p (q + a * e / (a + e))) (hG0 : 0 ≤ G)
    {B : ℝ} (hB : F * ((a + e) * (e / (a + e)) * (a / (a + e))) ^ (-κ) ≤ B) :
    F * (q ^ 2 * ((p + (q + a * e / (a + e)))⁻¹ ^ n * jdTwo (p + (q + a * e / (a + e))) * G)) ≤
      B * jsB p (q + a * e / (a + e)) := by
  have hV := add_pos ha he
  have eD : (a + e) * (e / (a + e)) * (a / (a + e)) = a * e / (a + e) := by field_simp
  rw [eD] at hB
  have hD : 0 < a * e / (a + e) := by positivity
  set D := a * e / (a + e)
  have hQ : 0 < q + D := by positivity
  have hW : 0 < p + (q + D) := by positivity
  have t0 := jdTwo_nonneg hW
  have g : 1 ≤ (p + (q + D)) ^ κ * D ^ (-κ) := by
    rw [Real.rpow_neg hD.le, ← div_eq_mul_inv, ← Real.div_rpow hW.le hD.le]
    exact Real.one_le_rpow ((one_le_div hD).2 (by linarith)) h0
  have X0 := (jsX_pos p (q + D)).le
  have c := powW hW n (σ + κ)
  rw [h, Real.rpow_add hW] at c
  have core := jsB_core hp hQ (e := 0) (e' := 0) (by norm_num) (by norm_num)
  simp only [Real.rpow_zero, mul_one] at core
  have hq' : q ^ 2 ≤ (p + (q + D)) ^ 2 := by gcongr; linarith
  have B0 : 0 ≤ F * D ^ (-κ) := by positivity
  calc _ ≤ F * ((p + (q + D)) ^ 2 * ((p + (q + D))⁻¹ ^ n * jdTwo (p + (q + D)) *
        ((p + (q + D)) ^ σ * jsX p (q + D)))) * ((p + (q + D)) ^ κ * D ^ (-κ)) := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) g)
        gcongr
    _ = (F * D ^ (-κ)) * (jdTwo (p + (q + D)) * ((p + (q + D)) ^ 2 * (p + (q + D))⁻¹ ^ n *
        ((p + (q + D)) ^ σ * (p + (q + D)) ^ κ) * jsX p (q + D))) := by ring
    _ ≤ _ := by rw [c]; exact mul_le_mul hB core (by positivity) (B0.trans hB)

theorem jsTwo_u (ha : 0 < a) (he : 0 < e) (hp : 0 < p) (hq : 0 < q) :
    e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a + e)⁻¹ *
        |Real.exp (-a) - Real.exp (-(e ^ 2 / (a + e)))| *
      (q ^ 2 * ((p + (q + a * e / (a + e)))⁻¹ ^ 4 * jdTwo (p + (q + a * e / (a + e))) *
        Real.exp (-p))) ≤ jsB a e * jsB p (q + a * e / (a + e)) := by
  have hV := add_pos ha he
  have t0 := jdTwo_nonneg hV
  have x0 := div_pos he hV; have x0' := div_pos ha hV
  have c := collect hV x0 x0' 3 0 (1 / 2) (1 / 4)
  rw [pow_zero, mul_one] at c
  refine shifted ha he hp hq 4 (σ := 0) (κ := 1 / 4) (by norm_num) (by norm_num) (by positivity)
    (by rw [Real.rpow_zero, one_mul, jsX]; exact le_add_of_nonneg_right (Real.exp_pos _).le)
    (Real.exp_pos _).le ?_
  refine le_trans ?_ (jsB_core ha he (e := 3 / 4) (e' := -(1 / 4)) (by norm_num) (by norm_num))
  calc _ ≤ e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a + e)⁻¹ * ((a + e) ^ (1 / 2 : ℝ) * jsX a e) *
        ((a + e) * (e / (a + e)) * (a / (a + e))) ^ (-(1 / 4) : ℝ) := by
        gcongr; exact jsGain ha he (by norm_num) (by norm_num)
    _ = jdTwo (a + e) * ((a + e) * (e / (a + e)) * (a + e)⁻¹ ^ 3 * (a + e) ^ (1 / 2 : ℝ) *
        ((a + e) * (e / (a + e)) * (a / (a + e))) ^ (-(1 / 4) : ℝ) * jsX a e) := by
        rw [mul_div_cancel₀ e hV.ne']; ring
    _ = _ := by rw [c]; norm_num

theorem jsTwo_v (ha : 0 < a) (he : 0 < e) (hp : 0 < p) (hq : 0 < q) :
    e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a / (a + e)) ^ 2 *
      (q ^ 2 * ((p + (q + a * e / (a + e)))⁻¹ ^ 5 * jdTwo (p + (q + a * e / (a + e))) *
        |Real.exp (-a) * Real.exp (-p) - Real.exp (-(e ^ 2 / (a + e))) *
          Real.exp (-((q + a * e / (a + e)) ^ 2 / (p + (q + a * e / (a + e)))))|)) ≤
      2 * (jsB a e * jsB p (q + a * e / (a + e))) := by
  have hV := add_pos ha he
  have t0 := jdTwo_nonneg hV
  have x0 := div_pos he hV; have x0' := div_pos ha hV
  have hQ : 0 < q + a * e / (a + e) := by positivity
  have t1 := jdTwo_nonneg (add_pos hp hQ)
  have EA := Real.exp_pos (-(e ^ 2 / (a + e)))
  have k1 := shifted ha he hp hq 5 (σ := 0) (κ := 5 / 4) (by norm_num) (by norm_num)
    (F := e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a / (a + e)) ^ 2 *
      |Real.exp (-a) - Real.exp (-(e ^ 2 / (a + e)))|) (G := Real.exp (-p)) (by positivity)
    (by rw [Real.rpow_zero, one_mul, jsX]; exact le_add_of_nonneg_right (Real.exp_pos _).le)
    (Real.exp_pos _).le (B := jsB a e) (by
      have c := collect hV x0 x0' 2 2 (1 / 2) (5 / 4)
      refine le_trans ?_ (jsB_core ha he (e := -(1 / 4)) (e' := 3 / 4) (by norm_num) (by norm_num))
      calc _ ≤ e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a / (a + e)) ^ 2 *
            ((a + e) ^ (1 / 2 : ℝ) * jsX a e) *
            ((a + e) * (e / (a + e)) * (a / (a + e))) ^ (-(5 / 4) : ℝ) := by
            gcongr; exact jsGain ha he (by norm_num) (by norm_num)
        _ = jdTwo (a + e) * ((a + e) * (e / (a + e)) * (a + e)⁻¹ ^ 2 * (a / (a + e)) ^ 2 *
            (a + e) ^ (1 / 2 : ℝ) *
            ((a + e) * (e / (a + e)) * (a / (a + e))) ^ (-(5 / 4) : ℝ) * jsX a e) := by
            rw [mul_div_cancel₀ e hV.ne']; ring
        _ = _ := by rw [c]; norm_num)
  have k2 := shifted ha he hp hq 5 (σ := 1 / 2) (κ := 3 / 4) (by norm_num) (by norm_num)
    (F := e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a / (a + e)) ^ 2 *
      Real.exp (-(e ^ 2 / (a + e)))) (by positivity)
    (jsGain hp hQ (by norm_num) (by norm_num)) (abs_nonneg _) (B := jsB a e) (by
      have c := collect hV x0 x0' 2 2 0 (3 / 4)
      rw [Real.rpow_zero, mul_one] at c
      refine le_trans ?_ (jsB_core ha he (e := 1 / 4) (e' := 5 / 4) (by norm_num) (by norm_num))
      calc _ ≤ e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a / (a + e)) ^ 2 * jsX a e *
            ((a + e) * (e / (a + e)) * (a / (a + e))) ^ (-(3 / 4) : ℝ) := by
            gcongr; unfold jsX; exact le_add_of_nonneg_left (Real.exp_pos _).le
        _ = jdTwo (a + e) * ((a + e) * (e / (a + e)) * (a + e)⁻¹ ^ 2 * (a / (a + e)) ^ 2 *
            ((a + e) * (e / (a + e)) * (a / (a + e))) ^ (-(3 / 4) : ℝ) * jsX a e) := by
            rw [mul_div_cancel₀ e hV.ne']; ring
        _ = _ := by rw [c]; norm_num)
  refine le_trans ?_ ((add_le_add k1 k2).trans_eq (by ring))
  generalize Real.exp (-((q + a * e / (a + e)) ^ 2 / (p + (q + a * e / (a + e))))) = EW
  generalize Real.exp (-(e ^ 2 / (a + e))) = E at EA ⊢
  have tri : |Real.exp (-a) * Real.exp (-p) - E * EW| ≤
      |Real.exp (-a) - E| * Real.exp (-p) + E * |Real.exp (-p) - EW| := by
    rw [show Real.exp (-a) * Real.exp (-p) - E * EW =
      (Real.exp (-a) - E) * Real.exp (-p) + E * (Real.exp (-p) - EW) by ring]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-p)), abs_of_pos EA]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tri
    (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  ring

/-! ### The difference between the shifted and the unshifted line -/

/-- The block `{1, 4}` with a numerator `v ^ 2 y ^ n` and the change of its damping. -/
@[expose] noncomputable def jsMu (d : ℂ) (n : ℕ) (p q : ℝ) : ℂ :=
  ((p + q : ℝ) : ℂ) ^ (-d / 2) * (((p + q)⁻¹ ^ 2 * (q / (p + q)) ^ n *
    (Real.exp (-p) - Real.exp (-(q ^ 2 / (p + q)))) : ℝ) : ℂ)

private theorem cpow_sub_le {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) {r R : ℝ} (hr : 0 < r) (h : r ≤ R) :
    ‖(R : ℂ) ^ (-d / 2 - 2) - (r : ℂ) ^ (-d / 2 - 2)‖ ≤
      5 * ((R - r) / r) * (r⁻¹ ^ 2 * (r⁻¹ ^ 2 * jdTwo r)) := by
  have hn : ‖-d / 2 - 2‖ ≤ 5 := by
    rw [show -d / 2 - 2 = -((d - 4) / 2 + 4) by ring, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]; linarith
  have ne : -d / 2 - 2 ≠ 0 := by
    intro h0
    have e : d - 4 = -8 := by linear_combination -2 * h0
    rw [e] at hd; norm_num at hd
  have key : ∀ x ∈ Icc r R, ‖(-d / 2 - 2) * (x : ℂ) ^ (-d / 2 - 2 - 1)‖ ≤
      5 * (r⁻¹ * (r⁻¹ ^ 2 * (r⁻¹ ^ 2 * jdTwo r))) := by
    intro x hx
    have hx0 : 0 < x := hr.trans_le hx.1
    rw [norm_mul]
    refine mul_le_mul hn ?_ (norm_nonneg _) (by norm_num)
    have re : (-d / 2 - 2 - 1).re < 0 := by
      have h1 := (Complex.abs_re_le_norm (d - 4)).trans hd
      rw [Complex.sub_re, Complex.re_ofNat] at h1
      have := (abs_le.1 h1).1
      simp; linarith
    have m : ‖(x : ℂ) ^ (-d / 2 - 2 - 1)‖ ≤ ‖(r : ℂ) ^ (-d / 2 - 2 - 1)‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hr]
      exact Real.rpow_le_rpow_of_nonpos hr hx.1 re.le
    refine m.trans ?_
    have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [show -d / 2 - 2 - 1 = -d / 2 - (3 : ℕ) by push_cast; ring, Complex.cpow_sub _ _ r0,
      Complex.cpow_natCast, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    calc _ ≤ r⁻¹ ^ 2 * jdTwo r / r ^ 3 := by gcongr; exact jsPow_le hr hd
      _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; ring
  have der : ∀ x ∈ Icc r R, HasDerivWithinAt (fun x : ℝ => (x : ℂ) ^ (-d / 2 - 2))
      ((-d / 2 - 2) * (x : ℂ) ^ (-d / 2 - 2 - 1)) (Icc r R) x := fun x hx =>
    (hasDerivAt_ofReal_cpow_const (hr.trans_le hx.1).ne' ne).hasDerivWithinAt
  have := (convex_Icc r R).norm_image_sub_le_of_norm_hasDerivWithin_le der key
    (left_mem_Icc.2 h) (right_mem_Icc.2 h)
  refine this.trans_eq ?_
  rw [Real.norm_of_nonneg (sub_nonneg.2 h)]
  rw [div_eq_mul_inv]; ring

private theorem pow_sub_le {x y r : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h : |x - y| ≤ r) : ∀ n : ℕ, |x ^ n - y ^ n| ≤ n * r
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_le hx hx1 hy hy1 h n
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    have yn := pow_le_one₀ (n := n) hy hy1
    have yn0 := pow_nonneg hy n
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg yn0]
    push_cast
    nlinarith [abs_nonneg (x ^ n - y ^ n), abs_nonneg (x - y)]

/-- **The difference of the second block**, with a quarter power of the relative shift. -/
theorem jsMu_diff {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) (n : ℕ) (hp : 0 < p) (hq : 0 < q) {D : ℝ}
    (hD : 0 < D) : ‖jsMu d n p (q + D) - jsMu d n p q‖ ≤ (5 + n) * (D / (p + q)) ^ (1 / 4 : ℝ) *
      ((p + q)⁻¹ ^ 4 * jdTwo (p + q) * ((p + q) ^ (1 / 2 : ℝ) * jsX p q +
        (p + q) * Real.exp (-(q ^ 2 / (p + q))))) := by
  have hW := add_pos hp hq
  have hW1 : 0 < p + (q + D) := by positivity
  have t0 := jdTwo_nonneg hW
  -- the three factors
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℂ, A = fun r : ℝ => (r : ℂ) ^ (-d / 2 - 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, Y = fun q => q / (p + q) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun q => Real.exp (-(q ^ 2 / (p + q))) := ⟨_, rfl⟩
  have mu {r : ℝ} (hr : 0 < p + r) :
      jsMu d n p r = A (p + r) * ((Y r ^ n * (Real.exp (-p) - E r) : ℝ) : ℂ) := by
    have r0 : ((p + r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e : ((p + r : ℝ) : ℂ) ^ (-d / 2 - 2) =
        ((p + r : ℝ) : ℂ) ^ (-d / 2) * (((p + r)⁻¹ ^ 2 : ℝ) : ℂ) := by
      rw [show -d / 2 - 2 = -d / 2 - (2 : ℕ) by push_cast; ring, Complex.cpow_sub _ _ r0,
        Complex.cpow_natCast, div_eq_mul_inv]
      push_cast; rw [inv_pow]
    simp only [jsMu, hA, hY, hE, e]; push_cast; ring
  have Yb {r : ℝ} (hr : 0 < r) : 0 ≤ Y r ∧ Y r ≤ 1 := by
    simp only [hY]
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (p + q)⁻¹ ^ 2 * ((p + q)⁻¹ ^ 2 * jdTwo (p + q)) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have nA {r : ℝ} (hr : p + q ≤ r) : ‖A r‖ ≤ ‖A (p + q)‖ := by
    simp only [hA]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hW.trans_le hr),
      Complex.norm_cpow_eq_rpow_re_of_pos hW]
    refine Real.rpow_le_rpow_of_nonpos hW hr ?_
    have h1 := (Complex.abs_re_le_norm (d - 4)).trans hd
    rw [Complex.sub_re, Complex.re_ofNat] at h1
    have := (abs_le.1 h1).1
    simp; linarith
  have A0 : ‖A (p + q)‖ ≤ M := by
    have r0 : ((p + q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    simp only [hA]
    rw [show -d / 2 - 2 = -d / 2 - (2 : ℕ) by push_cast; ring, Complex.cpow_sub _ _ r0,
      Complex.cpow_natCast, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hW.le, hM]
    calc _ ≤ (p + q)⁻¹ ^ 2 * jdTwo (p + q) / (p + q) ^ 2 := by gcongr; exact jsPow_le hW hd
      _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; ring
  have A1 : ‖A (p + (q + D))‖ ≤ M := (nA (by linarith)).trans A0
  have Ad : ‖A (p + (q + D)) - A (p + q)‖ ≤ 5 * (D / (p + q)) * M := by
    have := cpow_sub_le hd hW (show p + q ≤ p + (q + D) by linarith)
    rw [show p + (q + D) - (p + q) = D by ring] at this
    simpa only [hA, hM] using this
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = D / (p + q) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have Yd : |Y (q + D) - Y q| ≤ ρ := by
    have e : Y (q + D) - Y q = D / (p + q) * (p / (p + (q + D))) := by
      simp only [hY]; field_simp; ring
    rw [e, ← hρ, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right ρ0.le ((div_le_one hW1).2 (by linarith))
  have Pd := pow_sub_le (Yb (add_pos hq hD)).1 (Yb (add_pos hq hD)).2 (Yb hq).1 (Yb hq).2 Yd n
  have E0 : 0 < E q := by rw [hE]; exact Real.exp_pos _
  have Ele : E (q + D) ≤ E q := by
    simp only [hE]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_div_iff₀ hW hW1]
    nlinarith [mul_pos hp hq, mul_pos hq hD, mul_pos hp hD, mul_pos (mul_pos hq hD) hp,
      mul_pos (mul_pos hq hD) hq, mul_pos (mul_pos hq hD) hD, mul_pos (mul_pos hp hD) hD]
  have Ed : |E q - E (q + D)| ≤ ρ * (p + q) * E q := by
    have e1 : ρ * (p + q) = D := by rw [hρ]; field_simp
    have e2 : (q + D) ^ 2 / (p + (q + D)) ≤ q ^ 2 / (p + q) + D := by
      rw [div_add' _ _ _ hW.ne', div_le_div_iff₀ hW1 hW]
      nlinarith [mul_pos hp hD, mul_pos (mul_pos hp hD) hp, mul_pos (mul_pos hp hD) hq,
        mul_pos (mul_pos hp hD) hD]
    rw [abs_of_nonneg (by linarith), e1]
    have e3 : E q * Real.exp (-D) ≤ E (q + D) := by
      simp only [hE]; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    nlinarith [Real.add_one_le_exp (-D)]
  -- the two bounds
  have g0 := jsGain hp hq (σ := 1 / 2) (by norm_num) (by norm_num)
  have h1 : 0 ≤ (p + q) ^ (1 / 2 : ℝ) * jsX p q := mul_nonneg (by positivity) (jsX_pos p q).le
  obtain ⟨X, hX⟩ : ∃ X, X = (p + q) ^ (1 / 2 : ℝ) * jsX p q + (p + q) * E q := ⟨_, rfl⟩
  have g0' : |Real.exp (-p) - E q| ≤ (p + q) ^ (1 / 2 : ℝ) * jsX p q := by simpa only [hE] using g0
  have Yn {r : ℝ} (hr : 0 < r) : |Y r ^ n| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (Yb hr).1 _)]; exact pow_le_one₀ (Yb hr).1 (Yb hr).2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have b1 : ‖jsMu d n p (q + D) - jsMu d n p q‖ ≤ (5 + n) * ρ * (M * X) := by
    have e : jsMu d n p (q + D) - jsMu d n p q =
        A (p + (q + D)) * ((Y (q + D) ^ n * (E q - E (q + D)) : ℝ) : ℂ) +
        (A (p + (q + D)) - A (p + q)) * ((Y (q + D) ^ n * (Real.exp (-p) - E q) : ℝ) : ℂ) +
        A (p + q) * (((Y (q + D) ^ n - Y q ^ n) * (Real.exp (-p) - E q) : ℝ) : ℂ) := by
      rw [mu hW, mu hW1]; push_cast; ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have Yn1 := Yn (add_pos hq hD)
    have k1 : ‖A (p + (q + D))‖ * (|Y (q + D) ^ n| * |E q - E (q + D)|) ≤
        M * (1 * (ρ * (p + q) * E q)) := by gcongr
    have k2 : ‖A (p + (q + D)) - A (p + q)‖ * (|Y (q + D) ^ n| * |Real.exp (-p) - E q|) ≤
        5 * ρ * M * (1 * ((p + q) ^ (1 / 2 : ℝ) * jsX p q)) := by rw [← hρ] at Ad; gcongr
    have k3 : ‖A (p + q)‖ * (|Y (q + D) ^ n - Y q ^ n| * |Real.exp (-p) - E q|) ≤
        M * (n * ρ * ((p + q) ^ (1 / 2 : ℝ) * jsX p q)) := by gcongr
    refine (add_le_add (add_le_add k1 k2) k3).trans ?_
    rw [hX]
    have p1 : 0 ≤ ρ * M * ((p + q) * E q) := by positivity
    nlinarith [mul_nonneg hn0 p1]
  have nA' : ‖A (p + (q + D))‖ * (p + (q + D)) ≤ ‖A (p + q)‖ * (p + q) := by
    simp only [hA]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hW1, Complex.norm_cpow_eq_rpow_re_of_pos hW]
    nth_rewrite 2 [← Real.rpow_one (p + (q + D))]
    nth_rewrite 2 [← Real.rpow_one (p + q)]
    rw [← Real.rpow_add hW1, ← Real.rpow_add hW]
    refine Real.rpow_le_rpow_of_nonpos hW (by linarith) ?_
    have h1 := (Complex.abs_re_le_norm (d - 4)).trans hd
    rw [Complex.sub_re, Complex.re_ofNat] at h1
    have := (abs_le.1 h1).1
    simp; linarith
  have b2 : ‖jsMu d n p (q + D) - jsMu d n p q‖ ≤ (5 + n) * (M * X) := by
    have k0 : ‖jsMu d n p q‖ ≤ M * (1 * ((p + q) ^ (1 / 2 : ℝ) * jsX p q)) := by
      rw [mu hW, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have := Yn hq; gcongr
    have k1 : ‖jsMu d n p (q + D)‖ ≤ M * X := by
      rw [mu hW1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have e1 : ρ * (p + q) = D := by rw [hρ]; field_simp
      rw [e1] at Ed
      have t : |Real.exp (-p) - E (q + D)| ≤
          (p + q) ^ (1 / 2 : ℝ) * jsX p q + (p + (q + D)) * E q := by
        rw [show Real.exp (-p) - E (q + D) = (Real.exp (-p) - E q) + (E q - E (q + D)) by ring]
        refine (abs_add_le _ _).trans (add_le_add g0' (Ed.trans ?_))
        exact mul_le_mul_of_nonneg_right (by linarith) E0.le
      have y1 := Yn (add_pos hq hD)
      calc _ ≤ ‖A (p + (q + D))‖ * (1 * ((p + q) ^ (1 / 2 : ℝ) * jsX p q +
            (p + (q + D)) * E q)) := by gcongr
        _ = ‖A (p + (q + D))‖ * ((p + q) ^ (1 / 2 : ℝ) * jsX p q) +
            ‖A (p + (q + D))‖ * (p + (q + D)) * E q := by ring
        _ ≤ M * ((p + q) ^ (1 / 2 : ℝ) * jsX p q) + M * (p + q) * E q := by
            refine add_le_add (mul_le_mul_of_nonneg_right A1 h1) ?_
            exact mul_le_mul_of_nonneg_right (nA'.trans
              (mul_le_mul_of_nonneg_right A0 hW.le)) E0.le
        _ = _ := by rw [hX]; ring
    have k2 : M * (1 * ((p + q) ^ (1 / 2 : ℝ) * jsX p q)) ≤ M * X := by
      rw [hX, one_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) M0
    have X0 : 0 ≤ M * X := by rw [hX]; positivity
    refine (norm_sub_le _ _).trans ((add_le_add k1 (k0.trans k2)).trans ?_)
    nlinarith
  have X0 : 0 ≤ M * X := by rw [hX]; positivity
  have fin : ‖jsMu d n p (q + D) - jsMu d n p q‖ ≤ (5 + n) * ρ ^ (1 / 4 : ℝ) * (M * X) := by
    rcases le_total ρ 1 with h | h
    · refine b1.trans ?_
      have : ρ ≤ ρ ^ (1 / 4 : ℝ) := by
        calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ρ0 h (by norm_num)
      gcongr
    · refine b2.trans ?_
      have := Real.one_le_rpow h (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      refine mul_le_mul_of_nonneg_right ?_ X0
      exact le_mul_of_one_le_right (by positivity) this
  refine fin.trans_eq ?_
  rw [hM, hX, ← hρ]; simp only [hE]; ring

theorem jsTwo_d {d : ℂ} (hd : ‖d - 4‖ ≤ 1 / 50) (n : ℕ) (ha : 0 < a) (he : 0 < e) (hp : 0 < p)
    (hq : 0 < q) : e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a + e)⁻¹ *
        Real.exp (-(e ^ 2 / (a + e))) *
      (q ^ 2 * ‖jsMu d n p (q + a * e / (a + e)) - jsMu d n p q‖) ≤
      2 * (5 + n) * (jsB a e * jsB p q) := by
  have hV := add_pos ha he
  have hW := add_pos hp hq
  have t0 := jdTwo_nonneg hV
  have t1 := jdTwo_nonneg hW
  have x0 := div_pos he hV; have x0' := div_pos ha hV
  have eD : (a + e) * (e / (a + e)) * (a / (a + e)) = a * e / (a + e) := by field_simp
  have hD : 0 < a * e / (a + e) := by positivity
  have hy : q ^ 2 = (p + q) ^ 2 * (q / (p + q)) ^ 2 := by field_simp
  have y0 := div_pos hq hW
  -- the block `{2, 5}` takes the power of the shift
  have v : jdTwo (a + e) * (e * (a + e)⁻¹ ^ 3 * Real.exp (-(e ^ 2 / (a + e))) *
      (a * e / (a + e)) ^ (1 / 4 : ℝ)) ≤ jsB a e := by
    have c := collect hV x0 x0' 3 0 0 (-(1 / 4))
    rw [Real.rpow_zero, pow_zero, mul_one, mul_one, neg_neg, eD, mul_div_cancel₀ e hV.ne'] at c
    refine le_trans ?_ (jsB_core ha he (e := 5 / 4) (e' := 1 / 4) (by norm_num) (by norm_num))
    calc _ = jdTwo (a + e) * (e * (a + e)⁻¹ ^ 3 * (a * e / (a + e)) ^ (1 / 4 : ℝ) *
          Real.exp (-(e ^ 2 / (a + e)))) := by ring
      _ ≤ jdTwo (a + e) * (e * (a + e)⁻¹ ^ 3 * (a * e / (a + e)) ^ (1 / 4 : ℝ) * jsX a e) := by
          gcongr; unfold jsX; exact le_add_of_nonneg_left (Real.exp_pos _).le
      _ = _ := by rw [c]; norm_num
  -- the block `{1, 4}`
  have w : (p + q) ^ (-(1 / 4) : ℝ) * (q ^ 2 * ((p + q)⁻¹ ^ 4 * jdTwo (p + q) *
      ((p + q) ^ (1 / 2 : ℝ) * jsX p q + (p + q) * Real.exp (-(q ^ 2 / (p + q)))))) ≤
      2 * jsB p q := by
    have c1 := powW hW 4 (-(1 / 4) + 1 / 2)
    have c2 := powW hW 4 (-(1 / 4) + 1)
    rw [Real.rpow_add hW] at c1 c2
    rw [Real.rpow_one] at c2
    have k1 := jsB_core hp hq (e := 2) (e' := 0) (by norm_num) (by norm_num)
    have k2 := jsB_two hp hq
    rw [Real.rpow_zero, mul_one, Real.rpow_two] at k1
    refine le_trans (le_of_eq ?_) ((add_le_add k1 k2).trans_eq (two_mul _).symm)
    rw [show (-(7 / 4) : ℝ) = 2 - (4 : ℕ) + (-(1 / 4) + 1 / 2) by norm_num, ← c1,
      show (-(5 / 4) : ℝ) = 2 - (4 : ℕ) + (-(1 / 4) + 1) by norm_num, ← c2, hy]
    ring
  have B0 := jsB_nonneg ha he
  calc _ ≤ e * ((a + e)⁻¹ ^ 2 * jdTwo (a + e)) * (a + e)⁻¹ * Real.exp (-(e ^ 2 / (a + e))) *
        (q ^ 2 * ((5 + n) * (a * e / (a + e) / (p + q)) ^ (1 / 4 : ℝ) *
          ((p + q)⁻¹ ^ 4 * jdTwo (p + q) * ((p + q) ^ (1 / 2 : ℝ) * jsX p q +
            (p + q) * Real.exp (-(q ^ 2 / (p + q))))))) := by
        gcongr; exact jsMu_diff hd n hp hq hD
    _ = (5 + n) * ((jdTwo (a + e) * (e * (a + e)⁻¹ ^ 3 * Real.exp (-(e ^ 2 / (a + e))) *
          (a * e / (a + e)) ^ (1 / 4 : ℝ))) * ((p + q) ^ (-(1 / 4) : ℝ) *
          (q ^ 2 * ((p + q)⁻¹ ^ 4 * jdTwo (p + q) * ((p + q) ^ (1 / 2 : ℝ) * jsX p q +
            (p + q) * Real.exp (-(q ^ 2 / (p + q)))))))) := by
        rw [Real.div_rpow hD.le hW.le, Real.rpow_neg hW.le]; ring
    _ ≤ (5 + n) * (jsB a e * (2 * jsB p q)) := by
        have := jsX_pos p q
        refine mul_le_mul_of_nonneg_left (mul_le_mul v w (by positivity) B0) (by positivity)
    _ = _ := by ring

end QED.ThreeLoopE.SetEF3j
