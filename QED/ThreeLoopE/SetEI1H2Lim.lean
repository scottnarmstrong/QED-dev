/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H2Class
public import QED.ThreeLoopE.SetEI1UStepPrim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.FieldSimp

/-!
# Hölder functions of ratios of polynomials

`H2Lim r`: limits of `r x y` in `y` at the two ends with rate one and constants of polynomial
size in `x`; ratios of polynomials have them (`h2Lim_ratio`). If `g` is Hölder of order `1/2` and
grows more slowly than every power (`H2Fun`), then `g (r x y)` is of class `H2Edge`
(`H2Lim.comp`). This applies to the logarithm and to `D z = Re Li₂ (1 - z)`, also across `z = 0`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog
open QED.TwoLoop.UnitXClose (dilogI dilogKer)

namespace QED.ThreeLoopE

/-! ### Polynomial size -/

/-- Of polynomial size in `W`. -/
def H2Pol (A : ℝ → ℝ) : Prop := Measurable A ∧ ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
  ∀ x > 0, |A x| ≤ C * h2W x ^ n

namespace H2Pol

variable {A B : ℝ → ℝ}

theorem mul (hA : H2Pol A) (hB : H2Pol B) : H2Pol fun x => A x * B x := by
  obtain ⟨hm, n, C, hC, h⟩ := hA
  obtain ⟨hm', k, D, hD, h'⟩ := hB
  refine ⟨hm.mul hm', n + k, C * D, by positivity, fun x hx => ?_⟩
  have := h2W_pos hx
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h x hx) (h' x hx) (abs_nonneg _) (by positivity)

theorem add (hA : H2Pol A) (hB : H2Pol B) : H2Pol fun x => A x + B x := by
  obtain ⟨hm, n, C, hC, h⟩ := hA
  obtain ⟨hm', k, D, hD, h'⟩ := hB
  refine ⟨hm.add hm', n + k, C + D, by positivity, fun x hx => ?_⟩
  have h1 := one_le_h2W hx
  have h2 : h2W x ^ n ≤ h2W x ^ (n + k) := pow_le_pow_right₀ h1 (by omega)
  have h3 : h2W x ^ k ≤ h2W x ^ (n + k) := pow_le_pow_right₀ h1 (by omega)
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((h x hx).trans (by gcongr))
    ((h' x hx).trans (by gcongr)))

theorem abs (hA : H2Pol A) : H2Pol fun x => |A x| := by
  obtain ⟨hm, n, C, hC, h⟩ := hA
  exact ⟨hm.abs, n, C, hC, fun x hx => by rw [abs_abs]; exact h x hx⟩

theorem const (c : ℝ) : H2Pol fun _ => c :=
  ⟨measurable_const, 0, |c|, abs_nonneg _, fun x _ => by simp⟩

theorem id : H2Pol fun x => x :=
  ⟨measurable_id, 1, 1, zero_le_one, fun x hx => by
    rw [abs_of_pos hx, one_mul, pow_one]; exact le_h2W hx⟩

theorem inv : H2Pol fun x => x⁻¹ :=
  ⟨measurable_inv, 1, 1, zero_le_one, fun x hx => by
    rw [abs_of_pos (inv_pos.2 hx), one_mul, pow_one]; exact inv_le_h2W hx⟩

theorem quad (a b c : ℝ) (h : ∀ x, A x = a + b * x + c * (x * x)) : H2Pol A := by
  rw [show A = fun x => a + b * x + c * (x * x) from funext h]
  exact ((const a).add ((const b).mul id)).add ((const c).mul (id.mul id))

end H2Pol

/-- Positive, with inverse of polynomial size. -/
def H2Low (B : ℝ → ℝ) : Prop := (∀ x > 0, 0 < B x) ∧ H2Pol fun x => (B x)⁻¹

theorem h2Low_quad {B : ℝ → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h0 : 0 < a + b + c) (h : ∀ x, B x = a + b * x + c * (x * x)) : H2Low B := by
  have hm : Measurable B := by
    rw [show B = fun x => a + b * x + c * (x * x) from funext h]; fun_prop
  have key (x : ℝ) (hx : 0 < x) : a + b + c ≤ B x * h2W x ^ 2 := by
    have h1 := one_le_h2W hx
    have h2 : 1 ≤ x * h2W x := by unfold h2W; rw [mul_add, mul_inv_cancel₀ hx.ne']; nlinarith
    have h3 : h2W x ≤ h2W x ^ 2 := by nlinarith
    have h4 : (1 : ℝ) ≤ h2W x ^ 2 := one_le_pow₀ h1
    have h5 : 1 ≤ x * h2W x ^ 2 := h2.trans (by gcongr)
    have h6 : 1 ≤ x * x * h2W x ^ 2 := by nlinarith
    rw [h]; nlinarith
  have hp (x : ℝ) (hx : 0 < x) : 0 < B x := by
    have := h0.trans_le (key x hx)
    exact pos_of_mul_pos_left this (by positivity)
  refine ⟨hp, hm.inv, 2, (a + b + c)⁻¹, by positivity, fun x hx => ?_⟩
  have h1 := hp x hx
  rw [abs_of_pos (inv_pos.2 h1), inv_mul_eq_div, le_div_iff₀ h0, inv_mul_le_iff₀ h1]
  exact key x hx

/-! ### Limits with polynomial constants -/

/-- Limits in `y` at both ends at rate one, with constants of polynomial size in `x`. -/
def H2Lim (r : ℝ → ℝ → ℝ) : Prop := Measurable (Function.uncurry r) ∧ ∃ r₀ r₁ : ℝ → ℝ,
  Measurable r₀ ∧ Measurable r₁ ∧ ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x > 0,
    |r₀ x| ≤ C * h2W x ^ n ∧ |r₁ x| ≤ C * h2W x ^ n ∧ ∀ y > 0,
      |r x y - if y < 1 then r₀ x else r₁ x| ≤ C * h2W x ^ n * (h2W y)⁻¹

theorem H2Lim.of_bounds {r : ℝ → ℝ → ℝ} (hr : Measurable (Function.uncurry r)) {r₀ r₁ E : ℝ → ℝ}
    (h0 : H2Pol r₀) (h1 : H2Pol r₁) (hE : H2Pol E)
    (hl : ∀ x > 0, ∀ y > 0, y ≤ 1 → |r x y - r₀ x| ≤ E x * y)
    (hu : ∀ x > 0, ∀ y : ℝ, 1 ≤ y → |r x y - r₁ x| ≤ E x * y⁻¹) : H2Lim r := by
  obtain ⟨-, n, C, hC, h⟩ := (h0.abs.add h1.abs).add hE.abs
  refine ⟨hr, r₀, r₁, h0.1, h1.1, n, 2 * C, by positivity, fun x hx => ?_⟩
  have h2 := h x hx
  have h3 : 0 ≤ C * h2W x ^ n := (abs_nonneg _).trans h2
  have a0 := abs_nonneg (r₀ x)
  have a1 := abs_nonneg (r₁ x)
  have a2 := abs_nonneg (E x)
  rw [abs_of_nonneg (by positivity)] at h2
  have h4 : E x ≤ C * h2W x ^ n := by linarith [le_abs_self (E x)]
  refine ⟨by linarith, by linarith, fun y hy => ?_⟩
  rw [show 2 * C * h2W x ^ n * (h2W y)⁻¹ = C * h2W x ^ n * (2 * (h2W y)⁻¹) by ring]
  split_ifs with hy1
  · have h5 := hl x hx y hy hy1.le
    refine h5.trans ?_
    calc E x * y ≤ (C * h2W x ^ n) * y := by gcongr
      _ ≤ (C * h2W x ^ n) * (2 * (h2W y)⁻¹) := by gcongr; exact h2W_inv_lt hy hy1.le
  · have h5 := hu x hx y (not_lt.1 hy1)
    refine h5.trans ?_
    calc E x * y⁻¹ ≤ (C * h2W x ^ n) * y⁻¹ := by gcongr
      _ ≤ (C * h2W x ^ n) * (2 * (h2W y)⁻¹) := by gcongr; exact h2W_inv_gt hy (not_lt.1 hy1)

private theorem ratio_aux {a₀ a₁ a₂ b₀ b₁ b₂ y : ℝ} (h0 : 0 < b₀) (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂)
    (hy : 0 < y) (hy1 : y ≤ 1) :
    |(a₀ + a₁ * y + a₂ * y ^ 2) / (b₀ + b₁ * y + b₂ * y ^ 2) - a₀ * b₀⁻¹| ≤
      ((|a₁| + |a₂|) * b₀⁻¹ + |a₀| * (b₁ + b₂) * (b₀⁻¹ * b₀⁻¹)) * y := by
  have hd : b₀ ≤ b₀ + b₁ * y + b₂ * y ^ 2 := by
    nlinarith [mul_nonneg h1 hy.le, mul_nonneg h2 (sq_nonneg y)]
  have hd0 := h0.trans_le hd
  have e : (a₀ + a₁ * y + a₂ * y ^ 2) / (b₀ + b₁ * y + b₂ * y ^ 2) - a₀ * b₀⁻¹ =
      ((a₁ + a₂ * y) - a₀ * (b₁ + b₂ * y) * b₀⁻¹) * y / (b₀ + b₁ * y + b₂ * y ^ 2) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hy, abs_of_pos hd0]
  have h3 : |(a₁ + a₂ * y) - a₀ * (b₁ + b₂ * y) * b₀⁻¹| ≤
      |a₁| + |a₂| + |a₀| * (b₁ + b₂) * b₀⁻¹ := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul, abs_of_pos hy]
      nlinarith [abs_nonneg a₂]
    · have h4 : 0 ≤ b₂ * y := by positivity
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 h0), abs_of_nonneg (add_nonneg h1 h4)]
      have h5 : b₁ + b₂ * y ≤ b₁ + b₂ := by nlinarith
      have h6 := abs_nonneg a₀
      gcongr
  calc _ ≤ (|a₁| + |a₂| + |a₀| * (b₁ + b₂) * b₀⁻¹) * y / b₀ := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **Ratios of quadratic polynomials in `y`.** -/
theorem h2Lim_ratio {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ → ℝ} (a0 : H2Pol A₀) (a1 : H2Pol A₁) (a2 : H2Pol A₂)
    (b0 : H2Pol B₀) (b1 : H2Pol B₁) (b2 : H2Pol B₂) (l0 : H2Low B₀) (l1 : ∀ x > 0, 0 ≤ B₁ x)
    (l2 : H2Low B₂) :
    H2Lim fun x y => (A₀ x + A₁ x * y + A₂ x * y ^ 2) / (B₀ x + B₁ x * y + B₂ x * y ^ 2) := by
  have hE :=
    (((a1.abs.add a2.abs).mul l0.2).add ((a0.abs.mul (b1.add b2)).mul (l0.2.mul l0.2))).abs.add
    (((a1.abs.add a0.abs).mul l2.2).add ((a2.abs.mul (b1.add b0)).mul (l2.2.mul l2.2))).abs
  refine H2Lim.of_bounds ?_ (a0.mul l0.2) (a2.mul l2.2) hE (fun x hx y hy hy1 => ?_)
    fun x hx y hy => ?_
  · have := a0.1; have := a1.1; have := a2.1; have := b0.1; have := b1.1; have := b2.1
    unfold Function.uncurry
    fun_prop
  · refine (ratio_aux (l0.1 x hx) (l1 x hx) (l2.1 x hx).le hy hy1).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hy.le
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · have hy0 : 0 < y := by linarith
    have h1 := ratio_aux (a₀ := A₂ x) (a₁ := A₁ x) (a₂ := A₀ x) (l2.1 x hx) (l1 x hx)
      (l0.1 x hx).le (inv_pos.2 hy0) (inv_le_one_of_one_le₀ hy)
    have e : (A₂ x + A₁ x * y⁻¹ + A₀ x * y⁻¹ ^ 2) / (B₂ x + B₁ x * y⁻¹ + B₀ x * y⁻¹ ^ 2) =
        (A₀ x + A₁ x * y + A₂ x * y ^ 2) / (B₀ x + B₁ x * y + B₂ x * y ^ 2) := by
      have p0 := l0.1 x hx
      have p1 := l1 x hx
      have p2 := l2.1 x hx
      have : 0 < B₀ x + B₁ x * y + B₂ x * y ^ 2 := by positivity
      have : 0 < B₂ x + B₁ x * y⁻¹ + B₀ x * y⁻¹ ^ 2 := by positivity
      rw [div_eq_div_iff (by positivity) (by positivity)]
      field_simp
      ring
    rw [e] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hy0).le
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- Ratios of affine functions of `y`. -/
theorem h2Lim_ratio₁ {A₀ A₁ B₀ B₁ : ℝ → ℝ} (a0 : H2Pol A₀) (a1 : H2Pol A₁)
    (b0 : H2Pol B₀) (b1 : H2Pol B₁) (l0 : H2Low B₀) (l1 : H2Low B₁) :
    ∃ r, H2Lim r ∧ ∀ x > 0, ∀ y > 0, r x y = (A₀ x + A₁ x * y) / (B₀ x + B₁ x * y) := by
  refine ⟨_, h2Lim_ratio a0 (a0.add a1) a1 b0 (b0.add b1) b1 l0
    (fun x hx => (add_pos (l0.1 x hx) (l1.1 x hx)).le) l1, fun x hx y hy => ?_⟩
  have p0 := l0.1 x hx
  have p1 := l1.1 x hx
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ### Composition with Hölder functions -/

/-- Hölder of order `1/2`, with growth below every power. -/
structure H2Fun (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  holder : ∃ K : ℝ, 0 ≤ K ∧ ∀ z w, |g z - g w| ≤ K * |z - w| ^ (1 / 2 : ℝ)
  temp : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |g z| ≤ C * (1 + |z|) ^ δ

private theorem comp_temp {g : ℝ → ℝ} (hg : H2Fun g) (n : ℕ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x > 0, ∀ z, |z| ≤ C * h2W x ^ n → |g z| ≤ D * h2W x ^ δ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨D, hD, h⟩ := hg.temp (δ / (n + 1)) (by positivity)
  refine ⟨D * (1 + C) ^ (δ / (n + 1)), by positivity, fun x hx z hz => (h z).trans ?_⟩
  have h1 := one_le_h2W hx
  have h2 : 1 + |z| ≤ (1 + C) * h2W x ^ n := by nlinarith [one_le_pow₀ h1 (n := n)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hD
  calc (1 + |z|) ^ (δ / (n + 1)) ≤ ((1 + C) * h2W x ^ n) ^ (δ / (n + 1)) := by gcongr
    _ = (1 + C) ^ (δ / (n + 1)) * h2W x ^ (n * (δ / (n + 1))) := by
      rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul (by positivity)]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (h2W_rpow_mono hx ?_) (by positivity)
      rw [← mul_div_assoc, div_le_iff₀ hn]; nlinarith

/-- **Hölder functions of ratios.** -/
theorem H2Lim.comp {r : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hr : H2Lim r) (hg : H2Fun g) :
    H2Edge fun x y => g (r x y) := by
  obtain ⟨hm, r₀, r₁, h0, h1, n, C, hC, h⟩ := hr
  obtain ⟨K, hK, hH⟩ := hg.holder
  refine ⟨hg.meas.comp hm, fun x => g (r₀ x), fun x => g (r₁ x), ⟨hg.meas.comp h0, fun δ hδ => ?_⟩,
    ⟨hg.meas.comp h1, fun δ hδ => ?_⟩, fun δ hδ => ?_⟩
  · obtain ⟨D, hD, h2⟩ := comp_temp hg n hC hδ
    exact ⟨D, hD, fun x hx => h2 x hx _ (h x hx).1⟩
  · obtain ⟨D, hD, h2⟩ := comp_temp hg n hC hδ
    exact ⟨D, hD, fun x hx => h2 x hx _ (h x hx).2.1⟩
  obtain ⟨D, hD, h2⟩ := comp_temp hg n (C := 2 * C) (by positivity) (half_pos hδ)
  have hn : (0 : ℝ) < n + 1 := by positivity
  set θ : ℝ := min 1 (δ / (n + 1)) with hθ
  have t0 : 0 < θ := lt_min one_pos (by positivity)
  have t1 : θ ≤ 1 := min_le_left _ _
  have t2 : n * θ ≤ δ := by
    have := min_le_right 1 (δ / (n + 1))
    rw [← hθ, le_div_iff₀ hn] at this
    nlinarith
  refine ⟨θ / 2, half_pos t0, (K * C ^ (1 / 2 : ℝ)) ^ θ * (2 * D) ^ (1 - θ), by positivity,
    fun x hx y hy => ?_⟩
  obtain ⟨k0, k1, k2⟩ := h x hx
  have k2 := k2 y hy
  have w1 := one_le_h2W hx
  have w0 := h2W_pos hx
  have v0 := h2W_pos hy
  have hz : |if y < 1 then r₀ x else r₁ x| ≤ C * h2W x ^ n := by split_ifs <;> assumption
  rw [show (if y < 1 then g (r₀ x) else g (r₁ x)) = g (if y < 1 then r₀ x else r₁ x) by
    split_ifs <;> rfl]
  generalize (if y < 1 then r₀ x else r₁ x) = z at *
  have hCW : 0 ≤ C * h2W x ^ n := by positivity
  have hr : |r x y| ≤ 2 * C * h2W x ^ n := by
    have h3 := abs_sub_abs_le_abs_sub (r x y) z
    have h4 : C * h2W x ^ n * (h2W y)⁻¹ ≤ C * h2W x ^ n * 1 := by
      gcongr; exact inv_le_one_of_one_le₀ (one_le_h2W hy)
    linarith
  have b1 : |g (r x y) - g z| ≤ K * (C * h2W x ^ n * (h2W y)⁻¹) ^ (1 / 2 : ℝ) :=
    (hH _ _).trans (by gcongr)
  have b2 : |g (r x y) - g z| ≤ 2 * D * h2W x ^ (δ / 2) := by
    have h3 := h2 x hx _ hr
    have h4 := h2 x hx z (by linarith)
    linarith [abs_sub (g (r x y)) (g z)]
  generalize |g (r x y) - g z| = d at b1 b2
  rcases le_or_gt d 0 with hd | hd
  · exact hd.trans (by positivity)
  calc d = d ^ θ * d ^ (1 - θ) := by rw [← rpow_add hd]; simp
    _ ≤ (K * (C * h2W x ^ n * (h2W y)⁻¹) ^ (1 / 2 : ℝ)) ^ θ *
        (2 * D * h2W x ^ (δ / 2)) ^ (1 - θ) := by
      have : 0 ≤ 1 - θ := by linarith
      gcongr
    _ = (K * C ^ (1 / 2 : ℝ)) ^ θ * (2 * D) ^ (1 - θ) *
        (h2W x ^ (n * θ / 2) * h2W x ^ (δ / 2 * (1 - θ))) * h2W y ^ (-(θ / 2)) := by
      rw [mul_rpow (x := C * h2W x ^ n) (by positivity) (by positivity),
        mul_rpow (x := C) hC (by positivity), mul_rpow (x := 2 * D) (by positivity) (by positivity),
        ← rpow_mul w0.le, ← rpow_natCast, ← rpow_mul w0.le, inv_rpow v0.le, ← rpow_neg v0.le,
        ← mul_assoc, mul_rpow (by positivity) (by positivity),
        mul_rpow (x := K) hK (by positivity),
        mul_rpow (x := C ^ (1 / 2 : ℝ) * h2W x ^ ((n : ℝ) * (1 / 2))) (by positivity)
          (by positivity),
        mul_rpow (x := C ^ (1 / 2 : ℝ)) (by positivity) (by positivity), ← rpow_mul w0.le,
        ← rpow_mul v0.le,
        show (n : ℝ) * (1 / 2) * θ = n * θ / 2 by ring,
        show -(1 / 2 : ℝ) * θ = -(θ / 2) by ring]
      ring
    _ ≤ _ := by
      rw [← rpow_add w0]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2W_rpow_mono hx ?_)
        (by positivity)) (by positivity)
      nlinarith

/-- Bounded functions with limits. -/
theorem H2Lim.exp_of_bdd {r r' : ℝ → ℝ → ℝ} (hr : H2Lim r) {K : ℝ}
    (e : ∀ x > 0, ∀ y > 0, r x y = r' x y) (h : ∀ x > 0, ∀ y > 0, |r' x y| ≤ K) : H2Exp r' := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h 1 one_pos 1 one_pos)
  have hg : H2Fun fun z => max (-K) (min K z) := by
    refine ⟨by fun_prop, ⟨(2 * K) ^ (1 / 2 : ℝ), by positivity, fun z w => ?_⟩, fun δ hδ =>
      ⟨K, hK, fun z => ?_⟩⟩
    · have h1 : |max (-K) (min K z) - max (-K) (min K w)| ≤ |z - w| :=
        by
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
        exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
      have h2 : |max (-K) (min K z) - max (-K) (min K w)| ≤ 2 * K := by
        rw [abs_le]
        constructor <;> linarith [le_max_left (-K) (min K z), le_max_left (-K) (min K w),
          max_le (by linarith : -K ≤ K) (min_le_left K z),
          max_le (by linarith : -K ≤ K) (min_le_left K w)]
      generalize |max (-K) (min K z) - max (-K) (min K w)| = d at h1 h2
      rcases le_or_gt d 0 with hd | hd
      · exact hd.trans (by positivity)
      calc d = d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) := by rw [← rpow_add hd]; norm_num
        _ ≤ _ := by gcongr
    · refine le_trans ?_ (le_mul_of_one_le_right hK (one_le_rpow (by
        linarith [abs_nonneg z]) hδ.le))
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine (H2Exp.of_edge (hr.comp hg)).congr fun x hx y hy => ?_
  have h1 := abs_le.1 (h x hx y hy)
  rw [e x hx y hy, min_eq_right h1.2, max_eq_right h1.1]

/-- `log (1 + |z|)`. -/
theorem h2Fun_log : H2Fun fun z => log (1 + |z|) := by
  refine ⟨by fun_prop, ⟨2, by norm_num, fun z w => ?_⟩, fun δ hδ => ⟨1 / δ, by positivity,
    fun z => ?_⟩⟩
  · wlog h : |w| ≤ |z| generalizing z w
    · rw [abs_sub_comm, abs_sub_comm z]
      exact this w z (le_of_not_ge h)
    have hz : 0 < 1 + |z| := by positivity
    have hw : 0 < 1 + |w| := by positivity
    rw [abs_of_nonneg (sub_nonneg.2 (log_le_log hw (by linarith))), ← log_div hz.ne' hw.ne']
    set s := |z - w| ^ (1 / 2 : ℝ) with hs
    have hs0 : 0 ≤ s := by positivity
    have hs2 : s ^ 2 = |z - w| := by
      rw [hs, ← rpow_natCast, ← rpow_mul (abs_nonneg _)]; norm_num
    have h1 : (1 + |z|) / (1 + |w|) ≤ (1 + s) ^ 2 := by
      rw [div_le_iff₀ hw]
      have := abs_sub_abs_le_abs_sub z w
      nlinarith [abs_nonneg w, mul_nonneg hs0 (abs_nonneg w),
        mul_nonneg (sq_nonneg s) (abs_nonneg w)]
    calc _ ≤ log ((1 + s) ^ 2) := log_le_log (by positivity) h1
      _ = 2 * log (1 + s) := by rw [log_pow]; norm_num
      _ ≤ 2 * s := by
        have := log_le_sub_one_of_pos (show 0 < 1 + s by positivity)
        linarith
  · have hz : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
    rw [abs_of_nonneg (log_nonneg hz)]
    exact (log_le_rpow_div (by linarith) hδ).trans (le_of_eq (by ring))

/-- The logarithm of a positive ratio. -/
theorem H2Exp.log {r r' ρ : ℝ → ℝ → ℝ} (h : H2Lim r) (h' : H2Lim r')
    (hp : ∀ x > 0, ∀ y > 0, 0 < ρ x y) (e : ∀ x > 0, ∀ y > 0, r x y = ρ x y)
    (e' : ∀ x > 0, ∀ y > 0, r' x y = (ρ x y)⁻¹) : H2Exp fun x y => Real.log (ρ x y) := by
  refine ((H2Exp.of_edge (h.comp h2Fun_log)).sub (.of_edge (h'.comp h2Fun_log))).congr
    fun x hx y hy => ?_
  have h1 := hp x hx y hy
  rw [e x hx y hy, e' x hx y hy, abs_of_pos h1, abs_of_pos (inv_pos.2 h1), ← log_div (by positivity)
    (by positivity)]
  congr 1
  field_simp
  ring

/-! ### The dilogarithm -/

theorem h2_abs_log_le {z : ℝ} (hz : 0 < z) : |log z| ≤ |z - 1| * z ^ (-(1 / 2) : ℝ) := by
  have key {x : ℝ} (hx : 1 ≤ x) : log x ≤ (x - 1) * x ^ (-(1 / 2) : ℝ) := by
    have hx0 : 0 < x := by linarith
    have h1 := self_le_sinh_iff.2 (show 0 ≤ log x / 2 by have := log_nonneg hx; linarith)
    rw [sinh_eq] at h1
    have e1 : exp (log x / 2) = x * x ^ (-(1 / 2) : ℝ) := by
      rw [rpow_def_of_pos hx0]
      nth_rewrite 2 [← exp_log hx0]
      rw [← exp_add]; ring_nf
    have e2 : exp (-(log x / 2)) = x ^ (-(1 / 2) : ℝ) := by rw [rpow_def_of_pos hx0]; ring_nf
    rw [e1, e2] at h1
    linarith
  rcases le_total 1 z with h | h
  · rw [abs_of_nonneg (log_nonneg h), abs_of_nonneg (by linarith)]
    exact key h
  · have h1 := key ((one_le_inv₀ hz).2 h)
    rw [log_inv] at h1
    rw [abs_of_nonpos (log_nonpos hz.le h), abs_of_nonpos (by linarith)]
    refine h1.trans (le_of_eq ?_)
    rw [inv_rpow hz.le, ← rpow_neg hz.le]
    have e1 : z ^ (- -(1 / 2) : ℝ) = z * z ^ (-(1 / 2) : ℝ) := by
      nth_rewrite 2 [← rpow_one z]
      rw [← rpow_add hz]; norm_num
    rw [e1]
    field_simp
    ring

namespace I1UData

theorem h2_D_hasDerivAt {z : ℝ} (h0 : z ≠ 0) : HasDerivAt D (dilogKer (1 - z)) z := by
  have h : (1 : ℝ) - z ≠ 1 := by simpa using h0
  exact ((i1J3_hasDerivAt_dilogI h).comp z ((hasDerivAt_id z).const_sub 1)).congr_deriv (by simp)

theorem h2_D_continuous : Continuous D :=
  i1J3_continuous_dilogI.comp (continuous_const.sub continuous_id)

theorem h2_dilogKer_le {z : ℝ} (h0 : z ≠ 0) :
    |dilogKer (1 - z)| ≤ 2 * |z| ^ (-(1 / 2) : ℝ) := by
  unfold dilogKer
  have hp : 0 < |z| ^ (-(1 / 2) : ℝ) := rpow_pos_of_pos (abs_pos.2 h0) _
  split_ifs with h
  · obtain rfl : z = 1 := by linarith
    norm_num
  rw [sub_sub_cancel, abs_div, div_le_iff₀ (abs_pos.2 h)]
  rcases lt_or_gt_of_ne h0 with hz | hz
  · have hz' : 0 < |z| := abs_pos.2 h0
    rw [← log_abs, abs_of_pos (show 0 < 1 - z by linarith), show 1 - z = 1 + |z| by
      rw [abs_of_neg hz]; ring]
    have h1 := h2_abs_log_le hz'
    have h2 : |(|z| - 1)| ≤ 1 + |z| := by rw [abs_le]; constructor <;> linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hp.le]
  · have h1 := h2_abs_log_le hz
    rw [abs_of_pos hz] at hp ⊢
    rw [abs_sub_comm 1 z]
    nlinarith [mul_nonneg (abs_nonneg (z - 1)) hp.le]

theorem h2_sqrt_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => 4 * x ^ (1 / 2 : ℝ)) (2 * x ^ (-(1 / 2) : ℝ)) x := by
  refine ((hasDerivAt_rpow_const (p := 1 / 2) (.inl hx.ne')).const_mul 4).congr_deriv ?_
  norm_num
  ring

/-- Hölder on a half-line, for `ς = 1` or `ς = -1`. -/
theorem h2_D_half {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) :
    |D (ς * w) - D (ς * z)| ≤ 4 * (w - z) ^ (1 / 2 : ℝ) := by
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  have mono {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) :
      MonotoneOn (fun x : ℝ => 4 * x ^ (1 / 2 : ℝ) + τ * D (ς * x)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ((continuous_const.mul (continuous_id.rpow_const fun _ => .inr (by norm_num))).add
        (continuous_const.mul (h2_D_continuous.comp (by fun_prop)))).continuousOn
    all_goals
      rw [interior_Ici]
      intro x hx
      have hx : 0 < x := hx
      have h1 : HasDerivAt (fun x : ℝ => D (ς * x)) (dilogKer (1 - ς * x) * ς) x := by
        have h2 := (hasDerivAt_id x).const_mul ς
        rw [mul_one] at h2
        exact (h2_D_hasDerivAt (mul_ne_zero hς0 hx.ne')).comp x h2
      have h3 : HasDerivAt (fun x : ℝ => 4 * x ^ (1 / 2 : ℝ) + τ * D (ς * x)) _ x :=
        (h2_sqrt_deriv hx).add (h1.const_mul τ)
    · exact h3.differentiableAt.differentiableWithinAt
    · rw [h3.deriv]
      have h4 := h2_dilogKer_le (mul_ne_zero hς0 hx.ne')
      rw [abs_mul, hς1, one_mul, abs_of_pos hx] at h4
      have h5 : |τ * (dilogKer (1 - ς * x) * ς)| ≤ 2 * x ^ (-(1 / 2) : ℝ) := by
        have : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
        rw [abs_mul, abs_mul, this, hς1, one_mul, mul_one]; exact h4
      linarith [(abs_le.1 h5).1]
  have hw : 0 ≤ w := hz.trans hzw
  have h1 := mono (.inl rfl) hz hw hzw
  have h2 := mono (.inr rfl) hz hw hzw
  have h3 : w ^ (1 / 2 : ℝ) ≤ z ^ (1 / 2 : ℝ) + (w - z) ^ (1 / 2 : ℝ) := by
    have := rpow_add_le_add_rpow hz (sub_nonneg.2 hzw) (p := 1 / 2) (by norm_num) (by norm_num)
    simpa using this
  beta_reduce at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem h2_D_holder (z w : ℝ) : |D z - D w| ≤ 8 * |z - w| ^ (1 / 2 : ℝ) := by
  have half (z w : ℝ) (h : 0 ≤ z * w) : |D z - D w| ≤ 4 * |z - w| ^ (1 / 2 : ℝ) := by
    obtain ⟨ς, hς, hz, hw⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ z = ς * |z| ∧ w = ς * |w| := by
      rcases mul_nonneg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h1, one_mul], by rw [abs_of_nonneg h2, one_mul]⟩
      · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h1]; ring, by rw [abs_of_nonpos h2]; ring⟩
    have hs : |z - w| = |(|z| - |w|)| := by
      have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
      nth_rewrite 1 [hz, hw]
      rw [← mul_sub, abs_mul, hς1, one_mul]
    rw [hs, hz, hw]
    simp only [abs_mul, abs_abs, show |ς| = 1 by rcases hς with rfl | rfl <;> simp, one_mul]
    rcases le_total |w| |z| with h1 | h1
    · have := h2_D_half hς (abs_nonneg w) h1
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      rcases hς with rfl | rfl <;> simpa using this
    · have := h2_D_half hς (abs_nonneg z) h1
      rw [abs_of_nonpos (sub_nonpos.2 h1), neg_sub, abs_sub_comm (D _)]
      rcases hς with rfl | rfl <;> simpa using this
  rcases le_or_gt 0 (z * w) with h | h
  · refine (half z w h).trans ?_
    have : 0 ≤ |z - w| ^ (1 / 2 : ℝ) := by positivity
    linarith
  · have h1 := half z 0 (by simp)
    have h2 := half 0 w (by simp)
    have hs : |z - w| = |z| + |w| := by
      rcases mul_neg_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_of_pos a, abs_of_neg b, abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg a, abs_of_pos b, abs_of_neg (by linarith)]; ring
    have h3 : |z - 0| ^ (1 / 2 : ℝ) ≤ |z - w| ^ (1 / 2 : ℝ) := by
      rw [hs, sub_zero]; gcongr; linarith [abs_nonneg w]
    have h4 : |0 - w| ^ (1 / 2 : ℝ) ≤ |z - w| ^ (1 / 2 : ℝ) := by
      rw [hs, zero_sub, abs_neg]; gcongr; linarith [abs_nonneg z]
    linarith [abs_sub_le (D z) (D 0) (D w)]

/-- Growth of `D`: below every power. -/
theorem h2_D_temp {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |D z| ≤ C * (1 + |z|) ^ δ := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h2_D_continuous.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
  -- logarithms
  have hl {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (b : ℝ) (hxb : x ≤ b) (hyb : y ≤ b) :
      log x * log y ≤ (2 / δ) ^ 2 * b ^ δ := by
    have hb : 0 < b := by linarith
    have l (x : ℝ) (hx : 1 ≤ x) (hxb : x ≤ b) : log x ≤ 2 / δ * b ^ (δ / 2) := by
      refine (log_le_log (by linarith) hxb).trans ((log_le_rpow_div hb.le (half_pos hδ)).trans ?_)
      rw [div_eq_mul_inv, inv_div, mul_comm]
    calc log x * log y ≤ (2 / δ * b ^ (δ / 2)) * (2 / δ * b ^ (δ / 2)) := by
          gcongr
          · exact log_nonneg hy
          · exact l x hx hxb
          · exact l y hy hyb
      _ = (2 / δ) ^ 2 * (b ^ (δ / 2) * b ^ (δ / 2)) := by ring
      _ = _ := by rw [← rpow_add hb, add_halves]
  have hpos (z : ℝ) (hz : 1 ≤ z) (b : ℝ) (hzb : z ≤ b) : |D z| ≤ (A + (2 / δ) ^ 2) * b ^ δ := by
    have hz0 : 0 < z := by linarith
    have h1 := i1J3_dilogI_landen hz0
    have h2 : D (1 / z) + D z = -(log z ^ 2) / 2 := h1
    have h3 := hA (1 / z) ⟨by linarith [one_div_pos.2 hz0], (div_le_one hz0).2 hz⟩
    rw [Real.norm_eq_abs] at h3
    have h4 := hl hz hz b hzb hzb
    have h5 : 1 ≤ b ^ δ := one_le_rpow (by linarith) hδ.le
    have h6 := sq_nonneg (log z)
    rw [abs_le] at h3 ⊢
    constructor <;> nlinarith
  refine ⟨A + (2 / δ) ^ 2 + A + (2 / δ) ^ 2 + π ^ 2 / 6, by positivity, fun z => ?_⟩
  have h5 : 1 ≤ (1 + |z|) ^ δ := one_le_rpow (by linarith [abs_nonneg z]) hδ.le
  have q0 : 0 ≤ (2 / δ) ^ 2 := by positivity
  have q1 : 0 ≤ π ^ 2 / 6 := by positivity
  have q2 := mul_le_mul_of_nonneg_left h5 q0
  have q3 := mul_le_mul_of_nonneg_left h5 q1
  have q4 := mul_le_mul_of_nonneg_left h5 hA0
  rcases le_or_gt |z| 1 with h | h
  · have := hA z (abs_le.1 h)
    rw [Real.norm_eq_abs] at this
    nlinarith
  rcases lt_or_ge 0 z with hz | hz
  · rw [abs_of_pos hz] at h
    have := hpos z h.le (1 + |z|) (by rw [abs_of_pos hz]; linarith)
    nlinarith
  · rw [abs_of_nonpos hz] at h
    have h1 := i1J3_dilogI_reflection (x := z) (by linarith) (by linarith)
    have h2 := hpos (1 - z) (by linarith) (1 + |z|) (by rw [abs_of_nonpos hz]; linarith)
    have e1 : D (1 - z) = dilogI z := by rw [D, sub_sub_cancel]
    have h3 := hl (x := -z) (y := 1 - z) h.le (by linarith) (1 + |z|)
      (by rw [abs_of_nonpos hz]; linarith) (by rw [abs_of_nonpos hz]; linarith)
    have h4 : 0 ≤ log (-z) * log (1 - z) :=
      mul_nonneg (log_nonneg h.le) (log_nonneg (by linarith))
    rw [e1] at h2
    rw [← log_neg_eq_log z] at h1
    have e2 : D z = dilogI (1 - z) := rfl
    rw [abs_le] at h2 ⊢
    rw [e2]
    constructor <;> nlinarith

theorem h2Fun_D : H2Fun D := ⟨h2_D_continuous.measurable, ⟨8, by norm_num, h2_D_holder⟩,
  fun _ => h2_D_temp⟩

/-- `D` is Lipschitz away from `0` on the right. -/
theorem h2_D_lip {c z w : ℝ} (hc : 0 < c) (hz : c ≤ z) (hw : c ≤ w) :
    |D z - D w| ≤ 2 * c ^ (-(1 / 2) : ℝ) * |z - w| := by
  have := (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le (f := D)
    (f' := fun z => dilogKer (1 - z)) (C := 2 * c ^ (-(1 / 2) : ℝ))
    (fun x hx => (h2_D_hasDerivAt (hc.trans_le hx).ne').hasDerivWithinAt) (fun x hx => ?_) hw hz
  · simpa [Real.norm_eq_abs] using this
  · have hx0 : 0 < x := hc.trans_le hx
    refine (h2_dilogKer_le hx0.ne').trans ?_
    rw [abs_of_pos hx0]
    gcongr 2 * ?_
    exact rpow_le_rpow_of_nonpos hc hx (by norm_num)

end I1UData

theorem h2_log_lip {c z w : ℝ} (hc : 0 < c) (hz : c ≤ z) (hw : c ≤ w) :
    |log z - log w| ≤ c⁻¹ * |z - w| := by
  have := (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le (f := log)
    (f' := fun z => z⁻¹) (C := c⁻¹)
    (fun x hx => (hasDerivAt_log (hc.trans_le hx).ne').hasDerivWithinAt) (fun x hx => ?_) hw hz
  · simpa [Real.norm_eq_abs] using this
  · have hx0 : 0 < x := hc.trans_le hx
    rw [Real.norm_of_nonneg (inv_pos.2 hx0).le]
    exact inv_anti₀ hc hx

/-! ### A removable singularity that moves -/

/-- `y / (y - b x) * Δ x y`, where `Δ` vanishes at `y = b x`. -/
theorem h2_removable {Δ : ℝ → ℝ → ℝ} {Δ₁ b E : ℝ → ℝ} {c K : ℝ} (hc : 0 < c)
    (hm : Measurable (Function.uncurry fun x y => y / (y - b x) * Δ x y)) (h1 : Measurable Δ₁)
    (hE : H2Pol E) (hΔ : ∀ x > 0, ∀ y > 0, |Δ x y| ≤ K * |y - b x| / (y + c))
    (hΔ₁ : ∀ x > 0, ∀ y > 0, |Δ x y - Δ₁ x| ≤ E x / y) (hb : ∀ x > 0, 0 ≤ b x ∧ b x ≤ E x)
    (hK : ∀ x > 0, |Δ₁ x| ≤ K) : H2Exp fun x y => y / (y - b x) * Δ x y := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 1 one_pos)
  have key (x : ℝ) (hx : 0 < x) (y : ℝ) (hy : 0 < y) :
      |y / (y - b x) * Δ x y| ≤ K * (y / (y + c)) := by
    rcases eq_or_ne y (b x) with h | h
    · rw [h, sub_self, div_zero, zero_mul, abs_zero, ← h]; positivity
    · have h2 : 0 < |y - b x| := abs_pos.2 (sub_ne_zero.2 h)
      rw [abs_mul, abs_div, abs_of_pos hy]
      refine (mul_le_mul_of_nonneg_left (hΔ x hx y hy) (by positivity)).trans (le_of_eq ?_)
      field_simp
  refine H2Lim.exp_of_bdd (K := K) (H2Lim.of_bounds hm (r₀ := fun _ => 0) (r₁ := Δ₁)
    (E := fun x => K * c⁻¹ + (1 + K) * |E x|) (.const 0) ⟨h1, 0, K, hK0, fun x hx => by
      simpa using hK x hx⟩ ((H2Pol.const _).add ((H2Pol.const _).mul hE.abs))
      (fun x hx y hy _ => ?_)
      fun x hx y hy => ?_) (fun _ _ _ _ => rfl) fun x hx y hy => ?_
  · rw [sub_zero]
    refine (key x hx y hy).trans ?_
    have h3 : y / (y + c) ≤ c⁻¹ * y := by
      rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_left hy.le hc (by linarith)
    have h4 : 0 ≤ (1 + K) * |E x| * y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hK0]
  · have hy0 : 0 < y := by linarith
    obtain ⟨b0, b1⟩ := hb x hx
    have hE0 : 0 ≤ E x := b0.trans b1
    have goal' : |y / (y - b x) * Δ x y - Δ₁ x| ≤ (1 + K) * E x * y⁻¹ := by
      rcases eq_or_ne y (b x) with h | h
      · rw [← h, sub_self, div_zero, zero_mul, zero_sub, abs_neg]
        refine (hK x hx).trans ?_
        have h3 : 1 ≤ E x * y⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hy0]; linarith
        nlinarith
      · have h2 : y - b x ≠ 0 := sub_ne_zero.2 h
        have h3 : 0 < |y - b x| := abs_pos.2 h2
        have e : y / (y - b x) * Δ x y - Δ₁ x = (Δ x y - Δ₁ x) + b x / (y - b x) * Δ x y := by
          field_simp; ring
        rw [e]
        have h4 : |b x / (y - b x) * Δ x y| ≤ K * E x * y⁻¹ := by
          rw [abs_mul, abs_div, abs_of_nonneg b0]
          calc b x / |y - b x| * |Δ x y| ≤ b x / |y - b x| * (K * |y - b x| / (y + c)) := by
                gcongr; exact hΔ x hx y hy0
            _ = K * b x / (y + c) := by field_simp
            _ ≤ K * E x / y := by gcongr; linarith
            _ = _ := div_eq_mul_inv _ _
        have h5 := hΔ₁ x hx y hy0
        rw [div_eq_mul_inv] at h5
        refine (abs_add_le _ _).trans ((add_le_add h5 h4).trans (le_of_eq (by ring)))
    refine goal'.trans ?_
    rw [abs_of_nonneg hE0]
    gcongr
    have : 0 ≤ K * c⁻¹ := by positivity
    linarith
  · refine (key x hx y hy).trans (mul_le_of_le_one_right hK0 ?_)
    rw [div_le_one (by positivity)]
    linarith

end QED.ThreeLoopE
