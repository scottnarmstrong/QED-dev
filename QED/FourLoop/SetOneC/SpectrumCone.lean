/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.FlowLines
public import QED.FourLoop.SetOneC.SpectrumSimplex

/-!
# Convex combinations of denominators at rotated energies

At rotated loop energies all line denominators lie in a common half plane, with a lower bound by
the square of the line momentum. So a convex combination of the denominators is bounded below by
the convex combination of the squares. There are two versions:

* `rect_lower`: at fixed spatial momenta, for all rotation parameters in a rectangle;
* `tilt_lower`: for all momenta, at the fixed energy factor `1 + s i`.
-/

@[expose] public section

open Complex MeasureTheory
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.Integration.ThreeLoop
open QED.WickModel

namespace QED.FourLoop.DressedLoop.Spectrum

noncomputable section

variable {z : ℂ} {a ε t : ℝ} {y : Fin 3 → ℝ}

theorem den_re (M : ℝ) : (denC M ε (mk (z * t + a) y)).re =
    -(z.re * t + a) ^ 2 + (z.im * t) ^ 2 + (sq3 y + M ^ 2) := by
  rw [denC_mk]
  simp only [sub_re, add_re, neg_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, pow_two, add_im,
    mul_im]
  ring

theorem den_im (M : ℝ) : (denC M ε (mk (z * t + a) y)).im =
    -(2 * (z.re * t + a) * (z.im * t)) - ε := by
  rw [denC_mk]
  simp only [sub_im, add_im, neg_im, ofReal_re, mul_im, ofReal_im, I_re, I_im, pow_two, add_re,
    mul_re]
  ring

/-- The imaginary part is negative, with a quadratic bound. -/
theorem den_im_le (hr : 1 / 2 ≤ z.re) (hi : 0 ≤ z.im) (ha : z.im * a ^ 2 ≤ ε / 4) (M : ℝ) :
    z.im * t ^ 2 / 2 + ε / 2 ≤ -(denC M ε (mk (z * t + a) y)).im := by
  rw [den_im]
  have h1 : 0 ≤ z.im * (t + 2 * a) ^ 2 := by positivity
  have h2 : 0 ≤ (z.re - 1 / 2) * (z.im * t ^ 2) := mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- **Lower bound on the rectangle**, for every large coefficient `K`. -/
theorem rect_lower (ε a : ℝ) (hε : 0 < ε) (y : Fin 3 → ℝ) (M : ℝ) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
    ∀ K, K₀ ≤ K → ∀ z : ℂ, 1 / 2 ≤ z.re → 0 ≤ z.im → z.im ≤ 1 → z.im * a ^ 2 ≤ ε / 4 →
      ∀ t : ℝ, (1 + t ^ 2) / 8 ≤ (-1) * (denC M ε (mk (z * t + a) y)).re +
        (-K) * (denC M ε (mk (z * t + a) y)).im := by
  have hY : 0 ≤ sq3 y + M ^ 2 := add_nonneg (sq3_nonneg y) (sq_nonneg M)
  refine ⟨2 + 2 * (a ^ 2 + (sq3 y + M ^ 2) + 1) / ε, by positivity, fun K hK z hr hi h1 ha t => ?_⟩
  have h := den_im_le (t := t) (y := y) hr hi ha M
  have hK2 : 2 ≤ K := le_trans (by have : 0 ≤ 2 * (a ^ 2 + (sq3 y + M ^ 2) + 1) / ε := by positivity
                                   linarith) hK
  have hK3 : a ^ 2 + (sq3 y + M ^ 2) + 1 ≤ K * (ε / 2) := by
    have : 2 * (a ^ 2 + (sq3 y + M ^ 2) + 1) / ε ≤ K := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have h2 : K * (z.im * t ^ 2 / 2 + ε / 2) ≤ K * -(denC M ε (mk (z * t + a) y)).im :=
    mul_le_mul_of_nonneg_left h (by linarith)
  rw [den_re]
  have h3 : (z.im * t) ^ 2 ≤ z.im * t ^ 2 := by
    have : 0 ≤ z.im * (1 - z.im) * t ^ 2 :=
      mul_nonneg (mul_nonneg hi (by linarith)) (sq_nonneg t)
    nlinarith
  have h4 : z.im * t ^ 2 ≤ K * (z.im * t ^ 2 / 2) := by
    have : 0 ≤ (K - 2) * (z.im * t ^ 2 / 2) := mul_nonneg (by linarith) (by positivity)
    linarith
  have h5 : t ^ 2 / 8 - a ^ 2 ≤ (z.re * t + a) ^ 2 := by
    have h6 : t ^ 2 / 4 ≤ (z.re * t) ^ 2 := by
      have : 0 ≤ (z.re - 1 / 2) * (z.re + 1 / 2) * t ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg t)
      nlinarith
    nlinarith [sq_nonneg (z.re * t + 2 * a)]
  linarith

/-- **Lower bound at the energy factor `1 + s i`**, for every small coefficient `κ > 0`. -/
theorem tilt_lower {s : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (ha : s * a ^ 2 ≤ ε / 4) (q : Fin 3 → ℝ) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ c, 0 < c ∧ ∀ (t : ℝ) (v : Fin 3 → ℝ) (M : ℝ),
        c * nu (Fin.cons t v : Fin 4 → ℝ) ^ 2 ≤
          κ * (denC M ε (mk ((1 + s * I) * t + a) (v + q))).re +
            (-1) * (denC M ε (mk ((1 + s * I) * t + a) (v + q))).im := by
  refine ⟨min (s / 8) (ε / (8 * (1 + a ^ 2))), lt_min (by positivity) (by positivity),
    fun κ hκ hκ' => ?_⟩
  have hκ1 : κ ≤ s / 8 := hκ'.trans (min_le_left _ _)
  have hκ2 : κ * (1 + a ^ 2) ≤ ε / 8 := by
    have := hκ'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let c₀ := min κ (min (s / 4) (ε / 8))
  have hc₀ : 0 < c₀ := lt_min hκ (lt_min (by positivity) (by positivity))
  refine ⟨c₀ / (3 * (1 + ‖q‖) ^ 2), by positivity, fun t v M => ?_⟩
  have hr : ((1 : ℂ) + s * I).re = 1 := by simp
  have hi : ((1 : ℂ) + s * I).im = s := by simp
  have h := den_im_le (z := 1 + s * I) (t := t) (y := v + q) (by rw [hr]; norm_num)
    (by rw [hi]; exact hs.le) (by rw [hi]; exact ha) M
  rw [hi] at h
  have hre := den_re (z := 1 + s * I) (a := a) (ε := ε) (t := t) (y := v + q) M
  rw [hr, hi] at hre
  rw [hre]
  have hy : ‖v + q‖ ^ 2 ≤ sq3 (v + q) := norm_sq_le_sq3 _
  have hκM : 0 ≤ κ * M ^ 2 := by positivity
  have hX : (1 * t + a) ^ 2 ≤ 2 * t ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (t - a)]
  have h1 : c₀ * (1 + t ^ 2 + ‖v + q‖ ^ 2) ≤
      κ * (-(1 * t + a) ^ 2 + (s * t) ^ 2 + (sq3 (v + q) + M ^ 2)) + (s * t ^ 2 / 2 + ε / 2) := by
    have e1 : c₀ * ‖v + q‖ ^ 2 ≤ κ * sq3 (v + q) :=
      mul_le_mul (min_le_left _ _) hy (sq_nonneg _) hκ.le
    have e2 : c₀ * t ^ 2 ≤ s / 4 * t ^ 2 :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)
    have e3 : c₀ ≤ ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have e4 : κ * (1 * t + a) ^ 2 ≤ κ * (2 * t ^ 2 + 2 * a ^ 2) :=
      mul_le_mul_of_nonneg_left hX hκ.le
    have e5 : κ * t ^ 2 ≤ s / 8 * t ^ 2 := mul_le_mul_of_nonneg_right hκ1 (sq_nonneg _)
    have e6 : 0 ≤ κ * (s * t) ^ 2 := by positivity
    nlinarith
  have h2 : nu (Fin.cons t v : Fin 4 → ℝ) ≤ (1 + ‖q‖) * (1 + |t| + ‖v + q‖) := by
    have h3 := norm_cons_le t v
    have h4 : ‖v‖ ≤ ‖v + q‖ + ‖q‖ := by simpa using norm_sub_le (v + q) q
    unfold nu
    nlinarith [abs_nonneg t, norm_nonneg q, norm_nonneg (v + q),
      mul_nonneg (norm_nonneg q) (abs_nonneg t),
      mul_nonneg (norm_nonneg q) (norm_nonneg (v + q))]
  have h3 : nu (Fin.cons t v : Fin 4 → ℝ) ^ 2 ≤
      (1 + ‖q‖) ^ 2 * (3 * (1 + t ^ 2 + ‖v + q‖ ^ 2)) := by
    refine (pow_le_pow_left₀ (nu_pos _).le h2 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_abs t, sq_nonneg (1 - |t|), sq_nonneg (1 - ‖v + q‖), sq_nonneg (|t| - ‖v + q‖)]
  calc c₀ / (3 * (1 + ‖q‖) ^ 2) * nu (Fin.cons t v : Fin 4 → ℝ) ^ 2
      ≤ c₀ / (3 * (1 + ‖q‖) ^ 2) * ((1 + ‖q‖) ^ 2 * (3 * (1 + t ^ 2 + ‖v + q‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = c₀ * (1 + t ^ 2 + ‖v + q‖ ^ 2) := by
        have : (1 + ‖q‖) ≠ 0 := by positivity
        field_simp
    _ ≤ _ := h1.trans (by linarith)

/-- A linear lower bound on each denominator passes to nonnegative combinations. -/
theorem comb_lower {ι : Type*} [Fintype ι] {x u : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {D : ι → ℂ}
    {α β : ℝ} (h : ∀ i, u i ≤ α * (D i).re + β * (D i).im) :
    ∑ i, x i * u i ≤ (|α| + |β|) * ‖∑ i, (x i : ℂ) * D i‖ := by
  set S := ∑ i, (x i : ℂ) * D i with hS
  have h1 : ∑ i, x i * u i ≤ α * S.re + β * S.im := by
    have hr : S.re = ∑ i, x i * (D i).re := by simp [hS]
    have hi : S.im = ∑ i, x i * (D i).im := by simp [hS]
    rw [hr, hi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (h i) (hx i)
    linarith
  have h2 := abs_re_le_norm S
  have h3 := abs_im_le_norm S
  have h4 : α * S.re ≤ |α| * ‖S‖ := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have h5 : β * S.im ≤ |β| * ‖S‖ := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
  linarith

/-! ### Numerators -/

/-- A numerator of degree `d` on the rectangle, at fixed spatial momenta. -/
theorem num_rect {Nc : (Fin 4 → ℂ) → ℂ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hN : ∀ w, ‖Nc w‖ ≤ C * (1 + ‖w‖) ^ d) (a : ℝ) (y : Fin 3 → ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ z ∈ rotRect 1, ∀ t : ℝ, ‖Nc (mk (z * t + a) y)‖ ≤ B * nu t ^ d := by
  refine ⟨C * (4 + |a| + ‖y‖) ^ d, by positivity, fun z hz t => (hN _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hC
  have h1 := QED.ChainProof.SetALinkV.norm_mk_le (z * t + a) y
  have h2 : ‖z * t + a‖ ≤ 3 * |t| + |a| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_le_three_of_mem_rotRect hz le_rfl, abs_nonneg t]
  unfold nu
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg t, abs_nonneg a, norm_nonneg y]

/-- A numerator of degree `d` at the energy factor `1 + s i`. -/
theorem num_tilt {Nc : (Fin 4 → ℂ) → ℂ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hN : ∀ w, ‖Nc w‖ ≤ C * (1 + ‖w‖) ^ d) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (a : ℝ)
    (q : Fin 3 → ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ (t : ℝ) (v : Fin 3 → ℝ),
      ‖Nc (mk ((1 + s * I) * t + a) (v + q))‖ ≤ B * nu (Fin.cons t v : Fin 4 → ℝ) ^ d := by
  refine ⟨C * (4 + |a| + ‖q‖) ^ d, by positivity, fun t v => (hN _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hC
  have h1 := QED.ChainProof.SetALinkV.norm_mk_le ((1 + s * I) * t + a) (v + q)
  have h2 : ‖(1 + s * I) * t + a‖ ≤ 2 * |t| + |a| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_rot_le hs.le hs1, abs_nonneg t]
  have h3 := norm_add_le v q
  have h4 : |t| ≤ ‖(Fin.cons t v : Fin 4 → ℝ)‖ := by
    simpa using norm_le_pi_norm (Fin.cons t v : Fin 4 → ℝ) 0
  have h5 : ‖v‖ ≤ ‖(Fin.cons t v : Fin 4 → ℝ)‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    simpa using norm_le_pi_norm (Fin.cons t v : Fin 4 → ℝ) i.succ
  unfold nu
  nlinarith [abs_nonneg t, abs_nonneg a, norm_nonneg q, norm_nonneg v,
    mul_nonneg (abs_nonneg a) (norm_nonneg (Fin.cons t v : Fin 4 → ℝ)),
    mul_nonneg (norm_nonneg q) (norm_nonneg (Fin.cons t v : Fin 4 → ℝ))]

end

end QED.FourLoop.DressedLoop.Spectrum

end
