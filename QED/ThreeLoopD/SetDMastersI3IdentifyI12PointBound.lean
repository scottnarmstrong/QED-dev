/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12Def
import QED.ThreeLoopD.SetDMastersI12RestBounds

/-!
# Power bounds for the unsplit I₁₂ subtractions

The two subtractions are controlled by separated powers of the positive
arguments. The bounds apply across the strip connecting the local source
definition with the region of absolute convergence.
-/

@[expose] public section

open Complex Set
open scoped Interval

namespace QED.ThreeLoopD

private theorem i12_cpow_diff_le {a : ℂ} {q p M : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) (hM : ∀ t ∈ Ioc q p, t ^ (a.re - 1) ≤ M) :

    ‖(p : ℂ) ^ a - (q : ℂ) ^ a‖ ≤ ‖a‖ * ((p - q) * M) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h0 : (0 : ℝ) ∉ [[q, p]] := by
    rw [uIcc_of_le hqp]
    intro h
    linarith [h.1]
  have ha1 : a - 1 ≠ -1 := fun h => ha (by linear_combination h)
  have he := integral_cpow (a := q) (b := p) (r := a - 1) (Or.inr ⟨ha1, h0⟩)
  rw [sub_add_cancel] at he
  have H : (p : ℂ) ^ a - (q : ℂ) ^ a = a * (∫ t in q..p, (t : ℂ) ^ (a - 1)) := by
    rw [he]
    field_simp
  rw [H]
  refine i12_norm_int_le hqp (fun t ht => ?_) a
  rw [norm_cpow_eq_rpow_re_of_pos (hq.trans ht.1), sub_re, one_re]
  exact hM t ht

private theorem norm_i12Phi0_le_ordered {ε : ℂ} (hε : 0 < ε.re)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (hXY : X ≤ Y) :
    ‖i12Phi0 ε X Y‖ ≤ 2 * ‖2 - 3 * ε‖ * Y ^ (-3 * ε.re) +
      X ^ (1 - 3 * ε.re) / Y := by
  let a := 2 - 3 * ε
  let p := 1 - 3 * ε.re
  have ha : a.re = 2 - 3 * ε.re := by simp [a, sub_re, mul_re]
  have hp : a.re - 1 = p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have hM : ∀ t ∈ Ioc Y (X + Y), t ^ (a.re - 1) ≤ 2 * Y ^ p := by
    intro t ht
    rw [hp]
    by_cases h : p ≤ 0
    · exact (Real.rpow_le_rpow_of_nonpos hY ht.1.le h).trans
        (by linarith [Real.rpow_nonneg hY.le p])
    · have h' : t ≤ 2 * Y := by linarith [ht.2]
      calc
        t ^ p ≤ (2 * Y) ^ p := Real.rpow_le_rpow (by linarith [ht.1]) h' (le_of_not_ge h)
        _ = (2 : ℝ) ^ p * Y ^ p := Real.mul_rpow (by norm_num) hY.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * Y ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1)
            (by positivity)
        _ = _ := by rw [Real.rpow_one]
  have hd := i12_cpow_diff_le hY (le_add_of_nonneg_left hX.le) hM
  have hd' : ‖((X + Y : ℝ) : ℂ) ^ a - (Y : ℂ) ^ a‖ ≤ ‖a‖ * (X * (2 * Y ^ p)) := by
    simpa only [add_sub_cancel_right] using hd
  have hn : ‖((X + Y : ℝ) : ℂ) ^ a - (X : ℂ) ^ a - (Y : ℂ) ^ a‖ ≤
      ‖a‖ * (X * (2 * Y ^ p)) + X ^ (2 - 3 * ε.re) := by
    rw [sub_right_comm]
    refine (norm_sub_le _ _).trans (add_le_add hd' ?_)
    rw [norm_cpow_eq_rpow_re_of_pos hX, ha]
  have hR : Y ^ p / Y = Y ^ (-3 * ε.re) := by
    nth_rw 2 [← Real.rpow_one Y]
    rw [← Real.rpow_sub hY]
    congr 1
    unfold p
    ring
  have hL : X ^ (2 - 3 * ε.re) / X = X ^ p := by
    nth_rw 2 [← Real.rpow_one X]
    rw [← Real.rpow_sub hX]
    congr 1
    unfold p
    ring
  unfold i12Phi0
  rw [norm_div, norm_real, Real.norm_of_nonneg (mul_nonneg hX.le hY.le)]
  calc
    _ ≤ (‖a‖ * (X * (2 * Y ^ p)) + X ^ (2 - 3 * ε.re)) / (X * Y) :=
      div_le_div_of_nonneg_right hn (mul_nonneg hX.le hY.le)
    _ = 2 * ‖a‖ * (Y ^ p / Y) + (X ^ (2 - 3 * ε.re) / X) / Y := by
      field_simp
    _ = _ := by rw [hR, hL]

private theorem i12Phi0_ordered_pow_le {r X Y : ℝ} (hr : 0 ≤ r)
    (hX : 0 < X) (hY : 0 < Y) (hXY : X ≤ Y) (hY1 : Y ≤ 1) :
    Y ^ (-3 * r) ≤ (X * Y) ^ (-3 * r / 2) ∧
    X ^ (1 - 3 * r) / Y ≤ (X * Y) ^ (-3 * r / 2) + (X * Y) ^ (1 - 3 * r) := by
  have hx : X * Y ≤ Y ^ 2 := by nlinarith
  have hA := Real.rpow_le_rpow_of_nonpos (mul_pos hX hY) hx (by linarith : -3 * r / 2 ≤ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le] at hA
  norm_num at hA
  rw [show 2 * (-(3 * r) / 2) = -3 * r by ring] at hA
  refine ⟨by simpa only [neg_mul] using hA, ?_⟩
  rw [Real.mul_rpow hX.le hY.le, Real.mul_rpow hX.le hY.le]
  by_cases h : r ≤ 2 / 3
  · let d := 1 - 3 * r / 2
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have hp : X ^ d ≤ Y ^ d := Real.rpow_le_rpow hX.le hXY hd
    have hp' : 0 < Y ^ d := Real.rpow_pos_of_pos hY _
    have hX' : X ^ (1 - 3 * r) = X ^ (-3 * r / 2) * X ^ d := by
      rw [← Real.rpow_add hX]
      congr 1
      unfold d
      ring
    have hY' : Y ^ (-3 * r / 2) = Y ^ d / Y := by
      rw [show -3 * r / 2 = d - 1 by unfold d; ring, Real.rpow_sub hY, Real.rpow_one]
    rw [hX', hY']
    calc
      _ = X ^ (-3 * r / 2) * (X ^ d / Y) := by ring
      _ ≤ X ^ (-3 * r / 2) * (Y ^ d / Y) := by
        gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have H : 1 / Y ≤ Y ^ (1 - 3 * r) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hY hY1 (by linarith)
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))

/-- The homogeneous subtraction is bounded by two separable powers of the product. -/
theorem norm_i12Phi0_positive_strip {ε : ℂ} (hε : 0 < ε.re)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (hX1 : X ≤ 1) (hY1 : Y ≤ 1) :
    ‖i12Phi0 ε X Y‖ ≤ (2 * ‖2 - 3 * ε‖ + 1) *
      ((X * Y) ^ (-3 * ε.re / 2) + (X * Y) ^ (1 - 3 * ε.re)) := by
  have H {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) (hy1 : y ≤ 1) :
      ‖i12Phi0 ε x y‖ ≤ (2 * ‖2 - 3 * ε‖ + 1) *
        ((x * y) ^ (-3 * ε.re / 2) + (x * y) ^ (1 - 3 * ε.re)) := by
    obtain ⟨h1,h2⟩ := i12Phi0_ordered_pow_le hε.le hx hy hxy hy1
    refine (norm_i12Phi0_le_ordered hε hx hy hxy).trans ?_
    have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ‖2 - 3 * ε‖)
    have h' : 0 ≤ 2 * ‖2 - 3 * ε‖ * (x * y) ^ (1 - 3 * ε.re) := by positivity
    linarith
  rcases le_total X Y with h | h
  · exact H hX hY h hY1
  · have he : i12Phi0 ε X Y = i12Phi0 ε Y X := by
      unfold i12Phi0
      rw [add_comm X Y, mul_comm X Y, sub_right_comm]
    rw [he, mul_comm X Y]
    exact H hY hX h hX1

/-- The on-shell subtraction is bounded by a constant and one power of each argument. -/
theorem norm_i12Phi1_positive_strip {ε : ℂ} (hε : 0 < ε.re) (hε' : ε.re < 1)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (hS : X + Y ≤ 1) :
    ‖i12Phi1 ε X Y‖ ≤ 5 * ‖2 - 3 * ε‖ *
      (1 + X ^ (1 - 3 * ε.re) + Y ^ (1 - 3 * ε.re)) := by
  let a := 2 - 3 * ε
  let r := 1 - 3 * ε.re
  let q := X + Y - X * Y
  have hr : -2 ≤ r := by dsimp [r]; linarith
  have ha : a.re - 1 = r := by simp [a, r, sub_re, mul_re]; ring
  have hX1 : X ≤ 1 := by linarith
  have hY1 : Y ≤ 1 := by linarith
  have hXYhalf : (X + Y) / 2 ≤ q := by
    have h1 := mul_le_of_le_one_left hX.le hY1
    have h2 := mul_le_of_le_one_right hY.le hX1
    dsimp [q]
    nlinarith
  have hq : 0 < q := by linarith
  have hqS : q ≤ X + Y := sub_le_self _ (mul_nonneg hX.le hY.le)
  let M := 4 * (1 + X ^ r + Y ^ r)

  have hM : ∀ t ∈ Ioc q (X + Y), t ^ (a.re - 1) ≤ M := by
    intro t ht
    rw [ha]
    by_cases h : r ≤ 0
    · have hx : 0 < X / 2 := by linarith
      have hxt : X / 2 ≤ t := by linarith [ht.1]
      calc
        t ^ r ≤ (X / 2) ^ r := Real.rpow_le_rpow_of_nonpos hx hxt h
        _ = X ^ r * (1 / 2 : ℝ) ^ r := by
          rw [div_eq_mul_one_div, Real.mul_rpow hX.le (by norm_num)]
        _ ≤ X ^ r * (1 / 2 : ℝ) ^ (-2 : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hr)
            (Real.rpow_nonneg hX.le _)
        _ = 4 * X ^ r := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_two]
          norm_num
          ring
        _ ≤ M := by
          unfold M
          linarith [show 0 ≤ Y ^ r by positivity]
    · have ht1 : t ≤ 1 := ht.2.trans hS
      have ht0 : 0 < t := hq.trans ht.1
      exact (Real.rpow_le_one ht0.le ht1 (le_of_not_ge h)).trans (by
        unfold M
        linarith [show 0 ≤ X ^ r by positivity, show 0 ≤ Y ^ r by positivity])
  have hd := i12_cpow_diff_le hq hqS hM
  have hn : ‖(q : ℂ) ^ a - ((X + Y : ℝ) : ℂ) ^ a‖ ≤ ‖a‖ * ((X * Y) * M) := by
    rw [norm_sub_rev]
    convert hd using 2
    unfold q
    ring
  have hp (s : ℝ) (hs : 0 < s) : ‖(s : ℂ) ^ (1 - 3 * ε)‖ = s ^ r := by
    rw [norm_cpow_eq_rpow_re_of_pos hs]
    congr 1
    simp [r, sub_re, mul_re]
  unfold i12Phi1
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_real, Real.norm_of_nonneg (mul_nonneg hX.le hY.le), norm_mul]
  have h1 : ‖(q : ℂ) ^ a - ((X + Y : ℝ) : ℂ) ^ a‖ / (X * Y) ≤ ‖a‖ * M := by
    apply (div_le_iff₀ (mul_pos hX hY)).mpr
    exact hn.trans_eq (by ring)
  have h2 := (norm_add_le ((X : ℂ) ^ (1 - 3 * ε)) ((Y : ℂ) ^ (1 - 3 * ε)))
  rw [hp X hX, hp Y hY] at h2
  have HH := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg a))
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg _
  change _ ≤ 5 * ‖a‖ * (1 + X ^ r + Y ^ r)
  refine HH.trans ?_
  unfold M
  nlinarith

end QED.ThreeLoopD
