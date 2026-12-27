/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetOneC.NumExpandCalc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: expansions of the moments for large `L`

The function `loopJ`, the moments `∫ 1 / (w (s + L)^b) ds` for `b = 1, ..., 5` and the moments
`∫ s / (w q (s + L)^b) ds` for `b = 0, ..., 5` have explicit expansions as `L → ∞`. The first come
from the closed form of `loopJ`, the others from recurrences.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Asymptotics

namespace QED.FourLoop.DressedLoop.Num.Expand
open _root_.QED.FourLoop.DressedLoop.Num.Bound _root_.QED.FourLoop.DressedLoop.Num.Ends

noncomputable section

variable {K L s : ℝ}

/-! ### The one-loop function -/

/-- An expansion without logarithm. -/
theorem Pure.far {u v w : ℝ} {g : ℝ → ℝ} (h : Pure u v w g) : Far 0 u 0 v 0 w 0 g := by
  have h1 : (fun L : ℝ => 1 / L ^ 3) =O[atTop] fun L => log L / L ^ (0 + 3) := by
    simpa using term_small 1 0 (le_refl (0 + 3))
  refine (IsBigO.trans h h1).congr_left fun L => ?_
  simp [tail]

/-- The logarithm of `(1 + √(1 + 4 / L)) / 2`. -/
theorem pure_log : Pure 0 2 (-3) fun L => 2 * log ((1 + √(1 + 4 / L)) / 2) := by
  refine IsBigO.of_bound 13 ?_
  filter_upwards [eventually_ge_atTop 2] with L h1
  have h0 : 0 < L := by linarith
  have hx0 : 0 ≤ 1 + 4 / L := by positivity
  have hv := sq_sqrt hx0
  have hv1 : 1 ≤ √(1 + 4 / L) := one_le_sqrt.2 (by linarith [div_pos four_pos h0])
  generalize √(1 + 4 / L) = v at hv hv1
  obtain ⟨u, rfl⟩ : ∃ u, v = 1 + 2 * u := ⟨(v - 1) / 2, by ring⟩
  have hu : 0 ≤ u := by linarith
  have ht : 1 / L = u + u ^ 2 := by linear_combination (-1 / 4) * hv
  have ht2 : 1 / L ≤ 1 / 2 := by gcongr
  have hu2 : u ≤ 1 / 2 := by nlinarith
  have hl := abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg, abs_of_nonneg hu]; linarith) 2
  rw [abs_neg, abs_of_nonneg hu, sub_neg_eq_add] at hl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hl
  have hl2 : u ^ (2 + 1) / (1 - u) ≤ 2 * u ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    change u ^ 3 ≤ _
    nlinarith [mul_nonneg (pow_nonneg hu 3) (by linarith : 0 ≤ 1 - 2 * u)]
  have hl3 := abs_le.1 (hl.trans hl2)
  norm_num at hl3
  rw [show (1 + (1 + 2 * u)) / 2 = 1 + u by ring,
    show 0 + 2 / L + -3 / L ^ 2 = 2 * (1 / L) - 3 * (1 / L) ^ 2 by ring,
    show 1 / L ^ 3 = (1 / L) ^ 3 by ring, ht, norm_eq_abs, norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (u + u ^ 2) ^ 3)]
  have h3 : u ^ 3 ≤ (u + u ^ 2) ^ 3 := pow_le_pow_left₀ hu (by nlinarith) 3
  have h4 : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one hu (by linarith) (by norm_num)
  exact abs_le.2 ⟨by nlinarith [pow_nonneg hu 3, pow_nonneg hu 4], by nlinarith⟩

theorem far_log : Far 0 0 1 0 0 0 0 log := by
  refine (isBigO_zero _ _).congr_left fun L => ?_
  simp [tail]

theorem loopJ_closed (hL : 0 < L) : loopJ L =
    2 * ((log L + 2 * log ((1 + √(1 + 4 / L)) / 2)) * (√(1 + 4 / L))⁻¹ / L ^ 1) := by
  have hx0 : 0 < 1 + 4 / L := by positivity
  have hv := sq_sqrt hx0.le
  have hv1 : 1 < √(1 + 4 / L) := by
    rw [lt_sqrt zero_le_one]
    linarith [div_pos four_pos hL]
  rw [loopJ]
  generalize √(1 + 4 / L) = v at hv hv1
  have h1 : (v + 1) / (v - 1) = L * ((1 + v) / 2) ^ 2 := by
    have h2 : v - 1 ≠ 0 := by linarith
    have h3 : L * v ^ 2 = L + 4 := by rw [hv]; field_simp
    rw [div_eq_iff h2]
    linear_combination (-(v + 1) / 4) * h3
  rw [h1, log_mul hL.ne' (by positivity), log_pow]
  push_cast
  field_simp

/-- **`J` for large `L`** in the calculus. -/
theorem far_loopJ : Far 1 0 2 4 (-4) (-14) 12 loopJ := by
  refine Far.to (((far_log.add pure_log.far).mul pure_sqrt).divL 1 |>.smul 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL using loopJ_closed hL
  all_goals norm_num

/-! ### The moments of `1 / w` -/

/-- The factor `1 / (L (L + 4))`. -/
theorem inv_edge (hL : 0 < L) (x : ℝ) :
    x * (1 + 4 / L + 0 / L ^ 2)⁻¹ / L ^ 2 = x / (L * (L + 4)) := by
  have : L + 4 ≠ 0 := by positivity
  have : 1 + 4 / L + 0 / L ^ 2 = (L + 4) / L := by field_simp; ring
  rw [this]
  field_simp

theorem far_one : Far 1 0 1 2 (-2) (-7) 6 (moment 1) := by
  refine Far.to (far_loopJ.smul (1 / 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    rw [moment_one hL]; ring
  all_goals norm_num

theorem far_two : Far 2 (-1) 1 6 (-4) (-27) 18 (moment 2) := by
  refine Far.to ((((far_one.mulL.add (far_one.pad.smul 2)).add (far_const (-1))).mul
    (pure_inv 4 0)).divL 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    rw [inv_edge hL, eq_div_iff (by positivity), moment_one hL]
    linear_combination moment_two hL
  all_goals norm_num

theorem step_eq (n : ℕ) (hL : 0 < L) : moment (n + 3) L = 1 / ((n : ℝ) + 2) *
    (((2 * n + 3) * (L * moment (n + 2) L + 2 * moment (n + 2) L) +
      -(n + 1) * moment (n + 1) L) * (1 + 4 / L + 0 / L ^ 2)⁻¹ / L ^ 2) := by
  have h : ((n : ℝ) + 2) ≠ 0 := by positivity
  have h' : L + 4 ≠ 0 := by positivity
  rw [inv_edge hL]
  field_simp
  linear_combination moment_rec hL.le n

/-- The recurrence for expansions. -/
theorem far_step (n : ℕ) {a a' b b' c c' d d' e e' p p' x x' y y' z z' : ℝ}
    (h₂ : Far (n + 2) a a' b b' c c' (moment (n + 2)))
    (h₁ : Far (n + 1) d d' e e' p p' (moment (n + 1)))
    (e₁ : x = ((2 * n + 3) * a - (n + 1) * d) / (n + 2))
    (e₂ : x' = ((2 * n + 3) * a' - (n + 1) * d') / (n + 2))
    (e₃ : y = ((2 * n + 3) * (b + 2 * a) - (n + 1) * e) / (n + 2) - 4 * x)
    (e₄ : y' = ((2 * n + 3) * (b' + 2 * a') - (n + 1) * e') / (n + 2) - 4 * x')
    (e₅ : z = ((2 * n + 3) * (c + 2 * b) - (n + 1) * p) / (n + 2) - 4 * y)
    (e₆ : z' = ((2 * n + 3) * (c' + 2 * b') - (n + 1) * p') / (n + 2) - 4 * y') :
    Far (n + 3) x x' y y' z z' (moment (n + 3)) := by
  refine Far.to (((((h₂.mulL.add (h₂.pad.smul 2)).smul (2 * n + 3)).add (h₁.smul (-(n + 1)))).mul
    (pure_inv 4 0)).divL 2 |>.smul (1 / ((n : ℝ) + 2))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL using step_eq n hL
  · rw [e₁]; ring
  · rw [e₂]; ring
  · rw [e₃, e₁]; ring
  · rw [e₄, e₂]; ring
  · rw [e₅, e₃, e₁]; ring
  · rw [e₆, e₄, e₂]; ring

theorem far_three : Far 3 (-3 / 2) 1 11 (-6) (-63) 36 (moment 3) := by
  refine far_step 0 far_two far_one ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem far_four : Far 4 (-11 / 6) 1 (50 / 3) (-8) (-117) 60 (moment 4) := by
  refine far_step 1 far_three far_two ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem far_five : Far 5 (-25 / 12) 1 (137 / 6) (-10) (-381 / 2) 90 (moment 5) := by
  refine far_step 2 far_four far_three ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-! ### The moments of `s / (w q)` -/

/-- The moments `∫ s / (w q (s + L)^b) ds`. -/
def mixed (K : ℝ) (b : ℕ) (L : ℝ) : ℝ :=
  ∫ s in Ioi (4 : ℝ), s / (rootW s * denQ K L s * (s + L) ^ b)

theorem mixed_int (hK : 0 < K) (hL : 0 < L) (b : ℕ) :
    IntegrableOn (fun s => s / (rootW s * denQ K L s * (s + L) ^ b)) (Ioi 4) := by
  have := measurable_rootW
  have := measurable_denQ K L
  refine bounded_int (by fun_prop) (Elem.integral_s_div hK hL).1 fun s hs => ?_
  have hw := rootW_pos hs
  have hq := denQ_pos hK.le hL.le hs
  have hs0 : 0 < s := by linarith
  have h1 : 1 ≤ (s + L) ^ b := one_le_pow₀ (by linarith)
  rw [abs_of_pos (by positivity)]
  refine div_le_div_of_nonneg_left hs0.le (by positivity) ?_
  exact le_mul_of_one_le_right (by positivity) h1

theorem denQ_shift (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    denQ K L s = (s + L) ^ 2 + K * (L + 2) * (s + L) - K * (L ^ 2 + 4 * L - K) := by
  rw [denQ, Bound.rootR_sq hK hL hs, sumN]; ring

/-- The recurrence of the mixed moments. -/
theorem mixed_rec (hK : 0 < K) (hL : 0 < L) (n : ℕ) :
    K * (L ^ 2 + 4 * L - K) * mixed K (n + 2) L = mixed K n L + K * (L + 2) * mixed K (n + 1) L -
      moment (n + 1) L + L * moment (n + 2) L := by
  have i₀ := mixed_int hK hL n
  have i₁ := (mixed_int hK hL (n + 1)).const_mul (K * (L + 2))
  have i₂ := moment_int hL.le n
  have i₃ := (moment_int hL.le (n + 1)).const_mul L
  have i₄ : IntegrableOn (fun s => s / (rootW s * denQ K L s * (s + L) ^ n) +
      K * (L + 2) * (s / (rootW s * denQ K L s * (s + L) ^ (n + 1)))) (Ioi 4) := i₀.add i₁
  have i₅ : IntegrableOn (fun s => s / (rootW s * denQ K L s * (s + L) ^ n) +
      K * (L + 2) * (s / (rootW s * denQ K L s * (s + L) ^ (n + 1))) -
      1 / (rootW s * (s + L) ^ (n + 1))) (Ioi 4) := i₄.sub i₂
  simp only [mixed, moment]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i₀ i₁,
    ← integral_sub i₄ i₂, ← integral_add i₅ i₃]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hw := rootW_pos hs
  have hq := denQ_pos hK.le hL.le hs
  have e := denQ_shift hK.le hL.le hs
  have hR : 0 < s + L := by have : (4 : ℝ) < s := hs; linarith
  generalize denQ K L s = q at *
  obtain ⟨R, hR'⟩ : ∃ R, s + L = R := ⟨_, rfl⟩
  have hs' : s = R - L := by linarith
  rw [hR'] at e hR ⊢
  simp only [pow_add]
  field_simp
  linear_combination s * e - q * hs'

theorem mixed_zero (hK : 0 < K) (hL : 0 < L) :
    mixed K 0 L = (loopJ K + loopJ L) / (K + L + 4) := by
  simpa [mixed] using (Elem.integral_s_div hK hL).2

theorem mixed_one (hK : 0 < K) (hL : 0 < L) (hKL : K < L) : mixed K 1 L =
    ((L + 1) * loopJ L + (L - K - 2) * loopJ K / 2) /
      ((K + L + 4) * (L ^ 2 + 4 * L - K)) := by
  have hg : 0 < L ^ 2 + 4 * L - K := by nlinarith
  have hS : 0 < K + L + 4 := by positivity
  have hd : K - L ≠ 0 := by linarith
  have i₁ := (moment_int hL.le 0).const_mul L
  have i₂ := (Elem.integral_s_div hK hL).1.const_mul L
  have i₃ := (Elem.integral_one_div hK hL hKL.ne).1.const_mul ((K - L) ^ 2)
  have i₄ : IntegrableOn (fun s => L * (1 / (rootW s * (s + L) ^ (0 + 1))) -
      L * (s / (rootW s * denQ K L s))) (Ioi 4) := i₁.sub i₂
  have h : K * (L ^ 2 + 4 * L - K) * mixed K 1 L = L * moment 1 L -
      L * ((loopJ K + loopJ L) / (K + L + 4)) -
      (K - L) ^ 2 * (((K + 2) * loopJ K - (L + 2) * loopJ L) / (2 * (K - L) * (K + L + 4))) := by
    rw [← (Elem.integral_s_div hK hL).2, ← (Elem.integral_one_div hK hL hKL.ne).2]
    simp only [mixed, moment]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub i₁ i₂, ← integral_sub i₄ i₃]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hw := rootW_pos hs
    have hq := denQ_pos hK.le hL.le hs
    have e := denQ_shift hK.le hL.le hs
    have hR : 0 < s + L := by have : (4 : ℝ) < s := hs; linarith
    simp only [zero_add]
    generalize denQ K L s = q at *
    field_simp
    linear_combination -L * e
  rw [moment_one hL] at h
  rw [eq_div_iff (by positivity)]
  refine mul_left_cancel₀ hK.ne' ?_
  field_simp at h
  linear_combination h / 2

theorem far_mixed_zero (hK : 0 < K) : Far 1 (loopJ K) 0 (-(K + 4) * loopJ K) 2
    ((K + 4) ^ 2 * loopJ K + 4) (-2 * (K + 6)) (mixed K 0) := by
  refine Far.to (((far_const (loopJ K)).add far_loopJ.pad).mul (pure_inv (K + 4) 0) |>.divL 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have : L + (K + 4) ≠ 0 := by positivity
    have : 1 + (K + 4) / L + 0 / L ^ 2 = (L + (K + 4)) / L := by field_simp; ring
    rw [mixed_zero hK hL, this, show K + L + 4 = L + (K + 4) by ring]
    field_simp
  all_goals ring

theorem far_mixed_one (hK : 0 < K) : Far 2 (loopJ K / 2) 0 (-(K + 5) * loopJ K) 2
    ((2 * K ^ 2 + 23 * K + 64) / 2 * loopJ K + 4) (-2 * (K + 9)) (mixed K 1) := by
  refine Far.to (((((far_loopJ.pad.add (far_loopJ.divL 1).pad.pad).add
    (far_const (loopJ K / 2))).add ((far_const (-(K + 2) / 2 * loopJ K)).divL 1).pad).mul
      (pure_inv (K + 4) 0)).mul (pure_inv 4 (-K)) |>.divL 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop K, eventually_gt_atTop 0] with L hKL hL
    have h1 : L + (K + 4) ≠ 0 := by positivity
    have h2 : L ^ 2 + 4 * L - K ≠ 0 := by nlinarith
    have e1 : 1 + (K + 4) / L + 0 / L ^ 2 = (L + (K + 4)) / L := by field_simp; ring
    have e2 : 1 + 4 / L + -K / L ^ 2 = (L ^ 2 + 4 * L - K) / L ^ 2 := by field_simp; ring
    rw [mixed_one hK hL hKL, e1, e2, show K + L + 4 = L + (K + 4) by ring]
    field_simp
    ring
  all_goals ring

theorem mixed_step_eq (hK : 0 < K) (n : ℕ) : ∀ᶠ L in atTop, mixed K (n + 2) L =
    1 / K * ((mixed K n L + K * (L * mixed K (n + 1) L + 2 * mixed K (n + 1) L) +
      -1 * moment (n + 1) L + L * moment (n + 2) L) * (1 + 4 / L + -K / L ^ 2)⁻¹ / L ^ 2) := by
  filter_upwards [eventually_gt_atTop K, eventually_gt_atTop 0] with L hKL hL
  have h2 : L ^ 2 + 4 * L - K ≠ 0 := by nlinarith
  have e2 : 1 + 4 / L + -K / L ^ 2 = (L ^ 2 + 4 * L - K) / L ^ 2 := by field_simp; ring
  have h := mixed_rec hK hL n
  rw [e2]
  generalize L ^ 2 + 4 * L - K = g at *
  field_simp
  linear_combination h

/-- The recurrence for expansions of the mixed moments. -/
theorem far_mixed_step (hK : 0 < K) (n : ℕ)
    {a a' b b' c c' d d' e e' p p' u u' v v' w w' x x' y y' z z' f f' g g' h h' : ℝ}
    (h₂ : Far (n + 1) a a' b b' c c' (mixed K n))
    (h₁ : Far (n + 2) d d' e e' p p' (mixed K (n + 1)))
    (m₁ : Far (n + 1) u u' v v' w w' (moment (n + 1)))
    (m₂ : Far (n + 2) x x' y y' z z' (moment (n + 2)))
    (e₁ : f = (a + K * d - u + x) / K) (e₂ : f' = (a' + K * d' - u' + x') / K)
    (e₃ : g = (b + K * (e + 2 * d) - v + y) / K - 4 * f)
    (e₄ : g' = (b' + K * (e' + 2 * d') - v' + y') / K - 4 * f')
    (e₅ : h = (c + K * (p + 2 * e) - w + z) / K - 4 * g + K * f)
    (e₆ : h' = (c' + K * (p' + 2 * e') - w' + z') / K - 4 * g' + K * f') :
    Far (n + 3) f f' g g' h h' (mixed K (n + 2)) := by
  refine Far.to ((((h₂.add ((h₁.mulL.add (h₁.pad.smul 2)).smul K)).add (m₁.smul (-1))).add
    m₂.mulL).mul (pure_inv 4 (-K)) |>.divL 2 |>.smul (1 / K)) (mixed_step_eq hK n) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e₁]; ring
  · rw [e₂]; ring
  · rw [e₃, e₁]; ring
  · rw [e₄, e₂]; ring
  · rw [e₅, e₃, e₁]; ring
  · rw [e₆, e₄, e₂]; ring

theorem far_mixed_two (hK : 0 < K) : Far 3 ((K + 2) / (2 * K) * loopJ K - 1 / K) 0
    (-(K ^ 2 + 7 * K + 8) / K * loopJ K + 8 / K) 2
    ((K ^ 3 + 15 * K ^ 2 + 59 * K + 48) / K * loopJ K + 3 * (K - 16) / K) (-2 * (K + 12))
    (mixed K 2) := by
  refine far_mixed_step hK 0 (far_mixed_zero hK) (far_mixed_one hK) far_one far_two
    ?_ ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring

theorem far_mixed_three (hK : 0 < K) : Far 4 ((K + 3) / (2 * K) * loopJ K - 3 / (2 * K)) 0
    (-(K ^ 2 + 9 * K + 17) / K * loopJ K + 17 / K) 2
    ((2 * K ^ 3 + 37 * K ^ 2 + 188 * K + 264) / (2 * K) * loopJ K + 3 * (K - 88) / (2 * K))
    (-2 * (K + 15)) (mixed K 3) := by
  refine far_mixed_step hK 1 (far_mixed_one hK) (far_mixed_two hK) far_two far_three
    ?_ ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring

theorem far_mixed_four (hK : 0 < K) :
    Far 5 ((K ^ 2 + 4 * K + 2) / (2 * K ^ 2) * loopJ K - (11 * K + 6) / (6 * K ^ 2)) 0
    (-(K ^ 3 + 11 * K ^ 2 + 29 * K + 12) / K ^ 2 * loopJ K + 3 * (9 * K + 4) / K ^ 2) 2
    ((K ^ 4 + 22 * K ^ 3 + 137 * K ^ 2 + 274 * K + 96) / K ^ 2 * loopJ K -
      (K ^ 2 + 774 * K + 288) / (3 * K ^ 2)) (-2 * (K + 18)) (mixed K 4) := by
  refine far_mixed_step hK 2 (far_mixed_two hK) (far_mixed_three hK) far_three far_four
    ?_ ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring

theorem far_mixed_five (hK : 0 < K) :
    Far 6 ((K ^ 2 + 5 * K + 5) / (2 * K ^ 2) * loopJ K - 5 * (5 * K + 6) / (12 * K ^ 2)) 0
    (-(K ^ 3 + 13 * K ^ 2 + 44 * K + 37) / K ^ 2 * loopJ K + (227 * K + 222) / (6 * K ^ 2)) 2
    ((2 * K ^ 4 + 51 * K ^ 3 + 376 * K ^ 2 + 977 * K + 704) / (2 * K ^ 2) * loopJ K -
      (29 * K ^ 2 + 5158 * K + 4224) / (12 * K ^ 2)) (-2 * (K + 21)) (mixed K 5) := by
  refine far_mixed_step hK 3 (far_mixed_three hK) (far_mixed_four hK) far_four far_five
    ?_ ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring

end

end QED.FourLoop.DressedLoop.Num.Expand

end
