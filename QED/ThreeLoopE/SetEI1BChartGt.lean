/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BTabRays

/-!
# Side B, chart `gt`: the letters in the variables of the change of the cut

`i1BG w` is the solution `g > 0` of `w = (2 g + 1) / g ^ 2`. For `w = exp (-Y)` the letters of the
words in `s` are of exponent `0` or `1` (`i1B_letters_zero`), for `w = exp Y` of exponent `0`
(`i1B_letters_top`). Hence every table is in `WexpMem {0, 1}` and `WexpMem {0}`, respectively.
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

/-- The chart parameter `g` as a function of `w = (2 g + 1) / g ^ 2`. -/
noncomputable def i1BG (w : ℝ) : ℝ := (1 + √(1 + w)) / w

variable {w : ℝ}

theorem i1B_sqrt_le {x : ℝ} (hx : 0 ≤ x) : √(1 + x) ≤ 1 + x :=
  sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

theorem i1BG_pos (hw : 0 < w) : 0 < i1BG w := by unfold i1BG; positivity

theorem i1BG_eq (hw : 0 < w) : (2 * i1BG w + 1) / i1BG w ^ 2 = w := by
  have h := sq_sqrt (show 0 ≤ 1 + w by linarith)
  rw [div_eq_iff (pow_pos (i1BG_pos hw) 2).ne', i1BG]
  field_simp
  nlinarith

theorem i1BG_unique {g : ℝ} (hg : 0 < g) : i1BG ((2 * g + 1) / g ^ 2) = g := by
  have h : 1 + (2 * g + 1) / g ^ 2 = ((g + 1) / g) ^ 2 := by field_simp; ring
  rw [i1BG, h, sqrt_sq (by positivity)]
  field_simp
  ring

theorem measurable_i1BG : Measurable i1BG := by unfold i1BG; fun_prop

/-- A function of a small variable `a(Y)`, positive and with a limit at `a = 0`, is a letter of
exponent `0`. -/
theorem wexpLetter_of_small {a φ : ℝ → ℝ} (ha : Measurable a) (hφ : Measurable φ)
    {A B δ γ μ C : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hμ : 0 < μ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h1 : ∀ Y, 0 ≤ Y → 0 ≤ a Y ∧ a Y ≤ A ∧ a Y ≤ B * exp (-(δ * Y)))
    (h2 : ∀ x, 0 ≤ x → x ≤ A → μ ≤ φ x ∧ |φ x - γ| ≤ C * x) :
    WexpLetter 0 fun Y => φ (a Y) := by
  refine ⟨hφ.comp ha, γ, μ, C * B, δ, hγ, hμ, by positivity, hδ, fun Y hY => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h1 Y hY
  obtain ⟨h6, h7⟩ := h2 _ h3 h4
  simp only [zero_mul, neg_zero, exp_zero, mul_one, zero_sub]
  exact ⟨h6, h7.trans ((mul_le_mul_of_nonneg_left h5 hC).trans_eq (by ring))⟩

/-- The product of a letter of exponent `m` with a letter of exponent `0`. -/
theorem _root_.QED.Polylog.WexpLetter.mul_unit {m : ℝ} {c e : ℝ → ℝ} (hc : WexpLetter m c)
    (he : WexpLetter 0 e) : WexpLetter m fun Y => c Y * e Y := by
  obtain ⟨hcm, γ, μ, C, δ, hγ, hμ, hC, hδ, h⟩ := hc
  obtain ⟨hem, γ', μ', C', δ', hγ', hμ', hC', hδ', h'⟩ := he
  refine ⟨hcm.mul hem, γ * γ', μ * μ', C * (γ' + C') + γ * C', min δ δ', by positivity,
    by positivity, by positivity, lt_min hδ hδ', fun Y hY => ?_⟩
  obtain ⟨h1, h2⟩ := h Y hY
  obtain ⟨h3, h4⟩ := h' Y hY
  simp only [zero_mul, neg_zero, exp_zero, mul_one, zero_sub] at h3 h4
  have hE := exp_pos (-(m * Y))
  have hc0 : 0 < c Y := (mul_pos hμ hE).trans_le h1
  refine ⟨?_, ?_⟩
  · calc
      _ = μ * exp (-(m * Y)) * μ' := by ring
      _ ≤ _ := mul_le_mul h1 h3 hμ'.le hc0.le
  · have k1 : exp (-(m * Y) - δ * Y) ≤ exp (-(m * Y) - min δ δ' * Y) :=
      exp_le_exp.2 (by nlinarith [min_le_left δ δ'])
    have k2 : exp (-(m * Y)) * exp (-(δ' * Y)) ≤ exp (-(m * Y) - min δ δ' * Y) := by
      rw [← exp_add]
      exact exp_le_exp.2 (by nlinarith [min_le_right δ δ'])
    have k3 : |e Y| ≤ γ' + C' := by
      have : C' * exp (-(δ' * Y)) ≤ C' :=
        mul_le_of_le_one_right hC' (exp_le_one_iff.2 (by nlinarith))
      have := abs_le.1 (h4.trans this)
      rw [abs_le]
      constructor <;> linarith
    calc
      _ = |(c Y - γ * exp (-(m * Y))) * e Y + γ * exp (-(m * Y)) * (e Y - γ')| := by
        congr 1; ring
      _ ≤ |c Y - γ * exp (-(m * Y))| * |e Y| + γ * exp (-(m * Y)) * |e Y - γ'| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (mul_pos hγ hE)]
      _ ≤ C * exp (-(m * Y) - min δ δ' * Y) * (γ' + C') +
          γ * exp (-(m * Y)) * (C' * exp (-(δ' * Y))) := by
        gcongr
        · exact h2.trans (mul_le_mul_of_nonneg_left k1 hC)
      _ = C * (γ' + C') * exp (-(m * Y) - min δ δ' * Y) +
          γ * C' * (exp (-(m * Y)) * exp (-(δ' * Y))) := by ring
      _ ≤ _ := by
        rw [add_mul]
        gcongr

/-! ### The end `w = 0` -/

/-- `1 / g` for `w = exp (-Y)`. -/
theorem i1BG_inv_letter : WexpLetter 1 fun Y => (i1BG (exp (-Y)))⁻¹ := by
  refine ⟨(measurable_i1BG.comp (by fun_prop)).inv, 1 / 2, 1 / 3, 1, 1, by norm_num, by norm_num,
    zero_le_one, one_pos, fun Y hY => ?_⟩
  have hw := exp_pos (-Y)
  have hw1 : exp (-Y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [show -(1 * Y) - 1 * Y = -Y + -Y by ring, exp_add, one_mul Y]
  simp only [i1BG]
  set w := exp (-Y)
  have h1 : 1 ≤ √(1 + w) := one_le_sqrt.2 (by linarith)
  have h2 : √(1 + w) ≤ 1 + w := i1B_sqrt_le hw.le
  rw [inv_div]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [show w / (1 + √(1 + w)) - 1 / 2 * w = -(w * ((√(1 + w) - 1) / (2 * (1 + √(1 + w))))) by
      field_simp; ring, abs_neg, abs_of_nonneg (mul_nonneg hw.le
        (div_nonneg (by linarith) (by linarith))), one_mul]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem i1BG_inv_bounds {Y : ℝ} (hY : 0 ≤ Y) : 0 ≤ (i1BG (exp (-Y)))⁻¹ ∧
    (i1BG (exp (-Y)))⁻¹ ≤ 1 ∧ (i1BG (exp (-Y)))⁻¹ ≤ 1 * exp (-(1 * Y)) := by
  have hw := exp_pos (-Y)
  have h : (i1BG (exp (-Y)))⁻¹ ≤ exp (-Y) := by
    rw [i1BG, inv_div]
    exact div_le_self hw.le (by linarith [sqrt_nonneg (1 + exp (-Y))])
  refine ⟨(inv_pos.2 (i1BG_pos hw)).le, h.trans (exp_le_one_iff.2 (by linarith)), by simpa using h⟩

/-- `log g = Y + log 2`, up to an exponentially small error. -/
theorem i1BG_log_zero : ReparNear (fun Y => log (i1BG (exp (-Y))))
    (.C 1 * .X + .C (log 2)) := by
  refine ⟨1, 1, one_pos, zero_le_one, fun Y hY => ?_⟩
  have hw := exp_pos (-Y)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [i1BG, log_div (by positivity) hw.ne', log_exp]
  simp only [one_mul]
  set w := exp (-Y)
  have h1 : 1 ≤ √(1 + w) := one_le_sqrt.2 (by linarith)
  have h2 : √(1 + w) ≤ 1 + w := i1B_sqrt_le hw.le
  rw [show log (1 + √(1 + w)) - -Y - (Y + log 2) = log (1 + √(1 + w)) - log 2 by ring,
    ← log_div (by positivity) two_ne_zero, abs_of_nonneg (log_nonneg (by linarith))]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  linarith

/-- The letters of the chart `gt` for `w = exp (-Y)`. -/
theorem i1B_letters_zero (i : ℕ) : (∀ Y, 0 ≤ Y → i1WB2SGt (i1BG (exp (-Y))) i = 0) ∨
    ∃ m ∈ ({0, 1} : Set ℝ), WexpLetter m fun Y => i1WB2SGt (i1BG (exp (-Y))) i := by
  have ha : Measurable fun Y => (i1BG (exp (-Y)))⁻¹ := i1BG_inv_letter.1
  have hp (Y : ℝ) : 0 < i1BG (exp (-Y)) := i1BG_pos (exp_pos _)
  have key {φ : ℝ → ℝ} {γ : ℝ} (hm : Measurable φ) (hγ : 0 < γ)
      (h : ∀ x, 0 ≤ x → x ≤ 1 → 1 / 2 ≤ φ x ∧ |φ x - γ| ≤ 4 * x) :
      WexpLetter 0 fun Y => φ (i1BG (exp (-Y)))⁻¹ :=
    wexpLetter_of_small ha hm (δ := 1) (B := 1) one_pos hγ (by norm_num) (by norm_num)
      zero_le_one (fun Y hY => i1BG_inv_bounds hY) h
  have bd {n d γ x : ℝ} (hd : 0 < d) (h1 : d ≤ 2 * n) (h2 : n - γ * d ≤ 4 * x * d)
      (h3 : γ * d - n ≤ 4 * x * d) : 1 / 2 ≤ n / d ∧ |n / d - γ| ≤ 4 * x := by
    refine ⟨by rw [le_div_iff₀ hd]; linarith, ?_⟩
    rw [show n / d - γ = (n - γ * d) / d by field_simp, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact abs_le.2 ⟨by linarith, h2⟩
  match i with
  | 0 => exact .inl fun _ _ => rfl
  | 1 => exact .inr ⟨0, by simp, wexpLetter_one⟩
  | 2 =>
    refine .inr ⟨1, by simp, ?_⟩
    convert i1BG_inv_letter.mul_unit (key (φ := fun a => (2 + a) / (1 + a) ^ 2) (γ := 2)
      (by fun_prop) two_pos fun x h0 h1 =>
        bd (by positivity) (by nlinarith) (by nlinarith [pow_nonneg h0 3])
          (by nlinarith [pow_nonneg h0 3])) using 2 with Y
    have := hp Y
    simp only [i1WB2SGt]; field_simp
  | 3 =>
    refine .inr ⟨0, by simp, ?_⟩
    convert key (φ := fun a => (1 + a) ^ 2 / (2 + 2 * a + a ^ 2)) (γ := 1 / 2)
      (by fun_prop) (by norm_num) fun x h0 h1 =>
        bd (by positivity) (by nlinarith) (by nlinarith [pow_nonneg h0 3])
          (by nlinarith [pow_nonneg h0 3]) using 2 with Y
    have := hp Y
    simp only [i1WB2SGt]; field_simp
  | 4 =>
    refine .inr ⟨1, by simp, ?_⟩
    convert i1BG_inv_letter.mul_unit (key (φ := fun a => 1 / (1 + a)) (γ := 1)
      (by fun_prop) one_pos fun x h0 h1 =>
        bd (by positivity) (by nlinarith) (by nlinarith [pow_nonneg h0 3])
          (by nlinarith [pow_nonneg h0 3])) using 2 with Y
    have := hp Y
    simp only [i1WB2SGt]; field_simp
  | 5 =>
    refine .inr ⟨0, by simp, ?_⟩
    convert key (φ := fun a => (2 + a) / (1 + a)) (γ := 2)
      (by fun_prop) two_pos fun x h0 h1 =>
        bd (by positivity) (by nlinarith) (by nlinarith [pow_nonneg h0 3])
          (by nlinarith [pow_nonneg h0 3]) using 2 with Y
    have := hp Y
    simp only [i1WB2SGt]; field_simp
  | 6 =>
    refine .inr ⟨1, by simp, ?_⟩
    convert i1BG_inv_letter.mul_unit (key (φ := fun a => (2 + a) / (2 + 2 * a + a ^ 2)) (γ := 1)
      (by fun_prop) one_pos fun x h0 h1 =>
        bd (by positivity) (by nlinarith) (by nlinarith [pow_nonneg h0 3])
          (by nlinarith [pow_nonneg h0 3])) using 2 with Y
    have := hp Y
    simp only [i1WB2SGt]; field_simp
  | 7 =>
    refine .inr ⟨1, by simp, ?_⟩
    convert i1BG_inv_letter.mul_unit (key (φ := fun a => (1 + a) / (1 + a + a ^ 2)) (γ := 1)
      (by fun_prop) one_pos fun x h0 h1 =>
        bd (by positivity) (by nlinarith) (by nlinarith [pow_nonneg h0 3])
          (by nlinarith [pow_nonneg h0 3])) using 2 with Y
    have := hp Y
    simp only [i1WB2SGt]; field_simp
  | _ + 8 =>
    refine .inr ⟨0, by simp, ?_⟩
    convert key (φ := fun a => (1 + a) * (2 + a) / (3 + 3 * a + a ^ 2)) (γ := 2 / 3)
      (by fun_prop) (by norm_num) fun x h0 h1 =>
        bd (by positivity) (by nlinarith) (by nlinarith [pow_nonneg h0 3])
          (by nlinarith [pow_nonneg h0 3]) using 2 with Y
    have := hp Y
    simp only [i1WB2SGt]; field_simp

/-! ### The end `w = ∞` -/

theorem i1BG_exp (Y : ℝ) : i1BG (exp Y) = exp (-(1 / 2 * Y)) *
    (exp (-(1 / 2 * Y)) + √(1 + exp (-(1 / 2 * Y)) ^ 2)) := by
  set r := exp (-(1 / 2 * Y))
  have hr : 0 < r := exp_pos _
  have h : exp Y = (r ^ 2)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
  have h2 : 1 + (r ^ 2)⁻¹ = (1 + r ^ 2) / r ^ 2 := by field_simp; ring
  rw [i1BG, h, h2, sqrt_div (by positivity), sqrt_sq hr.le]
  field_simp

theorem i1BG_top_bounds {Y : ℝ} (hY : 0 ≤ Y) : 0 ≤ i1BG (exp Y) ∧ i1BG (exp Y) ≤ 3 ∧
    i1BG (exp Y) ≤ 3 * exp (-(1 / 2 * Y)) := by
  have hr := exp_pos (-(1 / 2 * Y))
  have hr1 : exp (-(1 / 2 * Y)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h : i1BG (exp Y) ≤ 3 * exp (-(1 / 2 * Y)) := by
    rw [i1BG_exp]
    set r := exp (-(1 / 2 * Y))
    have : √(1 + r ^ 2) ≤ 1 + r ^ 2 := i1B_sqrt_le (by positivity)
    nlinarith
  exact ⟨(i1BG_pos (exp_pos _)).le, by linarith, h⟩

/-- `log g = -Y / 2`, up to an exponentially small error. -/
theorem i1BG_log_top : ReparNear (fun Y => log (i1BG (exp Y))) (.C (-(1 / 2)) * .X + .C 0) := by
  refine ⟨1 / 2, 2, by norm_num, by norm_num, fun Y hY => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hr := exp_pos (-(1 / 2 * Y))
  have hr1 : exp (-(1 / 2 * Y)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [i1BG_exp, log_mul hr.ne' (by positivity), log_exp]
  set r := exp (-(1 / 2 * Y))
  have h1 : 1 ≤ √(1 + r ^ 2) := one_le_sqrt.2 (by nlinarith)
  have h2 : √(1 + r ^ 2) ≤ 1 + r ^ 2 := i1B_sqrt_le (by positivity)
  rw [show -(1 / 2 * Y) + log (r + √(1 + r ^ 2)) - (-(1 / 2) * Y + 0) =
    log (r + √(1 + r ^ 2)) by ring, abs_of_nonneg (log_nonneg (by linarith))]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  nlinarith

/-- The letters of the chart `gt` for `w = exp Y`. -/
theorem i1B_letters_top (i : ℕ) : (∀ Y, 0 ≤ Y → i1WB2SGt (i1BG (exp Y)) i = 0) ∨
    ∃ m ∈ ({0} : Set ℝ), WexpLetter m fun Y => i1WB2SGt (i1BG (exp Y)) i := by
  have key {φ : ℝ → ℝ} (hm : Measurable φ)
      (h : ∀ x, 0 ≤ x → x ≤ 3 → 1 / 4 ≤ φ x ∧ |φ x - 1| ≤ 4 * x) :
      WexpLetter 0 fun Y => φ (i1BG (exp Y)) :=
    wexpLetter_of_small (measurable_i1BG.comp measurable_exp) hm (δ := 1 / 2) (B := 3)
      (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
      (fun Y hY => i1BG_top_bounds hY) h
  have bd {n d x : ℝ} (hd : 0 < d) (h1 : d ≤ 4 * n) (h2 : n - d ≤ 4 * x * d)
      (h3 : d - n ≤ 4 * x * d) : 1 / 4 ≤ n / d ∧ |n / d - 1| ≤ 4 * x := by
    refine ⟨by rw [le_div_iff₀ hd]; linarith, ?_⟩
    rw [show n / d - 1 = (n - d) / d by field_simp, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact abs_le.2 ⟨by linarith, h2⟩
  match i with
  | 0 => exact .inl fun _ _ => rfl
  | 1 => exact .inr ⟨0, rfl, wexpLetter_one⟩
  | 2 => exact .inr ⟨0, rfl, key (φ := fun g => (2 * g + 1) / (g + 1) ^ 2)
      (by fun_prop) fun x h0 h1 =>
        bd (by positivity) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])⟩
  | 3 => exact .inr ⟨0, rfl, key (φ := fun g => (g + 1) ^ 2 / (2 * g ^ 2 + 2 * g + 1))
      (by fun_prop) fun x h0 h1 =>
        bd (by positivity) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])⟩
  | 4 => exact .inr ⟨0, rfl, key (φ := fun g => 1 / (g + 1))
      (by fun_prop) fun x h0 h1 =>
        bd (by positivity) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])⟩
  | 5 => exact .inr ⟨0, rfl, key (φ := fun g => (2 * g + 1) / (g + 1))
      (by fun_prop) fun x h0 h1 =>
        bd (by positivity) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])⟩
  | 6 => exact .inr ⟨0, rfl, key (φ := fun g => (2 * g + 1) / (2 * g ^ 2 + 2 * g + 1))
      (by fun_prop) fun x h0 h1 =>
        bd (by positivity) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])⟩
  | 7 => exact .inr ⟨0, rfl, key (φ := fun g => (g + 1) / (g ^ 2 + g + 1))
      (by fun_prop) fun x h0 h1 =>
        bd (by positivity) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])⟩
  | _ + 8 => exact .inr ⟨0, rfl, key (φ := fun g => (g + 1) * (2 * g + 1) / (3 * g ^ 2 + 3 * g + 1))
      (by fun_prop) fun x h0 h1 =>
        bd (by positivity) (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])
        (by nlinarith [pow_nonneg h0 3, sq_nonneg x])⟩

/-! ### The tables -/

theorem i1WB2GGt_nonneg (b : ℕ) : i1WB2GGt b = 0 ∨ 0 < i1WB2GGt b := by
  match b with
  | 0 => exact .inl rfl
  | 1 => exact .inr one_pos
  | _ + 2 => exact .inr (by simp [i1WB2GGt])

variable {N : ℕ} {T : List I1TabTerm}

theorem i1BTab_zero (hT : i1BLetters N T) : WexpMem {0, 1} fun X Y =>
    i1TabSum (i1WB2SGt (i1BG (exp (-Y)))) i1WB2GGt T (exp X) (i1BG (exp (-Y))) :=
  i1TabSum_mem (S := fun a Y => i1WB2SGt (i1BG (exp (-Y))) a) (by simp)
    (fun Y => i1BG_pos (exp_pos _)) (measurable_i1BG.comp (by fun_prop)) one_ne_zero
    i1BG_log_zero (fun a _ => i1B_letters_zero a) i1WB2GGt_nonneg hT

theorem i1BTab_top (hT : i1BLetters N T) : WexpMem {0} fun X Y =>
    i1TabSum (i1WB2SGt (i1BG (exp Y))) i1WB2GGt T (exp X) (i1BG (exp Y)) :=
  i1TabSum_mem (S := fun a Y => i1WB2SGt (i1BG (exp Y)) a) (by simp)
    (fun Y => i1BG_pos (exp_pos _)) (measurable_i1BG.comp (by fun_prop)) (by norm_num)
    i1BG_log_top (fun a _ => i1B_letters_top a) i1WB2GGt_nonneg hT

end QED.ThreeLoopE

end
