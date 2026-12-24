/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BChartGt
public import QED.ThreeLoopE.SetEI1BH10Join

/-!
# Side B, chart `lt`: letters, tables and the density in `(s, w)`

`w = (2 g + 1) / g ^ 2`, `q = s + w`, `p = s / (1 + w)`. For `w = exp (-Y)` the letters of the words
in `s` are of exponent `0` or `1`, for `w = exp Y` of exponent `-1`. The density `i1BLt s w` for
`dlog s dlog w` has prefactors that are rational in `s` and `w` (`i1BLt_eq`).
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

theorem i1WB2SLt_nonneg {g : ℝ} (hg : 0 < g) (a : ℕ) : 0 ≤ i1WB2SLt g a := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp only [i1WB2SLt]; positivity

theorem i1WB2GLt_nonneg (b : ℕ) : i1WB2GLt b = 0 ∨ 0 < i1WB2GLt b := by
  match b with
  | 0 => exact .inl rfl
  | 1 => exact .inr (by simp [i1WB2GLt])
  | _ + 2 => exact .inr one_pos

/-! ### The letters at `w = 0` -/

theorem i1BLt_letters_zero (i : ℕ) : (∀ Y, 0 ≤ Y → i1WB2SLt (i1BG (exp (-Y))) i = 0) ∨
    ∃ m ∈ ({0, 1} : Set ℝ), WexpLetter m fun Y => i1WB2SLt (i1BG (exp (-Y))) i := by
  have ha : Measurable fun Y => (i1BG (exp (-Y)))⁻¹ := i1BG_inv_letter.1
  have hp (Y : ℝ) : 0 < i1BG (exp (-Y)) := i1BG_pos (exp_pos _)
  have key {φ : ℝ → ℝ} {γ : ℝ} (hm : Measurable φ) (hγ : 0 < γ)
      (h : ∀ x, 0 ≤ x → x ≤ 1 → 1 / 2 ≤ φ x ∧ |φ x - γ| ≤ 8 * x) :
      WexpLetter 0 fun Y => φ (i1BG (exp (-Y)))⁻¹ :=
    wexpLetter_of_small ha hm (δ := 1) (B := 1) one_pos hγ (by norm_num) (by norm_num)
      zero_le_one (fun Y hY => i1BG_inv_bounds hY) h
  have bd {n d γ x : ℝ} (hd : 0 < d) (h1 : d ≤ 2 * n) (h2 : n - γ * d ≤ 8 * x * d)
      (h3 : γ * d - n ≤ 8 * x * d) : 1 / 2 ≤ n / d ∧ |n / d - γ| ≤ 8 * x := by
    refine ⟨by rw [le_div_iff₀ hd]; linarith, ?_⟩
    rw [show n / d - γ = (n - γ * d) / d by field_simp, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact abs_le.2 ⟨by linarith, h2⟩
  have pw {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 2 ≤ x ∧ x ^ 3 ≤ x ∧ x ^ 4 ≤ x ∧
      0 ≤ x ^ 2 ∧ 0 ≤ x ^ 3 ∧ 0 ≤ x ^ 4 :=
    ⟨pow_le_of_le_one h0 h1 two_ne_zero, pow_le_of_le_one h0 h1 three_ne_zero,
      pow_le_of_le_one h0 h1 four_ne_zero, by positivity, by positivity, by positivity⟩
  match i with
  | 0 => exact .inl fun _ _ => rfl
  | 1 =>
    refine .inr ⟨1, by simp, ?_⟩
    convert i1BG_inv_letter.mul_unit (key (φ := fun a => (2 + a) / 1) (γ := 2)
      (by fun_prop) two_pos fun x h0 h1 => by
        obtain ⟨p2, p3, p4, q2, q3, q4⟩ := pw h0 h1
        exact bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)) using 2 with Y
    have := hp Y
    simp only [i1WB2SLt]; field_simp
  | 2 =>
    refine .inr ⟨0, by simp, ?_⟩
    convert key (φ := fun a => (1 + a) ^ 2 / 1) (γ := 1)
      (by fun_prop) one_pos fun x h0 h1 => by
        obtain ⟨p2, p3, p4, q2, q3, q4⟩ := pw h0 h1
        exact bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith) using 2 with Y
    have := hp Y
    simp only [i1WB2SLt]; field_simp
  | 3 =>
    refine .inr ⟨1, by simp, ?_⟩
    convert i1BG_inv_letter.mul_unit (key (φ := fun a => (1 + a) / 1) (γ := 1)
      (by fun_prop) one_pos fun x h0 h1 => by
        obtain ⟨p2, p3, p4, q2, q3, q4⟩ := pw h0 h1
        exact bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)) using 2 with Y
    have := hp Y
    simp only [i1WB2SLt]; field_simp
  | 4 =>
    refine .inr ⟨0, by simp, ?_⟩
    convert key (φ := fun a => (1 + a) * (2 + a) / 1) (γ := 2)
      (by fun_prop) two_pos fun x h0 h1 => by
        obtain ⟨p2, p3, p4, q2, q3, q4⟩ := pw h0 h1
        exact bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith) using 2 with Y
    have := hp Y
    simp only [i1WB2SLt]; field_simp
  | 5 =>
    refine .inr ⟨0, by simp, ?_⟩
    convert key (φ := fun a => (1 + a) ^ 4 / (2 + 2 * a + a ^ 2)) (γ := 1 / 2)
      (by fun_prop) (by norm_num) fun x h0 h1 => by
        obtain ⟨p2, p3, p4, q2, q3, q4⟩ := pw h0 h1
        exact bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith) using 2 with Y
    have := hp Y
    simp only [i1WB2SLt]; field_simp
  | 6 =>
    refine .inr ⟨1, by simp, ?_⟩
    convert i1BG_inv_letter.mul_unit
      (key (φ := fun a => (1 + a) ^ 2 * (2 + a) / (2 + 2 * a + a ^ 2)) (γ := 1)
      (by fun_prop) one_pos fun x h0 h1 => by
        obtain ⟨p2, p3, p4, q2, q3, q4⟩ := pw h0 h1
        exact bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)) using 2 with Y
    have := hp Y
    simp only [i1WB2SLt]; field_simp
  | 7 =>
    refine .inr ⟨1, by simp, ?_⟩
    convert i1BG_inv_letter.mul_unit
      (key (φ := fun a => (1 + a) ^ 3 / (1 + a + a ^ 2)) (γ := 1)
      (by fun_prop) one_pos fun x h0 h1 => by
        obtain ⟨p2, p3, p4, q2, q3, q4⟩ := pw h0 h1
        exact bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)) using 2 with Y
    have := hp Y
    simp only [i1WB2SLt]; field_simp
  | _ + 8 =>
    refine .inr ⟨0, by simp, ?_⟩
    convert key (φ := fun a => (1 + a) ^ 3 * (2 + a) / (3 + 3 * a + a ^ 2)) (γ := 2 / 3)
      (by fun_prop) (by norm_num) fun x h0 h1 => by
        obtain ⟨p2, p3, p4, q2, q3, q4⟩ := pw h0 h1
        exact bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith) using 2 with Y
    have := hp Y
    simp only [i1WB2SLt]; field_simp

/-! ### The letters at `w = ∞` -/

theorem wexpLetter_exp : WexpLetter (-1) fun Y => exp Y :=
  ⟨measurable_exp, 1, 1, 0, 1, one_pos, one_pos, le_rfl, one_pos, fun Y _ => by simp⟩

theorem i1BLt_letters_top (i : ℕ) : (∀ Y, 0 ≤ Y → i1WB2SLt (i1BG (exp Y)) i = 0) ∨
    ∃ m ∈ ({-1, 0} : Set ℝ), WexpLetter m fun Y => i1WB2SLt (i1BG (exp Y)) i := by
  have hp (Y : ℝ) : 0 < i1BG (exp Y) := i1BG_pos (exp_pos _)
  have key {φ : ℝ → ℝ} (hm : Measurable φ)
      (h : ∀ x, 0 ≤ x → x ≤ 3 → 1 / 4 ≤ φ x ∧ |φ x - 1| ≤ 16 * x) :
      WexpLetter (-1) fun Y => exp Y * φ (i1BG (exp Y)) :=
    wexpLetter_exp.mul_unit (wexpLetter_of_small (measurable_i1BG.comp measurable_exp) hm
      (δ := 1 / 2) (B := 3) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
      (fun Y hY => i1BG_top_bounds hY) h)
  have bd {n d x : ℝ} (hd : 0 < d) (h1 : d ≤ 4 * n) (h2 : n - d ≤ 16 * x * d)
      (h3 : d - n ≤ 16 * x * d) : 1 / 4 ≤ n / d ∧ |n / d - 1| ≤ 16 * x := by
    refine ⟨by rw [le_div_iff₀ hd]; linarith, ?_⟩
    rw [show n / d - 1 = (n - d) / d by field_simp, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact abs_le.2 ⟨by linarith, h2⟩
  have fin {φ : ℝ → ℝ} {j : ℕ} (h : WexpLetter (-1) fun Y => exp Y * φ (i1BG (exp Y)))
      (e : ∀ g, 0 < g → i1WB2SLt g j = (2 * g + 1) / g ^ 2 * φ g) :
      (∀ Y, 0 ≤ Y → i1WB2SLt (i1BG (exp Y)) j = 0) ∨
        ∃ m ∈ ({-1, 0} : Set ℝ), WexpLetter m fun Y => i1WB2SLt (i1BG (exp Y)) j := by
    refine .inr ⟨-1, by simp, ?_⟩
    convert h using 2 with Y
    rw [e _ (hp Y), i1BG_eq (exp_pos Y)]
  have fk (j : ℕ) (φ : ℝ → ℝ) (hm : Measurable φ)
      (h : ∀ x, 0 ≤ x → x ≤ 3 → 1 / 4 ≤ φ x ∧ |φ x - 1| ≤ 16 * x)
      (e : ∀ g, 0 < g → i1WB2SLt g j = (2 * g + 1) / g ^ 2 * φ g) :
      (∀ Y, 0 ≤ Y → i1WB2SLt (i1BG (exp Y)) j = 0) ∨
        ∃ m ∈ ({-1, 0} : Set ℝ), WexpLetter m fun Y => i1WB2SLt (i1BG (exp Y)) j :=
    fin (key hm h) e
  match i with
  | 0 => exact .inl fun _ _ => rfl
  | 1 =>
    exact fin (j := 1) (φ := fun _ => 1) (by simpa using wexpLetter_exp) fun g hg => by
      simp [i1WB2SLt]
  | 2 =>
    exact fk 2 (fun g => (g + 1) ^ 2 / (2 * g + 1))
      (by fun_prop) (fun x h0 h1 =>
      bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)) fun g hg => by
        simp only [i1WB2SLt]; field_simp
  | 3 =>
    exact fk 3 (fun g => (g + 1) / (2 * g + 1))
      (by fun_prop) (fun x h0 h1 =>
      bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)) fun g hg => by
        simp only [i1WB2SLt]; field_simp
  | 4 =>
    exact fk 4 (fun g => (g + 1) / 1)
      (by fun_prop) (fun x h0 h1 =>
      bd (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)) fun g hg => by
        simp only [i1WB2SLt]; field_simp
  | 5 =>
    exact fk 5 (fun g => (g + 1) ^ 4 / ((2 * g + 1) * (2 * g ^ 2 + 2 * g + 1)))
      (by fun_prop) (fun x h0 h1 => bd (by positivity)
        (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4])
        (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4,
          mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1)])
        (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4])) fun g hg => by
        simp only [i1WB2SLt]; field_simp
  | 6 =>
    exact fk 6 (fun g => (g + 1) ^ 2 / (2 * g ^ 2 + 2 * g + 1))
      (by fun_prop) (fun x h0 h1 => bd (by positivity) (by nlinarith)
        (by nlinarith [pow_nonneg h0 3])
        (by nlinarith [pow_nonneg h0 3])) fun g hg => by
        simp only [i1WB2SLt]; field_simp
  | 7 =>
    exact fk 7 (fun g => (g + 1) ^ 3 / ((2 * g + 1) * (g ^ 2 + g + 1)))
      (by fun_prop) (fun x h0 h1 => bd (by positivity)
        (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3])
        (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4])
        (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4])) fun g hg => by
        simp only [i1WB2SLt]; field_simp
  | n + 8 =>
    exact fk (n + 8) (fun g => (g + 1) ^ 3 / (3 * g ^ 2 + 3 * g + 1))
      (by fun_prop) (fun x h0 h1 => bd (by positivity)
        (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3])
        (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3,
          mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 h1)])
        (by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3])) fun g hg => by
        simp only [i1WB2SLt]; field_simp

/-! ### The tables -/

/-- A table of the chart `lt` as a function of `s` and `w`. -/
noncomputable def i1BLtT (T : List I1TabTerm) (s w : ℝ) : ℝ :=
  i1TabSum (i1WB2SLt (i1BG w)) i1WB2GLt T s (i1BG w)

variable {N : ℕ} {T : List I1TabTerm}

theorem i1BLtT_zero (hT : i1BLetters N T) :
    WexpMem {0, 1} fun X Y => i1BLtT T (exp X) (exp (-Y)) :=
  i1TabSum_mem (S := fun a Y => i1WB2SLt (i1BG (exp (-Y))) a) (by simp)
    (fun Y => i1BG_pos (exp_pos _)) (measurable_i1BG.comp (by fun_prop)) one_ne_zero
    i1BG_log_zero (fun a _ => i1BLt_letters_zero a) i1WB2GLt_nonneg hT

theorem i1BLtT_top (hT : i1BLetters N T) :
    WexpMem {-1, 0} fun X Y => i1BLtT T (exp X) (exp Y) :=
  i1TabSum_mem (S := fun a Y => i1WB2SLt (i1BG (exp Y)) a) (by simp)
    (fun Y => i1BG_pos (exp_pos _)) (measurable_i1BG.comp (by fun_prop)) (by norm_num)
    i1BG_log_top (fun a _ => i1BLt_letters_top a) i1WB2GLt_nonneg hT

/-! ### The density -/

/-- Row 4 plus row 5. Each of the two has a pole at `w = 0`. -/
def i1BLtA : List I1TabTerm := i1WB2Lt4 ++ i1WB2Lt5

/-- The density of side B in the chart `lt`, for `dlog s dlog w`. -/
noncomputable def i1BLt (s w : ℝ) : ℝ :=
  (s / (s + w) * i1BLtT i1WB2Lt1 s w + (w - s) / (s + w) * i1BLtT i1WB2Lt2 s w +
    s / ((s + w) * (1 + s + w)) * i1BLtT i1WB2Lt3 s w +
    s ^ 2 / (w * (s + w) * (1 + s + w)) * i1BLtT i1BLtA s w -
    s ^ 2 / ((1 + w) * (s + w) * (1 + s + w)) * i1BLtT i1WB2Lt5 s w) / 12

/-- The density for `dlog s dlog g` in terms of the one for `dlog s dlog w`. -/
theorem i1BLt_eq {s g : ℝ} (hs : 0 < s) (hg : 0 < g) :
    i1fKLt i1TabWB2 s g =
      i1BLt s ((2 * g + 1) / g ^ 2) * (2 * (g + 1) / (2 * g + 1)) := by
  have h := i1TabWB2_lt hs hg
  have e : i1fLtQ s g = (1 + g) ^ 2 / g ^ 2 - 1 + s := rfl
  rw [i1fKLt, e, h, i1BLt]
  simp only [i1BLtT, i1BG_unique hg, i1BLtA, i1TabSum_append, i1WB2Lt]
  generalize i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt1 s g = c1
  generalize i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt2 s g = c2
  generalize i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt3 s g = c3
  generalize i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt4 s g = c4
  generalize i1TabSum (i1WB2SLt g) i1WB2GLt i1WB2Lt5 s g = c5
  have e1 : (1 + g) ^ 2 / g ^ 2 - 1 + s = (g ^ 2 * s + 2 * g + 1) / g ^ 2 := by field_simp; ring
  have e2 : s + (2 * g + 1) / g ^ 2 = (g ^ 2 * s + 2 * g + 1) / g ^ 2 := by
    field_simp; ring
  have e3 : 1 + s + (2 * g + 1) / g ^ 2 = (g ^ 2 * s + g ^ 2 + 2 * g + 1) / g ^ 2 := by
    field_simp; ring
  have e4 : 1 + (2 * g + 1) / g ^ 2 = (g + 1) ^ 2 / g ^ 2 := by field_simp; ring
  have e5 : (1 + g) ^ 2 / g ^ 2 + s = (g ^ 2 * s + g ^ 2 + 2 * g + 1) / g ^ 2 := by
    field_simp; ring
  rw [e1, e2, e3, e4, e5]
  have h1 : 0 < g ^ 2 * s + 2 * g + 1 := by positivity
  have h2 : 0 < g ^ 2 * s + g ^ 2 + 2 * g + 1 := by positivity
  have h3 : 0 < 2 * g + 1 := by positivity
  have h4 : 0 < g + 1 := by positivity
  rw [add_comm 1 g]
  field_simp
  ring

end QED.ThreeLoopE

end
