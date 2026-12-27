/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A polynomial from one division

Let `v_k = a_k + x v_(k+1)` be the values of Horner's scheme for the coefficients
`a_0, …, a_(n-1)`. Then `(∑ a_k B ^ (k + 1)) / (B - x)` is `∑ v_k B ^ k`, up to a fraction, and the
value `v_0` of the polynomial is its last digit in base `B`. So the kernel evaluates a polynomial
with one division, one remainder and one shift, for any number of coefficients. For the sign `-` the
divisor is `B + x`.

All numbers are scaled so that no value of the scheme is rounded: with `x` in units of `2 ^ (-P)`
the coefficient `a_k` is `c_k * 2 ^ (P (n - 1 - k))`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

/-- The coefficients of a polynomial in one number. -/
structure Series where
  /-- `∑ a_k B ^ (k + 1)`. -/
  num : ℕ
  /-- The base `B`. -/
  base : ℕ
  /-- The number of binary places by which the value is too long. -/
  drop : ℕ

/-- The test of equality. -/
def Series.same (S S' : Series) : Bool :=
  Nat.beq S.num S'.num && (Nat.beq S.base S'.base && Nat.beq S.drop S'.drop)

theorem Series.eq_of_same {S S' : Series} (h : S.same S' = true) : S = S' := by
  unfold Series.same at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases S
  cases S'
  congr
  · exact Nat.eq_of_beq_eq_true h1
  · exact Nat.eq_of_beq_eq_true h2
  · exact Nat.eq_of_beq_eq_true h3

/-- The value for the sign `-`. -/
def Series.minus (S : Series) (x : ℕ) : ℕ :=
  Nat.shiftRight (Nat.mod (Nat.div S.num (Nat.add S.base x)) S.base) S.drop

/-- The value for the sign `+`. -/
def Series.plus (S : Series) (x : ℕ) : ℕ :=
  Nat.shiftRight (Nat.mod (Nat.div S.num (Nat.sub S.base x)) S.base) S.drop

/-! ### The exact scheme -/

/-- The coefficients as digits in base `B`. -/
def digitSum (P B : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: l => c * 2 ^ (P * l.length) + B * digitSum P B l

/-- The exact value of the scheme, for the sign `-` if `s = true`. -/
def exactValue (s : Bool) (P x : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: l => bif s then c * 2 ^ (P * l.length) - x * exactValue s P x l
    else c * 2 ^ (P * l.length) + x * exactValue s P x l

/-- All values of the scheme as digits in base `B`. -/
def valueSum (s : Bool) (P B x : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: l => exactValue s P x (c :: l) + B * valueSum s P B x l

/-- No subtraction in the scheme is cut off. -/
def Proper (P x : ℕ) : List ℕ → Prop
  | [] => True
  | c :: l => x * exactValue true P x l ≤ c * 2 ^ (P * l.length) ∧ Proper P x l

theorem valueSum_minus (P B x : ℕ) : ∀ l, Proper P x l →
    B * digitSum P B l + x * exactValue true P x l = valueSum true P B x l * (B + x)
  | [], _ => by simp [digitSum, exactValue, valueSum]
  | c :: l, h => by
    have ih := valueSum_minus P B x l h.2
    have e : exactValue true P x (c :: l) + x * exactValue true P x l = c * 2 ^ (P * l.length) :=
      Nat.sub_add_cancel h.1
    have e2 : valueSum true P B x (c :: l)
        = exactValue true P x (c :: l) + B * valueSum true P B x l := rfl
    have e3 : digitSum P B (c :: l) = c * 2 ^ (P * l.length) + B * digitSum P B l := rfl
    rw [e2, e3, ← e]
    generalize exactValue true P x (c :: l) = v at *
    linear_combination B * ih

theorem valueSum_plus (P : ℕ) {B x : ℕ} (hx : x ≤ B) : ∀ l,
    B * digitSum P B l = valueSum false P B x l * (B - x) + x * exactValue false P x l
  | [] => by simp [digitSum, exactValue, valueSum]
  | c :: l => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
    have ih := valueSum_plus P hx l
    have e : exactValue false P x (c :: l)
        = c * 2 ^ (P * l.length) + x * exactValue false P x l := rfl
    have e2 : valueSum false P (x + d) x (c :: l)
        = exactValue false P x (c :: l) + (x + d) * valueSum false P (x + d) x l := rfl
    have e3 : digitSum P (x + d) (c :: l)
        = c * 2 ^ (P * l.length) + (x + d) * digitSum P (x + d) l := rfl
    rw [Nat.add_sub_cancel_left] at ih ⊢
    rw [e2, e3, e]
    linear_combination (x + d) * ih

theorem digit_minus {P B x : ℕ} {l : List ℕ} (h : Proper P x l) (h0 : 0 < exactValue true P x l)
    (h1 : x * exactValue true P x l < B) (h2 : exactValue true P x l < B) :
    exactValue true P x l ≤ B * digitSum P B l / (B + x) % B + 1 ∧
      B * digitSum P B l / (B + x) % B ≤ exactValue true P x l := by
  have e := valueSum_minus P B x l h
  have hB : 0 < B := h0.trans h2
  have e2 : valueSum true P B x l = exactValue true P x l + B * (valueSum true P B x l / B) := by
    cases l with
    | nil => exact absurd h0 (lt_irrefl 0)
    | cons c l =>
      have : valueSum true P B x (c :: l)
        = exactValue true P x (c :: l) + B * valueSum true P B x l := rfl
      rw [this, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h2, Nat.zero_add]
  generalize valueSum true P B x l / B = R at e2
  generalize valueSum true P B x l = F at e e2
  generalize exactValue true P x l = v at *
  generalize B * digitSum P B l = N at *
  have hF : 1 ≤ F := by omega
  rcases Nat.eq_zero_or_pos (x * v) with h3 | h3
  · have : N / (B + x) = F := by
      rw [h3, Nat.add_zero] at e
      rw [e, Nat.mul_div_cancel _ (by omega)]
    rw [this, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    omega
  · have : N / (B + x) = F - 1 := by
      obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      refine Nat.div_eq_of_lt_le ?_ ?_
      · have : (G + 1) * (B + x) = G * (B + x) + (B + x) := by ring
        omega
      · omega
    have h4 : F - 1 = v - 1 + B * R := by omega
    rw [this, h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

theorem digit_plus {P B x : ℕ} {l : List ℕ} (hx : x < B)
    (h1 : x * exactValue false P x l < B - x) (h2 : exactValue false P x l < B) :
    B * digitSum P B l / (B - x) % B = exactValue false P x l := by
  have e := valueSum_plus P hx.le l
  have hB : 0 < B := by omega
  have e3 : B * digitSum P B l / (B - x) = valueSum false P B x l := by
    rw [e, Nat.mul_comm (valueSum false P B x l), Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1,
      Nat.add_zero]
  rw [e3]
  cases l with
  | nil => simp [valueSum, exactValue]
  | cons c l =>
    have : valueSum false P B x (c :: l)
      = exactValue false P x (c :: l) + B * valueSum false P B x l := rfl
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

/-! ### The series of a list of coefficients -/

/-- The value of a series; the sign is `-` for `s = true`. -/
def Series.value (s : Bool) (S : Series) (x : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) (S.plus x) (S.minus x) s

/-- The series with the coefficients `l`, in units of `2 ^ (-P)`. -/
def seriesOf (P : ℕ) (l : List ℕ) : Series where
  num := 2 ^ (P * (l.length + 1) + 8) * digitSum P (2 ^ (P * (l.length + 1) + 8)) l
  base := 2 ^ (P * (l.length + 1) + 8)
  drop := P * (l.length - 1)

/-- The numbers of the list do not increase. -/
def Descending : List ℕ → Prop
  | [] => True
  | [_] => True
  | c :: c' :: l => c' ≤ c ∧ Descending (c' :: l)

theorem Descending.tail {c : ℕ} : ∀ {l : List ℕ}, Descending (c :: l) → Descending l
  | [], _ => trivial
  | _ :: _, h => h.2

theorem exactValue_le_true {P x : ℕ} (hx : x ≤ 2 ^ P) : ∀ (l : List ℕ) (c : ℕ),
    Descending (c :: l) → Proper P x (c :: l) ∧
      exactValue true P x (c :: l) ≤ c * 2 ^ (P * l.length)
  | [], c, _ => by simp [Proper, exactValue]
  | c' :: l, c, h => by
    obtain ⟨h1, h2⟩ := exactValue_le_true hx l c' h.2
    refine ⟨⟨?_, h1⟩, Nat.sub_le _ _⟩
    calc x * exactValue true P x (c' :: l) ≤ 2 ^ P * (c * 2 ^ (P * l.length)) :=
          Nat.mul_le_mul hx (h2.trans (Nat.mul_le_mul_right _ h.1))
      _ = c * 2 ^ (P * (c' :: l).length) := by
          rw [List.length_cons, Nat.mul_succ, pow_add]
          ring

theorem exactValue_pos {P x : ℕ} (hx : 2 * x ≤ 2 ^ P) {l : List ℕ} {c : ℕ} (hc : 0 < c)
    (h : Descending (c :: l)) : 0 < exactValue true P x (c :: l) := by
  have hP : 0 < 2 ^ P := Nat.two_pow_pos P
  cases l with
  | nil => simpa [exactValue] using hc
  | cons c' l =>
    have h2 := (exactValue_le_true (by omega : x ≤ 2 ^ P) l c' h.2).2
    have h3 : 2 * (x * exactValue true P x (c' :: l)) ≤ c * 2 ^ (P * (c' :: l).length) := by
      calc 2 * (x * exactValue true P x (c' :: l)) = 2 * x * exactValue true P x (c' :: l) := by
            ring
        _ ≤ 2 ^ P * (c * 2 ^ (P * l.length)) :=
          Nat.mul_le_mul hx (h2.trans (Nat.mul_le_mul_right _ h.1))
        _ = _ := by
          rw [List.length_cons, Nat.mul_succ, pow_add]
          ring
    have h4 : 0 < c * 2 ^ (P * (c' :: l).length) := Nat.mul_pos hc (Nat.two_pow_pos _)
    have e : exactValue true P x (c :: c' :: l)
      = c * 2 ^ (P * (c' :: l).length) - x * exactValue true P x (c' :: l) := rfl
    omega

theorem exactValue_le_false {P x : ℕ} (hx : 2 * x ≤ 2 ^ P) : ∀ (l : List ℕ) (c : ℕ),
    Descending (c :: l) → exactValue false P x (c :: l) ≤ 2 * (c * 2 ^ (P * l.length))
  | [], c, _ => by simp [exactValue]; omega
  | c' :: l, c, h => by
    have h2 := exactValue_le_false hx l c' h.2
    have e : exactValue false P x (c :: c' :: l)
      = c * 2 ^ (P * (c' :: l).length) + x * exactValue false P x (c' :: l) := rfl
    have h3 : x * exactValue false P x (c' :: l) ≤ c * 2 ^ (P * (c' :: l).length) := by
      calc x * exactValue false P x (c' :: l) ≤ x * (2 * (c * 2 ^ (P * l.length))) :=
            Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.1)))
        _ = 2 * x * (c * 2 ^ (P * l.length)) := by ring
        _ ≤ 2 ^ P * (c * 2 ^ (P * l.length)) := Nat.mul_le_mul_right _ hx
        _ = _ := by
          rw [List.length_cons, Nat.mul_succ, pow_add]
          ring
    omega

theorem digitSum_zero (P B : ℕ) : ∀ l : List ℕ, Descending (0 :: l) → digitSum P B (0 :: l) = 0
  | [], _ => by simp [digitSum]
  | c :: l, h => by
    obtain rfl : c = 0 := Nat.le_zero.mp h.1
    have e : digitSum P B (0 :: 0 :: l) = 0 * 2 ^ (P * (0 :: l).length)
      + B * digitSum P B (0 :: l) := rfl
    rw [e, digitSum_zero P B l h.2, Nat.zero_mul, Nat.mul_zero]

/-- The value from one division is at most one less than the exact value of the scheme. -/
theorem value_bounds (s : Bool) {P x c : ℕ} {l : List ℕ} (hx : 2 * x ≤ 2 ^ P)
    (hc : c ≤ 2 ^ P) (h : Descending (c :: l)) :
    (((seriesOf P (c :: l)).value s x : ℕ) : ℝ)
        ≤ (exactValue s P x (c :: l) : ℝ) / 2 ^ (P * l.length) ∧
      (exactValue s P x (c :: l) : ℝ) / 2 ^ (P * l.length)
        ≤ ((seriesOf P (c :: l)).value s x : ℕ) + 1 := by
  have hlen : P * ((c :: l).length - 1) = P * l.length := by rw [List.length_cons]; rfl
  set B := 2 ^ (P * ((c :: l).length + 1) + 8) with hB
  have hBe : B = 256 * (2 ^ P * (2 ^ P * 2 ^ (P * l.length))) := by
    rw [hB, List.length_cons, show P * (l.length + 1 + 1) + 8 = 8 + (P + (P + P * l.length)) by
      ring, pow_add, pow_add 2 P, pow_add 2 P]
    norm_num
  have hV : exactValue s P x (c :: l) ≤ 2 * (2 ^ P * 2 ^ (P * l.length)) := by
    have hc2 : c * 2 ^ (P * l.length) ≤ 2 ^ P * 2 ^ (P * l.length) := Nat.mul_le_mul_right _ hc
    cases s
    · exact (exactValue_le_false hx l c h).trans (Nat.mul_le_mul_left _ hc2)
    · exact ((exactValue_le_true (by omega) l c h).2.trans hc2).trans (by omega)
  have hP1 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  have hP2 : 1 ≤ 2 ^ (P * l.length) := Nat.one_le_two_pow
  have hxV : x * exactValue s P x (c :: l) ≤ 2 ^ P * (2 ^ P * 2 ^ (P * l.length)) := by
    calc x * exactValue s P x (c :: l) ≤ x * (2 * (2 ^ P * 2 ^ (P * l.length))) :=
          Nat.mul_le_mul_left _ hV
      _ = 2 * x * (2 ^ P * 2 ^ (P * l.length)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hx
  have h1 : 2 ^ P ≤ 2 ^ P * (2 ^ P * 2 ^ (P * l.length)) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hP1 hP2)
  have h2 : 2 ^ P * 2 ^ (P * l.length) ≤ 2 ^ P * (2 ^ P * 2 ^ (P * l.length)) :=
    Nat.le_mul_of_pos_left _ hP1
  have key : ∃ E : ℕ, (seriesOf P (c :: l)).value s x = Nat.shiftRight E (P * l.length) ∧
      E ≤ exactValue s P x (c :: l) ∧ exactValue s P x (c :: l) ≤ E + 1 := by
    cases s
    · refine ⟨B * digitSum P B (c :: l) / (B - x) % B, ?_, ?_⟩
      · rw [← hlen]
        rfl
      · rw [digit_plus (by omega) (by omega) (by omega)]
        omega
    · refine ⟨B * digitSum P B (c :: l) / (B + x) % B, ?_, ?_⟩
      · rw [← hlen]
        rfl
      · rcases Nat.eq_zero_or_pos c with hc0 | hc0
        · subst hc0
          have h3 := (exactValue_le_true (by omega : x ≤ 2 ^ P) l 0 h).2
          rw [digitSum_zero P B l h, Nat.mul_zero, Nat.zero_div, Nat.zero_mod]
          omega
        · have := digit_minus (exactValue_le_true (by omega) l c h).1 (exactValue_pos hx hc0 h)
            (by omega : x * exactValue true P x (c :: l) < B) (by omega)
          omega
  obtain ⟨E, e1, e2, e3⟩ := key
  obtain ⟨b1, b2⟩ := shift_bounds E (P * l.length)
  have hD := two_pos (P * l.length)
  rw [e1]
  constructor
  · exact b1.trans (div_le_div_of_nonneg_right (by exact_mod_cast e2) hD.le)
  · have h3 : E < 2 ^ (P * l.length) * (E / 2 ^ (P * l.length) + 1) :=
      Nat.lt_mul_div_succ E (Nat.two_pow_pos _)
    rw [div_le_iff₀ hD, shift_eq]
    have h4 : exactValue s P x (c :: l) ≤ (E / 2 ^ (P * l.length) + 1) * 2 ^ (P * l.length) := by
      rw [Nat.mul_comm]
      omega
    exact_mod_cast h4

/-! ### The error -/

/-- The value of a list, in units of `2 ^ (-P)`. -/
noncomputable def realValue (s : Bool) (P x : ℕ) (l : List ℕ) : ℝ :=
  2 ^ P * (exactValue s P x l : ℝ) / 2 ^ (P * l.length)

theorem realValue_cons (s : Bool) {P x c : ℕ} {l : List ℕ} (h : Proper P x (c :: l)) :
    realValue s P x (c :: l) = (exactValue s P x (c :: l) : ℝ) / 2 ^ (P * l.length) ∧
      realValue s P x (c :: l) = c - (bif s then 1 else -1) * (x / 2 ^ P) * realValue s P x l := by
  have hD := two_pos P
  have hE := two_pos (P * l.length)
  have h1 : realValue s P x (c :: l) = (exactValue s P x (c :: l) : ℝ) / 2 ^ (P * l.length) := by
    unfold realValue
    rw [List.length_cons, Nat.mul_succ, pow_add]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold realValue
  cases s
  · have e : exactValue false P x (c :: l)
      = c * 2 ^ (P * l.length) + x * exactValue false P x l := rfl
    rw [e, Bool.cond_false]
    push_cast
    field_simp
    ring
  · have e : exactValue true P x (c :: l)
      = c * 2 ^ (P * l.length) - x * exactValue true P x l := rfl
    rw [e, Nat.cast_sub h.1, Bool.cond_true]
    push_cast
    field_simp

end QED.FourLoop.SetFourA.Num.Eval
end
