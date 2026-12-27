/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring

/-!
# Truncated subtraction in all digits at once

Lists of numbers below `8` are written as one number with four bits for each entry (`enc`). For
two such numbers `satS H c r` subtracts digit by digit, and gives `0` where the result would be
negative (`satS_enc`); `H` has the digits `8`. It takes six operations on natural numbers, which
the kernel does with its fast arithmetic.
-/

@[expose] public section

namespace QED.DimReg.LineCont.Pack

/-- A list of numbers below `16` as one number. -/
def enc : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 16 * enc l

/-- The number with `n` digits `a`. -/
def rep (a n : ℕ) : ℕ := enc (List.replicate n a)

/-- Subtraction in all digits, truncated at `0`. -/
def satS (H c r : ℕ) : ℕ :=
  let x := (c ||| H) - r
  let g := x &&& H
  x &&& (g - g >>> 3)

theorem land_digit {a b : ℕ} (ha : a < 16) (hb : b < 16) (x y : ℕ) :
    (a + 16 * x) &&& (b + 16 * y) = (a &&& b) + 16 * (x &&& y) := by
  have hab : a &&& b < 2 ^ 4 := Nat.and_lt_two_pow _ hb
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, add_comm a, add_comm b, add_comm (a &&& b), show 16 = 2 ^ 4 by rfl,
    Nat.testBit_two_pow_mul_add _ (show a < 2 ^ 4 from ha),
    Nat.testBit_two_pow_mul_add _ (show b < 2 ^ 4 from hb), Nat.testBit_two_pow_mul_add _ hab]
  split_ifs <;> simp

theorem lor_digit {a b : ℕ} (ha : a < 16) (hb : b < 16) (x y : ℕ) :
    (a + 16 * x) ||| (b + 16 * y) = (a ||| b) + 16 * (x ||| y) := by
  have hab : a ||| b < 2 ^ 4 := Nat.or_lt_two_pow ha hb
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, add_comm a, add_comm b, add_comm (a ||| b), show 16 = 2 ^ 4 by rfl,
    Nat.testBit_two_pow_mul_add _ (show a < 2 ^ 4 from ha),
    Nat.testBit_two_pow_mul_add _ (show b < 2 ^ 4 from hb), Nat.testBit_two_pow_mul_add _ hab]
  split_ifs <;> simp

theorem digit_cases : ∀ d < 8, ∀ r < 8, (d ||| 8) = d + 8 ∧
    (d + 8 - r &&& 8 = 0 ∨ d + 8 - r &&& 8 = 8) ∧
    (d + 8 - r &&& ((d + 8 - r &&& 8) - (d + 8 - r &&& 8) / 8)) = d - r := by
  decide +kernel

/-- **`satS` subtracts digit by digit.** -/
theorem satS_enc : ∀ (l m : List ℕ), l.length = m.length → (∀ d ∈ l, d < 8) → (∀ d ∈ m, d < 8) →
    satS (rep 8 l.length) (enc l) (enc m) = enc (List.zipWith (· - ·) l m) := by
  -- with the digits come two facts that are needed for the induction
  suffices H : ∀ (l m : List ℕ), l.length = m.length → (∀ d ∈ l, d < 8) → (∀ d ∈ m, d < 8) →
      enc m ≤ (enc l ||| rep 8 l.length) ∧
      8 ∣ ((enc l ||| rep 8 l.length) - enc m &&& rep 8 l.length) ∧
      satS (rep 8 l.length) (enc l) (enc m) = enc (List.zipWith (· - ·) l m) from
    fun l m h h1 h2 => (H l m h h1 h2).2.2
  intro l
  induction l with
  | nil =>
    intro m h _ _
    obtain rfl : m = [] := List.length_eq_zero_iff.1 h.symm
    exact ⟨le_rfl, by simp [enc, rep], rfl⟩
  | cons d l ih =>
    intro m h h1 h2
    cases m with
    | nil => simp at h
    | cons r m =>
      obtain ⟨i1, i2, i3⟩ := ih m (by simpa using h) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        fun x hx => h2 x (List.mem_cons_of_mem _ hx)
      have hd := h1 d List.mem_cons_self
      have hr := h2 r List.mem_cons_self
      obtain ⟨c1, c2, c3⟩ := digit_cases d hd r hr
      have hH : rep 8 (d :: l).length = 8 + 16 * rep 8 l.length := rfl
      set H := rep 8 l.length
      set c := enc l
      set e := enc m
      have hor : (enc (d :: l) ||| (8 + 16 * H)) = d + 8 + 16 * (c ||| H) := by
        rw [enc, lor_digit (by omega) (by omega), c1]
      have hx : d + 8 + 16 * (c ||| H) - enc (r :: m) = (d + 8 - r) + 16 * ((c ||| H) - e) := by
        rw [enc]; omega
      have hg : (d + 8 - r) + 16 * ((c ||| H) - e) &&& (8 + 16 * H) =
          (d + 8 - r &&& 8) + 16 * ((c ||| H) - e &&& H) := land_digit (by omega) (by omega) _ _
      refine ⟨by rw [hH, hor, enc]; omega, ?_, ?_⟩
      · rw [hH, hor, hx, hg]
        rcases c2 with h' | h' <;> rw [h'] <;> omega
      · simp only [satS] at i3 ⊢
        rw [hH, hor, hx, hg]
        set g := (c ||| H) - e &&& H
        set g₀ := d + 8 - r &&& 8
        have hs : g₀ + 16 * g - (g₀ + 16 * g) >>> 3 = (g₀ - g₀ / 8) + 16 * (g - g >>> 3) := by
          simp only [Nat.shiftRight_eq_div_pow]
          rcases c2 with h' | h' <;> rw [h'] <;> omega
        rw [hs, land_digit (by omega) (by rcases c2 with h' | h' <;> rw [h'] <;> omega), c3, i3]
        rfl

/-- A digit. -/
theorem enc_digit : ∀ (l : List ℕ) (k : ℕ), (∀ d ∈ l, d < 16) →
    (enc l >>> (4 * k)) % 16 = l.getD k 0 := by
  intro l
  induction l with
  | nil => intro k _; simp [enc]
  | cons d l ih =>
    intro k h
    have hd := h d List.mem_cons_self
    cases k with
    | zero => simp only [enc, mul_zero, Nat.shiftRight_zero, List.getD_cons_zero]; omega
    | succ k =>
      rw [List.getD_cons_succ, ← ih k fun x hx => h x (List.mem_cons_of_mem _ hx),
        show 4 * (k + 1) = 4 + 4 * k by ring, Nat.shiftRight_add, enc]
      congr 2
      rw [Nat.shiftRight_eq_div_pow]
      omega

theorem enc_add : ∀ l m : List ℕ, l.length = m.length →
    enc l + enc m = enc (List.zipWith (· + ·) l m)
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    have := enc_add l m (by simpa using h)
    simp only [List.zipWith_cons_cons, enc]
    omega

theorem enc_eq_zero : ∀ l : List ℕ, enc l = 0 → ∀ d ∈ l, d = 0
  | [], _ => by simp
  | a :: l, h => by
    rw [enc] at h
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · omega
    · exact enc_eq_zero l (by omega) d hd

/-- If no digit has the bit `8`, all digits are below `8`. -/
theorem lt_of_land_eq_zero : ∀ l : List ℕ, (∀ d ∈ l, d < 16) → enc l &&& rep 8 l.length = 0 →
    ∀ d ∈ l, d < 8
  | [], _, _ => by simp
  | a :: l, h, h0 => by
    have ha := h a List.mem_cons_self
    rw [show rep 8 (a :: l).length = 8 + 16 * rep 8 l.length from rfl, enc,
      land_digit ha (by omega)] at h0
    have key : ∀ a < 16, a &&& 8 = 0 → a < 8 := by decide +kernel
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact key _ ha (by omega)
    · exact lt_of_land_eq_zero l (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega) d hd

end QED.DimReg.LineCont.Pack
