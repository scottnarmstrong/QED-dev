/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A recursion of second order from one division

Let `V_k = a_k + T V_(k+1) - N V_(k+2)`. Then `(∑ a_k B ^ (k + 2)) / (B ^ 2 - T B + N)` is
`∑ V_k B ^ k`, up to a fraction, and `V_0` and `V_1` are its last two digits in base `B`. For the
sign `-` in front of `T` the divisor is `B ^ 2 + T B + N`.

As for polynomials, all numbers are scaled so that nothing is rounded: `T` is in units of
`2 ^ (-P)` and `N` in units of `2 ^ (-2 P)`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

/-- The coefficients of a recursion of second order in one number. -/
structure PairSeries where
  /-- `∑ a_k B ^ (k + 2)`. -/
  num : ℕ
  /-- The base `B`. -/
  base : ℕ
  /-- The number of binary places by which the value `V_0` is too long. -/
  drop : ℕ
  /-- The number of binary places by which the value `V_1` is too long. -/
  dropNext : ℕ

/-- The test of equality. -/
def PairSeries.same (S S' : PairSeries) : Bool :=
  Nat.beq S.num S'.num && (Nat.beq S.base S'.base &&
    (Nat.beq S.drop S'.drop && Nat.beq S.dropNext S'.dropNext))

theorem PairSeries.eq_of_same {S S' : PairSeries} (h : S.same S' = true) : S = S' := by
  unfold PairSeries.same at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases S
  cases S'
  congr
  · exact Nat.eq_of_beq_eq_true h1
  · exact Nat.eq_of_beq_eq_true h2
  · exact Nat.eq_of_beq_eq_true h3
  · exact Nat.eq_of_beq_eq_true h4

/-- The divisor; `s = true` stands for the sign `-` in front of `T`. -/
def pairDivisor (s : Bool) (B T N : ℕ) : ℕ :=
  Nat.add (Nat.mul B (@Bool.rec (fun _ => ℕ) (Nat.sub B T) (Nat.add B T) s)) N

/-- The value `V_0` from the quotient `q`. -/
def PairSeries.value (S : PairSeries) (q : ℕ) : ℕ :=
  Nat.shiftRight (Nat.mod q S.base) S.drop

/-- The value `V_1` from the quotient `q`. -/
def PairSeries.next (S : PairSeries) (q : ℕ) : ℕ :=
  Nat.shiftRight (Nat.mod (Nat.div q S.base) S.base) S.dropNext

/-- The number for the coefficients `l`. -/
def pairSeriesOf (P : ℕ) (l : List ℕ) : PairSeries where
  num := 2 ^ (P * (l.length + 1) + 8) * 2 ^ (P * (l.length + 1) + 8) *
    digitSum P (2 ^ (P * (l.length + 1) + 8)) l
  base := 2 ^ (P * (l.length + 1) + 8)
  drop := P * (l.length - 1)
  dropNext := P * (l.length - 2)

/-! ### The exact recursion -/

/-- The exact values `V_k` and `V_(k+1)`. -/
def pairState (s : Bool) (P T N : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | c :: l =>
    let r := pairState s P T N l
    (bif s then c * 2 ^ (P * l.length) - (T * r.1 + N * r.2)
      else c * 2 ^ (P * l.length) + T * r.1 - N * r.2, r.1)

/-- All values as digits in base `B`. -/
def pairSum (s : Bool) (P B T N : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: l => (pairState s P T N (c :: l)).1 + B * pairSum s P B T N l

/-- Each coefficient is at most half of the one before. -/
def Halving : List ℕ → Prop
  | [] => True
  | c :: l => 2 * l.headD 0 ≤ c ∧ Halving l

/-- The first coefficient, scaled. -/
def leading (P : ℕ) (l : List ℕ) : ℕ := l.headD 0 * 2 ^ (P * (l.length - 1))

theorem leading_step (P : ℕ) {c : ℕ} {l : List ℕ} (h : Halving (c :: l)) :
    2 * (2 ^ P * leading P l) ≤ c * 2 ^ (P * l.length) := by
  cases l with
  | nil => simp [leading]
  | cons d l =>
    have h1 : 2 * d ≤ c := h.1
    have e : 2 * (2 ^ P * leading P (d :: l)) = 2 * d * 2 ^ (P * (d :: l).length) := by
      simp only [leading, List.headD_cons, List.length_cons, Nat.add_sub_cancel, Nat.mul_succ,
        pow_add]
      ring
    rw [e]
    exact Nat.mul_le_mul_right _ h1

theorem pairState_bounds (s : Bool) {P T N : ℕ} (hT : 32 * T ≤ 13 * 2 ^ P)
    (hN : 24 * N ≤ 2 ^ P * 2 ^ P) : ∀ l, Halving l →
      (pairState s P T N l).1 ≤ 2 * leading P l ∧ 2 ^ P * (pairState s P T N l).2 ≤ leading P l
  | [], _ => by simp [pairState, leading]
  | c :: l, h => by
    obtain ⟨h1, h2⟩ := pairState_bounds s hT hN l h.2
    have h3 := leading_step P h
    have e : leading P (c :: l) = c * 2 ^ (P * l.length) := rfl
    have h4 : 32 * (T * (pairState s P T N l).1) ≤ 13 * (c * 2 ^ (P * l.length)) := by
      calc 32 * (T * (pairState s P T N l).1) = 32 * T * (pairState s P T N l).1 := by ring
        _ ≤ 13 * 2 ^ P * (2 * leading P l) := Nat.mul_le_mul hT h1
        _ = 13 * (2 * (2 ^ P * leading P l)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    rw [e]
    constructor
    · cases s
      · change c * 2 ^ (P * l.length) + T * (pairState false P T N l).1 - _ ≤ _
        omega
      · change c * 2 ^ (P * l.length) - _ ≤ _
        omega
    · change 2 ^ P * (pairState s P T N l).1 ≤ _
      calc _ ≤ 2 ^ P * (2 * leading P l) := Nat.mul_le_mul_left _ h1
        _ = 2 * (2 ^ P * leading P l) := by ring
        _ ≤ _ := h3

theorem pairState_products (s : Bool) {P T N : ℕ} (hT : 32 * T ≤ 13 * 2 ^ P)
    (hN : 24 * N ≤ 2 ^ P * 2 ^ P) {c : ℕ} {l : List ℕ} (h : Halving (c :: l)) :
    32 * (T * (pairState s P T N l).1) ≤ 13 * (c * 2 ^ (P * l.length)) ∧
      48 * (N * (pairState s P T N l).2) ≤ c * 2 ^ (P * l.length) := by
  obtain ⟨h1, h2⟩ := pairState_bounds s hT hN l h.2
  have h3 := leading_step P h
  constructor
  · calc 32 * (T * (pairState s P T N l).1) = 32 * T * (pairState s P T N l).1 := by ring
      _ ≤ 13 * 2 ^ P * (2 * leading P l) := Nat.mul_le_mul hT h1
      _ = 13 * (2 * (2 ^ P * leading P l)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  · calc 48 * (N * (pairState s P T N l).2) = 2 * (24 * N * (pairState s P T N l).2) := by ring
      _ ≤ 2 * (2 ^ P * 2 ^ P * (pairState s P T N l).2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hN)
      _ = 2 * (2 ^ P * (2 ^ P * (pairState s P T N l).2)) := by ring
      _ ≤ 2 * (2 ^ P * leading P l) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ ≤ _ := h3

/-- Nothing is cut off in a step of the recursion. -/
theorem pairState_step (s : Bool) {P T N : ℕ} (hT : 32 * T ≤ 13 * 2 ^ P)
    (hN : 24 * N ≤ 2 ^ P * 2 ^ P) {c : ℕ} {l : List ℕ} (h : Halving (c :: l)) :
    (pairState s P T N (c :: l)).1 + N * (pairState s P T N l).2 +
        (bif s then T * (pairState s P T N l).1 else 0) =
      c * 2 ^ (P * l.length) + (bif s then 0 else T * (pairState s P T N l).1) ∧
    c * 2 ^ (P * l.length) ≤ 2 * (pairState s P T N (c :: l)).1 := by
  obtain ⟨h1, h2⟩ := pairState_products s hT hN h
  cases s
  · change c * 2 ^ (P * l.length) + T * (pairState false P T N l).1
        - N * (pairState false P T N l).2 + _ + 0 = _ + T * _ ∧ _ ≤ 2 * (c * 2 ^ (P * l.length)
        + T * (pairState false P T N l).1 - N * (pairState false P T N l).2)
    omega
  · change c * 2 ^ (P * l.length) - (T * (pairState true P T N l).1
        + N * (pairState true P T N l).2) + _ + T * _ = _ + 0 ∧ _ ≤ 2 * (c * 2 ^ (P * l.length)
        - (T * (pairState true P T N l).1 + N * (pairState true P T N l).2))
    omega

theorem pairSum_down {P T N : ℕ} (B : ℕ) (hT : 32 * T ≤ 13 * 2 ^ P)
    (hN : 24 * N ≤ 2 ^ P * 2 ^ P) : ∀ l, Halving l →
      B * B * digitSum P B l + (T * B * (pairState true P T N l).1
        + N * (pairState true P T N l).1 + N * B * (pairState true P T N l).2)
        = pairSum true P B T N l * (B * (B + T) + N)
  | [], _ => by simp [digitSum, pairState, pairSum]
  | c :: l, h => by
    have ih := pairSum_down B hT hN l h.2
    have e := (pairState_step true hT hN h).1
    simp only [Bool.cond_true, Nat.add_zero] at e
    have e2 : pairSum true P B T N (c :: l)
        = (pairState true P T N (c :: l)).1 + B * pairSum true P B T N l := rfl
    have e3 : digitSum P B (c :: l) = c * 2 ^ (P * l.length) + B * digitSum P B l := rfl
    have e4 : (pairState true P T N (c :: l)).2 = (pairState true P T N l).1 := rfl
    rw [e2, e3, e4, ← e]
    generalize (pairState true P T N (c :: l)).1 = v at *
    linear_combination B * ih

theorem pairSum_up {P T N : ℕ} (d : ℕ) (hT : 32 * T ≤ 13 * 2 ^ P)
    (hN : 24 * N ≤ 2 ^ P * 2 ^ P) : ∀ l, Halving l →
      (T + d) * (T + d) * digitSum P (T + d) l + (N * (pairState false P T N l).1
        + N * (T + d) * (pairState false P T N l).2)
        = pairSum false P (T + d) T N l * ((T + d) * d + N)
          + T * (T + d) * (pairState false P T N l).1
  | [], _ => by simp [digitSum, pairState, pairSum]
  | c :: l, h => by
    have ih := pairSum_up d hT hN l h.2
    have e := (pairState_step false hT hN h).1
    simp only [Bool.cond_false, Nat.add_zero] at e
    have e2 : pairSum false P (T + d) T N (c :: l)
        = (pairState false P T N (c :: l)).1 + (T + d) * pairSum false P (T + d) T N l := rfl
    have e3 : digitSum P (T + d) (c :: l)
        = c * 2 ^ (P * l.length) + (T + d) * digitSum P (T + d) l := rfl
    have e4 : (pairState false P T N (c :: l)).2 = (pairState false P T N l).1 := rfl
    rw [e2, e3, e4]
    generalize (pairState false P T N (c :: l)).1 = v at *
    linear_combination (T + d) * ih - (T + d) * (T + d) * e

/-! ### The two digits -/

/-- A quotient with a remainder that may be negative. -/
theorem quotient_near {n W D r r' : ℕ} (e : n + r = W * D + r') (h : r ≤ D) (h' : r' < D) :
    n / D ≤ W ∧ W ≤ n / D + 1 := by
  have hD : 0 < D := by omega
  constructor
  · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr ?_)
    rw [Nat.succ_mul]
    omega
  · have h1 : W * D ≤ n + D := by omega
    have h2 := Nat.div_le_div_right (c := D) h1
    rwa [Nat.mul_div_cancel _ hD, Nat.add_div_right _ hD] at h2

theorem two_digits {B v v' R q : ℕ} (hv0 : 0 < v) (hv : v < B) (hv' : v' < B)
    (h : q ≤ v + B * (v' + B * R)) (h' : v + B * (v' + B * R) ≤ q + 1) :
    q % B ≤ v ∧ v ≤ q % B + 1 ∧ q / B % B = v' := by
  obtain ⟨u, hu, hu1, hu2⟩ : ∃ u, q = u + B * (v' + B * R) ∧ u ≤ v ∧ v ≤ u + 1 :=
    ⟨q - B * (v' + B * R), by omega, by omega, by omega⟩
  have hB : 0 < B := by omega
  have huB : u < B := by omega
  rw [hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt huB, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt huB, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv']
  exact ⟨hu1, hu2, rfl⟩

theorem pairSum_digits (s : Bool) (P B T N c : ℕ) (l : List ℕ) :
    ∃ R, pairSum s P B T N (c :: l) = (pairState s P T N (c :: l)).1
      + B * ((pairState s P T N (c :: l)).2 + B * R) := by
  cases l with
  | nil => exact ⟨0, by simp [pairSum, pairState]⟩
  | cons d l => exact ⟨pairSum s P B T N l, rfl⟩

/-- The two digits of the quotient are the two exact values; the first one may be one less. -/
theorem pair_digits (s : Bool) {P T N c : ℕ} {l : List ℕ} (hT : 32 * T ≤ 13 * 2 ^ P)
    (hN : 24 * N ≤ 2 ^ P * 2 ^ P) (hc0 : 0 < c) (hc : c ≤ 2 ^ P) (h : Halving (c :: l)) :
    let S := pairSeriesOf P (c :: l)
    let q := S.num / pairDivisor s S.base T N
    q % S.base ≤ (pairState s P T N (c :: l)).1 ∧
      (pairState s P T N (c :: l)).1 ≤ q % S.base + 1 ∧
      q / S.base % S.base = (pairState s P T N (c :: l)).2 := by
  intro S q
  obtain ⟨b1, b2⟩ := pairState_bounds s hT hN _ h
  have b3 := (pairState_step s hT hN h).2
  have el : leading P (c :: l) = c * 2 ^ (P * l.length) := rfl
  rw [el] at b1 b2
  obtain ⟨R, hR⟩ := pairSum_digits s P S.base T N c l
  have hD : 0 < 2 ^ P := Nat.two_pow_pos P
  have hM : 0 < 2 ^ (P * l.length) := Nat.two_pow_pos _
  have hB : S.base = 256 * (2 ^ P * (2 ^ P * 2 ^ (P * l.length))) := by
    change 2 ^ (P * (l.length + 1 + 1) + 8) = _
    rw [pow_add, Nat.mul_succ, Nat.mul_succ, pow_add, pow_add]
    ring
  have hnum : S.num = S.base * S.base * digitSum P S.base (c :: l) := rfl
  have hq : q = S.num / pairDivisor s S.base T N := rfl
  have h0 : 0 < c * 2 ^ (P * l.length) := Nat.mul_pos hc0 hM
  have h1 : c * 2 ^ (P * l.length) ≤ 2 ^ P * 2 ^ (P * l.length) := Nat.mul_le_mul_right _ hc
  have down : s = true → _ := fun _ => pairSum_down S.base hT hN (c :: l) h
  have up : s = false → S.base = T + (S.base - T) → _ :=
    fun _ _ => pairSum_up (S.base - T) hT hN (c :: l) h
  obtain ⟨hv0, hTv, hNw, hNv, hTu, hv, hw⟩ : 0 < (pairState s P T N (c :: l)).1 ∧
      T * (pairState s P T N (c :: l)).1 ≤ 2 ^ P * (2 ^ P * 2 ^ (P * l.length)) ∧
      N * (pairState s P T N (c :: l)).2 ≤ 2 ^ P * (2 ^ P * 2 ^ (P * l.length)) ∧
      N * (pairState s P T N (c :: l)).1 ≤
        2 * (2 ^ P * (2 ^ P * 2 ^ (P * l.length)) * (2 ^ P * (2 ^ P * 2 ^ (P * l.length)))) ∧
      T ≤ 2 ^ P * (2 ^ P * 2 ^ (P * l.length)) ∧
      (pairState s P T N (c :: l)).1 ≤ 2 * (2 ^ P * (2 ^ P * 2 ^ (P * l.length))) ∧
      (pairState s P T N (c :: l)).2 ≤ 2 ^ P * (2 ^ P * 2 ^ (P * l.length)) := by
    clear down up hR hnum hq hB
    generalize (pairState s P T N (c :: l)).1 = v at *
    generalize (pairState s P T N (c :: l)).2 = w at *
    generalize 2 ^ (P * l.length) = m at *
    generalize 2 ^ P = p at *
    have hv1 : v ≤ 2 * (p * m) := by omega
    have hw1 : w ≤ m := Nat.le_of_mul_le_mul_left (b2.trans h1) hD
    have hNp : N ≤ p * p := by omega
    have hpm : p * m ≤ p * (p * m) := Nat.le_mul_of_pos_left _ hD
    have hppm : p * p ≤ p * (p * m) := by
      rw [← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ hM
    have hpp : p ≤ p * p := Nat.le_mul_of_pos_left _ hD
    refine ⟨by omega, ?_, ?_, ?_, by omega, by omega, ?_⟩
    · have h2 : 32 * (T * v) ≤ 13 * p * (2 * (p * m)) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul hT hv1
      have h3 : 13 * p * (2 * (p * m)) = 26 * (p * (p * m)) := by ring
      omega
    · calc N * w ≤ p * p * m := Nat.mul_le_mul hNp hw1
        _ = _ := Nat.mul_assoc _ _ _
    · calc N * v ≤ p * (p * m) * (2 * (p * (p * m))) :=
            Nat.mul_le_mul (hNp.trans hppm) (hv1.trans (Nat.mul_le_mul_left _ hpm))
        _ = _ := by ring
    · exact hw1.trans ((Nat.le_mul_of_pos_left _ hD).trans hpm)
  have hu : 0 < 2 ^ P * (2 ^ P * 2 ^ (P * l.length)) := by positivity
  have key : S.num / pairDivisor s S.base T N ≤ pairSum s P S.base T N (c :: l) ∧
      pairSum s P S.base T N (c :: l) ≤ S.num / pairDivisor s S.base T N + 1 := by
    rw [hnum]
    have hTB : T ≤ S.base := by omega
    generalize 2 ^ P * (2 ^ P * 2 ^ (P * l.length)) = u at *
    have hBB : S.base * S.base = 256 * (S.base * u) := by
      calc S.base * S.base = S.base * (256 * u) := by rw [← hB]
        _ = _ := by ring
    have hBu : 256 * (u * u) = S.base * u := by rw [hB]; ring
    have huu : 0 < u * u := Nat.mul_pos hu hu
    have kT : T * S.base * (pairState s P T N (c :: l)).1 ≤ S.base * u := by
      calc _ = S.base * (T * (pairState s P T N (c :: l)).1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hTv
    have kN : N * S.base * (pairState s P T N (c :: l)).2 ≤ S.base * u := by
      calc _ = S.base * (N * (pairState s P T N (c :: l)).2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hNw
    have kB : S.base * T ≤ S.base * u := Nat.mul_le_mul_left _ hTu
    cases s
    · have e := up rfl (by omega)
      rw [Nat.add_sub_cancel' hTB] at e
      have kD : pairDivisor false S.base T N = S.base * (S.base - T) + N := rfl
      have kM : S.base * (S.base - T) = S.base * S.base - S.base * T := Nat.mul_sub _ _ _
      rw [kD]
      refine quotient_near e ?_ ?_ <;> omega
    · have e := down rfl
      have kD : pairDivisor true S.base T N = S.base * (S.base + T) + N := rfl
      have kM : S.base * (S.base + T) = S.base * S.base + S.base * T := Nat.mul_add _ _ _
      rw [kD]
      refine quotient_near (r' := 0) (e.trans (Nat.add_zero _).symm) ?_ ?_ <;> omega
  rw [hR] at key
  exact two_digits hv0 (by omega) (by omega) key.1 key.2

end QED.FourLoop.SetFourA.Num.Eval
end
