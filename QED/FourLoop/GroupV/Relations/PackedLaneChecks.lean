/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib
public import QED.FourLoop.GroupV.Relations.PackedCore

/-!
# Packed Lane Checks

The arithmetic of packed lanes and the test that reads their labels.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations

/-- If a `Bool.rec` with the value zero on false is not zero, then the condition is true and the
other value is not zero. -/
theorem brec {b : Bool} {x : Nat} (h : (Bool.rec (nat_lit 0) x b : Nat) ≠ 0) : b = true ∧ x ≠ 0 :=
    by
  cases b
  · exact absurd rfl h
  · exact ⟨rfl, h⟩

/-- If a `Bool.rec` with the value false on false is true, then both the condition and the other
value are true. -/
theorem brec2 {b x : Bool} (h : (Bool.rec false x b : Bool) = true) : b = true ∧ x = true := by
  cases b
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

private theorem CM_eq : CM = 2 ^ 191 - 1 := by unfold CM; decide +kernel
private theorem AM_eq : AM = (2 ^ 117 - 1) * 2 ^ 16 + 2 ^ 190 := by unfold AM; decide +kernel

/-! ### splitting off the lowest lane -/
theorem land_lane (n x s a t : Nat) (hx : x < 2 ^ n) (ha : a < 2 ^ n) : (x + s * 2 ^ n) &&& (a + t *
    2 ^ n) = (x &&& a) + (s &&& t) * 2 ^ n := by
  have h1 : ∀ y u : Nat, y < 2 ^ n → y + u * 2 ^ n = u <<< n ||| y := fun y u hy => by
    rw [Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hy]
  have hxa : x &&& a < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hx
  rw [h1 x s hx, h1 a t ha, h1 _ _ hxa]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : n ≤ i
  · have e1 : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right
      (by norm_num) hi))
    have e2 : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right
        (by norm_num) hi))
    simp [e1, e2, hi]
  · simp [hi]

/-- the fields of a lane `x` -/
def fl (x : Nat) : Nat := x / 2 ^ 16 % 2 ^ 117
private theorem and_AM (x : Nat) (hx : x < 2 ^ 191) :
    x &&& AM = fl x * 2 ^ 16 + (if x.testBit 190 then 2 ^
    190 else 0) := by
  have h1 : AM = (2 ^ 117 - 1) <<< 16 ||| 2 ^ 190 := by rw [AM_eq]; decide +kernel
  have h2 : fl x * 2 ^ 16 + (if x.testBit 190 then 2 ^ 190 else 0) = (fl x) <<< 16 ||| (if x.testBit
      190 then 2 ^ 190 else 0) := by
    have hf : fl x < 2 ^ 117 := Nat.mod_lt _ (by positivity)
    split_ifs
    · rw [Nat.or_comm, ← Nat.shiftLeft_eq]
      have : fl x <<< 16 < 2 ^ 190 := by rw [Nat.shiftLeft_eq]; omega
      have h3 := Nat.two_pow_add_eq_or_of_lt this 1
      rw [Nat.mul_one] at h3; rw [← h3, Nat.add_comm]
    · simp [Nat.shiftLeft_eq]
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      fl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h190 : i = 190
  · subst h190
    by_cases hb : x.testBit 190 <;> simp [hb]
  · have e : (2 ^ 190 : Nat).testBit i = false := by rw [Nat.testBit_two_pow]; simp; omega
    have e' : (if x.testBit 190 then 2 ^ 190 else 0 : Nat).testBit i = false := by
      split_ifs
      · exact e
      · exact Nat.zero_testBit i
    rw [e, e']
    by_cases hi : 191 ≤ i
    · have hb := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))
      rw [hb]
      have h133 : ¬ i - 16 < 117 := by omega
      simp [h133]
    · by_cases h16 : 16 ≤ i
      · by_cases h133 : i - 16 < 117
        · simp [h16, h133, Nat.sub_add_cancel h16]
        · simp [h16, h133]
      · simp [h16]

/-- For `y` below `2 ^ (n + 1)` the bitwise "and" with `2 ^ n` is `2 ^ n` if `y` is at least `2 ^
n`, and else zero. -/
theorem and_bit (n y : Nat) (hy : y < 2 ^ (n+1)) : y &&& 2 ^ n = if 2 ^ n ≤ y then 2 ^ n else 0 :=
    by
  rw [Nat.and_two_pow]
  have : (y.testBit n) = decide (2 ^ n ≤ y) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2 : y / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ] at hy
      simpa [Nat.mul_comm] using hy
    by_cases h : 2 ^ n ≤ y
    · have : 1 ≤ y / 2 ^ n := (Nat.one_le_div_iff (by positivity)).2 h
      have : y / 2 ^ n = 1 := by omega
      simp [h, this]
    · have : y / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
      simp [h, this]
  rw [this]; by_cases h : 2 ^ n ≤ y <;> simp [h]

/-! ### the test of the lanes -/
/-- The first lane of a list, with zero as the default. -/
def hd0 : List Nat → Nat | [] => 0 | x :: _ => x
private theorem SM_div (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ 191) :
    SM l / 2 ^ 192 = SM l.tail ∧ SM l % 2 ^
    192 = hd0 l := by
  cases l with
  | nil => simp [SM, hd0]
  | cons x l =>
    have hx := h x List.mem_cons_self
    simp only [SM, List.tail_cons, hd0]
    constructor
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- left side of the test -/
def LT (l : List Nat) : Nat := (SM l &&& on l.length * AM) + ((SM l + on l.length * CM - SM l / 2 ^
    192) &&& on l.length * 2 ^ 191)
private theorem LT_cons (x : Nat) (l : List Nat) (hx : x < 2 ^ 191) (h : ∀ y ∈ l, y < 2 ^ 191) :
    LT (x :: l) = (x &&& AM) + (if hd0 l < x then 2 ^ 191 else 0) + LT l * 2 ^ 192 := by
  have hA : AM < 2 ^ 192 := by rw [AM_eq]; norm_num
  have hh : hd0 l < 2 ^ 191 := by
    cases l with
    | nil => simp [hd0]
    | cons y l => exact h y List.mem_cons_self
  have hd := (SM_div (x :: l) (by simpa using ⟨hx, h⟩)).1
  have hl := SM_div l h
  have hs : SM l = hd0 l + SM l.tail * 2 ^ 192 := by
    have := Nat.div_add_mod (SM l) (2 ^ 192); rw [hl.1, hl.2] at this; omega
  have hle : SM l.tail ≤ SM l := by omega
  unfold LT
  rw [hd, List.tail_cons, hl.1]
  simp only [SM, List.length_cons, on]
  rw [show (1 + on l.length * 2 ^ 192) * AM = AM + (on l.length * AM) * 2 ^ 192 by ring, land_lane _
      _ _ _ _ (by omega) hA,
    show (1 + on l.length * 2 ^ 192) * 2 ^ 191 = 2 ^ 191 + (on l.length * 2 ^ 191) * 2 ^ 192 by
        ring]
  have e : x + SM l * 2 ^ 192 + (1 + on l.length * 2 ^ 192) * CM - SM l = (x + CM - hd0 l) + (SM l +
      on l.length * CM - SM l.tail) * 2 ^ 192 := by
    have h1 : SM l.tail ≤ SM l + on l.length * CM := by omega
    have h2 : hd0 l ≤ x + CM := by rw [CM_eq]; omega
    have h3 : SM l ≤ x + SM l * 2 ^ 192 + (1 + on l.length * 2 ^ 192) * CM := by
      nlinarith [Nat.zero_le ((1 + on l.length * 2 ^ 192) * CM), Nat.zero_le (SM l)]
    zify [h1, h2, h3]
    have : (SM l : ℤ) = hd0 l + SM l.tail * 2 ^ 192 := by exact_mod_cast hs
    linear_combination (-1 : ℤ) * this
  rw [e, land_lane _ _ _ _ _ (by rw [CM_eq]; omega) (by norm_num),
    and_bit 191 _ (by rw [CM_eq]; omega)]
  have e2 : (2 ^ 191 ≤ x + CM - hd0 l) ↔ hd0 l < x := by rw [CM_eq]; omega
  simp only [e2]; ring

/-- right side of the test: `n` lanes with sign, then others -/
theorem lanes_eq (F : Nat) (hF : 2 ^ 175 ≤ F) (hF2 : F < 2 ^ 175 + 2 ^ 117) : ∀ (l : List Nat) (n :
    Nat), n ≤ l.length → (∀ x ∈ l, x < 2 ^ 191) →
    LT l = on l.length * 2 ^ 16 * F + on n * 2 ^ 190 → (∀ i (hi : i < l.length), fl l[i] = F - 2 ^
        175 ∧ l[i].testBit 190 = decide (i < n)) ∧ l.Pairwise (· > ·) ∧ 2 ^ 16 ∣ LT l
  | [], n, _, _, _ => by simp [LT, SM, on]
  | x :: l, n, hn, hx, he => by
    have hx0 := hx x List.mem_cons_self
    have hl : ∀ y ∈ l, y < 2 ^ 191 := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hdiv : ∀ l : List Nat, (∀ y ∈ l, y < 2 ^ 191) → 2 ^ 16 ∣ LT l := by
      intro l; induction l with
      | nil => intro _; simp [LT, SM, on]
      | cons y l ih =>
        intro h
        rw [LT_cons y l (h y List.mem_cons_self) fun z hz => h z (List.mem_cons_of_mem _ hz), and_AM
            y (h y List.mem_cons_self)]
        obtain ⟨q, hq⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
        rw [hq]; refine Dvd.dvd.add (Dvd.dvd.add (Dvd.dvd.add ⟨fl y, by ring⟩ ?_) ?_) ⟨q * 2 ^ 192,
            by ring⟩
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
    obtain ⟨T, hT⟩ := hdiv l hl
    have hfl : fl x < 2 ^ 117 := Nat.mod_lt _ (by positivity)
    rw [LT_cons x l hx0 hl, and_AM x hx0, List.length_cons, hT] at he
    obtain ⟨σ, n', hσ, hn', hon⟩ : ∃ σ n' : Nat, (σ = if 0 < n then 1 else 0) ∧ n' ≤ l.length ∧ on n
        = σ + on n' * 2 ^ 192 ∧ ∀ i, (i + 1 < n ↔ i < n') := by
      cases n with
      | zero => exact ⟨0, 0, by simp, by omega, by simp [on], by omega⟩
      | succ n => exact ⟨1, n, by simp, by simpa using hn, by simp [on], by omega⟩
    rw [hon.1, on, show (1 + on l.length * 2 ^ 192) * 2 ^ 16 * F + (σ + on n' * 2 ^ 192) * 2 ^ 190 =
        (2 ^ 16 * F + σ * 2 ^ 190) + 2 ^ 208 * (on l.length * F + on n' * 2 ^ 174) by ring,
      show 2 ^ 16 * T * 2 ^ 192 = 2 ^ 208 * T by ring] at he
    generalize hU : on l.length * F + on n' * 2 ^ 174 = U at he
    have key : T = U ∧ fl x = F - 2 ^ 175 ∧ (x.testBit 190 = decide (0 < n)) ∧ hd0 l < x := by
      obtain ⟨b, b1, b2, b3⟩ : ∃ b : Nat, b ≤ 1 ∧ (if x.testBit 190 then 2 ^ 190 else 0 : Nat) = b *
          2 ^ 190 ∧ x.testBit 190 = decide (b = 1) := by
        cases x.testBit 190
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      obtain ⟨c, c1, c2, c3⟩ : ∃ c : Nat, c ≤ 1 ∧ (if hd0 l < x then 2 ^ 191 else 0 : Nat) = c * 2 ^
          191 ∧ (c = 1 → hd0 l < x) := by
        by_cases h : hd0 l < x
        · exact ⟨1, by simp [h]⟩
        · exact ⟨0, by simp [h]⟩
      have s1 : σ ≤ 1 ∧ (σ = 1 ↔ 0 < n) := by rw [hσ]; split_ifs <;> simp [*]
      rw [b2, c2] at he
      clear hσ hon hn hx hx0 hl hT b2 c2
      have e1 : T = U ∧ fl x = F - 2 ^ 175 ∧ b = σ ∧ c = 1 := by omega
      refine ⟨e1.1, e1.2.1, ?_, c3 e1.2.2.2⟩
      rw [b3, e1.2.2.1]; exact decide_eq_decide.2 s1.2
    obtain ⟨k1, k2, k3, k4⟩ := key
    have ih := lanes_eq F hF hF2 l n' hn' hl (by rw [hT, k1, ← hU]; ring)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨k2, by simpa using k3⟩
      | succ i =>
        have := ih.1 i (by simpa using hi)
        refine ⟨this.1, ?_⟩
        simp only [List.getElem_cons_succ, this.2, decide_eq_decide]; exact (hon.2 i).symm
    · rw [List.pairwise_cons]; refine ⟨fun y hy => ?_, ih.2.1⟩
      cases l with
      | nil => simp at hy
      | cons z l =>
        simp only [hd0] at k4
        rcases List.mem_cons.1 hy with rfl | hy
        · exact k4
        · exact lt_trans ((List.pairwise_cons.1 ih.2.1).1 y hy) k4
    · exact hdiv _ hx
end QED.FourLoop.GroupV.Relations
