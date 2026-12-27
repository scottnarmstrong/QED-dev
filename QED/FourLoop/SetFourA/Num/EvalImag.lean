/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalDilog
public import QED.FourLoop.SetFourA.Num.EvalPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The imaginary part of the Bernoulli series on natural numbers

`bernoulliPair P S a b` is `2 ^ P * (8 + bernoulliIm a b)` up to 110 units, where `a` and `b`
are given with `P` binary places and `a ^ 2 + b ^ 2 ≤ 13 / 4`. The series `S` contains the
coefficients of the recursion of second order for the real and imaginary part, which is evaluated
with one division.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

noncomputable section

/-! ### The computation -/

/-- The coefficient of index `k` with `P` binary places, rounded down. -/
def bernoulliTerm (P k : ℕ) : ℕ :=
  (2 ^ P * (16 ^ k * bernoulliNumerators.getD k 0)) /
    (bernoulliDenominator * (2 * k + 2).factorial * (2 * k + 3))

/-- The coefficients of index `k, ..., k + K - 1`. -/
def bernoulliTerms (P : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | K + 1, k => bernoulliTerm P k :: bernoulliTerms P K (k + 1)

theorem bernoulliTerms_length (P : ℕ) : ∀ K k, (bernoulliTerms P K k).length = K
  | 0, _ => rfl
  | K + 1, k => congrArg (· + 1) (bernoulliTerms_length P K (k + 1))

/-- The result from the two values of the recursion. -/
def pairLast (P b a2 b2 m2 x y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.sub
    (Nat.add (Nat.shiftLeft 8 (Nat.mul 3 P))
      (Nat.mul b (Nat.add (Nat.mul (Nat.mul 3 a2) x) (Nat.shiftRight (Nat.mul m2 y) 4))))
    (Nat.mul b (Nat.mul b2 x))) (Nat.mul 2 P)

/-- The imaginary part of the Bernoulli series at `a + i b`, plus `8`. -/
def bernoulliPair (P : ℕ) (S : PairSeries) (a b : ℕ) : ℕ :=
  letI a2 := mulDown P a a
  letI b2 := mulDown P b b
  letI m := Nat.mul (Nat.add a2 b2) (Nat.add a2 b2)
  letI N := Nat.shiftRight m 8
  letI q := Nat.div S.num (@Bool.rec (fun _ => ℕ)
    (pairDivisor true S.base (Nat.shiftRight (Nat.sub a2 b2) 3) N)
    (pairDivisor false S.base (Nat.shiftRight (Nat.sub b2 a2) 3) N) (Nat.ble a2 b2))
  pairLast P b a2 b2 (Nat.shiftRight m P) (S.value q) (S.next q)

/-! ### Errors of elementary steps -/

/-- Subtraction of natural numbers does not increase the distance to a number `v ≥ 0`. -/
theorem natSub_error {p q : ℕ} {v ε : ℝ} (hv : 0 ≤ v) (h : |(p : ℝ) - q - v| ≤ ε) :
    |((p - q : ℕ) : ℝ) - v| ≤ ε := by
  rcases le_total q p with hc | hc
  · rw [Nat.cast_sub hc]
    exact h
  · have hc' : (p : ℝ) ≤ q := by exact_mod_cast hc
    rw [Nat.sub_eq_zero_of_le hc, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hv]
    have := (abs_le.mp h).1
    linarith

/-- The error of a product of a natural number `X` and another one, in units of `D`. -/
theorem prod_error {X Y : ℕ} {D x y M m εx εy : ℝ} (hD : 0 < D) (hx : |(X : ℝ) - D * x| ≤ εx)
    (hy : |(Y : ℝ) - D * y| ≤ εy) (hX : (X : ℝ) ≤ D * M) (hy0 : 0 ≤ y) (hym : y ≤ m) :
    |(X : ℝ) * Y - D * (D * (x * y))| ≤ D * (M * εy + m * εx) := by
  have hεx : 0 ≤ εx := (abs_nonneg _).trans hx
  have hεy : 0 ≤ εy := (abs_nonneg _).trans hy
  have e : (X : ℝ) * Y - D * (D * (x * y)) = X * (Y - D * y) + (X - D * x) * (D * y) := by ring
  rw [e]
  calc _ ≤ |(X : ℝ) * (Y - D * y)| + |(X - D * x) * (D * y)| := abs_add_le _ _
    _ = X * |(Y : ℝ) - D * y| + |(X : ℝ) - D * x| * (D * y) := by
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (mul_nonneg hD.le hy0)]
    _ ≤ D * M * εy + εx * (D * m) := by
      refine add_le_add (mul_le_mul hX hy (abs_nonneg _) ((Nat.cast_nonneg X).trans hX)) ?_
      exact mul_le_mul hx (mul_le_mul_of_nonneg_left hym hD.le) (mul_nonneg hD.le hy0) hεx
    _ = _ := by ring

/-- The error of a shift. -/
theorem shift_error {P n : ℕ} {v ε : ℝ} (h : |(n : ℝ) - 2 ^ P * v| ≤ 2 ^ P * ε) :
    |((Nat.shiftRight n P : ℕ) : ℝ) - v| ≤ ε + 1 := by
  obtain ⟨h1, h2⟩ := shift_bounds n P
  have hD := two_pos P
  obtain ⟨h3, h4⟩ := abs_le.mp h
  have h5 : v - ε ≤ n / 2 ^ P := by
    rw [le_div_iff₀ hD]
    linarith
  have h6 : (n : ℝ) / 2 ^ P ≤ v + ε := by
    rw [div_le_iff₀ hD]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ### The recursion -/

/-- The second number of the state after `s` steps. -/
def pairPrevious (t n : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | s + 1, k => pairValue t n s k

theorem pairValue_succ (t n : ℝ) (s k : ℕ) : pairValue t n (s + 1) k
    = scaledCoeff k + t * pairValue t n s (k + 1) - n * pairPrevious t n s (k + 2) := by
  cases s with
  | zero => simp [pairValue, pairPrevious]
  | succ s => rfl

theorem pairValue_range {t n : ℝ} (ht : |t| ≤ 13 / 32) (hn0 : 0 ≤ n) (hn : n ≤ 1 / 24)
    (s k : ℕ) : 0 ≤ pairValue t n s k ∧ pairValue t n s k ≤ 5 / 144 := by
  have h := (pairValue_bounds ht hn0 hn s k).1
  exact ⟨h.1, h.2.trans (by linarith [scaledCoeff_le k])⟩

theorem pairPrevious_range {t n : ℝ} (ht : |t| ≤ 13 / 32) (hn0 : 0 ≤ n) (hn : n ≤ 1 / 24)
    (s k : ℕ) : 0 ≤ pairPrevious t n s k ∧ pairPrevious t n s k ≤ 5 / 144 := by
  cases s with
  | zero => exact ⟨le_rfl, by norm_num [pairPrevious]⟩
  | succ s => exact pairValue_range ht hn0 hn s k

/-- The first exact value in units of `2 ^ (-P)`. -/
def firstReal (s : Bool) (P T N : ℕ) (l : List ℕ) : ℝ :=
  2 ^ P * ((pairState s P T N l).1 : ℝ) / 2 ^ (P * l.length)

/-- The second exact value in units of `2 ^ (-P)`. -/
def secondReal (s : Bool) (P T N : ℕ) (l : List ℕ) : ℝ :=
  2 ^ P * (2 ^ P * ((pairState s P T N l).2 : ℝ)) / 2 ^ (P * l.length)

/-- The number `T` with its sign. -/
def signedReal (s : Bool) (T : ℕ) : ℝ := bif s then -(T : ℝ) else T

theorem firstReal_cons (s : Bool) {P T N : ℕ} (hT : 32 * T ≤ 13 * 2 ^ P)
    (hN : 24 * N ≤ 2 ^ P * 2 ^ P) {c : ℕ} {l : List ℕ} (h : Halving (c :: l)) :
    firstReal s P T N (c :: l) = c + signedReal s T / 2 ^ P * firstReal s P T N l
      - N / (2 ^ P * 2 ^ P) * secondReal s P T N l := by
  have h1 := (pairState_step s hT hN h).1
  have h2 := congrArg (Nat.cast (R := ℝ)) h1
  have hD := two_pos P
  have hE := two_pos (P * l.length)
  unfold firstReal secondReal signedReal
  rw [List.length_cons, Nat.mul_succ, pow_add]
  cases s
  · simp only [Bool.cond_false] at h2 ⊢
    push_cast at h2
    field_simp
    linear_combination h2
  · simp only [Bool.cond_true] at h2 ⊢
    push_cast at h2
    field_simp
    linear_combination h2

theorem secondReal_cons (s : Bool) (P T N c : ℕ) (l : List ℕ) :
    secondReal s P T N (c :: l) = firstReal s P T N l := by
  have hD := two_pos P
  have hE := two_pos (P * l.length)
  have h1 : (pairState s P T N (c :: l)).2 = (pairState s P T N l).1 := rfl
  unfold firstReal secondReal
  rw [h1, List.length_cons, Nat.mul_succ, pow_add]
  field_simp

theorem bernoulliTerm_bounds (P : ℕ) {k : ℕ} (hk : k < bernoulliCount) :
    (bernoulliTerm P k : ℝ) ≤ 2 ^ P * scaledCoeff k ∧
      2 ^ P * scaledCoeff k < bernoulliTerm P k + 1 := by
  have hD : 0 < bernoulliDenominator := by decide +kernel
  have hpos : 0 < bernoulliDenominator * (2 * k + 2).factorial * (2 * k + 3) :=
    Nat.mul_pos (Nat.mul_pos hD (Nat.factorial_pos _)) (Nat.succ_pos _)
  have h := div_bounds (2 ^ P * (16 ^ k * bernoulliNumerators.getD k 0)) hpos
  have e : ((2 ^ P * (16 ^ k * bernoulliNumerators.getD k 0) : ℕ) : ℝ)
      / ((bernoulliDenominator * (2 * k + 2).factorial * (2 * k + 3) : ℕ) : ℝ)
      = 2 ^ P * scaledCoeff k := by
    unfold scaledCoeff
    rw [bernCoeff_value hk]
    push_cast
    field_simp
  rw [e] at h
  exact h

theorem bernoulliTerms_halving (P : ℕ) : ∀ K k, k + K ≤ bernoulliCount →
    Halving (bernoulliTerms P K k)
  | 0, _, _ => trivial
  | 1, _, _ => ⟨Nat.zero_le _, trivial⟩
  | K + 2, k, h => by
    refine ⟨?_, bernoulliTerms_halving P (K + 1) (k + 1) (by omega)⟩
    change 2 * bernoulliTerm P (k + 1) ≤ bernoulliTerm P k
    have h1 := (bernoulliTerm_bounds P (by omega : k + 1 < bernoulliCount)).1
    have h2 := (bernoulliTerm_bounds P (by omega : k < bernoulliCount)).2
    have h3 := mul_le_mul_of_nonneg_left (scaledCoeff_succ_le k) (two_pos P).le
    have h4 := mul_nonneg (two_pos P).le (scaledCoeff_nonneg k)
    have h5 : ((2 * bernoulliTerm P (k + 1) : ℕ) : ℝ) < ((bernoulliTerm P k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h5)

theorem bernoulliTerm_error (P : ℕ) {k : ℕ} (hk : k < bernoulliCount) :
    |(bernoulliTerm P k : ℝ) - 2 ^ P * scaledCoeff k| ≤ 1 := by
  obtain ⟨h1, h2⟩ := bernoulliTerm_bounds P hk
  rw [abs_le]
  constructor <;> linarith

/-- The exact values belong to parameters that are close to `t` and `n`. -/
theorem pairReal_error (s : Bool) {P T N : ℕ} {t n : ℝ} (ht : |t| ≤ 13 / 32) (hn0 : 0 ≤ n)
    (hn : n ≤ 1 / 24) (hT : |signedReal s T - 2 ^ P * t| ≤ 5 / 4)
    (hN : |(N : ℝ) / 2 ^ P - 2 ^ P * n| ≤ 5 / 4) (hT' : 32 * T ≤ 13 * 2 ^ P)
    (hN' : 24 * N ≤ 2 ^ P * 2 ^ P) : ∀ K k : ℕ, k + K ≤ bernoulliCount →
      Halving (bernoulliTerms P K k) →
      |firstReal s P T N (bernoulliTerms P K k) - 2 ^ P * pairValue t n K k| ≤ 2 ∧
        |secondReal s P T N (bernoulliTerms P K k) - 2 ^ P * pairPrevious t n K (k + 1)| ≤ 2
  | 0, k, _, _ => by
    simp [firstReal, secondReal, bernoulliTerms, pairState, pairValue, pairPrevious]
  | K + 1, k, hk, h => by
    obtain ⟨h1, h2⟩ := pairReal_error s ht hn0 hn hT hN hT' hN' K (k + 1) (by omega) h.2
    have e : bernoulliTerms P (K + 1) k = bernoulliTerm P k :: bernoulliTerms P K (k + 1) := rfl
    rw [e] at h ⊢
    rw [secondReal_cons, firstReal_cons s hT' hN' h, pairValue_succ]
    refine ⟨?_, h1⟩
    have hD := two_pos P
    have h3 := pairValue_range ht hn0 hn K (k + 1)
    have h4 := pairPrevious_range ht hn0 hn K (k + 2)
    have h5 := abs_le.mp (bernoulliTerm_error P (by omega : k < bernoulliCount))
    have hT1 : |signedReal s T / 2 ^ P| ≤ 13 / 32 := by
      have h6 : (32 : ℝ) * T ≤ 13 * 2 ^ P := by exact_mod_cast hT'
      have h7 : |signedReal s T| = T := by
        unfold signedReal
        cases s <;> simp
      rw [abs_div, h7, abs_of_pos hD, div_le_iff₀ hD]
      linarith
    have hN1 : |(N : ℝ) / (2 ^ P * 2 ^ P)| ≤ 1 / 24 := by
      have h6 : (24 : ℝ) * N ≤ 2 ^ P * 2 ^ P := by exact_mod_cast hN'
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      linarith
    have mulBound : ∀ {u v p q : ℝ}, |u| ≤ p → |v| ≤ q → |u * v| ≤ p * q := fun hu hv => by
      rw [abs_mul]
      exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
    have a1 := abs_le.mp (mulBound hT1 h1)
    have a2 := abs_le.mp (mulBound hN1 h2)
    have a3 := abs_le.mp (mulBound hT (abs_le.mpr ⟨by linarith [h3.1], h3.2⟩))
    have a4 := abs_le.mp (mulBound hN (abs_le.mpr ⟨by linarith [h4.1], h4.2⟩))
    set x := pairValue t n K (k + 1)
    set y := pairPrevious t n K (k + 2)
    set u := firstReal s P T N (bernoulliTerms P K (k + 1))
    set w := secondReal s P T N (bernoulliTerms P K (k + 1))
    set τ := signedReal s T
    have e1 : ((bernoulliTerm P k : ℕ) : ℝ) + τ / 2 ^ P * u - N / (2 ^ P * 2 ^ P) * w
        - 2 ^ P * (scaledCoeff k + t * x - n * y)
        = (bernoulliTerm P k - 2 ^ P * scaledCoeff k) + τ / 2 ^ P * (u - 2 ^ P * x)
          + (τ - 2 ^ P * t) * x - N / (2 ^ P * 2 ^ P) * (w - 2 ^ P * y)
          - (N / 2 ^ P - 2 ^ P * n) * y := by
      field_simp
      ring
    rw [e1, abs_le]
    constructor <;> linarith [h5.1, h5.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- The value of a number without its last `d` binary places. -/
theorem cut_error {p v d : ℕ} (h : p ≤ v) (h' : v ≤ p + 1) :
    |((Nat.shiftRight p d : ℕ) : ℝ) - v / 2 ^ d| ≤ 1 := by
  have hD := two_pos d
  have e : Nat.shiftRight p d = p / 2 ^ d := shift_eq p d
  have h1 : p / 2 ^ d * 2 ^ d ≤ v := (Nat.div_mul_le_self _ _).trans h
  have h2 : v ≤ (p / 2 ^ d + 1) * 2 ^ d := by
    have := Nat.lt_mul_div_succ p (Nat.two_pow_pos d)
    rw [Nat.mul_comm]
    omega
  have h3 : ((p / 2 ^ d : ℕ) : ℝ) * 2 ^ d ≤ v := by exact_mod_cast h1
  have h4 : (v : ℝ) ≤ (((p / 2 ^ d : ℕ) : ℝ) + 1) * 2 ^ d := by exact_mod_cast h2
  have h5 := (le_div_iff₀ hD).mpr h3
  have h6 := (div_le_iff₀ hD).mpr h4
  rw [e, abs_le]
  constructor <;> linarith

/-- The series with `K + 1` coefficients. -/
def bernoulliSeries (P K : ℕ) : PairSeries := pairSeriesOf P (bernoulliTerms P (K + 1) 0)

theorem bernoulliTerm_zero_le (P : ℕ) : bernoulliTerm P 0 ≤ 2 ^ P := by
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by decide +kernel)

/-- The two values of the recursion from the quotient. -/
theorem bernoulliSeries_error (s : Bool) {P K T N : ℕ} {t n : ℝ} (hK : K < bernoulliCount)
    (hg : 0 < bernoulliTerm P 0) (ht : |t| ≤ 13 / 32)
    (hn0 : 0 ≤ n) (hn : n ≤ 1 / 24) (hT : |signedReal s T - 2 ^ P * t| ≤ 5 / 4)
    (hN : |(N : ℝ) / 2 ^ P - 2 ^ P * n| ≤ 5 / 4) (hT' : 32 * T ≤ 13 * 2 ^ P)
    (hN' : 24 * N ≤ 2 ^ P * 2 ^ P) :
    let S := bernoulliSeries P K
    let q := Nat.div S.num (pairDivisor s S.base T N)
    |(S.value q : ℝ) - 2 ^ P * pairValue t n (K + 1) 0| ≤ 4 ∧
      |(S.next q : ℝ) - 2 ^ P * pairValue t n K 1| ≤ 4 := by
  intro S q
  have hD := two_pos P
  have hg' := bernoulliTerms_halving P (K + 1) 0 (by omega)
  obtain ⟨h1, h2⟩ := pairReal_error s ht hn0 hn hT hN hT' hN' (K + 1) 0 (by omega) hg'
  obtain ⟨d1, d2, d3⟩ := pair_digits s hT' hN' hg (bernoulliTerm_zero_le P) hg'
  have d1' : q % S.base ≤ (pairState s P T N (bernoulliTerms P (K + 1) 0)).1 := d1
  have d2' : (pairState s P T N (bernoulliTerms P (K + 1) 0)).1 ≤ q % S.base + 1 := d2
  have d3' : q / S.base % S.base = (pairState s P T N (bernoulliTerms P (K + 1) 0)).2 := d3
  have hl : (bernoulliTerms P K 1).length = K := bernoulliTerms_length P K 1
  constructor
  · have h3 := cut_error (d := P * K) d1' d2'
    have e1 : S.value q = Nat.shiftRight (q % S.base) (P * K) :=
      congrArg (fun j => Nat.shiftRight (q % S.base) (P * j)) hl
    have e2 : firstReal s P T N (bernoulliTerms P (K + 1) 0)
        = ((pairState s P T N (bernoulliTerms P (K + 1) 0)).1 : ℝ) / 2 ^ (P * K) := by
      unfold firstReal
      rw [bernoulliTerms_length, Nat.mul_succ, pow_add]
      field_simp
    rw [e2] at h1
    rw [e1]
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h3
    change |(((q % S.base).shiftRight (P * K) : ℕ) : ℝ) - _| ≤ 4
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · have e1 : S.next q = Nat.shiftRight (q / S.base % S.base) (P * (K - 1)) :=
      congrArg (fun j => Nat.shiftRight (q / S.base % S.base) (P * (j - 1))) hl
    have h3 := cut_error (d := P * (K - 1)) d3'.le (by omega)
    have e2 : secondReal s P T N (bernoulliTerms P (K + 1) 0)
        = ((pairState s P T N (bernoulliTerms P (K + 1) 0)).2 : ℝ) / 2 ^ (P * (K - 1)) := by
      unfold secondReal
      rw [bernoulliTerms_length]
      cases K with
      | zero => simp [bernoulliTerms, pairState]
      | succ K =>
        rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.mul_succ, pow_add, pow_add]
        field_simp
    have h2' : |secondReal s P T N (bernoulliTerms P (K + 1) 0) - 2 ^ P * pairValue t n K 1| ≤ 2 :=
      h2
    rw [e2] at h2'
    rw [e1]
    have a1 := abs_le.mp h2'
    have a2 := abs_le.mp h3
    change |(((q / S.base % S.base).shiftRight (P * (K - 1)) : ℕ) : ℝ) - _| ≤ 4
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! ### The result -/

/-- The numbers computed from `a` and `b` before the recursion. -/
structure Prepared (P : ℕ) (α β : ℝ) (a2 b2 m2 : ℕ) : Prop where
  errA : |(a2 : ℝ) - 2 ^ P * α ^ 2| ≤ 1
  errB : |(b2 : ℝ) - 2 ^ P * β ^ 2| ≤ 1
  errM : |(m2 : ℝ) - 2 ^ P * (α ^ 2 + β ^ 2) ^ 2| ≤ 14
  leA : (a2 : ℝ) ≤ 2 ^ P * α ^ 2
  leB : (b2 : ℝ) ≤ 2 ^ P * β ^ 2
  leM : (m2 : ℝ) ≤ 2 ^ P * (α ^ 2 + β ^ 2) ^ 2

theorem square_bounds (P a : ℕ) : ((mulDown P a a : ℕ) : ℝ) ≤ 2 ^ P * scaled P a ^ 2 ∧
    2 ^ P * scaled P a ^ 2 - 1 ≤ (mulDown P a a : ℕ) := by
  obtain ⟨h1, h2⟩ := shift_bounds (Nat.mul a a) P
  have e : ((Nat.mul a a : ℕ) : ℝ) / 2 ^ P = 2 ^ P * scaled P a ^ 2 := by
    have : ((Nat.mul a a : ℕ) : ℝ) = a * a := Nat.cast_mul a a
    rw [this]
    unfold scaled
    field_simp
  rw [e] at h1 h2
  exact ⟨h1, by unfold mulDown; linarith⟩

theorem prepared (P a b : ℕ) (hab : scaled P a ^ 2 + scaled P b ^ 2 ≤ 13 / 4) :
    Prepared P (scaled P a) (scaled P b) (mulDown P a a) (mulDown P b b)
      (mulDown P (mulDown P a a + mulDown P b b) (mulDown P a a + mulDown P b b)) := by
  have hD := two_pos P
  obtain ⟨h1, h2⟩ := square_bounds P a
  obtain ⟨h3, h4⟩ := square_bounds P b
  set a2 := mulDown P a a
  set b2 := mulDown P b b
  set μ := scaled P a ^ 2 + scaled P b ^ 2 with hμ
  have hμ0 : 0 ≤ μ := by positivity
  obtain ⟨h5, h6⟩ := square_bounds P (a2 + b2)
  have e : 2 ^ P * scaled P (a2 + b2) = a2 + b2 := by
    unfold scaled
    push_cast
    field_simp
  set σ := scaled P (a2 + b2)
  have hσ0 : 0 ≤ σ := scaled_nonneg _ _
  have h7 : 2 ^ P * σ ≤ 2 ^ P * μ := by rw [e, hμ]; linarith
  have h8 : 2 ^ P * μ - 2 ≤ 2 ^ P * σ := by rw [e, hμ]; linarith
  have h9 : σ ≤ μ := le_of_mul_le_mul_left h7 hD
  have h10 : 2 ^ P * σ ^ 2 ≤ 2 ^ P * μ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0 h9 2) hD.le
  have h11 : 2 ^ P * μ ^ 2 - 13 ≤ 2 ^ P * σ ^ 2 := by
    have h12 : 2 ^ P * μ ^ 2 - 2 ^ P * σ ^ 2 = (2 ^ P * μ - 2 ^ P * σ) * (μ + σ) := by ring
    have h13 : (2 ^ P * μ - 2 ^ P * σ) * (μ + σ) ≤ 2 * (13 / 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith
  refine ⟨?_, ?_, ?_, h1, h3, h5.trans h10⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem difference_error {D u v p q : ℝ} (h : |u - D * (D * (D * p))| ≤ D * (D * (47 / 26 * 43)))
    (h' : |v - D * (D * (D * q))| ≤ D * (D * (47 / 26 * (13 / 4 * 4 + 5 / 144 * 1)))) :
    |8 * (D * (D * D)) + u - v - D * D * (D * (8 + p - q))| ≤ D * D * 102 := by
  have h1 := abs_le.mp h
  have h2 := abs_le.mp h'
  have h3 : 0 ≤ D * D := mul_self_nonneg D
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem pairLast_error {P b a2 b2 m2 X Y : ℕ} {α x y : ℝ} (hp : Prepared P α (scaled P b) a2 b2 m2)
    (hab : α ^ 2 + scaled P b ^ 2 ≤ 13 / 4) (hX : |(X : ℝ) - 2 ^ P * x| ≤ 4)
    (hY : |(Y : ℝ) - 2 ^ P * y| ≤ 4) (hx0 : 0 ≤ x) (hx : x ≤ 5 / 144) (hy0 : 0 ≤ y)
    (hy : y ≤ 5 / 144) :
    |(pairLast P b a2 b2 m2 X Y : ℝ) - 2 ^ P * (8 + pairForm α (scaled P b) x y)| ≤ 109 := by
  have hD := two_pos P
  have hD1 : (1 : ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
  set β := scaled P b with hβ
  have hβ0 : 0 ≤ β := scaled_nonneg _ _
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  have hβ1 : β ≤ 47 / 26 := by nlinarith
  have hb : (b : ℝ) = 2 ^ P * β := by
    rw [hβ]
    unfold scaled
    field_simp
  have hb' : |(b : ℝ) - 2 ^ P * β| ≤ 0 := by rw [hb, sub_self, abs_zero]
  have hbM : (b : ℝ) ≤ 2 ^ P * (47 / 26) := by
    rw [hb]
    exact mul_le_mul_of_nonneg_left hβ1 hD.le
  have hm : (α ^ 2 + β ^ 2) ^ 2 ≤ 169 / 16 := by nlinarith
  have ha2 : (a2 : ℝ) ≤ 2 ^ P * (13 / 4) :=
    hp.leA.trans (mul_le_mul_of_nonneg_left (by linarith) hD.le)
  have hb2 : (b2 : ℝ) ≤ 2 ^ P * (13 / 4) :=
    hp.leB.trans (mul_le_mul_of_nonneg_left (by linarith) hD.le)
  have hm2 : (m2 : ℝ) ≤ 2 ^ P * (169 / 16) :=
    hp.leM.trans (mul_le_mul_of_nonneg_left hm hD.le)
  have k1 := abs_le.mp (prod_error hD hp.errA hX ha2 hx0 hx)
  have k2 := abs_le.mp (prod_error hD hp.errM hY hm2 hy0 hy)
  have k3 := prod_error hD hp.errB hX hb2 hx0 hx
  -- the positive part
  have p1 : |((3 * a2 * X + Nat.shiftRight (m2 * Y) 4 : ℕ) : ℝ)
      - 2 ^ P * (2 ^ P * (3 * α ^ 2 * x + (α ^ 2 + β ^ 2) ^ 2 * y / 16))| ≤ 2 ^ P * 43 := by
    obtain ⟨s1, s2⟩ := shift_bounds (m2 * Y) 4
    rw [show (2 : ℝ) ^ 4 = 16 by norm_num] at s1 s2
    push_cast at s1 s2 ⊢
    rw [abs_le]
    constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2]
  have hpos0 : 0 ≤ 3 * α ^ 2 * x + (α ^ 2 + β ^ 2) ^ 2 * y / 16 := by positivity
  have hneg0 : 0 ≤ β ^ 2 * x := by positivity
  have hneg1 : β ^ 2 * x ≤ 1 := by
    have h1 : β ^ 2 * x ≤ 13 / 4 * (5 / 144) := mul_le_mul (by linarith) hx hx0 (by norm_num)
    linarith
  -- the products with `b`
  have scale : ∀ {v w ε : ℝ}, |v - 2 ^ P * (2 ^ P * w)| ≤ 2 ^ P * ε → 0 ≤ ε →
      |b * v - 2 ^ P * (2 ^ P * (2 ^ P * (β * w)))| ≤ 2 ^ P * (2 ^ P * (47 / 26 * ε)) := by
    intro v w ε h hε
    have e : (b : ℝ) * v - 2 ^ P * (2 ^ P * (2 ^ P * (β * w))) = b * (v - 2 ^ P * (2 ^ P * w)) := by
      rw [hb]
      ring
    rw [e, abs_mul, Nat.abs_cast]
    calc _ ≤ 2 ^ P * (47 / 26) * (2 ^ P * ε) := mul_le_mul hbM h (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have p2 := scale p1 (by norm_num)
  have n2 := scale k3 (by norm_num)
  have hform : 8 + pairForm α β x y = 8 + β * (3 * α ^ 2 * x + (α ^ 2 + β ^ 2) ^ 2 * y / 16)
      - β * (β ^ 2 * x) := by
    unfold pairForm
    ring
  have hge : 0 ≤ 8 + pairForm α β x y := by
    rw [hform]
    have h1 : 0 ≤ β * (3 * α ^ 2 * x + (α ^ 2 + β ^ 2) ^ 2 * y / 16) := mul_nonneg hβ0 hpos0
    have h2 : β * (β ^ 2 * x) ≤ 47 / 26 * 1 := mul_le_mul hβ1 hneg1 hneg0 (by norm_num)
    linarith
  have hr : pairLast P b a2 b2 m2 X Y = Nat.shiftRight (8 * 2 ^ (3 * P)
      + b * (3 * a2 * X + Nat.shiftRight (m2 * Y) 4) - b * (b2 * X)) (2 * P) := by
    unfold pairLast
    rw [left_eq]
    rfl
  have h22 : (2 : ℝ) ^ (2 * P) = 2 ^ P * 2 ^ P := by rw [two_mul, pow_add]
  have h33 : (2 : ℝ) ^ (3 * P) = 2 ^ P * (2 ^ P * 2 ^ P) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have total : |((8 * 2 ^ (3 * P) + b * (3 * a2 * X + Nat.shiftRight (m2 * Y) 4)
      - b * (b2 * X) : ℕ) : ℝ) - 2 ^ (2 * P) * (2 ^ P * (8 + pairForm α β x y))|
      ≤ 2 ^ (2 * P) * 102 := by
    refine natSub_error (by positivity) ?_
    rw [hform, h22]
    have e8 : ((8 * 2 ^ (3 * P) + b * (3 * a2 * X + Nat.shiftRight (m2 * Y) 4) : ℕ) : ℝ)
        = 8 * (2 ^ P * (2 ^ P * 2 ^ P))
          + b * ((3 * a2 * X + Nat.shiftRight (m2 * Y) 4 : ℕ) : ℝ) := by
      rw [← h33]
      push_cast
      ring
    have e9 : ((b * (b2 * X) : ℕ) : ℝ) = b * ((b2 : ℝ) * X) := by push_cast; ring
    rw [e8, e9]
    exact difference_error p2 n2
  rw [hr]
  exact (shift_error total).trans (by norm_num)

/-- **The imaginary part of the Bernoulli series, with an error of at most 110 units**, if the
omitted terms are at most one unit. -/
theorem bernoulliPair_error {P K a b : ℕ} (hK : K < bernoulliCount) (hg : 0 < bernoulliTerm P 0)
    (hab : scaled P a ^ 2 + scaled P b ^ 2 ≤ 13 / 4)
    (hcut : 2 ^ P * ‖oddSeries (scaled P a + scaled P b * Complex.I) -
      ∑ k ∈ Finset.range (K + 1), oddTerm (scaled P a + scaled P b * Complex.I) k‖ ≤ 1) :
    |(bernoulliPair P (bernoulliSeries P K) a b : ℝ)
      - 2 ^ P * (8 + bernoulliIm (scaled P a) (scaled P b))| ≤ 110 := by
  have hD := two_pos P
  have hp := prepared P a b hab
  have hσ1 := square_bounds P a
  have hσ2 := square_bounds P b
  set α := scaled P a
  set β := scaled P b with hβ
  set a2 := mulDown P a a with ha2
  set b2 := mulDown P b b with hb2
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  have hm : (α ^ 2 + β ^ 2) ^ 2 ≤ 169 / 16 := by nlinarith
  -- the parameters of the recursion
  have ht : |pairT α β| ≤ 13 / 32 := by
    unfold pairT
    rw [abs_le]
    constructor <;> linarith
  have hn0 : 0 ≤ pairN α β := by
    unfold pairN
    positivity
  have hn : pairN α β ≤ 1 / 24 := by
    unfold pairN
    linarith
  have a20 : (0 : ℝ) ≤ a2 := Nat.cast_nonneg _
  have b20 : (0 : ℝ) ≤ b2 := Nat.cast_nonneg _
  set N := Nat.shiftRight ((a2 + b2) * (a2 + b2)) 8 with hNdef
  have hDD : (0 : ℝ) < 2 ^ P * 2 ^ P := by positivity
  have hD1 : (1 : ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
  have hs1 : (a2 : ℝ) + b2 ≤ 2 ^ P * (α ^ 2 + β ^ 2) := by linarith [hσ1.1, hσ2.1]
  have hs2 : 2 ^ P * (α ^ 2 + β ^ 2) - 2 ≤ (a2 : ℝ) + b2 := by linarith [hσ1.2, hσ2.2]
  obtain ⟨s1, s2⟩ := shift_bounds ((a2 + b2) * (a2 + b2)) 8
  rw [show (2 : ℝ) ^ 8 = 256 by norm_num] at s1 s2
  push_cast at s1 s2
  have hsq : ((a2 : ℝ) + b2) * (a2 + b2) ≤ 2 ^ P * 2 ^ P * (α ^ 2 + β ^ 2) ^ 2 := by
    calc _ ≤ (2 ^ P * (α ^ 2 + β ^ 2)) * (2 ^ P * (α ^ 2 + β ^ 2)) :=
          mul_le_mul hs1 hs1 (by positivity) (by positivity)
      _ = _ := by ring
  have hsq' : 2 ^ P * 2 ^ P * (α ^ 2 + β ^ 2) ^ 2 - 2 ^ P * 13 ≤ ((a2 : ℝ) + b2) * (a2 + b2) := by
    have h1 : 2 ^ P * 2 ^ P * (α ^ 2 + β ^ 2) ^ 2 - ((a2 : ℝ) + b2) * (a2 + b2)
        = (2 ^ P * (α ^ 2 + β ^ 2) - (a2 + b2)) * (2 ^ P * (α ^ 2 + β ^ 2) + (a2 + b2)) := by ring
    have h2 : 2 ^ P * (α ^ 2 + β ^ 2) + ((a2 : ℝ) + b2) ≤ 2 ^ P * (13 / 2) := by
      have := mul_le_mul_of_nonneg_left hab hD.le
      linarith
    have h3 := mul_le_mul (by linarith : 2 ^ P * (α ^ 2 + β ^ 2) - ((a2 : ℝ) + b2) ≤ 2) h2
      (by positivity) (by norm_num)
    linarith
  have hN : |(N : ℝ) / 2 ^ P - 2 ^ P * pairN α β| ≤ 5 / 4 := by
    have e : (N : ℝ) / 2 ^ P - 2 ^ P * pairN α β
        = (N - 2 ^ P * 2 ^ P * (α ^ 2 + β ^ 2) ^ 2 / 256) / 2 ^ P := by
      unfold pairN
      field_simp
    rw [e, abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
    constructor <;> linarith
  have hN' : 24 * N ≤ 2 ^ P * 2 ^ P := by
    have h1 : (24 : ℝ) * N ≤ 2 ^ P * 2 ^ P := by
      have := mul_le_mul_of_nonneg_left hm hDD.le
      linarith
    exact_mod_cast h1
  have q1 := abs_le.mp hp.errA
  have q2 := abs_le.mp hp.errB
  have hT0 : (2 : ℝ) ^ P * pairT α β = (2 ^ P * β ^ 2 - 2 ^ P * α ^ 2) / 8 := by unfold pairT; ring
  have hbβ : 2 ^ P * β ^ 2 ≤ 2 ^ P * (13 / 4) := mul_le_mul_of_nonneg_left (by linarith) hD.le
  have haα : 2 ^ P * α ^ 2 ≤ 2 ^ P * (13 / 4) := mul_le_mul_of_nonneg_left (by linarith) hD.le
  -- the recursion and the last step
  have main : ∀ (s : Bool) (T : ℕ), |signedReal s T - 2 ^ P * pairT α β| ≤ 5 / 4 →
      32 * T ≤ 13 * 2 ^ P →
      |(pairLast P b a2 b2 (mulDown P (a2 + b2) (a2 + b2))
          ((bernoulliSeries P K).value (Nat.div (bernoulliSeries P K).num
            (pairDivisor s (bernoulliSeries P K).base T N)))
          ((bernoulliSeries P K).next (Nat.div (bernoulliSeries P K).num
            (pairDivisor s (bernoulliSeries P K).base T N))) : ℝ)
        - 2 ^ P * (8 + pairForm α β (pairValue (pairT α β) (pairN α β) (K + 1) 0)
          (pairValue (pairT α β) (pairN α β) K 1))| ≤ 109 := by
    intro s T h1 h2
    obtain ⟨h3, h4⟩ := bernoulliSeries_error s hK hg ht hn0 hn h1 hN h2 hN'
    have h5 := pairValue_range ht hn0 hn (K + 1) 0
    have h6 := pairValue_range ht hn0 hn K 1
    exact pairLast_error hp hab h3 h4 h5.1 h5.2 h6.1 h6.2
  have hfold : |(bernoulliPair P (bernoulliSeries P K) a b : ℝ)
        - 2 ^ P * (8 + pairForm α β (pairValue (pairT α β) (pairN α β) (K + 1) 0)
          (pairValue (pairT α β) (pairN α β) K 1))| ≤ 109 := by
    cases h : Nat.ble a2 b2
    · have hle : b2 ≤ a2 := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (not_le.mp hc).le] at h
        exact Bool.noConfusion h
      have hr : bernoulliPair P (bernoulliSeries P K) a b
          = pairLast P b a2 b2 (mulDown P (a2 + b2) (a2 + b2))
          ((bernoulliSeries P K).value (Nat.div (bernoulliSeries P K).num
            (pairDivisor true (bernoulliSeries P K).base (Nat.shiftRight (a2 - b2) 3) N)))
          ((bernoulliSeries P K).next (Nat.div (bernoulliSeries P K).num
            (pairDivisor true (bernoulliSeries P K).base (Nat.shiftRight (a2 - b2) 3) N))) := by
        unfold bernoulliPair
        rw [← ha2, ← hb2, h]
        rfl
      obtain ⟨t1, t2⟩ := shift_bounds (a2 - b2) 3
      rw [Nat.cast_sub hle, show (2 : ℝ) ^ 3 = 8 by norm_num] at t1 t2
      rw [hr]
      refine main true _ ?_ ?_
      · rw [hT0]
        change |-((Nat.shiftRight (a2 - b2) 3 : ℕ) : ℝ) - _| ≤ _
        rw [abs_le]
        constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
      · have h1 : (32 : ℝ) * (Nat.shiftRight (a2 - b2) 3 : ℕ) ≤ 13 * 2 ^ P := by
          linarith [hp.leA]
        exact_mod_cast h1
    · have hle : a2 ≤ b2 := Nat.le_of_ble_eq_true h
      have hr : bernoulliPair P (bernoulliSeries P K) a b
          = pairLast P b a2 b2 (mulDown P (a2 + b2) (a2 + b2))
          ((bernoulliSeries P K).value (Nat.div (bernoulliSeries P K).num
            (pairDivisor false (bernoulliSeries P K).base (Nat.shiftRight (b2 - a2) 3) N)))
          ((bernoulliSeries P K).next (Nat.div (bernoulliSeries P K).num
            (pairDivisor false (bernoulliSeries P K).base (Nat.shiftRight (b2 - a2) 3) N))) := by
        unfold bernoulliPair
        rw [← ha2, ← hb2, h]
        rfl
      obtain ⟨t1, t2⟩ := shift_bounds (b2 - a2) 3
      rw [Nat.cast_sub hle, show (2 : ℝ) ^ 3 = 8 by norm_num] at t1 t2
      rw [hr]
      refine main false _ ?_ ?_
      · rw [hT0]
        change |((Nat.shiftRight (b2 - a2) 3 : ℕ) : ℝ) - _| ≤ _
        rw [abs_le]
        constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
      · have h1 : (32 : ℝ) * (Nat.shiftRight (b2 - a2) 3 : ℕ) ≤ 13 * 2 ^ P := by
          linarith [hp.leB]
        exact_mod_cast h1
  -- the tail
  have htail := Complex.abs_im_le_norm (oddSeries (α + β * Complex.I) -
    ∑ k ∈ Finset.range (K + 1), oddTerm (α + β * Complex.I) k)
  rw [Complex.sub_im, partial_im] at htail
  have hb : bernoulliIm α β = (oddSeries (α + β * Complex.I)).im := rfl
  rw [← hb] at htail
  set S := bernoulliIm α β
  set F := pairForm α β (pairValue (pairT α β) (pairN α β) (K + 1) 0)
    (pairValue (pairT α β) (pairN α β) K 1)
  have htail' : |2 ^ P * (S - F)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hD]
    calc _ ≤ 2 ^ P * ‖oddSeries (α + β * Complex.I) -
          ∑ k ∈ Finset.range (K + 1), oddTerm (α + β * Complex.I) k‖ :=
        mul_le_mul_of_nonneg_left htail hD.le
      _ ≤ 1 := hcut
  rw [abs_le] at hfold htail' ⊢
  constructor <;> linarith [hfold.1, hfold.2, htail'.1, htail'.2]

/-- The case without a condition on the size of the argument. -/
theorem bernoulliPair_full {P K a b : ℕ} (hP : 2 * P ≤ 7 * (K + 1)) (hK : K < bernoulliCount)
    (hg : 0 < bernoulliTerm P 0) (hab : scaled P a ^ 2 + scaled P b ^ 2 ≤ 13 / 4) :
    |(bernoulliPair P (bernoulliSeries P K) a b : ℝ)
      - 2 ^ P * (8 + bernoulliIm (scaled P a) (scaled P b))| ≤ 110 := by
  refine bernoulliPair_error hK hg hab ?_
  have hL : ‖(scaled P a : ℂ) + scaled P b * Complex.I‖ ^ 2 ≤ 13 / 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    exact hab
  have htail := oddSeries_tail hL (K + 1)
  have hcut : (1 / 12 : ℝ) ^ (K + 1) * 2 ^ P ≤ 1 := by
    have h1 : ((1 / 12 : ℝ) ^ (K + 1) * 2 ^ P) ^ 2 ≤ 1 := by
      have h2 : ((1 / 12 : ℝ) ^ (K + 1) * 2 ^ P) ^ 2 = (1 / 144) ^ (K + 1) * 2 ^ (2 * P) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (K + 1) 2, mul_comm P 2, pow_mul (1 / 12 : ℝ)]
        norm_num
      have h3 : (2 : ℝ) ^ (2 * P) ≤ 128 ^ (K + 1) := by
        rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) hP
      rw [h2]
      calc _ ≤ (1 / 144 : ℝ) ^ (K + 1) * 128 ^ (K + 1) := by gcongr
        _ = (1 / 144 * 128) ^ (K + 1) := (mul_pow _ _ _).symm
        _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : 0 ≤ (1 / 12 : ℝ) ^ (K + 1) * 2 ^ P := by positivity
    nlinarith
  calc _ ≤ 2 ^ P * (1 / 5 * (1 / 12 : ℝ) ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left htail (two_pos P).le
    _ ≤ 1 := by linarith

end

end QED.FourLoop.SetFourA.Num.Eval
end
