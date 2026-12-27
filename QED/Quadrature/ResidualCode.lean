/-
Released under Apache 2.0.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Integer polynomials packed into one natural number

A polynomial with integer coefficients of absolute value at most `2 ^ (a - 1)` is stored as one
natural number whose digits in base `2 ^ a` are the coefficients plus `2 ^ (a - 1)`. For the
arithmetic the digits are spread to a larger width `w`: the result is the value of the polynomial
at `2 ^ w`, written as a difference of two natural numbers, so that a product of polynomials is one
product of integers. A single bitwise conjunction then bounds all coefficients of a polynomial
from its value at `2 ^ w`.
-/

@[expose] public section
namespace QED.Quadrature.Residual
open Polynomial Finset

/-- A packed polynomial: the number of coefficients and the number with these digits. -/
structure Code where
  len : ℕ
  code : ℕ

noncomputable section

/-- The digit of index `k` in base `2 ^ a`. -/
def digit (a X k : ℕ) : ℕ := Nat.mod (Nat.shiftRight X (Nat.mul a k)) (Nat.pow 2 a)

/-- The first `n` digits in base `2 ^ a`, read in base `2 ^ w`. -/
def spread (a w X n : ℕ) : ℕ :=
  Nat.rec 0 (fun k s => Nat.add s (Nat.shiftLeft (digit a X k) (Nat.mul w k))) n

/-- The same with the digit of index `k` multiplied by `k`. -/
def slope (a w X n : ℕ) : ℕ :=
  Nat.rec 0 (fun k s => Nat.add s (Nat.shiftLeft (Nat.mul k (digit a X k)) (Nat.mul w k))) n

/-- The number with `n` digits one in base `2 ^ w`. -/
def ones (w n : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1) (Nat.sub (Nat.pow 2 w) 1)

/-- The number with the digits `0, 1, ..., n - 1` in base `2 ^ w`. -/
def ramp (w n : ℕ) : ℕ :=
  Nat.rec 0 (fun k s => Nat.add s (Nat.shiftLeft k (Nat.mul w k))) n

/-- The offset of the digits. -/
def half (a : ℕ) : ℕ := Nat.pow 2 (Nat.sub a 1)

/-- The positive part of the value at `2 ^ w`. -/
def up (a w : ℕ) (c : Code) : ℕ := spread a w c.code c.len
/-- The negative part of the value at `2 ^ w`. -/
def dn (a w : ℕ) (c : Code) : ℕ := Nat.mul (half a) (ones w c.len)
/-- The positive part of the value of `X p'` at `2 ^ w`. -/
def upS (a w : ℕ) (c : Code) : ℕ := slope a w c.code c.len
/-- The negative part of the value of `X p'` at `2 ^ w`. -/
def dnS (a w : ℕ) (c : Code) : ℕ := Nat.mul (half a) (ramp w c.len)

/-- The coefficient of index `k`. -/
def coef (a : ℕ) (c : Code) (k : ℕ) : ℤ := (digit a c.code k : ℤ) - half a

/-- The polynomial of a code. -/
def poly (a : ℕ) (c : Code) : ℤ[X] := ∑ k ∈ range c.len, C (coef a c k) * X ^ k

/-! ### Values at a power of two -/

theorem spread_eq (a w X n : ℕ) :
    spread a w X n = ∑ k ∈ range n, digit a X k * (2 ^ w) ^ k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← pow_mul, ← Nat.shiftLeft_eq]; rfl

theorem slope_eq (a w X n : ℕ) :
    slope a w X n = ∑ k ∈ range n, k * digit a X k * (2 ^ w) ^ k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← pow_mul, ← Nat.shiftLeft_eq]; rfl

theorem ramp_eq (w n : ℕ) : ramp w n = ∑ k ∈ range n, k * (2 ^ w) ^ k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← pow_mul, ← Nat.shiftLeft_eq]; rfl

theorem ones_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : ones w n = ∑ k ∈ range n, (2 ^ w) ^ k := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [Nat.geomSum_eq h2, ← pow_mul]; rfl

theorem value {w : ℕ} (hw : 0 < w) (a : ℕ) (c : Code) :
    (up a w c : ℤ) - dn a w c = (poly a c).eval (2 ^ w) := by
  have h : dn a w c = half a * ones w c.len := rfl
  rw [up, h, spread_eq, ones_eq hw, poly, eval_finsetSum, mul_sum]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [coef, eval_mul, eval_C, eval_pow, eval_X]; ring

theorem valueS (w a : ℕ) (c : Code) :
    (upS a w c : ℤ) - dnS a w c = (X * derivative (poly a c)).eval (2 ^ w) := by
  have h : dnS a w c = half a * ramp w c.len := rfl
  rw [upS, h, slope_eq, ramp_eq, poly, derivative_sum, mul_sum, mul_sum, eval_finsetSum]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [coef, derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X,
      Nat.add_sub_cancel]
    push_cast; ring

/-! ### Bounds of the coefficients -/

theorem coef_le (a : ℕ) (c : Code) (k : ℕ) : |coef a c k| ≤ 2 ^ a := by
  have h1 : digit a c.code k < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have h2 : half a ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h1' : (digit a c.code k : ℤ) < 2 ^ a := by exact_mod_cast h1
  have h2' : (half a : ℤ) ≤ 2 ^ a := by exact_mod_cast h2
  rw [coef, abs_le]; constructor <;> omega

theorem coeff_poly (a : ℕ) (c : Code) (k : ℕ) :
    (poly a c).coeff k = if k < c.len then coef a c k else 0 := by
  simp [poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]

theorem coeff_poly_le (a : ℕ) (c : Code) (k : ℕ) : |(poly a c).coeff k| ≤ 2 ^ a := by
  rw [coeff_poly]
  split_ifs
  · exact coef_le a c k
  · simp

theorem coeff_slope_le (a : ℕ) (c : Code) (k : ℕ) :
    |(X * derivative (poly a c)).coeff k| ≤ (c.len : ℤ) * 2 ^ a := by
  rcases k with _ | k
  · simp only [mul_coeff_zero, coeff_X_zero, zero_mul, abs_zero]; positivity
  · rw [coeff_X_mul, coeff_derivative, coeff_poly]
    split_ifs with h
    · rw [abs_mul, mul_comm]
      have h1 : |((k : ℤ) + 1)| ≤ c.len := by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast h.le
      exact mul_le_mul h1 (coef_le a c _) (abs_nonneg _) (by positivity)
    · simp only [zero_mul, abs_zero]; positivity

/-- The coefficients of a product with a packed polynomial. -/
theorem coeff_mul_le (a : ℕ) (c : Code) {q : ℤ[X]} {m : ℤ} (hq : ∀ k, |q.coeff k| ≤ m) (k : ℕ) :
    |(poly a c * q).coeff k| ≤ (c.len : ℤ) * (2 ^ a * m) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hq 0)
  rw [poly, sum_mul, finsetSum_coeff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ range c.len, |(C (coef a c i) * X ^ i * q).coeff k| ≤ 2 ^ a * m := by
    intro i _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul]
    refine mul_le_mul (coef_le a c i) ?_ (abs_nonneg _) (by positivity)
    split_ifs
    · exact hq _
    · simpa using hm
  simpa using sum_le_sum h

/-! ### Reading all coefficients at once -/

/-- A polynomial with coefficients smaller than `b` which vanishes at `b` is zero. -/
theorem eq_zero_of_eval {b : ℤ} : ∀ {r : ℤ[X]}, (∀ k, |r.coeff k| < b) → r.eval b = 0 → r = 0 := by
  have key : ∀ k, ∀ r : ℤ[X], (∀ k, |r.coeff k| < b) → r.eval b = 0 → r.coeff k = 0 := by
    have step : ∀ r : ℤ[X], (∀ k, |r.coeff k| < b) → r.eval b = 0 →
        r.coeff 0 = 0 ∧ r.divX.eval b = 0 := by
      intro r hr he
      have hb : 0 < b := (abs_nonneg _).trans_lt (hr 0)
      have h := congrArg (eval b) (divX_mul_X_add r)
      rw [eval_add, eval_mul, eval_X, eval_C, he] at h
      have h0 : r.coeff 0 = 0 :=
        Int.eq_zero_of_abs_lt_dvd ⟨-r.divX.eval b, by linear_combination h⟩ (hr 0)
      rw [h0, add_zero] at h
      exact ⟨h0, (mul_eq_zero.mp h).resolve_right hb.ne'⟩
    intro k
    induction k with
    | zero => exact fun r hr he => (step r hr he).1
    | succ k ih =>
      intro r hr he
      rw [← coeff_divX]
      exact ih _ (fun j => by rw [coeff_divX]; exact hr _) (step r hr he).2
  intro r hr he
  ext k
  simpa using key k r hr he

/-- Conjunction with a mask of equal digits. -/
theorem land_ones {w m : ℕ} (hm : m ≤ w) (n : ℕ) : ∀ Y : ℕ,
    Y &&& ((2 ^ m - 1) * ∑ k ∈ range n, (2 ^ w) ^ k) =
      ∑ k ∈ range n, (Y / (2 ^ w) ^ k % 2 ^ m) * (2 ^ w) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro Y
    set M := (2 ^ m - 1) * ∑ k ∈ range n, (2 ^ w) ^ k with hM
    have hlt : 2 ^ m - 1 < 2 ^ w :=
      (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) hm)
    have hN : (2 ^ m - 1) * ∑ k ∈ range (n + 1), (2 ^ w) ^ k = 2 ^ w * M + (2 ^ m - 1) := by
      rw [sum_range_succ', hM, mul_add, pow_zero, mul_one]
      simp only [pow_succ, ← sum_mul]; ring
    rw [hN, sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have h1 := Nat.and_div_two_pow (a := Y) (b := 2 ^ w * M + (2 ^ m - 1)) (n := w)
    have h2 := Nat.and_mod_two_pow (a := Y) (b := 2 ^ w * M + (2 ^ m - 1)) (n := w)
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, add_zero, ih] at h1
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hm)] at h2
    rw [← Nat.div_add_mod (Y &&& (2 ^ w * M + (2 ^ m - 1))) (2 ^ w), h1, h2, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.div_div_eq_div_mul, pow_succ']; ring

/-- The digits of a number which is not changed by a mask of equal digits with indices from `q`
to `q + n - 1`. -/
theorem digits_of_land {w m q n Y : ℕ} (hm : m ≤ w)
    (h : Y &&& (((2 ^ m - 1) * ∑ k ∈ range n, (2 ^ w) ^ k) * 2 ^ (w * q)) = Y) :
    ∃ g : ℕ → ℕ, (∀ k, g k < 2 ^ m) ∧ Y = ∑ k ∈ range n, g k * (2 ^ w) ^ (q + k) := by
  set M := (2 ^ m - 1) * ∑ k ∈ range n, (2 ^ w) ^ k
  have h1 := Nat.and_div_two_pow (a := Y) (b := M * 2 ^ (w * q)) (n := w * q)
  have h2 := Nat.and_mod_two_pow (a := Y) (b := M * 2 ^ (w * q)) (n := w * q)
  rw [h, Nat.mul_div_cancel _ (by positivity), land_ones hm] at h1
  rw [h, Nat.mul_mod_left, Nat.and_zero] at h2
  refine ⟨fun k => Y / 2 ^ (w * q) / (2 ^ w) ^ k % 2 ^ m, fun k => Nat.mod_lt _ (by positivity), ?_⟩
  conv_lhs => rw [← Nat.div_add_mod Y (2 ^ (w * q)), h2, add_zero, h1, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_add, pow_mul 2 w q]; ring

/-- The test of all coefficients: `p - q'` is the value of the polynomial at `2 ^ w`. -/
def test (w q n e p p' : ℕ) : Bool :=
  let E := Nat.shiftLeft (ones w n) (Nat.mul w q)
  let Y := Nat.sub (Nat.add p (Nat.mul (Nat.pow 2 e) E)) p'
  and (Nat.ble p' (Nat.add p (Nat.mul (Nat.pow 2 e) E)))
    (Nat.beq (Nat.land Y (Nat.shiftLeft (Nat.mul (Nat.sub (Nat.pow 2 (Nat.add e 1)) 1) (ones w n))
      (Nat.mul w q))) Y)

/-- The test bounds the coefficients with indices from `q` to `q + n - 1`; the others vanish. -/
theorem test_sound {w q n e p p' m : ℕ} {r : ℤ[X]} (hw : 0 < w)
    (hr : (p : ℤ) - p' = r.eval (2 ^ w)) (hm : ∀ k, |r.coeff k| ≤ m)
    (hs : m + 2 ^ (e + 1) ≤ 2 ^ w) (h : test w q n e p p' = true) (k : ℕ) :
    |r.coeff k| ≤ 2 ^ e ∧ (k < q ∨ q + n ≤ k → r.coeff k = 0) := by
  have hew : e + 1 ≤ w := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
  set O := ∑ k ∈ range n, (2 ^ w) ^ k with hO
  have hE : Nat.shiftLeft (ones w n) (Nat.mul w q) = O * 2 ^ (w * q) := by
    rw [ones_eq hw, hO, ← Nat.shiftLeft_eq]; rfl
  have hF : Nat.shiftLeft (Nat.mul (Nat.sub (Nat.pow 2 (Nat.add e 1)) 1) (ones w n))
      (Nat.mul w q) = ((2 ^ (e + 1) - 1) * O) * 2 ^ (w * q) := by
    rw [ones_eq hw, hO, ← Nat.shiftLeft_eq]; rfl
  simp only [test, hE, hF, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  replace h1 : p' ≤ p + 2 ^ e * (O * 2 ^ (w * q)) := Nat.le_of_ble_eq_true h1
  replace h2 := Nat.eq_of_beq_eq_true h2
  obtain ⟨g, hg, hY⟩ := digits_of_land (Y := p + 2 ^ e * (O * 2 ^ (w * q)) - p') hew h2
  let G : ℤ[X] := ∑ k ∈ range n, C ((g k : ℤ) - 2 ^ e) * X ^ (q + k)
  have hc : ∀ k, G.coeff k = if q ≤ k ∧ k < q + n then (g (k - q) : ℤ) - 2 ^ e else 0 := by
    intro k
    simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    split_ifs with hk
    · rw [sum_eq_single (k - q)]
      · rw [ite_eq_left (by omega), mul_one]
      · intro j _ hj; rw [ite_eq_right (by omega), mul_zero]
      · intro hj; exact absurd (mem_range.mpr (by omega)) hj
    · refine sum_eq_zero fun j hj => ?_
      rw [ite_eq_right (by have := mem_range.mp hj; omega), mul_zero]
  have hG : ∀ k, |G.coeff k| ≤ 2 ^ e := by
    intro k
    rw [hc]
    split_ifs
    · have h3 : (g (k - q) : ℤ) < 2 ^ (e + 1) := by exact_mod_cast hg _
      rw [pow_succ] at h3
      rw [abs_le]; constructor <;> omega
    · simp
  have hv : r.eval (2 ^ w) = G.eval (2 ^ w) := by
    have h3 : ((p + 2 ^ e * (O * 2 ^ (w * q)) - p' : ℕ) : ℤ) =
        p + 2 ^ e * (O * 2 ^ (w * q)) - p' := by
      rw [Nat.cast_sub h1]; push_cast; ring
    have h4 : (O : ℤ) * 2 ^ (w * q) = ∑ k ∈ range n, (2 ^ w) ^ (q + k) := by
      rw [hO]; push_cast; rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add, ← pow_mul]; ring
    have h5 : ((p + 2 ^ e * (O * 2 ^ (w * q)) - p' : ℕ) : ℤ) =
        ∑ k ∈ range n, (g k : ℤ) * (2 ^ w) ^ (q + k) := by
      rw [hY]; push_cast; rfl
    have h6 : G.eval (2 ^ w) = ∑ k ∈ range n, (g k : ℤ) * (2 ^ w) ^ (q + k) -
        2 ^ e * ∑ k ∈ range n, (2 ^ w) ^ (q + k) := by
      simp only [G, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [h6, ← h5, h3, h4, ← hr]; ring
  have hz : r - G = 0 := by
    refine eq_zero_of_eval (b := 2 ^ w) (fun k => ?_) (by rw [eval_sub, hv, sub_self])
    rw [coeff_sub]
    have h7 : (m : ℤ) + 2 ^ (e + 1) ≤ 2 ^ w := by exact_mod_cast hs
    have h8 : (0 : ℤ) < 2 ^ e := by positivity
    rw [pow_succ] at h7
    have := abs_sub (r.coeff k) (G.coeff k)
    linarith [hm k, hG k]
  rw [sub_eq_zero.mp hz]
  refine ⟨hG k, fun hk => ?_⟩
  rw [hc, ite_eq_right (by omega)]

end
end QED.Quadrature.Residual
end
