/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalDivision
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horner's scheme for the series of the arctangent and of the logarithm

Let `A n` be real numbers with `A n = c n - w * A (n + 1)`, for example the remainders of an
alternating power series in `w`. `series_error` bounds the error of `Series.value` for `A 0`. The
numbers `A n` need not be finite sums, so the error of cutting off the series is included.

For the arctangent, `A n = ∫ t in 0..1, t ^ (2 * n) / (1 + w * t ^ 2)`, and for the inverse
hyperbolic tangent the same with `-w`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

open MeasureTheory Set

noncomputable section

/-! ### Horner's scheme -/

/-- The sign of the scheme as a real number. -/
def signOf (s : Bool) : ℝ := bif s then 1 else -1

/-- The natural numbers of the list are `2 ^ P * γ n, 2 ^ P * γ (n + 1), ...` up to one unit. -/
def Coeffs (P : ℕ) (γ : ℕ → ℝ) : ℕ → List ℕ → Prop
  | _, [] => True
  | n, c :: l => |(c : ℝ) - 2 ^ P * γ n| ≤ 1 ∧ Coeffs P γ (n + 1) l

theorem realValue_error {s : Bool} {P W : ℕ} {A γ : ℕ → ℝ} {ω δ ρ B K : ℝ}
    (hA : ∀ n, A n = γ n - signOf s * ω * A (n + 1)) (hA0 : ∀ n, 0 ≤ A n) (hAB : ∀ n, A n ≤ B)
    (hω : |(W : ℝ) - 2 ^ P * ω| ≤ δ) (hW : (W : ℝ) ≤ 2 ^ P * ρ) (hWP : W ≤ 2 ^ P)
    (hK0 : 0 ≤ K) (hK : 1 + δ * B + ρ * K ≤ K) :
    ∀ (l : List ℕ) (n : ℕ), Coeffs P γ n l → Descending l →
      |realValue s P W l - 2 ^ P * A n| ≤ K + ρ ^ l.length * (2 ^ P * B)
  | [], n, _, _ => by
    have h1 : realValue s P W [] = 0 := by simp [realValue, exactValue]
    have h2 : 0 ≤ 2 ^ P * A n := mul_nonneg (two_pos P).le (hA0 n)
    have h3 : 2 ^ P * A n ≤ 2 ^ P * B := mul_le_mul_of_nonneg_left (hAB n) (two_pos P).le
    rw [h1, zero_sub, abs_neg, abs_of_nonneg h2, List.length_nil, pow_zero, one_mul]
    linarith
  | c :: l, n, h, hd => by
    have ih := realValue_error hA hA0 hAB hω hW hWP hK0 hK l (n + 1) h.2 hd.tail
    have hD : (0 : ℝ) < 2 ^ P := two_pos P
    rw [(realValue_cons s (exactValue_le_true hWP l c hd).1).2, List.length_cons, pow_succ]
    set y := realValue s P W l
    set E := K + ρ ^ l.length * (2 ^ P * B) with hE
    have hE0 : 0 ≤ E := (abs_nonneg _).trans ih
    have hWD : (W : ℝ) / 2 ^ P ≤ ρ := by
      rw [div_le_iff₀ hD]
      linarith
    have hWD0 : (0 : ℝ) ≤ W / 2 ^ P := by positivity
    have hprod : |(W : ℝ) / 2 ^ P * y - 2 ^ P * (ω * A (n + 1))| ≤ δ * B + ρ * E := by
      have e : (W : ℝ) / 2 ^ P * y - 2 ^ P * (ω * A (n + 1))
          = (W : ℝ) / 2 ^ P * (y - 2 ^ P * A (n + 1)) + (W - 2 ^ P * ω) * A (n + 1) := by
        field_simp
        ring
      have hδ : 0 ≤ δ := (abs_nonneg _).trans hω
      rw [e]
      calc _ ≤ |(W : ℝ) / 2 ^ P * (y - 2 ^ P * A (n + 1))| + |(W - 2 ^ P * ω) * A (n + 1)| :=
            abs_add_le _ _
        _ = (W : ℝ) / 2 ^ P * |y - 2 ^ P * A (n + 1)| + |(W : ℝ) - 2 ^ P * ω| * A (n + 1) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hWD0, abs_of_nonneg (hA0 _)]
        _ ≤ ρ * E + δ * B := by
          have := hAB (n + 1)
          have := hA0 (n + 1)
          gcongr
          exact hWD0.trans hWD
        _ = _ := by ring
    have hc := abs_le.mp h.1
    have hp := abs_le.mp hprod
    have hgoal : K + ρ ^ l.length * ρ * (2 ^ P * B) = K - ρ * K + ρ * E := by
      rw [hE]
      ring
    rw [hA n, hgoal, abs_le]
    cases s
    · simp only [signOf, Bool.cond_false]
      constructor <;> linarith [hc.1, hc.2, hp.1, hp.2]
    · simp only [signOf, Bool.cond_true]
      constructor <;> linarith [hc.1, hc.2, hp.1, hp.2]

/-- **The error of the value from one division**, in units of the last place. The part
`ρ ^ length` comes from cutting off the series. -/
theorem series_error {s : Bool} {P W : ℕ} {A γ : ℕ → ℝ} {ω δ ρ B K : ℝ}
    (hA : ∀ n, A n = γ n - signOf s * ω * A (n + 1)) (hA0 : ∀ n, 0 ≤ A n) (hAB : ∀ n, A n ≤ B)
    (hω : |(W : ℝ) - 2 ^ P * ω| ≤ δ) (hW : (W : ℝ) ≤ 2 ^ P * ρ) (hρ : ρ ≤ 1 / 2)
    (hK1 : 1 ≤ K) (hK : 2 + δ * B + ρ * K ≤ K) {c : ℕ} {l : List ℕ} {n : ℕ}
    (h : Coeffs P γ n (c :: l)) (hd : Descending (c :: l)) (hc : c ≤ 2 ^ P) :
    |(((seriesOf P (c :: l)).value s W : ℕ) : ℝ) - 2 ^ P * A n|
      ≤ K + ρ ^ (c :: l).length * (2 ^ P * B) := by
  have hD : (0 : ℝ) < 2 ^ P := two_pos P
  have hρ0 : 0 ≤ ρ := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg hD (not_le.mp hneg)
    linarith [Nat.cast_nonneg (α := ℝ) W]
  have h2W : 2 * W ≤ 2 ^ P := by
    have h1 : (2 : ℝ) * W ≤ 2 ^ P := by nlinarith
    exact_mod_cast h1
  have h1 := realValue_error (K := K - 1) hA hA0 hAB hω hW (by omega) (by linarith)
    (by nlinarith) (c :: l) n h hd
  obtain ⟨b1, b2⟩ := value_bounds s h2W hc hd
  rw [← (realValue_cons s (exactValue_le_true (by omega) l c hd).1).1] at b1 b2
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-! ### The remainders of the series of the arctangent -/

/-- The remainder `∑ (-w) ^ j / (2 * (n + j) + 1)` of the series, as an integral. -/
def atanTail (w : ℝ) (n : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ (2 * n) / (1 + w * t ^ 2)

theorem half_le_denominator {w t : ℝ} (hw : -(1 / 2) ≤ w) (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ 1 + w * t ^ 2 := by
  have h1 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  nlinarith [sq_nonneg t]

theorem atanTail_integrable {w : ℝ} (hw : -(1 / 2) ≤ w) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ (2 * n) / (1 + w * t ^ 2)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  linarith [half_le_denominator hw ht]

theorem atanTail_step {w : ℝ} (hw : -(1 / 2) ≤ w) (n : ℕ) :
    atanTail w n = 1 / (2 * n + 1) - w * atanTail w (n + 1) := by
  have h : atanTail w n + w * atanTail w (n + 1) = ∫ t in (0 : ℝ)..1, t ^ (2 * n) := by
    unfold atanTail
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (atanTail_integrable hw n) ((atanTail_integrable hw (n + 1)).const_mul w)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have : 1 + w * t ^ 2 ≠ 0 := by linarith [half_le_denominator hw ht]
    change t ^ (2 * n) / (1 + w * t ^ 2) + w * (t ^ (2 * (n + 1)) / (1 + w * t ^ 2)) = t ^ (2 * n)
    field_simp
    ring
  rw [integral_pow] at h
  have e : ((1 : ℝ) ^ (2 * n + 1) - 0 ^ (2 * n + 1)) / ((2 * n : ℕ) + 1) = 1 / (2 * n + 1) := by
    rw [one_pow, zero_pow (Nat.succ_ne_zero _)]
    push_cast
    ring
  rw [e] at h
  linarith

theorem atanTail_nonneg {w : ℝ} (hw : -(1 / 2) ≤ w) (n : ℕ) : 0 ≤ atanTail w n := by
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_
  exact div_nonneg (pow_nonneg ht.1 _) (by linarith [half_le_denominator hw ht])

theorem atanTail_le_two {w : ℝ} (hw : -(1 / 2) ≤ w) (n : ℕ) : atanTail w n ≤ 2 := by
  have h := intervalIntegral.integral_mono_on zero_le_one (atanTail_integrable hw n)
    (intervalIntegrable_const (c := (2 : ℝ))) fun t ht => ?_
  · simpa [atanTail] using h
  · have h1 := half_le_denominator hw ht
    rw [div_le_iff₀ (by linarith)]
    linarith [pow_le_one₀ (n := 2 * n) ht.1 ht.2]

/-- The arctangent from the remainder of index zero. -/
theorem atanTail_arctan (x : ℝ) : x * atanTail (x ^ 2) 0 = Real.arctan x := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Real.arctan (x * t))
      (x * (t ^ (2 * 0) / (1 + x ^ 2 * t ^ 2))) t := by
    intro t _
    have h1 := ((hasDerivAt_id t).const_mul x).arctan
    refine h1.congr_deriv ?_
    simp only [id, mul_zero, pow_zero]
    ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((atanTail_integrable (by nlinarith [sq_nonneg x]) 0).const_mul x)
  rw [intervalIntegral.integral_const_mul] at h2
  simpa [atanTail] using h2

/-- The logarithm from the remainder of index zero with the other sign. -/
theorem atanTail_log {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    2 * (x * atanTail (-(x ^ 2)) 0) = Real.log ((1 + x) / (1 - x)) := by
  have hw : -(1 / 2) ≤ -(x ^ 2) := by nlinarith
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => Real.log (1 + x * t) - Real.log (1 - x * t))
      (2 * x * (t ^ (2 * 0) / (1 + -(x ^ 2) * t ^ 2))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h3 : 0 ≤ x * t := mul_nonneg hx0 ht.1
    have h4 : x * t ≤ 1 / 2 := by nlinarith [ht.1, ht.2]
    have h5 : 1 + x * t ≠ 0 := by linarith
    have h6 : 1 - x * t ≠ 0 := by linarith
    have h7 : 1 + -(x ^ 2) * t ^ 2 = (1 + x * t) * (1 - x * t) := by ring
    have h1 := (((hasDerivAt_id t).const_mul x).const_add 1).log h5
    have h2 := (((hasDerivAt_id t).const_mul x).const_sub 1).log h6
    refine (h1.sub h2).congr_deriv ?_
    simp only [id, mul_zero, pow_zero]
    rw [h7]
    field_simp
    ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((atanTail_integrable hw 0).const_mul (2 * x))
  rw [intervalIntegral.integral_const_mul] at h2
  rw [Real.log_div (by linarith) (by linarith)]
  simpa [atanTail, mul_assoc] using h2

/-! ### The arctangent and the logarithm for a small quotient -/

/-- The coefficients `2 ^ P / (2 * n + 1), 2 ^ P / (2 * n + 3), ...`, rounded down. -/
def oddReciprocals (P : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => Nat.div (Nat.shiftLeft 1 P) (Nat.add (Nat.mul 2 n) 1) :: oddReciprocals P k (n + 1)

theorem oddReciprocals_length (P : ℕ) : ∀ k n, (oddReciprocals P k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg Nat.succ (oddReciprocals_length P k (n + 1))

theorem oddReciprocals_coeffs (P : ℕ) : ∀ k n,
    Coeffs P (fun n => 1 / (2 * (n : ℝ) + 1)) n (oddReciprocals P k n)
  | 0, _ => trivial
  | k + 1, n => by
    refine ⟨?_, oddReciprocals_coeffs P k (n + 1)⟩
    have h := div_bounds (Nat.shiftLeft 1 P) (Nat.succ_pos (2 * n))
    have e : ((Nat.shiftLeft 1 P : ℕ) : ℝ) / ((2 * n).succ : ℕ)
        = 2 ^ P * (1 / (2 * (n : ℝ) + 1)) := by
      rw [left_eq]
      push_cast
      ring
    rw [e] at h
    change |((Nat.div (Nat.shiftLeft 1 P) (2 * n).succ : ℕ) : ℝ)
      - 2 ^ P * (1 / (2 * (n : ℝ) + 1))| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem oddReciprocals_descending (P : ℕ) : ∀ k n, Descending (oddReciprocals P k n)
  | 0, _ => trivial
  | 1, _ => trivial
  | k + 2, n => by
    refine ⟨?_, oddReciprocals_descending P (k + 1) (n + 1)⟩
    refine Nat.div_le_div_left ?_ (Nat.succ_pos _)
    change 2 * n + 1 ≤ 2 * (n + 1) + 1
    omega

/-- The series with the coefficients `1 / (2 n + 1)`. -/
def oddSeriesOf (P k : ℕ) : Series := seriesOf P (oddReciprocals P k 0)

/-- The error of the series of the arctangent (`s = true`) or of the logarithm, without the leading
factor. -/
theorem oddSeriesOf_error (s : Bool) {P W k : ℕ} {x δ ρ K : ℝ} (hk : 0 < k)
    (hsign : -(1 / 2) ≤ signOf s * x) (hx : |(W : ℝ) - 2 ^ P * x| ≤ δ) (hW : (W : ℝ) ≤ 2 ^ P * ρ)
    (hρ : ρ ≤ 1 / 2) (hK1 : 1 ≤ K) (hK : 2 + δ * 2 + ρ * K ≤ K) :
    |(((oddSeriesOf P k).value s W : ℕ) : ℝ) - 2 ^ P * atanTail (signOf s * x) 0|
      ≤ K + ρ ^ k * (2 ^ P * 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := series_error (A := atanTail (signOf s * x)) (s := s)
    (fun n => atanTail_step hsign n) (atanTail_nonneg hsign) (atanTail_le_two hsign) hx hW hρ hK1 hK
    (oddReciprocals_coeffs P (j + 1) 0) (oddReciprocals_descending P (j + 1) 0)
    (by
      refine (Nat.div_le_self _ _).trans (le_of_eq ?_)
      rw [left_eq, Nat.one_mul])
  have hl : (oddReciprocals P (j + 1) 0).length = j + 1 := oddReciprocals_length P _ _
  change |(((seriesOf P (oddReciprocals P (j + 1) 0)).value s W : ℕ) : ℝ) - _| ≤
    K + ρ ^ (oddReciprocals P (j + 1) 0).length * _ at h
  rw [hl] at h
  exact h

/-- The arctangent (`s = true`) or half the logarithm of `(1 + x) / (1 - x)` for `x = p / q`. -/
def smallQuotient (s : Bool) (P : ℕ) (l : Series) (p q : ℕ) : ℕ :=
  letI z := Nat.div (Nat.shiftLeft p P) q
  Nat.shiftRight (Nat.mul z (l.value s (Nat.shiftRight (Nat.mul z z) P))) P

/-- The function that `smallQuotient` computes. -/
def smallValue (s : Bool) (x : ℝ) : ℝ := x * atanTail (signOf s * x ^ 2) 0

theorem signOf_abs (s : Bool) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    -(1 / 2) ≤ signOf s * y := by
  cases s <;> simp only [signOf, Bool.cond_true, Bool.cond_false] <;> linarith

/-- **An error of at most four units for the small quotient.** -/
theorem smallQuotient_error (s : Bool) {P k p q : ℕ} (hq : 0 < q) (hpq : 256 * p ≤ q)
    (hk : P + 1 ≤ 16 * k) :
    |(smallQuotient s P (oddSeriesOf P k) p q : ℝ) - 2 ^ P * smallValue s (p / q)| ≤ 4 := by
  have hD : (0 : ℝ) < 2 ^ P := two_pos P
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set x : ℝ := (p : ℝ) / q with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 256 := by
    rw [hx, div_le_iff₀ hq']
    have : (256 : ℝ) * p ≤ q := by exact_mod_cast hpq
    linarith
  have hxx : x ^ 2 ≤ 1 / 65536 := by nlinarith
  obtain ⟨z1, z2⟩ := div_bounds (Nat.shiftLeft p P) hq
  set z : ℕ := Nat.div (Nat.shiftLeft p P) q
  have e : ((Nat.shiftLeft p P : ℕ) : ℝ) / q = 2 ^ P * x := by
    rw [left_eq, hx]
    push_cast
    ring
  rw [e] at z1 z2
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  obtain ⟨w1, w2⟩ := shift_bounds (Nat.mul z z) P
  set W : ℕ := Nat.shiftRight (Nat.mul z z) P
  have ez : ((Nat.mul z z : ℕ) : ℝ) = z * z := Nat.cast_mul z z
  rw [ez] at w1 w2
  rw [le_div_iff₀ hD] at w1
  rw [div_lt_iff₀ hD] at w2
  have hWup : (W : ℝ) ≤ 2 ^ P * x ^ 2 := by
    have : (W : ℝ) * 2 ^ P ≤ (2 ^ P * x) * (2 ^ P * x) := w1.trans (mul_self_le_mul_self hz0 z1)
    refine le_of_mul_le_mul_right ?_ hD
    linarith
  have hWlo : 2 ^ P * x ^ 2 - 2 ≤ (W : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hD
    have h1 : (2 ^ P * x) * (2 ^ P * x) ≤ z * z + 2 * (2 ^ P * x) := by nlinarith
    nlinarith
  have hW : |(W : ℝ) - 2 ^ P * x ^ 2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hsign := signOf_abs s (sq_nonneg x) (by linarith)
  have hh := oddSeriesOf_error s (P := P) (W := W) (k := k) (K := 7) (ρ := 1 / 65536) (by omega)
    hsign hW (hWup.trans (mul_le_mul_of_nonneg_left hxx hD.le)) (by norm_num) (by norm_num)
    (by norm_num)
  have hcut : (1 / 65536 : ℝ) ^ k * (2 ^ P * 2) ≤ 1 := by
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one,
      ← pow_succ, show (65536 : ℝ) = 2 ^ 16 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hk
  have hr : smallQuotient s P (oddSeriesOf P k) p q
      = Nat.shiftRight (Nat.mul z ((oddSeriesOf P k).value s W)) P := rfl
  rw [hr]
  obtain ⟨r1, r2⟩ := shift_bounds (Nat.mul z ((oddSeriesOf P k).value s W)) P
  set h : ℕ := (oddSeriesOf P k).value s W
  set r : ℕ := Nat.shiftRight (Nat.mul z h) P
  have eh : ((Nat.mul z h : ℕ) : ℝ) = z * h := Nat.cast_mul z h
  rw [eh] at r1 r2
  rw [le_div_iff₀ hD] at r1
  rw [div_lt_iff₀ hD] at r2
  have hh' := abs_le.mp (hh.trans (add_le_add le_rfl hcut))
  have a0 := atanTail_nonneg hsign 0
  have a2 := atanTail_le_two hsign 0
  unfold smallValue
  set a := atanTail (signOf s * x ^ 2) 0
  have hzD : (z : ℝ) ≤ 2 ^ P / 256 := by linarith [mul_le_mul_of_nonneg_left hx1 hD.le]
  have k1 : (z : ℝ) * h ≤ z * (2 ^ P * a + 8) := mul_le_mul_of_nonneg_left (by linarith [hh'.2]) hz0
  have k2 : (z : ℝ) * (2 ^ P * a - 8) ≤ z * h := mul_le_mul_of_nonneg_left (by linarith [hh'.1]) hz0
  have k3 : (z : ℝ) * (2 ^ P * a) ≤ 2 ^ P * x * (2 ^ P * a) :=
    mul_le_mul_of_nonneg_right z1 (by positivity)
  have k4 : (2 ^ P * x - 1) * (2 ^ P * a) ≤ z * (2 ^ P * a) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k5 : 2 ^ P * a ≤ 2 ^ P * 2 := mul_le_mul_of_nonneg_left a2 hD.le
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ hD
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hD
    nlinarith

end

end QED.FourLoop.SetFourA.Num.Eval
end
