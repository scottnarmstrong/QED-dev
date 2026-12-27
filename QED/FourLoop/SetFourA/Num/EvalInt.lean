/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Natural numbers as real numbers with `P` binary places

The natural number `n` stands for `n / 2 ^ P`. This file contains products, quotients and square
roots, rounded down or up, for evaluation in the kernel, and the statement `Within` that a real
number lies between two such numbers.

`force x k` is `k x`. The kernel keeps the values of closed expressions in a table, so an expression
which is inserted at several places is evaluated once. Evaluating `x` before `k x` would cost more.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

noncomputable section

/-! ### Values which are used several times -/

/-- `k x`, for an expression `x` which is used several times in `k`. -/
def force (x : ℕ) (k : ℕ → ℕ) : ℕ := k x

@[simp]
theorem force_eq (x : ℕ) (k : ℕ → ℕ) : force x k = k x := by cases x <;> rfl

/-! ### Rounded operations -/

/-- The real number with `P` binary places that `n` stands for. -/
def scaled (P n : ℕ) : ℝ := (n : ℝ) / 2 ^ P

/-- The product, rounded down. -/
def mulDown (P a b : ℕ) : ℕ := Nat.shiftRight (Nat.mul a b) P

/-- The product, rounded up. -/
def mulUp (P a b : ℕ) : ℕ := Nat.add (Nat.shiftRight (Nat.mul a b) P) 1

/-- The quotient, rounded down. -/
def quoDown (P a b : ℕ) : ℕ := Nat.div (Nat.shiftLeft a P) b

/-- The quotient, rounded up. -/
def quoUp (P a b : ℕ) : ℕ := Nat.add (Nat.div (Nat.shiftLeft a P) b) 1

variable {P : ℕ}

theorem two_pos (P : ℕ) : (0 : ℝ) < 2 ^ P := by positivity

theorem scaled_nonneg (P n : ℕ) : 0 ≤ scaled P n := by
  unfold scaled
  positivity

theorem scaled_mono {m n : ℕ} (h : m ≤ n) : scaled P m ≤ scaled P n := by
  unfold scaled
  gcongr

theorem scaled_pos {n : ℕ} (h : 0 < n) : 0 < scaled P n := by
  unfold scaled
  positivity

theorem scaled_add (P m n : ℕ) : scaled P (m + n) = scaled P m + scaled P n := by
  unfold scaled
  push_cast
  ring

theorem shift_eq (n P : ℕ) : Nat.shiftRight n P = n / 2 ^ P := Nat.shiftRight_eq_div_pow n P

theorem left_eq (n P : ℕ) : Nat.shiftLeft n P = n * 2 ^ P := Nat.shiftLeft_eq n P

/-- A shift loses less than one unit. -/
theorem shift_bounds (n P : ℕ) : ((Nat.shiftRight n P : ℕ) : ℝ) ≤ n / 2 ^ P ∧
    (n : ℝ) / 2 ^ P < (Nat.shiftRight n P : ℕ) + 1 := by
  rw [shift_eq]
  have h := Nat.div_mul_le_self n (2 ^ P)
  have h' := Nat.lt_mul_div_succ n (Nat.two_pow_pos P)
  constructor
  · rw [le_div_iff₀ (two_pos P)]
    exact_mod_cast h
  · rw [div_lt_iff₀ (two_pos P)]
    have : (n : ℝ) < 2 ^ P * ((n / 2 ^ P : ℕ) + 1) := by exact_mod_cast h'
    linarith

/-- An integer quotient loses less than one unit. -/
theorem div_bounds (n : ℕ) {d : ℕ} (hd : 0 < d) : ((Nat.div n d : ℕ) : ℝ) ≤ n / d ∧
    (n : ℝ) / d < (Nat.div n d : ℕ) + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · exact Nat.cast_div_le
  · rw [div_lt_iff₀ hd']
    have : (n : ℝ) < d * ((n / d : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n hd
    have e : (Nat.div n d : ℕ) = n / d := rfl
    rw [e]
    linarith

theorem scaled_mul (P a b : ℕ) : scaled P a * scaled P b = (a * b : ℕ) / 2 ^ P / 2 ^ P := by
  unfold scaled
  push_cast
  field_simp

theorem mulDown_le (P a b : ℕ) : scaled P (mulDown P a b) ≤ scaled P a * scaled P b := by
  rw [scaled_mul]
  exact div_le_div_of_nonneg_right (shift_bounds (a * b) P).1 (two_pos P).le

theorem lt_mulUp (P a b : ℕ) : scaled P a * scaled P b < scaled P (mulUp P a b) := by
  rw [scaled_mul]
  have h : ((mulUp P a b : ℕ) : ℝ) = (Nat.shiftRight (a * b) P : ℕ) + 1 := by
    unfold mulUp
    push_cast
    rfl
  rw [scaled, h]
  exact div_lt_div_of_pos_right (shift_bounds (a * b) P).2 (two_pos P)

theorem scaled_quo (P a : ℕ) {b : ℕ} (hb : 0 < b) :
    scaled P a / scaled P b = ((Nat.shiftLeft a P : ℕ) : ℝ) / b / 2 ^ P := by
  have : (0 : ℝ) < b := by exact_mod_cast hb
  rw [left_eq]
  unfold scaled
  push_cast
  field_simp

theorem quoDown_le (P a : ℕ) {b : ℕ} (hb : 0 < b) :
    scaled P (quoDown P a b) ≤ scaled P a / scaled P b := by
  rw [scaled_quo P a hb]
  exact div_le_div_of_nonneg_right (div_bounds _ hb).1 (two_pos P).le

theorem lt_quoUp (P a : ℕ) {b : ℕ} (hb : 0 < b) :
    scaled P a / scaled P b < scaled P (quoUp P a b) := by
  rw [scaled_quo P a hb]
  have h : ((quoUp P a b : ℕ) : ℝ) = (Nat.div (Nat.shiftLeft a P) b : ℕ) + 1 := by
    unfold quoUp
    push_cast
    rfl
  rw [scaled, h]
  exact div_lt_div_of_pos_right (div_bounds _ hb).2 (two_pos P)

/-! ### Enclosures -/

/-- The real number `x` lies between the numbers that `lo` and `hi` stand for. -/
structure Within (P lo hi : ℕ) (x : ℝ) : Prop where
  lower : scaled P lo ≤ x
  upper : x ≤ scaled P hi

namespace Within

variable {a b c d : ℕ} {x y : ℝ}

theorem nonneg (h : Within P a b x) : 0 ≤ x := (scaled_nonneg P a).trans h.lower

theorem mono (h : Within P a b x) {a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') : Within P a' b' x :=
  ⟨(scaled_mono ha).trans h.lower, h.upper.trans (scaled_mono hb)⟩

theorem add (h : Within P a b x) (k : Within P c d y) :
    Within P (Nat.add a c) (Nat.add b d) (x + y) :=
  ⟨(scaled_add P a c).le.trans (add_le_add h.lower k.lower),
    (add_le_add h.upper k.upper).trans (scaled_add P b d).ge⟩

/-- A difference that is not negative. -/
theorem sub (h : Within P a b x) (k : Within P c d y) (hxy : y ≤ x) :
    Within P (Nat.sub a d) (Nat.sub b c) (x - y) := by
  have hb : scaled P c ≤ scaled P b := k.lower.trans (hxy.trans h.upper)
  have hcb : c ≤ b := by
    have := (div_le_div_iff_of_pos_right (two_pos P)).mp hb
    exact_mod_cast this
  constructor
  · rcases le_total d a with hd | hd
    · have e : scaled P (Nat.sub a d) = scaled P a - scaled P d := by
        rw [eq_sub_iff_add_eq, ← scaled_add]
        exact congrArg _ (Nat.sub_add_cancel hd)
      rw [e]
      exact sub_le_sub h.lower k.upper
    · have e : Nat.sub a d = 0 := Nat.sub_eq_zero_of_le hd
      rw [e]
      simpa [scaled] using hxy
  · have e : scaled P (Nat.sub b c) = scaled P b - scaled P c := by
      rw [eq_sub_iff_add_eq, ← scaled_add]
      exact congrArg _ (Nat.sub_add_cancel hcb)
    rw [e]
    exact sub_le_sub h.upper k.lower

theorem mul (h : Within P a b x) (k : Within P c d y) :
    Within P (mulDown P a c) (mulUp P b d) (x * y) :=
  ⟨(mulDown_le P a c).trans (mul_le_mul h.lower k.lower (scaled_nonneg P c) h.nonneg),
    (mul_le_mul h.upper k.upper k.nonneg (scaled_nonneg P b)).trans (lt_mulUp P b d).le⟩

theorem quo (h : Within P a b x) (k : Within P c d y) (hc : 0 < c) :
    Within P (quoDown P a d) (quoUp P b c) (x / y) := by
  have hy : 0 < y := (scaled_pos hc).trans_le k.lower
  have hd : 0 < d := by
    by_contra h0
    have e : d = 0 := by omega
    have := hy.trans_le k.upper
    simp [e, scaled] at this
  exact ⟨(quoDown_le P a hd).trans (div_le_div₀ h.nonneg h.lower hy k.upper),
    (div_le_div₀ (scaled_nonneg P b) h.upper (scaled_pos hc) k.lower).trans (lt_quoUp P b hc).le⟩

end Within

/-! ### The binary exponent -/

/-- The binary logarithms of `0, …, 255`, with four binary places each. -/
def exponentTable : ℕ :=
  0x5555555555555555555555555555555544444444444444443333333322221100 * 2 ^ 0 +
  0x6666666666666666666666666666666666666666666666666666666666666666 * 2 ^ 256 +
  0x7777777777777777777777777777777777777777777777777777777777777777 * 2 ^ 512 +
  0x7777777777777777777777777777777777777777777777777777777777777777 * 2 ^ 768

/-- The binary logarithm of a number below 256, plus `e`. -/
def exponentLast (x e : ℕ) : ℕ :=
  Nat.add e (Nat.land (Nat.shiftRight exponentTable (Nat.mul 4 x)) 15)

/-- One bisection step: remove `b` binary places if the number has more than `b`. -/
def exponentStep (b : ℕ) (r : ℕ → ℕ → ℕ) (x e : ℕ) : ℕ :=
  force (Nat.shiftRight x b) fun y => bif Nat.beq y 0 then r x e else r y (Nat.add e b)

/-- The binary logarithm, rounded down. The kernel evaluates `Nat.log2` by its recursion, one step
for each binary place; here eight shifts and a table suffice below `2 ^ 1024`. -/
def binaryExponent (x : ℕ) : ℕ :=
  bif Nat.beq (Nat.shiftRight x (Nat.add 512 512)) 0 then
    exponentStep 512 (exponentStep 256 (exponentStep 128 (exponentStep 64 (exponentStep 32
      (exponentStep 16 (exponentStep 8 exponentLast)))))) x 0
  else Nat.log2 x

theorem lt_of_div_eq_zero {x k : ℕ} (h : x / 2 ^ k = 0) : x < 2 ^ k :=
  (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h

theorem exponentLast_eq (x e : ℕ) (hx : x < 2 ^ 8) : exponentLast x e = e + Nat.log2 x := by
  have h : ∀ y < 2 ^ 8, exponentLast y 0 = Nat.log2 y := by decide +kernel
  have h' := h x hx
  unfold exponentLast at h' ⊢
  exact congrArg (e + ·) ((Nat.zero_add _).symm.trans h')

theorem exponentStep_eq {b N : ℕ} {r : ℕ → ℕ → ℕ} (hN : b + b = N)
    (hr : ∀ x e : ℕ, x < 2 ^ b → r x e = e + Nat.log2 x) (x e : ℕ) (hx : x < 2 ^ N) :
    exponentStep b r x e = e + Nat.log2 x := by
  unfold exponentStep
  rw [force_eq, shift_eq]
  rw [← hN, pow_add] at hx
  cases h : Nat.beq (x / 2 ^ b) 0
  · have h0 : x / 2 ^ b ≠ 0 := Nat.ne_of_beq_eq_false h
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h0
    rw [Bool.cond_false, hr _ _ (Nat.div_lt_of_lt_mul hx), Nat.log2_eq_log_two,
      Nat.log2_eq_log_two, Nat.log_div_base_pow]
    have : b ≤ Nat.log 2 x := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      by_contra hc
      exact h0 (Nat.div_eq_of_lt (not_le.mp hc))
    change e + b + _ = _
    omega
  · rw [Bool.cond_true]
    exact hr _ _ (lt_of_div_eq_zero (Nat.eq_of_beq_eq_true h))

theorem binaryExponent_eq (x : ℕ) : binaryExponent x = Nat.log2 x := by
  have key : ∀ N, 512 + 512 = N → (bif Nat.beq (Nat.shiftRight x N) 0 then
      exponentStep 512 (exponentStep 256 (exponentStep 128 (exponentStep 64 (exponentStep 32
        (exponentStep 16 (exponentStep 8 exponentLast)))))) x 0
      else Nat.log2 x) = Nat.log2 x := by
    intro N hN
    cases h : Nat.beq (Nat.shiftRight x N) 0
    · rfl
    · have h0 : Nat.shiftRight x N = 0 := Nat.eq_of_beq_eq_true h
      rw [shift_eq] at h0
      rw [Bool.cond_true]
      refine (exponentStep_eq hN (exponentStep_eq (b := 256) rfl (exponentStep_eq (b := 128) rfl
        (exponentStep_eq (b := 64) rfl (exponentStep_eq (b := 32) rfl (exponentStep_eq (b := 16) rfl
        (exponentStep_eq (b := 8) rfl exponentLast_eq)))))) x 0 (lt_of_div_eq_zero h0)).trans
        (Nat.zero_add _)
  exact key _ rfl

theorem binaryExponent_bounds {x : ℕ} (hx : x ≠ 0) :
    2 ^ binaryExponent x ≤ x ∧ x < 2 ^ (binaryExponent x + 1) := by
  rw [binaryExponent_eq]
  exact ⟨Nat.log2_self_le hx, Nat.lt_log2_self⟩

/-- The binary logarithm with a proposal `k` for the value. A wrong proposal costs time only. -/
def exponentWith (k x : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) (binaryExponent x) k (Nat.beq (Nat.shiftRight x k) 1)

theorem exponentWith_eq (k x : ℕ) : exponentWith k x = binaryExponent x := by
  unfold exponentWith
  cases h : Nat.beq (Nat.shiftRight x k) 1
  · rfl
  · have h1 : x / 2 ^ k = 1 := by
      rw [← shift_eq]
      exact Nat.eq_of_beq_eq_true h
    have h2 : Nat.log 2 x - k = 0 := by
      rw [← Nat.log_div_base_pow, h1, Nat.log_one_right]
    have h3 : k ≤ Nat.log 2 x := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      by_contra hc
      rw [Nat.div_eq_of_lt (not_le.mp hc)] at h1
      exact absurd h1 (by norm_num)
    change k = binaryExponent x
    rw [binaryExponent_eq, Nat.log2_eq_log_two]
    omega

/-! ### Square roots -/

/-- One step of Newton's method for the root of `n`. -/
def newtonStep (n s : ℕ) : ℕ := Nat.shiftRight (Nat.add (Nat.div n s) s) 1

/-- A first approximation of the root of `n`, correct to about a quarter; `e` is half the binary
logarithm of `n`. -/
def rootStart (n e : ℕ) : ℕ :=
  Nat.shiftRight (Nat.shiftLeft (Nat.add 16 (Nat.shiftRight (Nat.shiftLeft n 4) (Nat.mul 2 e))) e) 5

/-- One to three more steps of Newton's method. -/
def moreSteps (P n s : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) (@Bool.rec (fun _ => ℕ) (newtonStep n (newtonStep n (newtonStep n s)))
    (newtonStep n (newtonStep n s)) (Nat.ble P 180)) (newtonStep n s) (Nat.ble P 90)

/-- An approximation of the root of `2 ^ P * a`, by five to seven steps of Newton's method. A few
low binary places of `a` are added to `2 ^ P * a`: the kernel's cache is slow for numbers that end
with 64 zeros. The function `half` gives half the binary logarithm.
Nothing is claimed about the result; `rootCheck` tests it. -/
def rootGuess (P a : ℕ) (half : ℕ → ℕ) : ℕ :=
  letI n := Nat.add (Nat.shiftLeft a P) (Nat.land a 281474976710655)
  Nat.sub (moreSteps P n (newtonStep n (newtonStep n (newtonStep n (newtonStep n
    (rootStart n (half n))))))) 2

/-- The candidate `s` if `s ^ 2 ≤ n ≤ (s + 4) ^ 2`, and the exact integer root otherwise. -/
def rootCheck (n s : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) (Nat.sqrt n) (@Bool.rec (fun _ => ℕ) (Nat.sqrt n) s
    (Nat.ble n (Nat.mul (Nat.add s 4) (Nat.add s 4)))) (Nat.ble (Nat.mul s s) n)

/-- The square root with `P` binary places, less than or equal to the true value and at most four
units below it. -/
def rootDown (P a : ℕ) : ℕ :=
  rootCheck (Nat.shiftLeft a P) (rootGuess P a fun n => Nat.shiftRight (binaryExponent n) 1)

/-- The same with a proposal `e` for half the binary logarithm of `2 ^ P * a`, which is also the
binary logarithm of the result. A wrong proposal costs time only. -/
def rootWith (P e a : ℕ) : ℕ :=
  rootCheck (Nat.shiftLeft a P) (rootGuess P a fun _ => e)

theorem rootCheck_bounds (n s : ℕ) :
    rootCheck n s * rootCheck n s ≤ n ∧ n ≤ (rootCheck n s + 4) * (rootCheck n s + 4) := by
  have h0 : Nat.sqrt n * Nat.sqrt n ≤ n ∧ n ≤ (Nat.sqrt n + 4) * (Nat.sqrt n + 4) :=
    ⟨Nat.sqrt_le n, (Nat.lt_succ_sqrt n).le.trans
      (Nat.mul_le_mul (by omega) (by omega))⟩
  unfold rootCheck
  cases h1 : Nat.ble (Nat.mul s s) n
  · exact h0
  · cases h2 : Nat.ble n (Nat.mul (Nat.add s 4) (Nat.add s 4))
    · exact h0
    · exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩

theorem rootCheck_within (P a s : ℕ) : Within P (rootCheck (Nat.shiftLeft a P) s)
    (rootCheck (Nat.shiftLeft a P) s + 4) √(scaled P a) := by
  have h := rootCheck_bounds (Nat.shiftLeft a P) s
  rw [left_eq] at h
  rw [left_eq]
  have e : scaled P a = ((a * 2 ^ P : ℕ) : ℝ) / (2 ^ P) ^ 2 := by
    unfold scaled
    push_cast
    field_simp
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [e, scaled, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [sq]
    exact_mod_cast h.1
  · refine (Real.sqrt_le_left (scaled_nonneg P _)).mpr ?_
    rw [e, scaled, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [sq]
    exact_mod_cast h.2

/-- **The square root, with an error of at most four units.** -/
theorem root_within (P a : ℕ) : Within P (rootDown P a) (rootDown P a + 4) √(scaled P a) := by
  exact rootCheck_within P a _

theorem rootWith_within (P e a : ℕ) :
    Within P (rootWith P e a) (rootWith P e a + 4) √(scaled P a) := by
  exact rootCheck_within P a _

theorem Within.root {a b : ℕ} {x : ℝ} (h : Within P a b x) :
    Within P (rootDown P a) (rootDown P b + 4) √x :=
  ⟨(root_within P a).lower.trans (Real.sqrt_le_sqrt h.lower),
    (Real.sqrt_le_sqrt h.upper).trans (root_within P b).upper⟩

end

end QED.FourLoop.SetFourA.Num.Eval
end
