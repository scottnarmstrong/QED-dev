/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BudgetGrid
public import QED.FourLoop.SetFourA.Num.EvalInt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bounds by natural numbers for the error of the finite sum

A natural number `n` stands for `n / 2 ^ P`. `Up P n x` says that `0 ≤ x ≤ n / 2 ^ P`. This file
gives such bounds for rational numbers, powers, exponentials, the parameter of the ellipse in
`-log r`, `ruleFactor` and `panelsError`. All of them are functions which the kernel evaluates.
-/

@[expose] public section

open Set

namespace QED.FourLoop.SetFourA.Num.Budget

open Eval (scaled mulUp quoUp force force_eq scaled_nonneg scaled_mono scaled_add lt_mulUp
  lt_quoUp)

/-- The number `x` is not negative, and at most `n / 2 ^ P`. -/
structure Up (P n : ℕ) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ scaled P n

variable {P a b : ℕ} {x y : ℝ}

theorem scaled_unit (P : ℕ) : scaled P (2 ^ P) = 1 := by
  rw [scaled]; push_cast; exact div_self (by positivity)

theorem scaled_mul_nat (P k n : ℕ) : scaled P (k * n) = k * scaled P n := by
  rw [scaled, scaled]; push_cast; ring

namespace Up

theorem mono (h : Up P a x) (hy : 0 ≤ y) (hxy : y ≤ x) : Up P a y := ⟨hy, hxy.trans h.le⟩

theorem add (h : Up P a x) (k : Up P b y) : Up P (a + b) (x + y) :=
  ⟨add_nonneg h.nonneg k.nonneg, by rw [scaled_add]; exact add_le_add h.le k.le⟩

theorem mul (h : Up P a x) (k : Up P b y) : Up P (mulUp P a b) (x * y) :=
  ⟨mul_nonneg h.nonneg k.nonneg,
    (mul_le_mul h.le k.le k.nonneg (scaled_nonneg _ _)).trans (lt_mulUp _ _ _).le⟩

/-- The product with a number which is bounded by a natural number. -/
theorem nat_mul (h : Up P a x) {n : ℕ} (hy : 0 ≤ y) (hn : y ≤ n) : Up P (n * a) (y * x) :=
  ⟨mul_nonneg hy h.nonneg, by
    rw [scaled_mul_nat]; exact mul_le_mul hn h.le h.nonneg (Nat.cast_nonneg _)⟩

theorem one (P : ℕ) : Up P (2 ^ P) 1 := ⟨zero_le_one, (scaled_unit P).ge⟩

/-- Division by a natural number. -/
theorem div_nat (h : Up P a x) {d : ℕ} (hd : 0 < d) : Up P (a / d + 1) (x / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨div_nonneg h.nonneg hd'.le, (div_le_div_of_nonneg_right h.le hd'.le).trans ?_⟩
  have k : (a : ℝ) / d ≤ (a / d + 1 : ℕ) := by
    rw [div_le_iff₀ hd']
    exact_mod_cast (Nat.lt_mul_div_succ a hd).le.trans (Nat.mul_comm _ _).le
  rw [scaled, scaled, div_right_comm]
  exact div_le_div_of_nonneg_right k (by positivity)

/-- A quotient by `1 - y`. -/
theorem div_one_sub (h : Up P a x) (k : Up P b y) (hb : b < 2 ^ P) :
    Up P (quoUp P a (2 ^ P - b)) (x / (1 - y)) := by
  have pos : 0 < 2 ^ P - b := by omega
  have e : scaled P (2 ^ P - b) = 1 - scaled P b := by
    have := scaled_add P (2 ^ P - b) b
    rw [Nat.sub_add_cancel hb.le, scaled_unit] at this
    linarith
  have p := Eval.scaled_pos (P := P) pos
  have le : scaled P (2 ^ P - b) ≤ 1 - y := by rw [e]; linarith [k.le]
  exact ⟨div_nonneg h.nonneg (p.le.trans le),
    (div_le_div₀ (scaled_nonneg _ _) h.le p le).trans (lt_quoUp P a pos).le⟩

end Up

/-! ### Rational numbers and powers -/

/-- An upper bound of a rational number. -/
def ratUp (P : ℕ) (q : ℚ) : ℕ := q.num.toNat * 2 ^ P / q.den + 1

theorem ratUp_up (P : ℕ) {q : ℚ} (hq : 0 ≤ q) : Up P (ratUp P q) q := by
  have h : Up P (q.num.toNat * 2 ^ P) (q.num.toNat : ℝ) :=
    ⟨Nat.cast_nonneg _, by rw [scaled_mul_nat, scaled_unit, mul_one]⟩
  have k := h.div_nat q.den_pos
  have e : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    have n : ((q.num.toNat : ℤ) : ℝ) = q.num := by rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
    rw [← Int.cast_natCast, n]
    exact (Rat.cast_def q)
  rwa [e]

/-- An upper bound of the power `x ^ n`, by repeated squaring. -/
def powUp (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => a ^ n * 2 ^ P / (2 ^ P) ^ n + 1
  | k + 1, a, n => bif Nat.beq n 0 then 2 ^ P else
      force (mulUp P a a) fun a' => force (powUp P k a' (n / 2)) fun r =>
        bif Nat.beq (n % 2) 0 then r else mulUp P a r

theorem powUp_up : ∀ (k : ℕ) {a : ℕ} {x : ℝ} (_ : Up P a x) (n : ℕ), Up P (powUp P k a n) (x ^ n)
  | 0, a, x, h, n => by
    have k : Up P (a ^ n * 2 ^ P) ((a : ℝ) ^ n) := ⟨by positivity, by
      rw [scaled_mul_nat, scaled_unit, mul_one]; push_cast; exact le_rfl⟩
    refine (k.div_nat (d := (2 ^ P) ^ n) (by positivity)).mono (pow_nonneg h.nonneg _) ?_
    refine (pow_le_pow_left₀ h.nonneg h.le n).trans (le_of_eq ?_)
    rw [scaled, div_pow]; push_cast; rfl
  | k + 1, a, x, h, n => by
    rw [powUp, force_eq, force_eq]
    cases h₀ : Nat.beq n 0
    · have r := powUp_up k (h.mul h) (n / 2)
      cases h₁ : Nat.beq (n % 2) 0
      · have e : x ^ n = x * (x * x) ^ (n / 2) := by
          have m : n % 2 = 1 := by have := Nat.ne_of_beq_eq_false h₁; omega
          rw [← pow_two, ← pow_mul, ← pow_succ']
          congr 1; omega
        rw [e]; exact h.mul r
      · have e : x ^ n = (x * x) ^ (n / 2) := by
          have m : n % 2 = 0 := Nat.eq_of_beq_eq_true h₁
          rw [← pow_two, ← pow_mul]
          congr 1; omega
        rw [e]; exact r
    · rw [Nat.eq_of_beq_eq_true h₀, pow_zero]; exact Up.one P

/-! ### Exponentials -/

/-- The beginning of the exponential series. -/
def expSum (q : ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, q ^ i / i.factorial

theorem expSum_le {q : ℚ} (hq : 0 ≤ q) (n : ℕ) : (expSum q n : ℝ) ≤ Real.exp q := by
  have := Real.sum_le_exp_of_nonneg (x := q) (by exact_mod_cast hq) n
  rw [expSum]; push_cast; exact this

theorem one_le_expSum {q : ℚ} (hq : 0 ≤ q) (n : ℕ) : 1 ≤ expSum q (n + 1) := by
  rw [expSum, Finset.sum_range_succ']
  have : 0 ≤ ∑ i ∈ Finset.range n, q ^ (i + 1) / ((i + 1).factorial : ℚ) := by positivity
  simpa using this

/-- An upper bound of `exp (-q)`. -/
def expNegUp (P : ℕ) (q : ℚ) : ℕ := ratUp P (1 / expSum q 24)

theorem expNegUp_up {q : ℚ} (hq : 0 ≤ q) : Up P (expNegUp P q) (Real.exp (-q)) := by
  have one := one_le_expSum hq 23
  refine (ratUp_up P (by positivity : 0 ≤ 1 / expSum q 24)).mono (Real.exp_pos _).le ?_
  have one' : (1 : ℝ) ≤ expSum q 24 := by exact_mod_cast one
  rw [Real.exp_neg]
  push_cast
  rw [one_div]
  exact inv_anti₀ (by linarith) (expSum_le hq 24)

/-- An upper bound of `exp q` for `q ≤ 1`. -/
def expPosUp (P : ℕ) (q : ℚ) : ℕ :=
  ratUp P (expSum q 24 + q ^ 24 * (24 + 1) / ((24).factorial * 24))

theorem expPosUp_up {q : ℚ} (hq : 0 ≤ q) (h₁ : q ≤ 1) :
    Up P (expPosUp P q) (Real.exp q) := by
  have one := one_le_expSum hq 23
  refine (ratUp_up P (by positivity)).mono (Real.exp_pos _).le ?_
  have k := Real.exp_bound' (x := q) (by exact_mod_cast hq) (by exact_mod_cast h₁)
    (n := 24) (by norm_num)
  rw [expSum]; push_cast at k ⊢; exact k

/-! ### The factor of a rule -/

/-- An upper bound of `ruleFactor`, where `d` and `i` belong to the defect and to `ρ⁻¹`. -/
def factorUp (P d i n : ℕ) : ℕ :=
  quoUp P (d + mulUp P (4 * 2 ^ P + d) (powUp P 12 i (2 * n))) (2 ^ P - i)

theorem factorUp_up {d i : ℕ} {δ ρ : ℝ} (hd : Up P d δ) (hi : Up P i ρ⁻¹) (h : i < 2 ^ P) (n : ℕ) :
    Up P (factorUp P d i n) (ruleFactor ρ n δ) := by
  have four : Up P (4 * 2 ^ P) 4 := by
    simpa using (Up.one P).nat_mul (n := 4) (y := 4) (by norm_num) (by norm_num)
  exact (hd.add ((four.add hd).mul (powUp_up 12 hi _))).div_one_sub hi h

/-- One step of Newton's method for the root of `v`. -/
def rootStep (P v s : ℕ) : ℕ := (s + quoUp P v s) / 2 + 1

theorem rootStep_up {v s : ℕ} (hv : Up P v x) (h₀ : 0 < s) :
    Up P (rootStep P v s) √x := by
  have p := Eval.scaled_pos (P := P) h₀
  have q : Up P (quoUp P v s) (x / scaled P s) :=
    ⟨div_nonneg hv.nonneg p.le, (div_le_div_of_nonneg_right hv.le p.le).trans
      (lt_quoUp P v h₀).le⟩
  have t : Up P s (scaled P s) := ⟨p.le, le_rfl⟩
  refine ((t.add q).div_nat two_pos).mono (Real.sqrt_nonneg _) ?_
  push_cast
  rw [le_div_iff₀ two_pos]
  have e := Real.sq_sqrt hv.nonneg
  have : √x * scaled P s * 2 ≤ scaled P s * scaled P s + x := by
    nlinarith [sq_nonneg (√x - scaled P s)]
  calc √x * 2 = √x * scaled P s * 2 / scaled P s := by field_simp
    _ ≤ (scaled P s * scaled P s + x) / scaled P s := div_le_div_of_nonneg_right this p.le
    _ = _ := by field_simp

/-- An upper bound of `1 / longEllipse` for the width `W` and the length `B`. -/
def longUp (P : ℕ) (W : ℚ) (B : ℕ) : ℕ :=
  force (ratUp P (2 * W / B) - 1) fun t =>
  force (ratUp P (1 + (2 * W / B) ^ 2)) fun v =>
  force (rootStep P v v) fun s => force (rootStep P v s) fun s => force (rootStep P v s) fun s =>
  force (rootStep P v s) fun s => rootStep P v s - t

theorem longUp_up {W : ℚ} (hW : 0 < W) {B : ℕ} (hB : 0 < B) {c : BoundData}
    (hc : (W : ℝ) ≤ c.longWidth) : Up P (longUp P W B) (longEllipse c B)⁻¹ := by
  set t : ℚ := 2 * W / B with ht
  have t₀ : 0 < t := by positivity
  have v := ratUp_up P (q := 1 + t ^ 2) (by positivity)
  have pos (s : ℕ) : 0 < rootStep P (ratUp P (1 + t ^ 2)) s := by rw [rootStep]; omega
  have step := fun r => rootStep_up v (pos r)
  have low : scaled P (ratUp P t - 1) ≤ t := by
    rw [ratUp, Nat.add_sub_cancel, scaled, div_le_iff₀ (by positivity)]
    refine Nat.cast_div_le.trans ?_
    have n : ((t.num.toNat : ℤ) : ℝ) = t.num := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr t₀.le)]
    have e : (t : ℝ) = (t.num.toNat : ℝ) / t.den := by
      rw [← Int.cast_natCast, n]; exact Rat.cast_def t
    rw [e]; push_cast
    exact le_of_eq (by ring)
  simp only [longUp, force_eq, ← ht]
  have s₅ := step (rootStep P (ratUp P (1 + t ^ 2)) (rootStep P (ratUp P (1 + t ^ 2))
    (rootStep P (ratUp P (1 + t ^ 2)) (ratUp P (1 + t ^ 2)))))
  generalize rootStep P _ _ = s at s₅ ⊢
  generalize ratUp P t - 1 = u at low ⊢
  have sub : scaled P s - scaled P u ≤ scaled P (s - u) := by
    have k : scaled P s ≤ scaled P (s - u + u) := scaled_mono (by omega)
    rw [scaled_add] at k; linarith
  refine ⟨by rw [longEllipse]; positivity, le_trans ?_ sub⟩
  have mono : Real.exp (Real.arsinh t) ≤ longEllipse c B := by
    rw [longEllipse, Real.exp_le_exp, Real.arsinh_le_arsinh, ht]
    push_cast
    gcongr
  refine (inv_anti₀ (Real.exp_pos _) mono).trans ?_
  have e : (Real.exp (Real.arsinh t))⁻¹ = √((1 + t ^ 2 : ℚ) : ℝ) - t := by
    rw [← Real.exp_neg, ← Real.arsinh_neg, Real.exp_arsinh]
    push_cast; rw [neg_sq]; ring
  rw [e]
  linarith [s₅.le]

/-! ### The intervals of the angular variable -/

/-- An upper bound of `panelsError`; `f` and `p` belong to the parameters of the two ellipses. -/
def panelsUp (P d f p : ℕ) : List (Panel × ℕ) → ℕ
  | [] => 0
  | (.full, n) :: l => factorUp P d f (2 * n) + panelsUp P d f p l
  | (.step q, n) :: l => (4 * factorUp P d p n / (5 * 125 ^ q) + 1) + panelsUp P d f p l
  | (.last q, n) :: l => (factorUp P d p n / 125 ^ q + 1) + panelsUp P d f p l

theorem panelsUp_up {d f p : ℕ} {δ : ℝ} {c : BoundData} (hd : Up P d δ)
    (hf : Up P f c.fullEllipse⁻¹) (hp : Up P p c.panelEllipse⁻¹) (h₁ : f < 2 ^ P)
    (h₂ : p < 2 ^ P) : ∀ l, Up P (panelsUp P d f p l) (panelsError c δ l)
  | [] => ⟨le_rfl, scaled_nonneg _ _⟩
  | (.full, n) :: l => by
    rw [panelsError, List.map_cons, List.sum_cons]
    exact (factorUp_up hd hf h₁ _).add (panelsUp_up hd hf hp h₁ h₂ l)
  | (.step q, n) :: l => by
    rw [panelsError, List.map_cons, List.sum_cons]
    refine Up.add ?_ (panelsUp_up hd hf hp h₁ h₂ l)
    have k := ((factorUp_up hd hp h₂ n).nat_mul (n := 4) (y := 4) (by norm_num)
      (by norm_num)).div_nat (d := 5 * 125 ^ q) (by positivity)
    have e : panelError c δ (.step q, n) =
        4 * ruleFactor c.panelEllipse n δ / (5 * 125 ^ q : ℕ) := by
      rw [panelError, ← pow_mul, mul_comm q 3, pow_mul]
      push_cast
      rw [show ((1 : ℝ) / 5) ^ 3 = 1 / 125 by norm_num, one_div_pow]
      field_simp
    rwa [e]
  | (.last q, n) :: l => by
    rw [panelsError, List.map_cons, List.sum_cons]
    refine Up.add ?_ (panelsUp_up hd hf hp h₁ h₂ l)
    have k := (factorUp_up hd hp h₂ n).div_nat (d := 125 ^ q) (by positivity)
    have e : panelError c δ (.last q, n) = ruleFactor c.panelEllipse n δ / (125 ^ q : ℕ) := by
      rw [panelError, ← pow_mul, mul_comm q 3, pow_mul]
      push_cast
      rw [show ((1 : ℝ) / 5) ^ 3 = 1 / 125 by norm_num, one_div_pow]
      field_simp
    rwa [e]

end QED.FourLoop.SetFourA.Num.Budget

end
