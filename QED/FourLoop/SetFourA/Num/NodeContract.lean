/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The sum over the table of coefficients

The integrand at one node contains the sums `∑ c i (5 j + l) * e i * v j * p l` over six rows `i`,
five columns `j` and five powers `l`, one with the nonnegative and one with the negative
coefficients. The coefficients of one row are the digits of one number: first the `25` coefficients
of the first sum, then those of the second, each time with the last coefficient lowest. The numbers
`v j * p l` are the digits of another number, in the other order. So the two sums are the digits
`24` and `49` of one product.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeContract
open Finset Eval NodeSpan NodeParts

/-! ### Definitions -/

/-- `∑ f R_i * g s_i` for a list of rows and a list of spans. -/
def rowSum (f : Row → ℕ) (g : Span → ℕ) : List Row → List Span → ℕ :=
  @List.rec Row (fun _ => List Span → ℕ) (fun _ => 0) fun R _ next l =>
    @List.rec Span (fun _ => ℕ) 0 (fun s l' _ => Nat.add (Nat.mul (f R) (g s)) (next l')) l

/-- The number with the digits `g s_i` in base `2 ^ w`, the first one lowest. -/
def packEnds (w : ℕ) (g : Span → ℕ) : List Span → ℕ :=
  @List.rec Span (fun _ => ℕ) 0 fun s _ r => Nat.add (g s) (Nat.shiftLeft r w)

/-- The sum of the upper ends. -/
def upperSum : List Span → ℕ :=
  @List.rec Span (fun _ => ℕ) 0 fun s _ r => Nat.add s.hi r

/-- One end of all sums, as digits of one number. -/
def endProduct (W : ℕ) (f : Row → ℕ) (g : Span → ℕ) (rows : List Row) (E V u : List Span) : ℕ :=
  Nat.mul (rowSum f g rows E) (Nat.mul (packEnds (Nat.mul 5 W) g V) (packEnds W g u))

/-- The digit `i` of the product, from `4 P` to `P` binary places. -/
def readDigit (P W X i : ℕ) : ℕ := Nat.shiftRight (lane W X i) (Nat.mul 3 P)

/-- The sums for the nonnegative and for the negative coefficients. It fails if the digits are too
short, or if the numbers `e i`, `v j`, `p l` are too large, more than `2 ^ 16` together. -/
def contract (P W : ℕ) (rows : List Row) (E V u : List Span) (k : Span × Span → ℕ) : ℕ :=
  guard (and (Nat.ble (Nat.add (Nat.mul 4 P) 64) W)
      (Nat.ble (Nat.add (upperSum E) (Nat.add (upperSum V) (upperSum u)))
        (Nat.pow 2 (Nat.add P 16)))) <|
    force (endProduct W Row.lo Span.lo rows E V u) fun X =>
    force (endProduct W Row.hi Span.hi rows E V u) fun Y =>
    bind ⟨readDigit P W X 24, Nat.succ (readDigit P W Y 24)⟩ fun a =>
    bind ⟨readDigit P W X 49, Nat.succ (readDigit P W Y 49)⟩ fun b => k (a, b)

/-! ### The form for the kernel

For six rows and lists of five intervals the sums are written out. -/

/-- The row of index `i`. -/
def rowAt (i : ℕ) (rows : List Row) : Row :=
  @List.rec Row (fun _ => Row) ⟨0, 0⟩ (fun R _ _ => R)
    (@Nat.rec (fun _ => List Row) rows
      (fun _ l => @List.rec Row (fun _ => List Row) [] (fun _ t _ => t) l) i)

/-- `∑ r i * e i`. -/
def sixSum (r₀ r₁ r₂ r₃ r₄ r₅ e₀ e₁ e₂ e₃ e₄ e₅ : ℕ) : ℕ :=
  Nat.add (Nat.mul r₀ e₀) (Nat.add (Nat.mul r₁ e₁) (Nat.add (Nat.mul r₂ e₂)
    (Nat.add (Nat.mul r₃ e₃) (Nat.add (Nat.mul r₄ e₄) (Nat.mul r₅ e₅)))))

/-- The number with five digits in base `2 ^ w`. -/
def fiveDigits (w a b c d e : ℕ) : ℕ :=
  Nat.add a (Nat.shiftLeft (Nat.add b (Nat.shiftLeft (Nat.add c (Nat.shiftLeft
    (Nat.add d (Nat.shiftLeft e w)) w)) w)) w)

/-- The four digits of the two products. -/
def readDigits (P W : ℕ) (k : Span → Span → ℕ) (X Y : ℕ) : ℕ :=
  k ⟨readDigit P W X 24, Nat.succ (readDigit P W Y 24)⟩
    ⟨readDigit P W X 49, Nat.succ (readDigit P W Y 49)⟩

/-- The sum of the upper ends of five numbers. -/
def fiveSum (a b c d e : ℕ) : ℕ :=
  Nat.add a (Nat.add b (Nat.add c (Nat.add d e)))

/-- The sums for six rows, five intervals `v` and five intervals `u`. -/
def contractSix (P W : ℕ) (rows : List Row) (e₀ e₁ e₂ e₃ e₄ e₅ v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄ : Span)
    (k : Span → Span → ℕ) : ℕ :=
  guard (Nat.ble (Nat.add (Nat.mul 4 P) 64) W) <|
  guard (Nat.ble (Nat.add (Nat.add e₀.hi (fiveSum e₁.hi e₂.hi e₃.hi e₄.hi e₅.hi))
      (Nat.add (fiveSum v₀.hi v₁.hi v₂.hi v₃.hi v₄.hi) (fiveSum u₀.hi u₁.hi u₂.hi u₃.hi u₄.hi)))
        (Nat.pow 2 (Nat.add P 16))) <|
  readDigits P W k
    (Nat.mul (sixSum (rowAt 0 rows).lo (rowAt 1 rows).lo (rowAt 2 rows).lo (rowAt 3 rows).lo
        (rowAt 4 rows).lo (rowAt 5 rows).lo e₀.lo e₁.lo e₂.lo e₃.lo e₄.lo e₅.lo)
      (Nat.mul (fiveDigits (Nat.mul 5 W) v₀.lo v₁.lo v₂.lo v₃.lo v₄.lo)
        (fiveDigits W u₀.lo u₁.lo u₂.lo u₃.lo u₄.lo)))
    (Nat.mul (sixSum (rowAt 0 rows).hi (rowAt 1 rows).hi (rowAt 2 rows).hi (rowAt 3 rows).hi
        (rowAt 4 rows).hi (rowAt 5 rows).hi e₀.hi e₁.hi e₂.hi e₃.hi e₄.hi e₅.hi)
      (Nat.mul (fiveDigits (Nat.mul 5 W) v₀.hi v₁.hi v₂.hi v₃.hi v₄.hi)
        (fiveDigits W u₀.hi u₁.hi u₂.hi u₃.hi u₄.hi)))

theorem guard_and (a b : Bool) (n : ℕ) : guard a (guard b n) = guard (and a b) n := by
  cases a <;> cases b <;> rfl

theorem packEnds_five (w : ℕ) (g : Span → ℕ) (a b c d e : Span) :
    packEnds w g [a, b, c, d, e] = fiveDigits w (g a) (g b) (g c) (g d) (g e) := by
  have h : Nat.shiftLeft 0 w = 0 := Nat.zero_shiftLeft w
  change Nat.add (g a) (Nat.shiftLeft (Nat.add (g b) (Nat.shiftLeft (Nat.add (g c) (Nat.shiftLeft
    (Nat.add (g d) (Nat.shiftLeft (Nat.add (g e) (Nat.shiftLeft 0 w)) w)) w)) w)) w) = _
  rw [h]
  rfl

theorem contractSix_eq (P W : ℕ) {rows : List Row} (h : rows.length = 6)
    (e₀ e₁ e₂ e₃ e₄ e₅ v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄ : Span) (k : Span → Span → ℕ) :
    contractSix P W rows e₀ e₁ e₂ e₃ e₄ e₅ v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄ k =
      contract P W rows [e₀, e₁, e₂, e₃, e₄, e₅] [v₀, v₁, v₂, v₃, v₄] [u₀, u₁, u₂, u₃, u₄]
        fun q => k q.1 q.2 := by
  obtain ⟨r₀, r₁, r₂, r₃, r₄, r₅, rfl⟩ : ∃ r₀ r₁ r₂ r₃ r₄ r₅, rows = [r₀, r₁, r₂, r₃, r₄, r₅] := by
    match rows, h with
    | [r₀, r₁, r₂, r₃, r₄, r₅], _ => exact ⟨r₀, r₁, r₂, r₃, r₄, r₅, rfl⟩
  unfold contractSix
  rw [guard_and]
  unfold contract
  rw [force_eq, force_eq, bind_eq, bind_eq]
  unfold endProduct
  rw [packEnds_five, packEnds_five, packEnds_five, packEnds_five]
  rfl

/-! ### The numbers as sums -/

theorem rowSum_eq (f : Row → ℕ) (g : Span → ℕ) (hf : f ⟨0, 0⟩ = 0) :
    ∀ (rows : List Row) (l : List Span), rows.length = l.length → rowSum f g rows l
      = ∑ i ∈ range l.length, f (rows.getD i ⟨0, 0⟩) * g (l.getD i ⟨0, 0⟩)
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | R :: rows, s :: l, h => by
    have h1 : rowSum f g (R :: rows) (s :: l) = f R * g s + rowSum f g rows l := rfl
    rw [h1, rowSum_eq f g hf rows l (Nat.succ.inj h), List.length_cons, sum_range_succ', add_comm]
    rfl

theorem packEnds_eq (w : ℕ) (g : Span → ℕ) : ∀ l : List Span,
    packEnds w g l = packFun w (fun i => g (l.getD i ⟨0, 0⟩)) l.length
  | [] => rfl
  | s :: l => by
    have h1 : packEnds w g (s :: l) = g s + Nat.shiftLeft (packEnds w g l) w := rfl
    rw [h1, left_eq, packEnds_eq w g l, List.length_cons]
    unfold packFun
    rw [sum_range_succ', sum_mul, add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.mul_succ, pow_add, ← mul_assoc]
      rfl
    · rw [Nat.mul_zero, pow_zero, mul_one]
      rfl

theorem upperSum_eq : ∀ l : List Span,
    upperSum l = ∑ i ∈ range l.length, (l.getD i ⟨0, 0⟩).hi
  | [] => rfl
  | s :: l => by
    have h1 : upperSum (s :: l) = s.hi + upperSum l := rfl
    rw [h1, upperSum_eq l, List.length_cons, sum_range_succ', add_comm]
    rfl

/-- The products `v j * p l` are the digits of one product. -/
theorem packFun_grid (W : ℕ) (v p : ℕ → ℕ) :
    packFun (5 * W) v 5 * packFun W p 5 = packFun W (fun m => v (m / 5) * p (m % 5)) 25 := by
  rw [mul_comm 5 W]
  simp only [packFun, sum_range_succ, sum_range_zero, mul_assoc W 5, pow_mul 2 W]
  generalize 2 ^ W = B
  norm_num
  ring

/-- A sum over `25` digits as a double sum. -/
theorem sum_grid (f : ℕ → ℕ → ℝ) :
    ∑ m ∈ range 25, f (m / 5) (m % 5) = ∑ j ∈ range 5, ∑ l ∈ range 5, f j l := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  ring

/-- Two numbers with `n` digits, one after the other. -/
theorem packFun_append (w n : ℕ) (f g : ℕ → ℕ) : packFun w f n + packFun w g n * 2 ^ (n * w)
    = packFun w (fun m => if m < n then f m else g (m - n)) (n + n) := by
  unfold packFun
  rw [sum_range_add, sum_mul]
  refine congrArg₂ HAdd.hAdd (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => ?_)
  · beta_reduce
    rw [ite_eq_left (mem_range.mp hi)]
  · beta_reduce
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.mul_add, pow_add, mul_comm n w]
    ring

/-- A sum of packed numbers with factors. -/
theorem packFun_sum (w n k : ℕ) (a : ℕ → ℕ → ℕ) (e : ℕ → ℕ) :
    ∑ i ∈ range k, packFun w (a i) n * e i
      = packFun w (fun m => ∑ i ∈ range k, a i m * e i) n := by
  unfold packFun
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun i _ => ?_
  ring

/-- A digit of a product, for factors which may have more digits. -/
theorem lane_product {w n N : ℕ} (hn : n < N) {f g : ℕ → ℕ}
    (h : ∀ s ≤ n, ∑ i ∈ range (s + 1), f i * g (s - i) < 2 ^ w) :
    lane w (packFun w f N * packFun w g N) n = ∑ i ∈ range (n + 1), f i * g (n - i) := by
  obtain ⟨R, hR⟩ := packFun_mul w f g N
  obtain ⟨d, rfl⟩ : ∃ d, N = n + 1 + d := ⟨N - (n + 1), by omega⟩
  set c := fun s => ∑ i ∈ range (s + 1), f i * g (s - i) with hc
  have hlow := packFun_lt (w := w) (f := c) (n := n) fun s hs => h s hs.le
  have h1 : packFun w c (n + 1 + d) = packFun w c n + c n * 2 ^ (w * n)
      + packFun w (fun m => c (n + 1 + m)) d * 2 ^ (w * (n + 1)) := by
    unfold packFun
    rw [sum_range_add, sum_range_succ, sum_mul (range d)]
    refine congrArg₂ HAdd.hAdd rfl (sum_congr rfl fun i _ => ?_)
    rw [Nat.mul_add w (n + 1), pow_add]
    ring
  have h2 : packFun w c (n + 1 + d) + R * 2 ^ (w * (n + 1 + d)) = packFun w c n +
      (c n + (packFun w (fun m => c (n + 1 + m)) d + R * 2 ^ (w * d)) * 2 ^ w)
        * 2 ^ (w * n) := by
    rw [h1, Nat.mul_add w (n + 1), pow_add 2 (w * (n + 1)), Nat.mul_succ, pow_add]
    ring
  rw [hR, h2, lane_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h n le_rfl)]

/-! ### The two digits -/

/-- The digits of the first factor: first the coefficients `a`, then `b`. -/
def firstDigits (a b : ℕ → ℕ → ℕ) (e : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ range 6, (if m < 25 then a i (24 - m) else b i (24 - (m - 25))) * e i

/-- The digits of the second factor. -/
def secondDigits (v p : ℕ → ℕ) (m : ℕ) : ℕ := if m < 25 then v (m / 5) * p (m % 5) else 0

/-- One of the two sums. -/
def gridSum (a : ℕ → ℕ → ℕ) (e v p : ℕ → ℕ) : ℕ :=
  ∑ m ∈ range 25, (∑ i ∈ range 6, a i m * e i) * (v (m / 5) * p (m % 5))

theorem endProduct_eq {W : ℕ} {f : Row → ℕ} {g : Span → ℕ} {rows : List Row} {E V u : List Span}
    (hf : f ⟨0, 0⟩ = 0) (h₁ : rows.length = 6) (h₂ : E.length = 6) (h₃ : V.length = 5)
    (h₄ : u.length = 5) {a b : ℕ → ℕ → ℕ}
    (h : ∀ i < 6, f (rows.getD i ⟨0, 0⟩) = packFun W (fun m => a i (24 - m)) 25
      + packFun W (fun m => b i (24 - m)) 25 * 2 ^ (25 * W)) :
    endProduct W f g rows E V u
      = packFun W (firstDigits a b fun i => g (E.getD i ⟨0, 0⟩)) 50
        * packFun W (secondDigits (fun j => g (V.getD j ⟨0, 0⟩))
          fun l => g (u.getD l ⟨0, 0⟩)) 50 := by
  have h0 : endProduct W f g rows E V u
      = rowSum f g rows E * (packEnds (5 * W) g V * packEnds W g u) := rfl
  rw [h0, rowSum_eq f g hf rows E (h₁.trans h₂.symm), packEnds_eq, packEnds_eq, h₂, h₃, h₄,
    packFun_grid]
  refine congrArg₂ HMul.hMul ?_ ?_
  · unfold firstDigits
    rw [← packFun_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [h i (mem_range.mp hi), packFun_append]
  · unfold packFun
    rw [show 50 = 25 + 25 from rfl, sum_range_add, ← Nat.add_zero (∑ i ∈ range 25, _)]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · exact sum_congr rfl fun m hm => by rw [secondDigits, ite_eq_left (mem_range.mp hm)]
    · refine (sum_eq_zero fun m _ => ?_).symm
      rw [secondDigits, ite_eq_right (by omega), Nat.zero_mul]

/-- The digits `24` and `49` are the two sums. -/
theorem lane_sums {P W : ℕ} (hW : 4 * P + 64 ≤ W) {a b : ℕ → ℕ → ℕ} {e v p : ℕ → ℕ}
    (ha : ∀ i < 6, ∀ m < 25, a i m ≤ 2 ^ (P + 1)) (hb : ∀ i < 6, ∀ m < 25, b i m ≤ 2 ^ (P + 1))
    (he : ∑ i ∈ range 6, e i ≤ 2 ^ (P + 16)) (hv : ∀ j < 5, v j ≤ 2 ^ (P + 16))
    (hp : ∀ l < 5, p l ≤ 2 ^ (P + 16)) :
    lane W (packFun W (firstDigits a b e) 50 * packFun W (secondDigits v p) 50) 24
        = gridSum a e v p ∧
      lane W (packFun W (firstDigits a b e) 50 * packFun W (secondDigits v p) 50) 49
        = gridSum b e v p := by
  have h1 : ∀ m < 50, firstDigits a b e m ≤ 2 ^ (P + 1) * 2 ^ (P + 16) := fun m hm => by
    refine le_trans ?_ (Nat.mul_le_mul_left _ he)
    unfold firstDigits
    rw [mul_sum]
    refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    split_ifs
    · exact ha i (mem_range.mp hi) _ (by omega)
    · exact hb i (mem_range.mp hi) _ (by omega)
  have h2 : ∀ m, secondDigits v p m ≤ 2 ^ (P + 16) * 2 ^ (P + 16) := fun m => by
    unfold secondDigits
    split_ifs
    · exact Nat.mul_le_mul (hv _ (by omega)) (hp _ (by omega))
    · exact Nat.zero_le _
  have h3 : ∀ s < 50, ∑ i ∈ range (s + 1), firstDigits a b e i * secondDigits v p (s - i)
      < 2 ^ W := fun s hs => by
    calc _ ≤ ∑ _i ∈ range (s + 1), 2 ^ (P + 1) * 2 ^ (P + 16) * (2 ^ (P + 16) * 2 ^ (P + 16)) :=
          sum_le_sum fun i hi => Nat.mul_le_mul (h1 i (by have := mem_range.mp hi; omega)) (h2 _)
      _ = (s + 1) * 2 ^ (4 * P + 49) := by
          rw [sum_const, card_range, smul_eq_mul]
          ring
      _ < 2 ^ 6 * 2 ^ (4 * P + 49) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 2 ^ (4 * P + 55) := by ring
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  constructor
  · rw [lane_product (by norm_num) fun s hs => h3 s (by omega), ← sum_range_reflect]
    unfold gridSum
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    unfold firstDigits secondDigits
    rw [show 24 + 1 - 1 - m = 24 - m by omega, show 24 - (24 - m) = m by omega,
      ite_eq_left (by omega : m < 25)]
    refine congrArg₂ HMul.hMul (sum_congr rfl fun i _ => ?_) rfl
    rw [ite_eq_left (by omega : 24 - m < 25)]
  · rw [lane_product (by norm_num) fun s hs => h3 s (by omega), ← sum_range_reflect,
      show 49 + 1 = 25 + 25 from rfl, sum_range_add, ← Nat.add_zero (gridSum b e v p)]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · unfold gridSum
      refine sum_congr rfl fun m hm => ?_
      have hm := mem_range.mp hm
      unfold firstDigits secondDigits
      rw [show 25 + 25 - 1 - m = 49 - m by omega, show 49 - (49 - m) = m by omega,
        ite_eq_left (by omega : m < 25)]
      refine congrArg₂ HMul.hMul (sum_congr rfl fun i _ => ?_) rfl
      rw [ite_eq_right (by omega : ¬ 49 - m < 25), show 24 - (49 - m - 25) = m by omega]
    · refine sum_eq_zero fun m hm => ?_
      have hm := mem_range.mp hm
      rw [secondDigits, ite_eq_right (by omega), Nat.mul_zero]

/-! ### The sums as real numbers -/

/-- The sum over rows, columns and powers. -/
theorem tripleSum_eq (c : ℕ → ℕ → ℝ) (e v p : ℕ → ℝ) :
    ∑ i ∈ range 6, ∑ j ∈ range 5, ∑ l ∈ range 5, c i (5 * j + l) * e i * v j * p l
      = ∑ m ∈ range 25, (∑ i ∈ range 6, c i m * e i) * (v (m / 5) * p (m % 5)) := by
  have h := sum_grid fun j l => (∑ i ∈ range 6, c i (5 * j + l) * e i) * (v j * p l)
  simp only [Nat.div_add_mod] at h
  rw [h, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem gridSum_scaled (P : ℕ) (a : ℕ → ℕ → ℕ) (e v p : ℕ → ℕ) :
    ((gridSum a e v p : ℕ) : ℝ) / 2 ^ (4 * P)
      = ∑ m ∈ range 25, (∑ i ∈ range 6, scaled P (a i m) * scaled P (e i))
        * (scaled P (v (m / 5)) * scaled P (p (m % 5))) := by
  unfold gridSum scaled
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul, sum_mul, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [show 4 * P = P + P + P + P by ring, pow_add, pow_add, pow_add]
  field_simp

theorem readDigit_bounds {P W X i n : ℕ} (h : lane W X i = n) :
    scaled P (readDigit P W X i) ≤ (n : ℝ) / 2 ^ (4 * P) ∧
      (n : ℝ) / 2 ^ (4 * P) ≤ scaled P (Nat.succ (readDigit P W X i)) := by
  have h1 := shift_bounds n (3 * P)
  have h2 : readDigit P W X i = Nat.shiftRight n (3 * P) := by rw [← h]; rfl
  have h3 : (n : ℝ) / 2 ^ (4 * P) = (n : ℝ) / 2 ^ (3 * P) / 2 ^ P := by
    rw [div_div, ← pow_add]
    congr 2
    ring
  rw [h2, h3]
  refine ⟨div_le_div_of_nonneg_right h1.1 (two_pos P).le,
    div_le_div_of_nonneg_right ?_ (two_pos P).le⟩
  rw [Nat.cast_succ]
  exact h1.2.le

theorem grid_mono {a a' : ℕ → ℕ → ℝ} {e e' v v' p p' : ℕ → ℝ}
    (ha : ∀ i < 6, ∀ m < 25, 0 ≤ a i m ∧ a i m ≤ a' i m) (he : ∀ i < 6, 0 ≤ e i ∧ e i ≤ e' i)
    (hv : ∀ j < 5, 0 ≤ v j ∧ v j ≤ v' j) (hp : ∀ l < 5, 0 ≤ p l ∧ p l ≤ p' l) :
    ∑ m ∈ range 25, (∑ i ∈ range 6, a i m * e i) * (v (m / 5) * p (m % 5))
      ≤ ∑ m ∈ range 25, (∑ i ∈ range 6, a' i m * e' i) * (v' (m / 5) * p' (m % 5)) := by
  refine sum_le_sum fun m hm => ?_
  have hm := mem_range.mp hm
  obtain ⟨v1, v2⟩ := hv (m / 5) (by omega)
  obtain ⟨p1, p2⟩ := hp (m % 5) (by omega)
  have h1 : ∀ i ∈ range 6, 0 ≤ a i m * e i ∧ a i m * e i ≤ a' i m * e' i := fun i hi => by
    obtain ⟨a1, a2⟩ := ha i (mem_range.mp hi) m hm
    obtain ⟨e1, e2⟩ := he i (mem_range.mp hi)
    exact ⟨mul_nonneg a1 e1, mul_le_mul a2 e2 e1 (a1.trans a2)⟩
  exact mul_le_mul (sum_le_sum fun i hi => (h1 i hi).2) (mul_le_mul v2 p2 p1 (v1.trans v2))
    (mul_nonneg v1 p1) (sum_nonneg fun i hi => (h1 i hi).1.trans (h1 i hi).2)

theorem lo_le_hi {P : ℕ} {s : Span} {x : ℝ} (h : s.Holds P x) : s.lo ≤ s.hi := by
  have := (div_le_div_iff_of_pos_right (two_pos P)).mp (h.lower.trans h.upper)
  exact_mod_cast this

theorem scaled_nonneg (P n : ℕ) : 0 ≤ scaled P n := div_nonneg (Nat.cast_nonneg n) (two_pos P).le

/-- **The two sums over the table.** The row `i` contains the coefficients `c i` of the first sum
in its digits `0` to `24` and the coefficients `c' i` of the second sum in its digits `25` to `49`.
Unless the computation fails, it gives enclosures of both sums. -/
theorem contract_yields {P W : ℕ} {rows : List Row} {E V u : List Span} (h₁ : rows.length = 6)
    (h₂ : E.length = 6) (h₃ : V.length = 5) (h₄ : u.length = 5) {c c' : ℕ → ℕ → ℝ} {e v p : ℕ → ℝ}
    (hrows : ∀ i < 6, ∃ r r' : Row, r.Holds P W (c i) ∧ r'.Holds P W (c' i) ∧
      rows.getD i ⟨0, 0⟩ = ⟨r.lo + r'.lo * 2 ^ (25 * W), r.hi + r'.hi * 2 ^ (25 * W)⟩)
    (hE : ∀ i < 6, (E.getD i ⟨0, 0⟩).Holds P (e i))
    (hV : ∀ j < 5, (V.getD j ⟨0, 0⟩).Holds P (v j))
    (hu : ∀ l < 5, (u.getD l ⟨0, 0⟩).Holds P (p l)) :
    Yields (fun s : Span × Span =>
      s.1.Holds P (∑ i ∈ range 6, ∑ j ∈ range 5, ∑ l ∈ range 5,
        c i (5 * j + l) * e i * v j * p l) ∧
      s.2.Holds P (∑ i ∈ range 6, ∑ j ∈ range 5, ∑ l ∈ range 5,
        c' i (5 * j + l) * e i * v j * p l)) (contract P W rows E V u) := fun k hk => by
  obtain ⟨g, hk⟩ := guard_ne hk
  rw [Bool.and_eq_true] at g
  have g1 : 4 * P + 64 ≤ W := Nat.le_of_ble_eq_true g.1
  have g2 : upperSum E + (upperSum V + upperSum u) ≤ 2 ^ (P + 16) := Nat.le_of_ble_eq_true g.2
  have g3 := upperSum_eq E
  have g4 := upperSum_eq V
  have g5 := upperSum_eq u
  rw [h₂] at g3
  rw [h₃] at g4
  rw [h₄] at g5
  have hrows' : ∀ i, ∃ a b a' b' : ℕ → ℕ, i < 6 →
      (rows.getD i ⟨0, 0⟩).lo = packFun W (fun m => a (24 - m)) 25
        + packFun W (fun m => a' (24 - m)) 25 * 2 ^ (25 * W) ∧
      (rows.getD i ⟨0, 0⟩).hi = packFun W (fun m => b (24 - m)) 25
        + packFun W (fun m => b' (24 - m)) 25 * 2 ^ (25 * W) ∧
      (∀ m < 25, a m ≤ 2 ^ (P + 1) ∧ b m ≤ 2 ^ (P + 1) ∧ (⟨a m, b m⟩ : Span).Holds P (c i m)) ∧
      (∀ m < 25, a' m ≤ 2 ^ (P + 1) ∧ b' m ≤ 2 ^ (P + 1) ∧
        (⟨a' m, b' m⟩ : Span).Holds P (c' i m)) := by
    intro i
    by_cases hi : i < 6
    · obtain ⟨r, r', ⟨a, b, x1, x2, x3⟩, ⟨a', b', y1, y2, y3⟩, h⟩ := hrows i hi
      unfold Packed at x1 x2 y1 y2
      refine ⟨a, b, a', b', fun _ => ⟨?_, ?_, x3, y3⟩⟩
      · rw [h, ← x1, ← y1]
      · rw [h, ← x2, ← y2]
    · exact ⟨0, 0, 0, 0, fun h => absurd h hi⟩
  choose a b a' b' H using hrows'
  have eu : ∑ i ∈ range 6, (E.getD i ⟨0, 0⟩).hi ≤ 2 ^ (P + 16) := by omega
  have el : ∑ i ∈ range 6, (E.getD i ⟨0, 0⟩).lo ≤ 2 ^ (P + 16) :=
    (sum_le_sum fun i hi => lo_le_hi (hE i (mem_range.mp hi))).trans eu
  have vu : ∀ j < 5, (V.getD j ⟨0, 0⟩).hi ≤ 2 ^ (P + 16) := fun j hj => by
    have := single_le_sum (f := fun j => (V.getD j ⟨0, 0⟩).hi) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hj)
    omega
  have pu : ∀ l < 5, (u.getD l ⟨0, 0⟩).hi ≤ 2 ^ (P + 16) := fun l hl => by
    have := single_le_sum (f := fun l => (u.getD l ⟨0, 0⟩).hi) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hl)
    omega
  have low := lane_sums g1 (fun i hi m hm => ((H i hi).2.2.1 m hm).1)
    (fun i hi m hm => ((H i hi).2.2.2 m hm).1) el (fun j hj => (lo_le_hi (hV j hj)).trans (vu j hj))
    (fun l hl => (lo_le_hi (hu l hl)).trans (pu l hl))
  have upp := lane_sums g1 (fun i hi m hm => ((H i hi).2.2.1 m hm).2.1)
    (fun i hi m hm => ((H i hi).2.2.2 m hm).2.1) eu vu pu
  rw [← endProduct_eq (f := Row.lo) (g := Span.lo) rfl h₁ h₂ h₃ h₄ fun i hi => (H i hi).1] at low
  rw [← endProduct_eq (f := Row.hi) (g := Span.hi) rfl h₁ h₂ h₃ h₄ fun i hi => (H i hi).2.1] at upp
  refine ⟨_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hk.trans ((force_eq _ _).trans ((force_eq _ _).trans
    ((bind_eq _ _).trans (bind_eq _ _))))⟩
  · refine (readDigit_bounds low.1).1.trans ?_
    rw [gridSum_scaled, tripleSum_eq]
    exact grid_mono (fun i hi m hm => ⟨scaled_nonneg _ _, ((H i hi).2.2.1 m hm).2.2.lower⟩)
      (fun i hi => ⟨scaled_nonneg _ _, (hE i hi).lower⟩)
      (fun j hj => ⟨scaled_nonneg _ _, (hV j hj).lower⟩)
      (fun l hl => ⟨scaled_nonneg _ _, (hu l hl).lower⟩)
  · refine le_trans ?_ (readDigit_bounds upp.1).2
    rw [gridSum_scaled, tripleSum_eq]
    exact grid_mono (fun i hi m hm => ⟨((H i hi).2.2.1 m hm).2.2.nonneg,
        ((H i hi).2.2.1 m hm).2.2.upper⟩)
      (fun i hi => ⟨(hE i hi).nonneg, (hE i hi).upper⟩)
      (fun j hj => ⟨(hV j hj).nonneg, (hV j hj).upper⟩)
      (fun l hl => ⟨(hu l hl).nonneg, (hu l hl).upper⟩)
  · refine (readDigit_bounds low.2).1.trans ?_
    rw [gridSum_scaled, tripleSum_eq]
    exact grid_mono (fun i hi m hm => ⟨scaled_nonneg _ _, ((H i hi).2.2.2 m hm).2.2.lower⟩)
      (fun i hi => ⟨scaled_nonneg _ _, (hE i hi).lower⟩)
      (fun j hj => ⟨scaled_nonneg _ _, (hV j hj).lower⟩)
      (fun l hl => ⟨scaled_nonneg _ _, (hu l hl).lower⟩)
  · refine le_trans ?_ (readDigit_bounds upp.2).2
    rw [gridSum_scaled, tripleSum_eq]
    exact grid_mono (fun i hi m hm => ⟨((H i hi).2.2.2 m hm).2.2.nonneg,
        ((H i hi).2.2.2 m hm).2.2.upper⟩)
      (fun i hi => ⟨(hE i hi).nonneg, (hE i hi).upper⟩)
      (fun j hj => ⟨(hV j hj).nonneg, (hV j hj).upper⟩)
      (fun l hl => ⟨(hu l hl).nonneg, (hu l hl).upper⟩)

end QED.FourLoop.SetFourA.Num.NodeContract
end
