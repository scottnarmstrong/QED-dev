/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalConstants
public import QED.FourLoop.SetFourA.Num.NodeParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The factors of the electron line at one node

* `sideParts` computes the numbers of one photon (`Side`) from the scale and from the ratio of its
  length to the middle one;
* `angleRow` computes one of the three scaled angle terms, `electronPart` with the index `3 + i`.

All lengths are divided by `unit`, so with `u = unit` the number `4` under the root becomes
`4 / u ^ 2`. This is the only place where the upper and the lower form differ (`shiftSpan`).

For a small quotient `x` the angle is not computed as `arctan x`, because it is multiplied by large
factors. Then `arctan x / x` is computed, and the large factors cancel:
`sin α * (2 (a b) ^ 2 / (r √δ)) = a b` for the two sides `a`, `b` at the angle `α`.

The two functions are written with single numbers and not with the operations of `Span`, because
the kernel then needs less time. The lemmas before them give the enclosures. For the same reason
all names in them are introduced by `letI`, which inserts the value: the kernel evaluates equal
expressions once, and it does not copy the rest of the function for every name.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeSide
open Eval NodeSpan NodeParts NodeForm

/-- `pick b then x else y` is a case distinction which the kernel reduces in one step. -/
local notation "pick " b:max " then " x " else " y => @Bool.rec (fun _ => ℕ) y x b

theorem pick_ne {b : Bool} {n : ℕ} (h : (pick b then n else 0) ≠ 0) :
    b = true ∧ (pick b then n else 0) = n := by
  cases b
  · exact absurd rfl h
  · exact ⟨rfl, rfl⟩

/-! ### The scale -/

/-- The number `4 / unit ^ 2`. -/
def shiftSpan (P : ℕ) (S : Scale) : Span :=
  bif S.up then S.square.times 4 else (Span.one P).times 4

/-- The number `4 exp (2 x) / unit ^ 2`. -/
def risenSpan (P : ℕ) (S : Scale) : Span :=
  bif S.up then (Span.one P).times 4 else S.square.times 4

theorem unit_pos (up : Bool) (x : ℝ) : 0 < unit up x := by
  cases up
  · exact one_pos
  · exact Real.exp_pos x

theorem exp_double (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [← Real.exp_nat_mul]
  norm_num

theorem exp_neg_double (x : ℝ) : Real.exp (-2 * x) = 1 / Real.exp x ^ 2 := by
  rw [← exp_double, one_div, ← Real.exp_neg]
  congr 1
  ring

variable {P : ℕ} {S : Scale} {x : ℝ}

theorem shiftSpan_holds (h : S.Holds P x) : (shiftSpan P S).Holds P (4 / unit S.up x ^ 2) := by
  have hs := h.square
  unfold shiftSpan unit
  cases hu : S.up
  · simpa using (Span.one_holds P).times 4
  · rw [hu] at hs
    have hs := hs.times 4
    rw [ite_eq_left rfl, exp_neg_double] at hs
    simpa [div_eq_mul_inv] using hs

theorem risenSpan_holds (h : S.Holds P x) :
    (risenSpan P S).Holds P (4 * Real.exp x ^ 2 / unit S.up x ^ 2) := by
  have hs := h.square
  have hx := (Real.exp_pos x).ne'
  unfold risenSpan unit
  cases hu : S.up
  · rw [hu] at hs
    have hs := hs.times 4
    rw [ite_eq_right Bool.false_ne_true, exp_double] at hs
    simpa using hs
  · have e : 4 * Real.exp x ^ 2 / Real.exp x ^ 2 = 4 := by field_simp
    simpa [e] using (Span.one_holds P).times 4

/-! ### One photon -/

/-- The number `1026 log 2`, from the table. -/
def logTwoSpan (T : Table) : Span :=
  ⟨Nat.sub (Nat.shiftRight (Nat.mul 1026 T.logTwo) 24) 1,
    Nat.add (Nat.shiftRight (Nat.mul 1026 T.logTwo) 24) 2⟩

theorem logTwoSpan_holds {T : Table} (hT : T.Valid) :
    (logTwoSpan T).Holds T.bits (1026 * Real.log 2) := by
  have hD := two_pos T.bits
  have h : |((1026 * T.logTwo : ℕ) : ℝ) - 2 ^ (T.bits + 24) * (1026 * Real.log 2)| ≤ 2101248 := by
    have h₀ := abs_le.mp hT.logTwo
    push_cast
    rw [abs_le]
    constructor <;> linarith [h₀.1, h₀.2]
  obtain ⟨h₁, h₂⟩ := fine_shift h (by norm_num)
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  change Within T.bits (Nat.shiftRight (1026 * T.logTwo) 24 - 1)
    (Nat.shiftRight (1026 * T.logTwo) 24 + 2) _
  generalize Nat.shiftRight (1026 * T.logTwo) 24 = n at *
  constructor
  · refine scaled_le ?_
    rcases Nat.eq_zero_or_pos n with h₃ | h₃
    · rw [h₃]
      push_cast
      positivity
    · rw [Nat.cast_sub h₃]
      push_cast
      linarith
  · refine le_scaled ?_
    push_cast
    linarith

theorem root_two_le (Q : ℝ) : 2 ≤ √(Q ^ 2 + 4) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg Q])

theorem double_eq (up : Bool) (x : ℝ) :
    (if up then 2 * x else 0) = 2 * Real.log (unit up x) := by
  cases up <;> simp [unit]

theorem length_eq (up : Bool) (x : ℝ) :
    (if up then 1 else Real.exp x) = Real.exp x / unit up x := by
  cases up
  · simp [unit]
  · simp [unit, (Real.exp_pos x).ne']

/-- The logarithm of `decay Q` from the sum of the length and the root. -/
theorem log_decay {Q u : ℝ} (hQ : 0 < Q) (hu : 0 < u) : 2 * (512 * Real.log 2 +
    Real.log ((Q + √(Q ^ 2 + 4)) / u)) + 2 * Real.log u - 1026 * Real.log 2 =
      -Real.log (decay Q ^ 2) := by
  have hA : 0 < Q + √(Q ^ 2 + 4) := by linarith [root_two_le Q]
  rw [decay, Real.log_pow, Real.log_div two_ne_zero hA.ne', Real.log_div hA.ne' hu.ne']
  push_cast
  ring

theorem log_decay_nonneg {Q : ℝ} (hQ : 0 < Q) : 0 ≤ -Real.log (decay Q ^ 2) := by
  have hA : 2 ≤ Q + √(Q ^ 2 + 4) := by linarith [root_two_le Q]
  have h : decay Q ≤ 1 := (div_le_one (by linarith)).mpr hA
  have h₀ : 0 ≤ decay Q := div_nonneg zero_le_two (by linarith)
  exact neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) (pow_le_one₀ h₀ h))

/-- An enclosure of `x y / z` with one division. -/
theorem quotient_holds {s t q : Span} {x y z : ℝ} (hs : s.Holds P x) (ht : t.Holds P y)
    (hq : q.Holds P z) (h : 0 < q.lo) :
    Span.Holds P ⟨Nat.div (Nat.mul s.lo t.lo) q.hi, Nat.add (Nat.div (Nat.mul s.hi t.hi) q.lo) 1⟩
      (x * y / z) := by
  have hz : 0 < z := (scaled_pos h).trans_le hq.lower
  have hi : 0 < q.hi := by
    by_contra h₀
    have e : q.hi = 0 := by omega
    have := hz.trans_le hq.upper
    simp [e, scaled] at this
  have e (a b c : ℕ) : scaled P a * scaled P b / scaled P c = ((a * b : ℕ) : ℝ) / c / 2 ^ P := by
    have := two_pos P
    unfold scaled
    push_cast
    field_simp
  constructor
  · refine le_trans ?_ (div_le_div₀ (mul_nonneg hs.nonneg ht.nonneg)
      (mul_le_mul hs.lower ht.lower (scaled_nonneg _ _) hs.nonneg) hz hq.upper)
    rw [e]
    exact div_le_div_of_nonneg_right (div_bounds (s.lo * t.lo) hi).1 (two_pos P).le
  · refine (div_le_div₀ (mul_nonneg (scaled_nonneg _ _) (scaled_nonneg _ _))
      (mul_le_mul hs.upper ht.upper ht.nonneg (scaled_nonneg _ _)) (scaled_pos h)
        hq.lower).trans ?_
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (two_pos P).le
    refine (div_bounds (s.hi * t.hi) h).2.le.trans (le_of_eq ?_)
    change _ = ((Nat.div (s.hi * t.hi) q.lo + 1 : ℕ) : ℝ)
    push_cast
    rfl

/-- The square root from one evaluation at the lower end. -/
theorem root_holds {s : Span} (hs : s.Holds P x) (e : ℕ) (h : 0 < rootWith P e s.lo) :
    Span.Holds P ⟨rootWith P e s.lo, Nat.add (Nat.add (rootWith P e s.lo) 5)
      (Nat.div (Nat.shiftLeft (Nat.sub s.hi s.lo) P) (Nat.mul 2 (rootWith P e s.lo)))⟩ √x := by
  have hD := two_pos P
  have hw := rootWith_within P e s.lo
  generalize rootWith P e s.lo = q at *
  have hq := scaled_pos (P := P) h
  have ha : 0 < √(scaled P s.lo) := hq.trans_le hw.lower
  have hab : √(scaled P s.lo) ≤ √x := Real.sqrt_le_sqrt hs.lower
  have hle : s.lo ≤ s.hi := by
    have := (div_le_div_iff_of_pos_right hD).mp (hs.lower.trans hs.upper)
    exact_mod_cast this
  refine ⟨hw.lower.trans hab, ?_⟩
  have e₁ : √x - √(scaled P s.lo) ≤ scaled P (s.hi - s.lo) / (2 * scaled P q) := by
    have h₁ : (√x - √(scaled P s.lo)) * (√x + √(scaled P s.lo)) = x - scaled P s.lo := by
      have h₂ := Real.sq_sqrt hs.nonneg
      have h₃ := Real.sq_sqrt (scaled_nonneg P s.lo)
      linear_combination h₂ - h₃
    have h₄ : x - scaled P s.lo ≤ scaled P (s.hi - s.lo) := by
      have h₅ : scaled P (s.hi - s.lo) = scaled P s.hi - scaled P s.lo := by
        rw [eq_sub_iff_add_eq, ← scaled_add, Nat.sub_add_cancel hle]
      linarith [hs.upper]
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₄
    rw [← h₁]
    exact mul_le_mul_of_nonneg_left (by linarith [hw.lower]) (sub_nonneg.mpr hab)
  have e₂ : scaled P (s.hi - s.lo) / (2 * scaled P q) ≤
      scaled P (Nat.div (Nat.shiftLeft (s.hi - s.lo) P) (2 * q) + 1) := by
    have h₆ := (div_bounds (Nat.shiftLeft (s.hi - s.lo) P) (Nat.mul_pos Nat.two_pos h)).2.le
    have h₇ : scaled P (s.hi - s.lo) / (2 * scaled P q) =
        ((Nat.shiftLeft (s.hi - s.lo) P : ℕ) : ℝ) / ((2 * q : ℕ) : ℝ) / 2 ^ P := by
      have : (0 : ℝ) < q := by exact_mod_cast h
      rw [left_eq]
      unfold scaled
      push_cast
      field_simp
    rw [h₇]
    refine div_le_div_of_nonneg_right (h₆.trans (le_of_eq ?_)) hD.le
    push_cast
    rfl
  have e₃ : scaled P (q + 5 + Nat.div (Nat.shiftLeft (s.hi - s.lo) P) (2 * q)) =
      scaled P (q + 4) + scaled P (Nat.div (Nat.shiftLeft (s.hi - s.lo) P) (2 * q) + 1) := by
    rw [← scaled_add]
    congr 1
    omega
  change √x ≤ scaled P (q + 5 + Nat.div (Nat.shiftLeft (s.hi - s.lo) P) (2 * q))
  linarith [hw.upper]

/-- A computation which hands on one enclosure for every continuation. -/
theorem holds_of_gives {y : ℝ} {t : Span} {c : (Span → ℕ) → ℕ} (h : Gives P y c)
    (hc : ∀ k, c k = k t) : t.Holds P y := by
  classical
  obtain ⟨s, hs, e⟩ := h (fun s => if s = t then 1 else 0) (by rw [hc]; simp)
  rw [hc] at e
  have : s = t := by
    by_contra hne
    simp [hne] at e
  exact this ▸ hs

/-- The enclosure of `logarithm`. -/
theorem logarithm_holds {T : Table} (hT : T.Valid) (hb : T.bits ≤ 512) {s : Span}
    (h : s.Holds T.bits x) (h₁ : 1 ≤ s.lo) (h₂ : Nat.shiftRight s.lo (T.bits + 512) ≤ 1) :
    Span.Holds T.bits ⟨Nat.sub (logShifted T s.lo) 10, Nat.add (Nat.add (logShifted T s.lo) 10)
      (quoUp T.bits (Nat.sub s.hi s.lo) s.lo)⟩ (512 * Real.log 2 + Real.log x) :=
  holds_of_gives (logarithm_gives hT h) fun k => by
    unfold logarithm
    have e₁ : Nat.ble 1 s.lo = true := Nat.ble_eq_true_of_le h₁
    have e₂ : Nat.ble T.bits 512 = true := Nat.ble_eq_true_of_le hb
    have e₃ : Nat.ble (Nat.shiftRight s.lo (Nat.add T.bits 512)) 1 = true :=
      Nat.ble_eq_true_of_le h₂
    rw [e₁, e₂, e₃, force_eq, bind_eq]
    rfl

/-- The enclosure of `arctangent`. -/
theorem arctangent_holds {T : Table} (hT : T.Valid) {n d : Span} {x y : ℝ}
    (h : n.Holds T.bits x) (h' : d.Holds T.bits y) (h₁ : 1 ≤ d.lo) :
    Span.Holds T.bits ⟨Nat.sub (arctanQuot T n.lo d.hi) 6, Nat.add (Nat.add
      (arctanQuot T n.lo d.hi) 6) (Nat.sub (quoUp T.bits n.hi d.lo) (quoDown T.bits n.lo d.hi))⟩
        (Real.arctan (x / y)) :=
  holds_of_gives (arctangent_gives hT h h') fun k => by
    unfold arctangent
    rw [Nat.ble_eq_true_of_le h₁, force_eq, bind_eq]
    rfl

/-- The last three steps of the bisection in `halfExponent`. -/
def bisectLast (P R a : ℕ) : ℕ :=
  letI b := pick (Nat.beq (Nat.shiftRight R (Nat.sub P (Nat.add a 8))) 0) then Nat.add a 8 else a
  letI c := pick (Nat.beq (Nat.shiftRight R (Nat.sub P (Nat.add b 4))) 0) then Nat.add b 4 else b
  pick (Nat.beq (Nat.shiftRight R (Nat.sub P (Nat.add c 2))) 0) then
    Nat.sub P (Nat.add (Nat.shiftRight c 1) 2) else Nat.sub P (Nat.add (Nat.shiftRight c 1) 1)

/-- One step before them, for `2 ^ (P - a - 32) ≤ R < 2 ^ (P - a)`. -/
def bisectNear (P R a : ℕ) : ℕ :=
  bisectLast P R (pick (Nat.beq (Nat.shiftRight R (Nat.sub P (Nat.add a 16))) 0) then Nat.add a 16
    else a)

/-- Three steps before them, for `2 ^ (P - a - 128) ≤ R < 2 ^ (P - a)`. -/
def bisectFar (P R a : ℕ) : ℕ :=
  letI b := pick (Nat.beq (Nat.shiftRight R (Nat.sub P (Nat.add a 64))) 0) then Nat.add a 64 else a
  bisectNear P R (pick (Nat.beq (Nat.shiftRight R (Nat.sub P (Nat.add b 32))) 0) then Nat.add b 32
    else b)

/-- The case `R < 2 ^ P` of `halfExponent`. -/
def bisectExponent (P R : ℕ) : ℕ :=
  pick (Nat.beq (Nat.shiftRight R (Nat.sub P 32)) 0) then
    (pick (Nat.beq (Nat.shiftRight R (Nat.sub P 160)) 0) then
      Nat.shiftRight (Nat.add (binaryExponent R) P) 1 else bisectFar P R 32)
  else bisectNear P R 0

/-- Half the binary logarithm of `2 ^ P * R`. The usual values are tested first. This is only a
proposal for `rootWith`, and nothing is claimed about it. -/
def halfExponent (P R : ℕ) : ℕ :=
  pick (Nat.beq (Nat.shiftRight R P) 0) then bisectExponent P R
  else (pick (Nat.beq (Nat.shiftRight R (Nat.add P 2)) 0) then P else Nat.add P 1)

/-- **The numbers of one photon** with the length `exp x * d`. The names are those of `Side`: `p`
is the length, `q` the root, `A` the sum, `l` the logarithm. -/
def sideParts (C : Constants) (S : Scale) (d : Span) (k : Side → ℕ) : ℕ :=
  letI P := C.bits
  letI t₀ := (shiftSpan P S).lo
  letI t₁ := (shiftSpan P S).hi
  letI p₀ := Nat.shiftRight (Nat.mul S.length.lo d.lo) P
  letI p₁ := Nat.add (Nat.shiftRight (Nat.mul S.length.hi d.hi) P) 1
  letI R₀ := Nat.add (Nat.shiftRight (Nat.mul p₀ p₀) P) t₀
  letI R₁ := Nat.add (Nat.add (Nat.shiftRight (Nat.mul p₁ p₁) P) 1) t₁
  letI e := halfExponent P R₀
  letI q₀ := rootWith P e R₀
  letI q₁ := Nat.add (Nat.add q₀ 5)
    (Nat.div (Nat.shiftLeft (Nat.sub R₁ R₀) P) (Nat.mul 2 q₀))
  letI A₀ := Nat.add p₀ q₀
  letI A₁ := Nat.add p₁ q₁
  letI B₀ := Nat.shiftRight (Nat.mul A₀ A₀) P
  pick (Nat.ble 1 (Nat.mul (Nat.mul q₀ B₀)
    (Nat.sub 1 (Nat.shiftRight A₀ (Nat.add P 8))))) then
  letI L := logWith C.table (pick (Nat.beq (Nat.shiftRight A₀ (Nat.add e 1)) 0) then e
    else Nat.add e 1) A₀
  letI c := Nat.shiftRight (Nat.mul 1026 C.table.logTwo) 24
  letI l₀ := Nat.sub (Nat.add (Nat.mul 2 (Nat.sub L 10)) S.double.lo) (Nat.add c 2)
  letI l₁ := Nat.sub (Nat.add (Nat.mul 2 (Nat.add (Nat.add L 10)
    (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub A₁ A₀) P) A₀) 1))) S.double.hi)
      (Nat.sub c 1)
  letI v₀ := Nat.div (Nat.shiftLeft t₀ P) (Nat.add (Nat.shiftRight (Nat.mul A₁ A₁) P) 1)
  letI v₁ := Nat.add (Nat.div (Nat.shiftLeft t₁ P) B₀) 1
  letI e₀ := Nat.div (Nat.shiftLeft (Nat.mul 4 p₀) P) A₁
  letI e₁ := Nat.add (Nat.div (Nat.shiftLeft (Nat.mul 4 p₁) P) A₀) 1
  letI g₀ := Nat.div (Nat.mul (Nat.mul 2 l₀) p₀) q₁
  letI g₁ := Nat.add (Nat.div (Nat.mul (Nat.mul 2 l₁) p₁) q₀) 1
  k ⟨⟨p₀, p₁⟩, ⟨q₀, q₁⟩, ⟨A₀, A₁⟩, ⟨l₀, l₁⟩, ⟨v₀, v₁⟩, ⟨e₀, e₁⟩, ⟨g₀, g₁⟩⟩
  else 0

/-- **The numbers of one photon.** -/
theorem sideParts_yields {C : Constants} (hC : C.Valid) (hS : S.Holds C.bits x) {d : Span}
    {d' : ℝ} (hd' : 0 < d') (hd : d.Holds C.bits d') :
    Yields (fun s => s.Holds C.bits S.up x (Real.exp x * d')) (sideParts C S d) := fun k hk => by
  have hu := unit_pos S.up x
  have hQ : 0 < Real.exp x * d' := mul_pos (Real.exp_pos x) hd'
  have hp := hS.length.mul hd
  rw [length_eq, div_mul_eq_mul_div] at hp
  change Span.Holds C.bits ⟨Nat.shiftRight (Nat.mul S.length.lo d.lo) C.bits,
    Nat.add (Nat.shiftRight (Nat.mul S.length.hi d.hi) C.bits) 1⟩ _ at hp
  have hn := shiftSpan_holds hS
  have ht := hS.double
  have hc := logTwoSpan_holds hC.table
  have hle := hC.bits_le
  rw [double_eq] at ht
  unfold sideParts at hk ⊢
  generalize Real.exp x * d' = Q at *
  generalize hux : unit S.up x = u at *
  have hR : 0 < √(Q ^ 2 + 4) := by linarith [root_two_le Q]
  have hA : 0 < Q + √(Q ^ 2 + 4) := by linarith
  generalize shiftSpan C.bits S = t at *
  generalize Nat.shiftRight (Nat.mul S.length.lo d.lo) C.bits = p₀ at *
  generalize Nat.add (Nat.shiftRight (Nat.mul S.length.hi d.hi) C.bits) 1 = p₁ at *
  have hR' : Span.Holds C.bits ⟨Nat.add (Nat.shiftRight (Nat.mul p₀ p₀) C.bits) t.lo,
      Nat.add (Nat.add (Nat.shiftRight (Nat.mul p₁ p₁) C.bits) 1) t.hi⟩
        ((Q ^ 2 + 4) / u ^ 2) := by
    have e : (Q ^ 2 + 4) / u ^ 2 = Q / u * (Q / u) + 4 / u ^ 2 := by field_simp
    rw [e]
    exact (hp.mul hp).add hn
  generalize Nat.add (Nat.shiftRight (Nat.mul p₀ p₀) C.bits) t.lo = R₀ at *
  generalize Nat.add (Nat.add (Nat.shiftRight (Nat.mul p₁ p₁) C.bits) 1) t.hi = R₁ at *
  generalize halfExponent C.bits R₀ = e at *
  obtain ⟨hguard, hk'⟩ := pick_ne hk
  have hguard := Nat.pos_iff_ne_zero.mp (Nat.le_of_ble_eq_true hguard)
  obtain ⟨g₀, g₃⟩ := Nat.mul_ne_zero_iff.mp hguard
  obtain ⟨g₁, g₂⟩ := Nat.mul_ne_zero_iff.mp g₀
  have g₁ := Nat.pos_of_ne_zero g₁
  have g₂ := Nat.pos_of_ne_zero g₂
  have g₃ : Nat.shiftRight (Nat.add p₀ (rootWith C.bits e R₀)) (Nat.add C.bits 8) = 0 := by
    by_contra h
    exact g₃ (Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero h))
  rw [hk'] at hk ⊢
  clear hk'
  have hq := root_holds hR' e g₁
  rw [Real.sqrt_div' _ (sq_nonneg u), Real.sqrt_sq hu.le] at hq
  change Span.Holds C.bits ⟨rootWith C.bits e R₀, Nat.add (Nat.add (rootWith C.bits e R₀) 5)
    (Nat.div (Nat.shiftLeft (Nat.sub R₁ R₀) C.bits) (Nat.mul 2 (rootWith C.bits e R₀)))⟩ _ at hq
  generalize Nat.add (Nat.add (rootWith C.bits e R₀) 5)
    (Nat.div (Nat.shiftLeft (Nat.sub R₁ R₀) C.bits) (Nat.mul 2 (rootWith C.bits e R₀))) = q₁ at *
  generalize rootWith C.bits e R₀ = q₀ at *
  have hs : Span.Holds C.bits ⟨Nat.add p₀ q₀, Nat.add p₁ q₁⟩ ((Q + √(Q ^ 2 + 4)) / u) := by
    rw [add_div]
    exact hp.add hq
  generalize Nat.add p₀ q₀ = A₀ at *
  generalize Nat.add p₁ q₁ = A₁ at *
  have hA₀ : 0 < A₀ := by
    rcases Nat.eq_zero_or_pos A₀ with h | h
    · subst h
      simp at g₂
    · exact h
  have hL := logarithm_holds hC.table (by change C.bits ≤ 512; omega) hs hA₀ (by
    rw [shift_eq] at g₃ ⊢
    have h₁ := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp g₃
    rw [Nat.div_eq_of_lt (h₁.trans_le (Nat.pow_le_pow_right Nat.two_pos (by
      change C.bits + 8 ≤ C.bits + 512; omega)))]
    exact zero_le_one)
  rw [logWith_eq] at hk ⊢
  generalize logShifted C.table A₀ = L at *
  have hl : Span.Holds C.bits ⟨Nat.sub (Nat.add (Nat.mul 2 (Nat.sub L 10)) S.double.lo)
      (Nat.add (Nat.shiftRight (Nat.mul 1026 C.table.logTwo) 24) 2),
      Nat.sub (Nat.add (Nat.mul 2 (Nat.add (Nat.add L 10)
        (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub A₁ A₀) C.bits) A₀) 1))) S.double.hi)
          (Nat.sub (Nat.shiftRight (Nat.mul 1026 C.table.logTwo) 24) 1)⟩
        (-Real.log (decay Q ^ 2)) := by
    have e := log_decay hQ hu
    rw [← e]
    refine ((Span.Holds.times hL 2).add ht).sub hc ?_
    have := log_decay_nonneg hQ
    push_cast
    linarith
  generalize Nat.sub (Nat.add (Nat.mul 2 (Nat.sub L 10)) S.double.lo)
      (Nat.add (Nat.shiftRight (Nat.mul 1026 C.table.logTwo) 24) 2) = l₀ at *
  generalize Nat.sub (Nat.add (Nat.mul 2 (Nat.add (Nat.add L 10)
        (Nat.add (Nat.div (Nat.shiftLeft (Nat.sub A₁ A₀) C.bits) A₀) 1))) S.double.hi)
          (Nat.sub (Nat.shiftRight (Nat.mul 1026 C.table.logTwo) 24) 1) = l₁ at *
  have hv := hn.quo (hs.mul hs) g₂
  have he := (hp.times 4).quo hs hA₀
  have hg := quotient_holds (hl.times 2) hp hq g₁
  refine ⟨_, ⟨by rw [hux]; exact hp, by rw [hux]; exact hq, by rw [hux]; exact hs, hl,
    ?_, ?_, ?_⟩, rfl⟩
  · have e₁ : decay Q ^ 2 = 4 / u ^ 2 / ((Q + √(Q ^ 2 + 4)) / u * ((Q + √(Q ^ 2 + 4)) / u)) := by
      rw [decay]
      field_simp
      norm_num
    rw [e₁]
    exact hv
  · have e₁ : 2 * Q * decay Q = ((4 : ℕ) : ℝ) * (Q / u) / ((Q + √(Q ^ 2 + 4)) / u) := by
      rw [decay]
      push_cast
      field_simp
      norm_num
    rw [e₁]
    exact he
  · have e₁ : -4 * Real.log (decay Q) * Q / √(Q ^ 2 + 4) =
        ((2 : ℕ) : ℝ) * -Real.log (decay Q ^ 2) * (Q / u) / (√(Q ^ 2 + 4) / u) := by
      rw [Real.log_pow]
      push_cast
      field_simp
      ring
    rw [e₁]
    exact hg

/-! ### One angle -/

/-- The quotient `arctan x / x` decreases in `x ^ 2`, at most as fast as `x ^ 2` increases. -/
theorem atanTail_bounds {v w : ℝ} (hv : 0 ≤ v) (h : v ≤ w) :
    atanTail w 0 ≤ atanTail v 0 ∧ atanTail v 0 ≤ atanTail w 0 + (w - v) := by
  have iv := atanTail_integrable (by linarith : -(1 / 2) ≤ v) 0
  have iw := atanTail_integrable (by linarith : -(1 / 2) ≤ w) 0
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / (1 + w * t ^ 2) ≤ 1 / (1 + v * t ^ 2) ∧
      1 / (1 + v * t ^ 2) ≤ 1 / (1 + w * t ^ 2) + (w - v) := by
    intro t ht
    have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    have ht₀ := sq_nonneg t
    have h₁ : 1 ≤ 1 + v * t ^ 2 := by nlinarith
    have h₂ : 1 + v * t ^ 2 ≤ 1 + w * t ^ 2 := by nlinarith
    refine ⟨one_div_le_one_div_of_le (by linarith) h₂, ?_⟩
    have e : 1 / (1 + v * t ^ 2) - 1 / (1 + w * t ^ 2) =
        (w - v) * t ^ 2 / ((1 + v * t ^ 2) * (1 + w * t ^ 2)) := by
      have h₃ : 1 + v * t ^ 2 ≠ 0 := by linarith
      have h₄ : 1 + w * t ^ 2 ≠ 0 := by linarith
      rw [div_sub_div _ _ h₃ h₄]
      congr 1
      ring
    have h₅ : (w - v) * t ^ 2 / ((1 + v * t ^ 2) * (1 + w * t ^ 2)) ≤ w - v := by
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith [mul_le_mul_of_nonneg_left ht₂ (sub_nonneg.mpr h),
        mul_le_mul h₁ (h₁.trans h₂) zero_le_one (by linarith)]
    linarith
  unfold atanTail
  constructor
  · refine intervalIntegral.integral_mono_on zero_le_one iw iv fun t ht => ?_
    simpa using (key t ht).1
  · have e : (∫ t in (0 : ℝ)..1, t ^ (2 * 0) / (1 + w * t ^ 2)) + (w - v) =
        ∫ t in (0 : ℝ)..1, (t ^ (2 * 0) / (1 + w * t ^ 2) + (w - v)) := by
      rw [intervalIntegral.integral_add iw intervalIntegrable_const]
      simp
    rw [e]
    refine intervalIntegral.integral_mono_on zero_le_one iv
      (iw.add intervalIntegrable_const) fun t ht => ?_
    simpa using (key t ht).2

theorem atanTail_quotient {x : ℝ} (hx : x ≠ 0) : atanTail (x ^ 2) 0 = Real.arctan x / x := by
  rw [← atanTail_arctan x]
  field_simp

/-- The quotient `arctan x / x` for `x ≤ 1 / 256`: about `P / 16` coefficients suffice. -/
theorem shortSeries_error {P k y : ℕ} (hk : P + 1 ≤ 16 * k) (hy : 65536 * y ≤ 2 ^ P) {x : ℝ}
    (hx : x ≠ 0) (hxy : x ^ 2 = scaled P y) :
    |(arctanSeries P (oddSeriesOf P k) y : ℝ) - 2 ^ P * (Real.arctan x / x)| ≤ 4 := by
  have hD := two_pos P
  have hy' : (65536 : ℝ) * y ≤ 2 ^ P := by exact_mod_cast hy
  have hW : (y : ℝ) = 2 ^ P * x ^ 2 := by
    rw [hxy, scaled]
    field_simp
  have hw : -(1 / 2) ≤ x ^ 2 := by linarith [sq_nonneg x]
  have h := oddSeriesOf_error true (P := P) (W := y) (k := k) (x := x ^ 2) (δ := 0)
    (ρ := 1 / 65536) (K := 3) (by omega) (by simpa [signOf] using hw)
    (by rw [hW, sub_self, abs_zero]) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  simp only [signOf, Bool.cond_true, one_mul] at h
  have hcut : (1 / 65536 : ℝ) ^ k * (2 ^ P * 2) ≤ 1 := by
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one,
      ← pow_succ, show (65536 : ℝ) = 2 ^ 16 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hk
  rw [← atanTail_quotient hx]
  exact h.trans (by linarith)

/-- The number `arctan x / x` for `x ^ 2 = y ≤ 1 / 16`; the short series is used for
`y ≤ 1 / 65536`. -/
def seriesValue (C : Constants) (P y : ℕ) : ℕ :=
  pick (Nat.ble (Nat.mul 65536 y) (Nat.pow 2 P)) then arctanSeries P C.table.terms y
  else arctanSeries P C.angleTerms y

theorem seriesValue_error {C : Constants} (hC : C.Valid) {y : ℕ} (hy : 16 * y ≤ 2 ^ C.bits)
    {x : ℝ} (hx : x ≠ 0) (hxy : x ^ 2 = scaled C.bits y) :
    |(seriesValue C C.bits y : ℝ) - 2 ^ C.bits * (Real.arctan x / x)| ≤ 4 := by
  unfold seriesValue
  cases h : Nat.ble (Nat.mul 65536 y) (Nat.pow 2 C.bits)
  · exact hC.arctanSeries hy hx hxy
  · rw [hC.table.terms]
    exact shortSeries_error (termCount_le _) (Nat.le_of_ble_eq_true h) hx hxy

/-- **The quotient `arctan y / y` for a small number `y`**, from one evaluation of the series. -/
theorem series_holds {C : Constants} (hC : C.Valid) {X : Span} {y : ℝ}
    (hX : X.Holds C.bits y) (hy : 0 < y) (hs : 16 * mulUp C.bits X.hi X.hi ≤ 2 ^ C.bits) :
    Span.Holds C.bits ⟨Nat.sub (seriesValue C C.bits (mulUp C.bits X.hi X.hi)) 4,
      Nat.add (Nat.add (seriesValue C C.bits (mulUp C.bits X.hi X.hi)) 4)
        (Nat.sub (mulUp C.bits X.hi X.hi) (mulDown C.bits X.lo X.lo))⟩ (Real.arctan y / y) := by
  have hD := two_pos C.bits
  have h₁ : scaled C.bits (mulDown C.bits X.lo X.lo) ≤ y ^ 2 := by
    rw [sq]
    exact (hX.mul hX).lower
  have h₂ : y ^ 2 ≤ scaled C.bits (mulUp C.bits X.hi X.hi) := by
    rw [sq]
    exact (hX.mul hX).upper
  generalize mulDown C.bits X.lo X.lo = m at *
  generalize mulUp C.bits X.hi X.hi = n at *
  have hy₂ : 0 < y ^ 2 := by positivity
  have hr₀ : √(scaled C.bits n) ≠ 0 := (Real.sqrt_pos.mpr (hy₂.trans_le h₂)).ne'
  have hr : √(scaled C.bits n) ^ 2 = scaled C.bits n := Real.sq_sqrt (scaled_nonneg _ _)
  have err := abs_le.mp (seriesValue_error hC hs hr₀ hr)
  rw [← atanTail_quotient hr₀, hr] at err
  obtain ⟨b₁, b₂⟩ := atanTail_bounds hy₂.le h₂
  have hmn : m ≤ n := by
    have := (div_le_div_iff_of_pos_right hD).mp (h₁.trans h₂)
    exact_mod_cast this
  have e : scaled C.bits (n - m) = scaled C.bits n - scaled C.bits m := by
    rw [eq_sub_iff_add_eq, ← scaled_add, Nat.sub_add_cancel hmn]
  rw [← atanTail_quotient hy.ne']
  generalize seriesValue C C.bits n = V at *
  constructor
  · change scaled C.bits (V - 4) ≤ _
    refine le_trans ?_ b₁
    rcases Nat.le_total V 4 with h₆ | h₆
    · rw [Nat.sub_eq_zero_of_le h₆]
      have := atanTail_nonneg (by linarith [scaled_nonneg C.bits n] :
        -(1 / 2) ≤ scaled C.bits n) 0
      simpa [scaled] using this
    · refine scaled_le ?_
      rw [Nat.cast_sub h₆]
      push_cast
      linarith [err.2]
  · change _ ≤ scaled C.bits (V + 4 + (n - m))
    rw [scaled_add, e]
    have h₇ : atanTail (scaled C.bits n) 0 ≤ scaled C.bits (V + 4) := by
      refine le_scaled ?_
      push_cast
      linarith [err.1]
    linarith

theorem ratioLen_pos {r w : ℝ} (hr : r ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1) (i : Fin 3) :
    0 < ratioLen r w i := by
  have h₀ := hr.1
  have h₂ : 0 < 1 + r * w := by nlinarith [mul_pos hr.1 hw.1]
  fin_cases i
  exacts [h₀, one_pos, h₂]

/-- The sine of an angle from the area of the triangle. -/
theorem sine_eq {r w : ℝ} (hr : r ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1) (i : Fin 3) :
    1 - shapeCos r w i ^ 2 =
      (r * √(areaFactor r w) / (2 * (ratioLen r w (i + 1) * ratioLen r w (i + 2)))) ^ 2 := by
  have hj := ratioLen_pos hr hw (i + 1)
  have hk := ratioLen_pos hr hw (i + 2)
  rw [div_pow, mul_pow r, Real.sq_sqrt (areaFactor_pos hr hw).le, shapeCos]
  field_simp
  fin_cases i <;> simp [ratioLen, areaFactor] <;> ring

theorem electronPart_angle (x r w : ℝ) (i : Fin 3) : electronPart x r w (Fin.natAdd 3 i) =
    Real.exp x ^ 2 * (2 * (ratioLen r w (i + 1) * ratioLen r w (i + 2)) ^ 2 /
      (r * √(areaFactor r w))) * Real.arctan (decay (sideLen x r w (i + 1)) *
        decay (sideLen x r w (i + 2)) * √(1 - shapeCos r w i ^ 2) /
          (1 + decay (sideLen x r w (i + 1)) * decay (sideLen x r w (i + 2)) *
            shapeCos r w i)) := by
  fin_cases i <;> rfl

theorem decay_bounds {Q : ℝ} (hQ : 0 < Q) : 0 < decay Q ∧ decay Q ≤ 1 := by
  have hA : 2 ≤ Q + √(Q ^ 2 + 4) := by linarith [root_two_le Q]
  exact ⟨div_pos two_pos (by linarith), (div_le_one (by linarith)).mpr hA⟩

/-- `a b y (arctan x / x) / D` for `x = n / D` small: the scaled angle term for a small angle. The
factor `y` is `4` in the upper form and `4 exp (2 x)` in the lower form. -/
def smallRow (C : Constants) (P : ℕ) (S : Scale) (n₀ n₁ D₀ D₁ : ℕ) (d₁ d₂ : Span)
    (k : Span → ℕ) : ℕ :=
  letI X₀ := Nat.div (Nat.shiftLeft n₀ P) D₁
  letI X₁ := Nat.add (Nat.div (Nat.shiftLeft n₁ P) D₀) 1
  letI y := Nat.add (Nat.shiftRight (Nat.mul X₁ X₁) P) 1
  pick (Nat.ble (Nat.mul 16 y) (Nat.pow 2 P)) then
  letI V := seriesValue C P y
  letI N₀ := pick S.up then Nat.mul 4 (Nat.shiftRight (Nat.mul d₁.lo d₂.lo) P)
    else Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.mul 4 S.square.lo) d₁.lo) P)
      d₂.lo) P
  letI N₁ := pick S.up then Nat.mul 4 (Nat.add (Nat.shiftRight (Nat.mul d₁.hi d₂.hi) P) 1)
    else Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul
      (Nat.mul 4 S.square.hi) d₁.hi) P) 1) d₂.hi) P) 1
  letI r₀ := Nat.div (Nat.mul N₀ (Nat.sub V 4)) D₁
  letI r₁ := Nat.add (Nat.div (Nat.mul N₁ (Nat.add (Nat.add V 4)
    (Nat.sub y (Nat.shiftRight (Nat.mul X₀ X₀) P)))) D₀) 1
  k ⟨r₀, r₁⟩
  else 0

/-- `exp (2 x) g arctan (n / D)`: the scaled angle term for an angle which is not small. -/
def largeRow (T : Table) (P : ℕ) (S : Scale) (n₀ n₁ D₀ D₁ : ℕ) (g : Span) (k : Span → ℕ) : ℕ :=
  letI V := arctanQuot T n₀ D₁
  letI V₁ := Nat.add (Nat.add V 6) (Nat.sub (Nat.add (Nat.div (Nat.shiftLeft n₁ P) D₀) 1)
    (Nat.div (Nat.shiftLeft n₀ P) D₁))
  pick S.up then
    pick (Nat.ble 1 S.square.lo) then
    letI r₀ := Nat.div (Nat.mul (Nat.sub V 6) g.lo) S.square.hi
    letI r₁ := Nat.add (Nat.div (Nat.mul V₁ g.hi) S.square.lo) 1
    k ⟨r₀, r₁⟩
    else 0
  else
    letI r₀ := Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.sub V 6) g.lo) P)
      S.square.lo) P
    letI r₁ := Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul V₁ g.hi) P) 1)
      S.square.hi) P) 1
    k ⟨r₀, r₁⟩

/-- **The scaled angle term** from the two photons at the angle `a`. With `t = 4 / unit ^ 2` and
the sums `A₁`, `A₂` of the two photons, the tangent is `t sin α / (A₁ A₂ + t cos α)`. -/
def angleRow (C : Constants) (S : Scale) (a : Angle) (d₁ d₂ : Span) (s₁ s₂ : Side)
    (k : Span → ℕ) : ℕ :=
  letI P := C.bits
  letI t₀ := (shiftSpan P S).lo
  letI t₁ := (shiftSpan P S).hi
  letI n₀ := Nat.shiftRight (Nat.mul t₀ a.sine.lo) P
  letI n₁ := Nat.add (Nat.shiftRight (Nat.mul t₁ a.sine.hi) P) 1
  letI D₀ := pick a.obtuse then Nat.sub (Nat.shiftRight (Nat.mul s₁.sum.lo s₂.sum.lo) P)
      (Nat.add (Nat.shiftRight (Nat.mul t₁ a.cosine.hi) P) 1)
    else Nat.add (Nat.shiftRight (Nat.mul s₁.sum.lo s₂.sum.lo) P)
      (Nat.shiftRight (Nat.mul t₀ a.cosine.lo) P)
  letI D₁ := pick a.obtuse then
      Nat.sub (Nat.add (Nat.shiftRight (Nat.mul s₁.sum.hi s₂.sum.hi) P) 1)
        (Nat.shiftRight (Nat.mul t₀ a.cosine.lo) P)
    else Nat.add (Nat.add (Nat.shiftRight (Nat.mul s₁.sum.hi s₂.sum.hi) P) 1)
      (Nat.add (Nat.shiftRight (Nat.mul t₁ a.cosine.hi) P) 1)
  pick (Nat.ble 1 D₀) then
    pick (Nat.ble (Nat.mul 16 n₁) D₀) then smallRow C P S n₀ n₁ D₀ D₁ d₁ d₂ k
    else largeRow C.table P S n₀ n₁ D₀ D₁ a.ratio k
  else 0

theorem smallRow_gives {C : Constants} (hC : C.Valid) (hS : S.Holds C.bits x) {n₀ n₁ D₀ D₁ : ℕ}
    {n D p q : ℝ} (hn : Span.Holds C.bits ⟨n₀, n₁⟩ n) (hD : Span.Holds C.bits ⟨D₀, D₁⟩ D)
    (hn₀ : 0 < n) (h₁ : 1 ≤ D₀) {d₁ d₂ : Span} (hd₁ : d₁.Holds C.bits p)
    (hd₂ : d₂.Holds C.bits q) :
    Gives C.bits (4 * Real.exp x ^ 2 / unit S.up x ^ 2 * p * q * (Real.arctan (n / D) / (n / D)) /
      D) (smallRow C C.bits S n₀ n₁ D₀ D₁ d₁ d₂) := fun k hk => by
  have hX := hn.quo hD h₁
  have hD₀ : 0 < D := (scaled_pos h₁).trans_le hD.lower
  unfold smallRow at hk ⊢
  change Span.Holds C.bits ⟨Nat.div (Nat.shiftLeft n₀ C.bits) D₁,
    Nat.add (Nat.div (Nat.shiftLeft n₁ C.bits) D₀) 1⟩ _ at hX
  generalize Nat.div (Nat.shiftLeft n₀ C.bits) D₁ = X₀ at *
  generalize Nat.add (Nat.div (Nat.shiftLeft n₁ C.bits) D₀) 1 = X₁ at *
  obtain ⟨hy, hk'⟩ := pick_ne hk
  rw [hk']
  have hV := series_holds hC hX (div_pos hn₀ hD₀) (Nat.le_of_ble_eq_true hy)
  have hN : Span.Holds C.bits ⟨pick S.up then
        Nat.mul 4 (Nat.shiftRight (Nat.mul d₁.lo d₂.lo) C.bits)
      else Nat.shiftRight (Nat.mul (Nat.shiftRight (Nat.mul (Nat.mul 4 S.square.lo) d₁.lo) C.bits)
        d₂.lo) C.bits, pick S.up then
          Nat.mul 4 (Nat.add (Nat.shiftRight (Nat.mul d₁.hi d₂.hi) C.bits) 1)
        else Nat.add (Nat.shiftRight (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul
          (Nat.mul 4 S.square.hi) d₁.hi) C.bits) 1) d₂.hi) C.bits) 1⟩
        (4 * Real.exp x ^ 2 / unit S.up x ^ 2 * p * q) := by
    have hm := risenSpan_holds hS
    unfold risenSpan at hm
    cases hu : S.up
    · rw [hu] at hm
      exact (hm.mul hd₁).mul hd₂
    · have e : 4 * Real.exp x ^ 2 / unit true x ^ 2 * p * q = ((4 : ℕ) : ℝ) * (p * q) := by
        have := (Real.exp_pos x).ne'
        change 4 * Real.exp x ^ 2 / Real.exp x ^ 2 * p * q = _
        push_cast
        field_simp
      rw [e]
      exact (hd₁.mul hd₂).times 4
  exact ⟨_, quotient_holds hN hV hD h₁, rfl⟩

theorem largeRow_gives {C : Constants} (hC : C.Valid) (hS : S.Holds C.bits x) {n₀ n₁ D₀ D₁ : ℕ}
    {n D g : ℝ} (hn : Span.Holds C.bits ⟨n₀, n₁⟩ n) (hD : Span.Holds C.bits ⟨D₀, D₁⟩ D)
    (h₁ : 1 ≤ D₀) {G : Span} (hG : G.Holds C.bits g) :
    Gives C.bits (Real.exp x ^ 2 * g * Real.arctan (n / D))
      (largeRow C.table C.bits S n₀ n₁ D₀ D₁ G) := fun k hk => by
  have hV : Span.Holds C.bits _ _ := arctangent_holds hC.table hn hD h₁
  have hs := hS.square
  unfold largeRow at hk ⊢
  cases hu : S.up
  · rw [hu, ite_eq_right Bool.false_ne_true, exp_double] at hs
    refine ⟨_, ?_, rfl⟩
    have h := (hV.mul hG).mul hs
    have e : Real.exp x ^ 2 * g * Real.arctan (n / D) =
      Real.arctan (n / D) * g * Real.exp x ^ 2 := by ring
    rw [e]
    exact h
  · rw [hu, ite_eq_left rfl, exp_neg_double] at hs
    rw [hu] at hk
    obtain ⟨h₂, hk'⟩ := pick_ne hk
    refine ⟨_, ?_, hk'⟩
    have h := quotient_holds hV hG hs (Nat.le_of_ble_eq_true h₂)
    have e : Real.exp x ^ 2 * g * Real.arctan (n / D) =
        Real.arctan (n / D) * g / (1 / Real.exp x ^ 2) := by
      have := (Real.exp_pos x).ne'
      field_simp
    rw [e]
    exact h

/-- **The scaled angle terms.** -/
theorem angleRow_gives {C : Constants} (hC : C.Valid) {r w : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hw : w ∈ Set.Ioo 0 1) (i : Fin 3) (hS : S.Holds C.bits x) {a : Angle}
    (ha : a.Holds C.bits r w i) {d₁ d₂ : Span} (hd₁ : d₁.Holds C.bits (ratioLen r w (i + 1)))
    (hd₂ : d₂.Holds C.bits (ratioLen r w (i + 2))) {s₁ s₂ : Side}
    (hs₁ : s₁.Holds C.bits S.up x (sideLen x r w (i + 1)))
    (hs₂ : s₂.Holds C.bits S.up x (sideLen x r w (i + 2))) :
    Gives C.bits (electronPart x r w (Fin.natAdd 3 i)) (angleRow C S a d₁ d₂ s₁ s₂) :=
  fun k hk => by
  have hu := unit_pos S.up x
  have hM := Real.exp_pos x
  have ht := shiftSpan_holds hS
  have hj := ratioLen_pos hr hw (i + 1)
  have hl := ratioLen_pos hr hw (i + 2)
  have hQ₁ : 0 < sideLen x r w (i + 1) := mul_pos hM hj
  have hQ₂ : 0 < sideLen x r w (i + 2) := mul_pos hM hl
  have hz₁ := decay_bounds hQ₁
  have hz₂ := decay_bounds hQ₂
  have hB := hs₁.sum.mul hs₂.sum
  have hA₁ : 0 < sideLen x r w (i + 1) + √(sideLen x r w (i + 1) ^ 2 + 4) := by
    linarith [root_two_le (sideLen x r w (i + 1))]
  have hA₂ : 0 < sideLen x r w (i + 2) + √(sideLen x r w (i + 2) ^ 2 + 4) := by
    linarith [root_two_le (sideLen x r w (i + 2))]
  have eB : (sideLen x r w (i + 1) + √(sideLen x r w (i + 1) ^ 2 + 4)) / unit S.up x *
        ((sideLen x r w (i + 2) + √(sideLen x r w (i + 2) ^ 2 + 4)) / unit S.up x) =
      4 / unit S.up x ^ 2 / (decay (sideLen x r w (i + 1)) * decay (sideLen x r w (i + 2))) := by
    rw [decay, decay]
    field_simp
    norm_num
  rw [eB] at hB
  have hsin := sine_eq hr hw i
  have hsine := ha.sine
  have hratio := ha.ratio
  have hcosine := ha.cosine
  have hobtuse := ha.obtuse
  have hg : 0 < r * √(areaFactor r w) :=
    mul_pos hr.1 (Real.sqrt_pos.mpr (areaFactor_pos hr hw))
  rw [electronPart_angle]
  unfold angleRow at hk ⊢
  have hv : 0 < decay (sideLen x r w (i + 1)) * decay (sideLen x r w (i + 2)) :=
    mul_pos hz₁.1 hz₂.1
  have hv₁ : decay (sideLen x r w (i + 1)) * decay (sideLen x r w (i + 2)) ≤ 1 := by
    nlinarith [mul_nonneg hz₁.1.le (sub_nonneg.mpr hz₂.2), hz₁.2]
  generalize decay (sideLen x r w (i + 1)) * decay (sideLen x r w (i + 2)) = v at *
  generalize ratioLen r w (i + 1) = p at *
  generalize ratioLen r w (i + 2) = q at *
  generalize shapeCos r w i = c at *
  generalize r * √(areaFactor r w) = g at *
  have hgp : 0 < g / (2 * (p * q)) := by positivity
  rw [hsin, Real.sqrt_sq hgp.le] at hsine ⊢
  have hc : |c| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith [sq_nonneg (g / (2 * (p * q)))]
  have hy : 0 < 4 / unit S.up x ^ 2 := by positivity
  generalize shiftSpan C.bits S = t at *
  have hN := ht.mul hsine
  have hK := ht.mul hcosine
  have hD : Span.Holds C.bits ⟨pick a.obtuse then
        Nat.sub (Nat.shiftRight (Nat.mul s₁.sum.lo s₂.sum.lo) C.bits)
          (Nat.add (Nat.shiftRight (Nat.mul t.hi a.cosine.hi) C.bits) 1)
      else Nat.add (Nat.shiftRight (Nat.mul s₁.sum.lo s₂.sum.lo) C.bits)
        (Nat.shiftRight (Nat.mul t.lo a.cosine.lo) C.bits),
      pick a.obtuse then
        Nat.sub (Nat.add (Nat.shiftRight (Nat.mul s₁.sum.hi s₂.sum.hi) C.bits) 1)
          (Nat.shiftRight (Nat.mul t.lo a.cosine.lo) C.bits)
      else Nat.add (Nat.add (Nat.shiftRight (Nat.mul s₁.sum.hi s₂.sum.hi) C.bits) 1)
        (Nat.add (Nat.shiftRight (Nat.mul t.hi a.cosine.hi) C.bits) 1)⟩
      (4 / unit S.up x ^ 2 / v + 4 / unit S.up x ^ 2 * c) := by
    cases ho : a.obtuse
    · rw [ho, ite_eq_right Bool.false_ne_true] at hobtuse
      rw [abs_of_pos hobtuse] at hK
      exact hB.add hK
    · rw [ho, ite_eq_left rfl] at hobtuse
      have h₁ : 4 / unit S.up x ^ 2 * |c| ≤ 4 / unit S.up x ^ 2 / v := by
        rw [le_div_iff₀ hv]
        have : |c| * v ≤ 1 := by nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hc)]
        nlinarith [mul_le_mul_of_nonneg_left this hy.le]
      have h := hB.sub hK h₁
      rw [abs_of_neg hobtuse, mul_neg, sub_neg_eq_add] at h
      exact h
  change Span.Holds C.bits ⟨Nat.shiftRight (Nat.mul t.lo a.sine.lo) C.bits,
    Nat.add (Nat.shiftRight (Nat.mul t.hi a.sine.hi) C.bits) 1⟩ _ at hN
  generalize Nat.shiftRight (Nat.mul t.lo a.sine.lo) C.bits = n₀ at *
  generalize Nat.add (Nat.shiftRight (Nat.mul t.hi a.sine.hi) C.bits) 1 = n₁ at *
  generalize (pick a.obtuse then
        Nat.sub (Nat.shiftRight (Nat.mul s₁.sum.lo s₂.sum.lo) C.bits)
          (Nat.add (Nat.shiftRight (Nat.mul t.hi a.cosine.hi) C.bits) 1)
      else Nat.add (Nat.shiftRight (Nat.mul s₁.sum.lo s₂.sum.lo) C.bits)
        (Nat.shiftRight (Nat.mul t.lo a.cosine.lo) C.bits)) = D₀ at *
  generalize (pick a.obtuse then
        Nat.sub (Nat.add (Nat.shiftRight (Nat.mul s₁.sum.hi s₂.sum.hi) C.bits) 1)
          (Nat.shiftRight (Nat.mul t.lo a.cosine.lo) C.bits)
      else Nat.add (Nat.add (Nat.shiftRight (Nat.mul s₁.sum.hi s₂.sum.hi) C.bits) 1)
        (Nat.add (Nat.shiftRight (Nat.mul t.hi a.cosine.hi) C.bits) 1)) = D₁ at *
  obtain ⟨h₁, hk'⟩ := pick_ne hk
  have h₁ := Nat.le_of_ble_eq_true h₁
  rw [hk'] at hk ⊢
  clear hk'
  have hD₀ := (scaled_pos h₁).trans_le hD.lower
  have eD : 4 / unit S.up x ^ 2 / v + 4 / unit S.up x ^ 2 * c =
      4 / unit S.up x ^ 2 * (1 + v * c) / v := by
    field_simp
  rw [eD] at hD hD₀
  have hvc : 0 < 1 + v * c := by
    by_contra h
    have := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hy.le (not_lt.mp h)) hv.le
    linarith
  have eX : v * (g / (2 * (p * q))) / (1 + v * c) = 4 / unit S.up x ^ 2 * (g / (2 * (p * q))) /
      (4 / unit S.up x ^ 2 * (1 + v * c) / v) := by
    generalize 1 + v * c = E at *
    field_simp
  rw [eX]
  cases hb : Nat.ble (Nat.mul 16 n₁) D₀
  · rw [hb] at hk
    exact largeRow_gives hC hS hN hD h₁ hratio k hk
  · rw [hb] at hk
    have h := smallRow_gives hC hS hN hD (by positivity) h₁ hd₁ hd₂ k hk
    convert h using 4
    generalize Real.arctan _ = θ
    generalize 1 + v * c = E at *
    field_simp

end QED.FourLoop.SetFourA.Num.NodeSide
end
