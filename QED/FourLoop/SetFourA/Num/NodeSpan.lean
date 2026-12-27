/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enclosures in the kernel, with failure

A `Span` is a pair of natural numbers, `Span.Holds P s x` says that the real number `x` lies between
them, in units of `2 ^ (-P)`. The operations round outward.

A computation ends with a natural number, and `0` means failure. So a function which needs a
condition, for example a positive denominator, is written with a continuation: it fails if the
condition is not true. `Gives P x c` says: unless it fails, the computation `c` hands to its
continuation an enclosure of `x`. In this way the conditions are tests of the kernel and not
hypotheses of theorems.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeSpan
open Eval

/-- Two natural numbers, the ends of an interval. -/
structure Span where
  lo : ℕ
  hi : ℕ

/-- The real number `x` lies in the interval. -/
def Span.Holds (P : ℕ) (s : Span) (x : ℝ) : Prop := Within P s.lo s.hi x

/-- The continuation, applied to the interval. The kernel evaluates each end once, where it is
needed first. -/
def bind (s : Span) (k : Span → ℕ) : ℕ := k s

theorem bind_eq (s : Span) (k : Span → ℕ) : bind s k = k s := rfl

/-- Failure if the condition is not true. -/
def guard (b : Bool) (k : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) 0 k b

theorem guard_ne {b : Bool} {k : ℕ} (h : guard b k ≠ 0) : b = true ∧ guard b k = k := by
  cases b
  · exact absurd rfl h
  · exact ⟨rfl, rfl⟩

/-- Unless it fails, the computation hands an enclosure of `x` to its continuation. -/
def Gives (P : ℕ) (x : ℝ) (c : (Span → ℕ) → ℕ) : Prop :=
  ∀ k : Span → ℕ, c k ≠ 0 → ∃ s : Span, s.Holds P x ∧ c k = k s

theorem Gives.of_bind {P : ℕ} {x : ℝ} {s : Span} (h : s.Holds P x) : Gives P x (bind s) :=
  fun k _ => ⟨s, h, bind_eq s k⟩

/-! ### Operations -/

namespace Span

def add (s t : Span) : Span := ⟨Nat.add s.lo t.lo, Nat.add s.hi t.hi⟩

/-- A difference which is known to be nonnegative. -/
def sub (s t : Span) : Span := ⟨Nat.sub s.lo t.hi, Nat.sub s.hi t.lo⟩

def mul (P : ℕ) (s t : Span) : Span := ⟨mulDown P s.lo t.lo, mulUp P s.hi t.hi⟩

/-- A quotient; the lower end of the denominator has to be positive. -/
def quo (P : ℕ) (s t : Span) : Span := ⟨quoDown P s.lo t.hi, quoUp P s.hi t.lo⟩

/-- The product with a natural number. -/
def times (n : ℕ) (s : Span) : Span := ⟨Nat.mul n s.lo, Nat.mul n s.hi⟩

/-- The quotient by a natural number. -/
def part (n : ℕ) (s : Span) : Span := ⟨Nat.div s.lo n, Nat.add (Nat.div s.hi n) 1⟩

/-- The same number with `d` binary places less. -/
def drop (d : ℕ) (s : Span) : Span := ⟨Nat.shiftRight s.lo d, Nat.add (Nat.shiftRight s.hi d) 1⟩

/-- The square root. -/
def root (P : ℕ) (s : Span) : Span := ⟨rootDown P s.lo, Nat.add (rootDown P s.hi) 4⟩

/-- The number one. -/
def one (P : ℕ) : Span := ⟨Nat.pow 2 P, Nat.pow 2 P⟩

variable {P : ℕ} {s t : Span} {x y : ℝ}

theorem Holds.nonneg (h : s.Holds P x) : 0 ≤ x := Within.nonneg h

theorem Holds.add (h : s.Holds P x) (k : t.Holds P y) : (s.add t).Holds P (x + y) :=
  Within.add h k

theorem Holds.sub (h : s.Holds P x) (k : t.Holds P y) (hxy : y ≤ x) :
    (s.sub t).Holds P (x - y) := Within.sub h k hxy

theorem Holds.mul (h : s.Holds P x) (k : t.Holds P y) : (s.mul P t).Holds P (x * y) :=
  Within.mul h k

theorem Holds.quo (h : s.Holds P x) (k : t.Holds P y) (ht : 0 < t.lo) :
    (s.quo P t).Holds P (x / y) := Within.quo h k ht

theorem scaled_times (P n m : ℕ) : scaled P (n * m) = n * scaled P m := by
  unfold scaled
  push_cast
  ring

theorem Holds.times (h : s.Holds P x) (n : ℕ) : (s.times n).Holds P (n * x) :=
  ⟨(scaled_times P n s.lo).le.trans (mul_le_mul_of_nonneg_left h.lower (Nat.cast_nonneg n)),
    (mul_le_mul_of_nonneg_left h.upper (Nat.cast_nonneg n)).trans (scaled_times P n s.hi).ge⟩

theorem Holds.part (h : s.Holds P x) {n : ℕ} (hn : 0 < n) : (s.part n).Holds P (x / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e (m : ℕ) : scaled P m / n = (m : ℝ) / n / 2 ^ P := by unfold scaled; ring
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right h.lower hn'.le)
    rw [e]
    exact div_le_div_of_nonneg_right (div_bounds s.lo hn).1 (two_pos P).le
  · refine (div_le_div_of_nonneg_right h.upper hn'.le).trans ?_
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (two_pos P).le
    refine (div_bounds s.hi hn).2.le.trans (le_of_eq ?_)
    change _ = ((Nat.div s.hi n + 1 : ℕ) : ℝ)
    push_cast
    rfl

theorem Holds.drop {d : ℕ} (h : s.Holds (P + d) x) : (s.drop d).Holds P x := by
  have e (m : ℕ) : scaled (P + d) m = (m : ℝ) / 2 ^ d / 2 ^ P := by
    unfold scaled
    rw [pow_add]
    field_simp
  constructor
  · refine le_trans ?_ h.lower
    rw [e]
    exact div_le_div_of_nonneg_right (shift_bounds s.lo d).1 (two_pos P).le
  · refine h.upper.trans ?_
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (two_pos P).le
    refine (shift_bounds s.hi d).2.le.trans (le_of_eq ?_)
    change _ = ((Nat.shiftRight s.hi d + 1 : ℕ) : ℝ)
    push_cast
    rfl

theorem Holds.root (h : s.Holds P x) : (s.root P).Holds P √x :=
  ⟨(root_within P s.lo).lower.trans (Real.sqrt_le_sqrt h.lower),
    (Real.sqrt_le_sqrt h.upper).trans (root_within P s.hi).upper⟩

theorem one_holds (P : ℕ) : (one P).Holds P 1 := by
  have e : scaled P (Nat.pow 2 P) = 1 := by
    have : ((Nat.pow 2 P : ℕ) : ℝ) = 2 ^ P := by
      change ((2 ^ P : ℕ) : ℝ) = _
      push_cast; rfl
    rw [scaled, this, div_self (two_pos P).ne']
  exact ⟨e.le, e.ge⟩

end Span

theorem le_scaled {P n : ℕ} {x : ℝ} (h : 2 ^ P * x ≤ n) : x ≤ scaled P n := by
  rw [scaled, le_div_iff₀ (two_pos P), mul_comm]
  exact h

theorem scaled_le {P n : ℕ} {x : ℝ} (h : (n : ℝ) ≤ 2 ^ P * x) : scaled P n ≤ x := by
  rw [scaled, div_le_iff₀ (two_pos P), mul_comm]
  exact h

/-! ### Functions with conditions -/

/-- The quotient; it fails if the denominator may vanish. -/
def quotient (P : ℕ) (s t : Span) (k : Span → ℕ) : ℕ := guard (Nat.ble 1 t.lo) (bind (s.quo P t) k)

theorem quotient_gives {P : ℕ} {s t : Span} {x y : ℝ} (h : s.Holds P x) (h' : t.Holds P y) :
    Gives P (x / y) (quotient P s t) := fun k hk => by
  obtain ⟨h₁, h₂⟩ := guard_ne hk
  exact ⟨_, h.quo h' (Nat.le_of_ble_eq_true h₁), h₂.trans (bind_eq _ _)⟩

/-- The logarithm, increased by `512 log 2`: one evaluation at the lower end. -/
def logarithm (T : Table) (s : Span) (k : Span → ℕ) : ℕ :=
  guard (and (and (Nat.ble 1 s.lo) (Nat.ble T.bits 512))
    (Nat.ble (Nat.shiftRight s.lo (Nat.add T.bits 512)) 1)) <|
    force (logShifted T s.lo) fun L => bind ⟨Nat.sub L 10, Nat.add (Nat.add L 10)
      (quoUp T.bits (Nat.sub s.hi s.lo) s.lo)⟩ k

theorem logarithm_gives {T : Table} (hT : T.Valid) {s : Span} {x : ℝ} (h : s.Holds T.bits x) :
    Gives T.bits (512 * Real.log 2 + Real.log x) (logarithm T s) := fun k hk => by
  obtain ⟨h₁, h₂⟩ := guard_ne hk
  rw [Bool.and_eq_true, Bool.and_eq_true] at h₁
  obtain ⟨⟨h₃, h₄⟩, h₅⟩ := h₁
  have h₃ := Nat.le_of_ble_eq_true h₃
  have h₄ := Nat.le_of_ble_eq_true h₄
  have h₅ := Nat.le_of_ble_eq_true h₅
  have hD := two_pos T.bits
  have hlo : s.lo ≠ 0 := by omega
  have hexp : binaryExponent s.lo ≤ T.bits + 512 := by
    have h₆ := (binaryExponent_bounds hlo).1
    by_contra hc
    have h₇ : 2 ^ (T.bits + 512 + 1) ≤ s.lo :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans h₆
    rw [shift_eq] at h₅
    have h₈ : 2 ≤ s.lo / 2 ^ (T.bits + 512) := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_succ']
      exact h₇
    exact absurd (h₈.trans h₅) (by omega)
  have err := abs_le.mp (logShifted_error hT hlo (by omega) hexp)
  have hy : 0 < scaled T.bits s.lo := scaled_pos (by omega)
  have hx : scaled T.bits s.lo ≤ x := h.lower
  have hlog : Real.log (scaled T.bits s.lo) ≤ Real.log x := Real.log_le_log hy hx
  have hlog' : Real.log x ≤ Real.log (scaled T.bits s.lo) +
      scaled T.bits (s.hi - s.lo) / scaled T.bits s.lo := by
    have hs : s.lo ≤ s.hi := by
      have := (div_le_div_iff_of_pos_right hD).mp (h.lower.trans h.upper)
      exact_mod_cast this
    have e : scaled T.bits (s.hi - s.lo) = scaled T.bits s.hi - scaled T.bits s.lo := by
      rw [eq_sub_iff_add_eq, ← scaled_add, Nat.sub_add_cancel hs]
    have h₆ := Real.log_le_sub_one_of_pos (div_pos (hy.trans_le hx) hy)
    rw [Real.log_div (hy.trans_le hx).ne' hy.ne'] at h₆
    rw [e, sub_div, div_self hy.ne']
    have h₇ := div_le_div_of_nonneg_right h.upper hy.le
    linarith
  refine ⟨_, ?_, h₂.trans ((force_eq _ _).trans (bind_eq _ _))⟩
  generalize hL : logShifted T s.lo = L at *
  have hpos : 0 ≤ 512 * Real.log 2 + Real.log x := by
    have h₆ : Real.log ((1 : ℝ) / 2 ^ T.bits) ≤ Real.log x := by
      refine Real.log_le_log (by positivity) (le_trans ?_ hx)
      unfold scaled
      exact div_le_div_of_nonneg_right (by exact_mod_cast h₃) hD.le
    rw [one_div, Real.log_inv, Real.log_pow] at h₆
    have h₇ : (T.bits : ℝ) * Real.log 2 ≤ 512 * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h₄) (Real.log_nonneg (by norm_num))
    linarith
  constructor
  · change scaled T.bits (L - 10) ≤ _
    rcases Nat.le_total L 10 with h₆ | h₆
    · rw [Nat.sub_eq_zero_of_le h₆]
      simpa [scaled] using hpos
    · rw [scaled, Nat.cast_sub h₆, div_le_iff₀ hD]
      push_cast
      have := mul_le_mul_of_nonneg_right hlog hD.le
      linarith [err.2]
  · change _ ≤ scaled T.bits (L + 10 + quoUp T.bits (s.hi - s.lo) s.lo)
    have h₆ := (lt_quoUp T.bits (s.hi - s.lo) (by omega : 0 < s.lo)).le
    rw [scaled_add]
    have h₇ : 512 * Real.log 2 + Real.log (scaled T.bits s.lo) ≤ scaled T.bits (L + 10) := by
      refine le_scaled ?_
      push_cast
      linarith [err.1]
    linarith

/-- The arctangent of a quotient: one evaluation at the smallest quotient. -/
def arctangent (T : Table) (n d : Span) (k : Span → ℕ) : ℕ :=
  guard (Nat.ble 1 d.lo) <| force (arctanQuot T n.lo d.hi) fun A => bind ⟨Nat.sub A 6,
    Nat.add (Nat.add A 6) (Nat.sub (quoUp T.bits n.hi d.lo) (quoDown T.bits n.lo d.hi))⟩ k

theorem arctan_sub_le {a b : ℝ} (h : a ≤ b) : Real.arctan b ≤ Real.arctan a + (b - a) := by
  have h₁ : ∀ x y : ℝ, x ≤ y → y - Real.arctan y ≥ x - Real.arctan x := by
    have hm : Monotone fun x : ℝ => x - Real.arctan x := by
      refine monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_arctan) fun x => ?_
      have h₂ := ((hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)).deriv
      refine le_of_le_of_eq ?_ h₂.symm
      have : 1 / (1 + x ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
      linarith
    exact fun x y hxy => hm hxy
  linarith [h₁ a b h]

theorem arctangent_gives {T : Table} (hT : T.Valid) {n d : Span} {x y : ℝ}
    (h : n.Holds T.bits x) (h' : d.Holds T.bits y) :
    Gives T.bits (Real.arctan (x / y)) (arctangent T n d) := fun k hk => by
  obtain ⟨h₁, h₂⟩ := guard_ne hk
  have h₁ : 0 < d.lo := Nat.le_of_ble_eq_true h₁
  have hD := two_pos T.bits
  have hd : d.lo ≤ d.hi := by
    have := (div_le_div_iff_of_pos_right hD).mp (h'.lower.trans h'.upper)
    exact_mod_cast this
  have q := h.quo h' h₁
  have err := abs_le.mp (arctanQuot_error hT n.lo (h₁.trans_le hd))
  have e : ((n.lo : ℕ) : ℝ) / d.hi = scaled T.bits n.lo / scaled T.bits d.hi := by
    unfold scaled
    rw [div_div_div_cancel_right₀ hD.ne']
  have hq : scaled T.bits n.lo / scaled T.bits d.hi ≤ x / y :=
    div_le_div₀ h.nonneg h.lower ((scaled_pos h₁).trans_le h'.lower) h'.upper
  have hl := quoDown_le T.bits n.lo (h₁.trans_le hd)
  rw [e] at err
  refine ⟨_, ?_, h₂.trans ((force_eq _ _).trans (bind_eq _ _))⟩
  generalize arctanQuot T n.lo d.hi = A at *
  constructor
  · change scaled T.bits (A - 6) ≤ _
    rcases Nat.le_total A 6 with h₆ | h₆
    · rw [Nat.sub_eq_zero_of_le h₆]
      have : 0 ≤ Real.arctan (x / y) := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono.monotone (div_nonneg h.nonneg h'.nonneg)
      simpa [scaled] using this
    · rw [scaled, Nat.cast_sub h₆, div_le_iff₀ hD]
      push_cast
      have := mul_le_mul_of_nonneg_right (Real.arctan_strictMono.monotone hq) hD.le
      linarith [err.2]
  · change _ ≤ scaled T.bits (A + 6 + (quoUp T.bits n.hi d.lo - quoDown T.bits n.lo d.hi))
    have h₆ : quoDown T.bits n.lo d.hi ≤ quoUp T.bits n.hi d.lo := by
      have := (div_le_div_iff_of_pos_right hD).mp (q.lower.trans q.upper)
      exact_mod_cast this
    have e₂ : scaled T.bits (quoUp T.bits n.hi d.lo - quoDown T.bits n.lo d.hi) =
        scaled T.bits (quoUp T.bits n.hi d.lo) - scaled T.bits (quoDown T.bits n.lo d.hi) := by
      rw [eq_sub_iff_add_eq, ← scaled_add, Nat.sub_add_cancel h₆]
    have h₇ := arctan_sub_le hq
    have h₈ : Real.arctan (scaled T.bits n.lo / scaled T.bits d.hi) ≤ scaled T.bits (A + 6) := by
      refine le_scaled ?_
      push_cast
      linarith [err.1]
    have h₉ : x / y ≤ scaled T.bits (quoUp T.bits n.hi d.lo) := q.upper
    rw [scaled_add, e₂]
    linarith

end QED.FourLoop.SetFourA.Num.NodeSpan
end
