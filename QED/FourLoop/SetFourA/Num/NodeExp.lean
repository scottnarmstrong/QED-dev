/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeSpan
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponential of a negative rational number

`expNeg P m N a b` encloses `exp (-(a / b))`: the Taylor polynomial of degree `N` at
`a / (b * 2 ^ m) ≤ 1`, then `m` squarings, then the reciprocal. The numbers `m` and `N` are free;
a bad choice gives a wide interval or a failure, never a wrong one.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeSpan
open Eval Finset

/-- The Taylor terms `t` and their sum `s`, `n` steps from the index `k` on. -/
def expLoop (a D : ℕ) (n : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → ℕ :=
  Nat.rec (fun _ t s K => K s t) (fun _ ih k t s K =>
    force (Nat.div (Nat.mul t a) (Nat.mul D k)) fun t => force (Nat.add s t) fun s =>
      force (Nat.add k 1) fun k => ih k t s K) n

/-- Repeated squaring. -/
def squares (P : ℕ) (m : ℕ) : Span → (Span → ℕ) → ℕ :=
  Nat.rec (fun s k => k s) (fun _ ih s k => bind (s.mul P s) fun s => ih s k) m

/-- **The enclosure of `exp (-(a / b))`.** -/
def expNeg (P m N a b : ℕ) (k : Span → ℕ) : ℕ :=
  guard (and (Nat.ble 1 b) (Nat.ble a (Nat.mul b (Nat.pow 2 m)))) <|
    force (Nat.mul b (Nat.pow 2 m)) fun D =>
      expLoop a D N 1 (Nat.pow 2 P) (Nat.pow 2 P) fun s t =>
        bind ⟨s, Nat.add s (Nat.add (Nat.mul 2 N) (Nat.add (Nat.mul 2 t) 4))⟩ fun e =>
          squares P m e fun E => quotient P (Span.one P) E k

/-- One Taylor term after the other. -/
theorem taylor_step {c x : ℝ} {t a D k : ℕ} (hD : 0 < D) (hk : 0 < k) (hx : x = (a : ℝ) / D)
    (hx₁ : x ≤ 1) (h₁ : (t : ℝ) ≤ c) (h₂ : c ≤ t + 2) (h₃ : k = 1 → c = t) :
    ((t * a / (D * k) : ℕ) : ℝ) ≤ c * x / k ∧ c * x / k ≤ ((t * a / (D * k) : ℕ) : ℝ) + 2 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx₀ : 0 ≤ x := by rw [hx]; positivity
  have b := div_bounds (t * a) (Nat.mul_pos hD hk)
  have e : ((t * a : ℕ) : ℝ) / ((D * k : ℕ) : ℝ) = t * x / k := by
    rw [hx]; push_cast; field_simp
  rw [e] at b
  have b₁ : ((t * a / (D * k) : ℕ) : ℝ) ≤ t * x / k := b.1
  have b₂ : t * x / k < ((t * a / (D * k) : ℕ) : ℝ) + 1 := b.2
  constructor
  · refine b₁.trans ?_
    gcongr
  · rcases Nat.lt_or_ge 1 k with h | h
    · have h' : (2 : ℝ) ≤ k := by exact_mod_cast h
      have h₄ : c * x / k ≤ t * x / k + 1 := by
        rw [div_add_one hk'.ne']
        refine div_le_div_of_nonneg_right ?_ hk'.le
        nlinarith
      linarith
    · rw [h₃ (by omega)]
      linarith

theorem expLoop_sound {P a D : ℕ} {x : ℝ} (hD : 0 < D) (hx : x = (a : ℝ) / D) (hx₁ : x ≤ 1)
    (K : ℕ → ℕ → ℕ) : ∀ (n k t s : ℕ),
      (t : ℝ) ≤ 2 ^ P * (x ^ k / k.factorial) → 2 ^ P * (x ^ k / k.factorial) ≤ t + 2 →
      (k = 0 → 2 ^ P * (x ^ k / k.factorial) = t) →
      (s : ℝ) ≤ 2 ^ P * ∑ i ∈ range (k + 1), x ^ i / i.factorial →
      2 ^ P * ∑ i ∈ range (k + 1), x ^ i / i.factorial ≤ s + 2 * k →
      ∃ s' t' : ℕ, expLoop a D n (k + 1) t s K = K s' t' ∧
        2 ^ P * (x ^ (k + n) / (k + n).factorial) ≤ t' + 2 ∧
        (s' : ℝ) ≤ 2 ^ P * ∑ i ∈ range (k + n + 1), x ^ i / i.factorial ∧
        2 ^ P * ∑ i ∈ range (k + n + 1), x ^ i / i.factorial ≤ s' + 2 * (k + n : ℕ)
  | 0, k, t, s, _, h₂, _, h₄, h₅ => ⟨s, t, rfl, h₂, h₄, h₅⟩
  | n + 1, k, t, s, h₁, h₂, h₃, h₄, h₅ => by
    have e : expLoop a D (n + 1) (k + 1) t s K =
        force (t * a / (D * (k + 1))) fun t => force (s + t) fun s =>
          force (k + 1 + 1) fun k => expLoop a D n k t s K := rfl
    rw [e, force_eq, force_eq, force_eq]
    have hs := taylor_step hD (Nat.succ_pos k) hx hx₁ h₁ h₂ fun hk => h₃ (by omega)
    have e₁ : 2 ^ P * (x ^ k / k.factorial) * x / ((k + 1 : ℕ) : ℝ) =
        2 ^ P * (x ^ (k + 1) / (k + 1).factorial) := by
      rw [Nat.factorial_succ, pow_succ]
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [e₁] at hs
    change ((t * a / (D * (k + 1)) : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((t * a / (D * (k + 1)) : ℕ) : ℝ) + 2 at hs
    generalize t * a / (D * (k + 1)) = q at *
    have h := expLoop_sound hD hx hx₁ K n (k + 1) q (s + q) hs.1 hs.2
      (fun h => absurd h (Nat.succ_ne_zero k))
      (by rw [sum_range_succ, mul_add, Nat.cast_add]; exact add_le_add h₄ hs.1)
      (by rw [sum_range_succ, mul_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith [hs.2])
    rwa [show k + 1 + n = k + (n + 1) by omega] at h

theorem squares_holds {P : ℕ} (k : Span → ℕ) : ∀ (m : ℕ) {s : Span} {x : ℝ}, s.Holds P x →
    ∃ t : Span, t.Holds P (x ^ 2 ^ m) ∧ squares P m s k = k t
  | 0, s, x, h => ⟨s, by simpa using h, rfl⟩
  | m + 1, s, x, h => by
    have e : squares P (m + 1) s k = bind (s.mul P s) fun s => squares P m s k := rfl
    rw [e, bind_eq]
    obtain ⟨t, ht, h'⟩ := squares_holds k m (h.mul h)
    refine ⟨t, ?_, h'⟩
    rwa [← sq, ← pow_mul, ← pow_succ'] at ht

theorem expNeg_gives (P m N a b : ℕ) :
    Gives P (Real.exp (-((a : ℝ) / b))) (expNeg P m N a b) := fun k hk => by
  obtain ⟨h₁, h₂⟩ := guard_ne hk
  rw [Bool.and_eq_true] at h₁
  have hb : 0 < b := Nat.le_of_ble_eq_true h₁.1
  have ha : a ≤ b * 2 ^ m := Nat.le_of_ble_eq_true h₁.2
  have hD : 0 < b * 2 ^ m := Nat.mul_pos hb (Nat.two_pow_pos m)
  have hD' : (0 : ℝ) < (b * 2 ^ m : ℕ) := by exact_mod_cast hD
  have hx₁ : (a : ℝ) / (b * 2 ^ m : ℕ) ≤ 1 := by
    rw [div_le_one hD']; exact_mod_cast ha
  have hP := two_pos P
  have hx₀ : 0 ≤ (a : ℝ) / (b * 2 ^ m : ℕ) := by positivity
  have hpow : ((2 ^ P : ℕ) : ℝ) = 2 ^ P := by push_cast; rfl
  generalize hx : (a : ℝ) / (b * 2 ^ m : ℕ) = x at *
  obtain ⟨s, t, e, h₃, h₄, h₅⟩ := expLoop_sound (P := P) hD hx.symm hx₁ (fun s t =>
    bind ⟨s, Nat.add s (Nat.add (Nat.mul 2 N) (Nat.add (Nat.mul 2 t) 4))⟩ fun e =>
      squares P m e fun E => quotient P (Span.one P) E k) N 0 (2 ^ P) (2 ^ P)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  rw [zero_add] at h₃ h₄ h₅
  have hexp : (⟨s, Nat.add s (Nat.add (Nat.mul 2 N) (Nat.add (Nat.mul 2 t) 4))⟩ : Span).Holds P
      (Real.exp x) := by
    constructor
    · exact scaled_le (h₄.trans (mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg hx₀ _) hP.le))
    · refine le_scaled ?_
      have h₆ := Real.exp_bound' hx₀ hx₁ (Nat.succ_pos N)
      have h₇ : x ^ (N + 1) * (((N + 1 : ℕ) : ℝ) + 1) / ((N + 1).factorial * ((N + 1 : ℕ) : ℝ)) ≤
          2 * (x ^ N / N.factorial) := by
        rw [Nat.factorial_succ, pow_succ]
        have hf : (0 : ℝ) < N.factorial := by positivity
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        push_cast
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hf]
        have h₈ : x * ((N : ℝ) + 1 + 1) ≤ 2 * (((N : ℝ) + 1) * (N + 1)) := by nlinarith
        have h₉ : 0 ≤ x ^ N * (N.factorial : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left h₈ h₉
        nlinarith
      have h₈ := mul_le_mul_of_nonneg_left (h₆.trans (add_le_add_right h₇ _)) hP.le
      have e₂ : ((Nat.add s (Nat.add (Nat.mul 2 N) (Nat.add (Nat.mul 2 t) 4)) : ℕ) : ℝ) =
          s + (2 * N + (2 * t + 4)) := by
        change ((s + (2 * N + (2 * t + 4)) : ℕ) : ℝ) = _
        push_cast; ring
      rw [e₂]
      rw [mul_add] at h₈
      linarith
  obtain ⟨E, hE, e₃⟩ := squares_holds (fun E => quotient P (Span.one P) E k) m hexp
  have e₄ : expNeg P m N a b k = quotient P (Span.one P) E k := by
    refine h₂.trans ((force_eq _ _).trans (e.trans ((bind_eq _ _).trans e₃)))
  rw [e₄] at hk
  obtain ⟨q, hq, e₅⟩ := quotient_gives (Span.one_holds P) hE k hk
  refine ⟨q, ?_, e₄.trans e₅⟩
  have e₆ : 1 / Real.exp x ^ 2 ^ m = Real.exp (-((a : ℝ) / b)) := by
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← hx]
    congr 2
    have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    push_cast
    field_simp
  rwa [e₆] at hq

end QED.FourLoop.SetFourA.Num.NodeSpan
end
