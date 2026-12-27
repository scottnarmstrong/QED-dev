/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long sums in many small kernel computations

`Between P C S a b lo hi` says that the sum of `S t * 2 ^ P + C` over `a ≤ t < b` lies between the
natural numbers `lo` and `hi`. The number `C` makes the terms positive. One kernel computation,
`chunk`, proves this for a short interval; `Between.join` puts neighbouring intervals together,
which costs two additions of numbers, and `Between.value` gives the sum itself.

A term is given to the kernel as one natural number: the remainder modulo `2 ^ m` is the lower
bound, the quotient is the upper bound. So each term is evaluated once. The term `0` is a failure:
the test does not accept it, so the bounds of a term need a proof only if its number is not zero.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeChunk
open Finset

/-- Bounds for a part of a sum. -/
structure Between (P C : ℕ) (S : ℕ → ℝ) (a b lo hi : ℕ) : Prop where
  le : a ≤ b
  lower : (lo : ℝ) ≤ ∑ t ∈ Ico a b, (S t * 2 ^ P + C)
  upper : ∑ t ∈ Ico a b, (S t * 2 ^ P + C) ≤ hi

/-- Neighbouring parts. -/
theorem Between.join {P C : ℕ} {S : ℕ → ℝ} {a b c lo hi lo' hi' : ℕ}
    (h : Between P C S a b lo hi) (h' : Between P C S b c lo' hi') :
    Between P C S a c (lo + lo') (hi + hi') where
  le := h.le.trans h'.le
  lower := by
    rw [← sum_Ico_consecutive _ h.le h'.le, Nat.cast_add]
    exact add_le_add h.lower h'.lower
  upper := by
    rw [← sum_Ico_consecutive _ h.le h'.le, Nat.cast_add]
    exact add_le_add h.upper h'.upper

/-- The sum itself. -/
theorem Between.value {P C : ℕ} {S : ℕ → ℝ} {n lo hi : ℕ} (h : Between P C S 0 n lo hi) :
    ((lo : ℝ) - n * C) / 2 ^ P ≤ ∑ t ∈ range n, S t ∧
      ∑ t ∈ range n, S t ≤ ((hi : ℝ) - n * C) / 2 ^ P := by
  have hD : (0 : ℝ) < 2 ^ P := by positivity
  have e : ∑ t ∈ Ico 0 n, (S t * 2 ^ P + C) = (∑ t ∈ range n, S t) * 2 ^ P + n * C := by
    rw [sum_add_distrib, ← sum_mul, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero,
      range_eq_Ico]
  have h₁ := h.lower
  have h₂ := h.upper
  rw [e] at h₁ h₂
  exact ⟨by rw [div_le_iff₀ hD]; linarith, by rw [le_div_iff₀ hD]; linarith⟩

/-! ### The kernel computation -/

/-- Evaluation of the argument before the function is applied. -/
def forceTerm (x : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun i _ => k (Nat.succ i)) x

/-- The loop over `n` terms, from `t` on, with the sums `u` and `v` of the lower and the upper
bounds. -/
def chunkLoop (m lo hi : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ u v => and (Nat.ble lo u) (Nat.ble v hi)) (fun _ ih t u v =>
    forceTerm t fun t => forceTerm (f t) fun x => and (Nat.ble 1 x) <|
      forceTerm (Nat.add u (Nat.land x (Nat.sub (Nat.pow 2 m) 1))) fun u =>
        forceTerm (Nat.add v (Nat.shiftRight x m)) fun v => ih (Nat.succ t) u v) n

/-- **The test of a part of a sum**: the terms `a ≤ t < a + n`. -/
def chunk (m : ℕ) (f : ℕ → ℕ) (a n lo hi : ℕ) : Bool := chunkLoop m lo hi f n a 0 0

theorem forceTerm_eq (x : ℕ) (k : ℕ → Bool) : forceTerm x k = k x := by cases x <;> rfl

theorem chunkLoop_sound {m lo hi : ℕ} {f : ℕ → ℕ} : ∀ (n t u v : ℕ),
    chunkLoop m lo hi f n t u v = true →
      (∀ s ∈ Ico t (t + n), f s ≠ 0) ∧ lo ≤ u + ∑ s ∈ Ico t (t + n), f s % 2 ^ m ∧
        v + ∑ s ∈ Ico t (t + n), f s / 2 ^ m ≤ hi
  | 0, t, u, v, h => by
    have h' : (Nat.ble lo u && Nat.ble v hi) = true := h
    rw [Bool.and_eq_true] at h'
    simpa using And.intro (Nat.le_of_ble_eq_true h'.1) (Nat.le_of_ble_eq_true h'.2)
  | n + 1, t, u, v, h => by
    have h' : (forceTerm t fun t => forceTerm (f t) fun x => Nat.ble 1 x &&
      forceTerm (u + (x &&& (2 ^ m - 1))) fun u =>
        forceTerm (v + (x >>> m)) fun v => chunkLoop m lo hi f n (t + 1) u v) = true := h
    simp only [forceTerm_eq] at h'
    rw [Bool.and_eq_true] at h'
    obtain ⟨h₁, h₂⟩ := h'
    obtain ⟨h₃, this⟩ := chunkLoop_sound n (t + 1) _ _ h₂
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at this
    have hs (g : ℕ → ℕ) : ∑ s ∈ Ico t (t + (n + 1)), g s =
        g t + ∑ s ∈ Ico (t + 1) (t + 1 + n), g s := by
      rw [sum_eq_sum_Ico_succ_bot (by omega), show t + (n + 1) = t + 1 + n by omega]
    rw [hs, hs]
    refine ⟨fun s hs' => ?_, by rw [← add_assoc]; exact this.1, by rw [← add_assoc]; exact this.2⟩
    rcases Nat.eq_or_lt_of_le (mem_Ico.mp hs').1 with h | h
    · subst h
      have := Nat.le_of_ble_eq_true h₁
      omega
    · exact h₃ s (mem_Ico.mpr ⟨h, by have := (mem_Ico.mp hs').2; omega⟩)

/-- **Soundness of the test**, if the numbers `f t` contain bounds of the terms. -/
theorem chunk_sound {P C m : ℕ} {S : ℕ → ℝ} {f : ℕ → ℕ} {a n lo hi : ℕ}
    (hf : ∀ t, a ≤ t → t < a + n → f t ≠ 0 → ((f t % 2 ^ m : ℕ) : ℝ) ≤ S t * 2 ^ P + C ∧
      S t * 2 ^ P + C ≤ ((f t / 2 ^ m : ℕ) : ℝ)) (h : chunk m f a n lo hi = true) :
    Between P C S a (a + n) lo hi := by
  obtain ⟨h₀, h₁, h₂⟩ := chunkLoop_sound n a 0 0 h
  rw [zero_add] at h₁ h₂
  refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
  · refine le_trans (Nat.cast_le.mpr h₁) ?_
    rw [Nat.cast_sum]
    exact sum_le_sum fun t ht => (hf t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2 (h₀ t ht)).1
  · refine le_trans ?_ (Nat.cast_le.mpr h₂)
    rw [Nat.cast_sum]
    exact sum_le_sum fun t ht => (hf t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2 (h₀ t ht)).2

/-- A double sum as a sum over one index. -/
theorem sum_rows (g : ℕ → ℕ → ℝ) (n : ℕ) : ∀ m : ℕ,
    ∑ i ∈ range m, ∑ j ∈ range n, g i j = ∑ t ∈ range (m * n), g (t / n) (t % n)
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, sum_rows g n m, Nat.succ_mul, sum_range_add]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hn : 0 < n := by omega
    rw [Nat.mul_comm m n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj', Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj', Nat.add_zero]

end QED.FourLoop.SetFourA.Num.NodeChunk
end
