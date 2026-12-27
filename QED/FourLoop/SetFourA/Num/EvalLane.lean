/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalTable
import Mathlib.Tactic.Ring

/-!
# Sums of products from one product of packed numbers

If `a` and `b` are lists of `n` natural numbers, packed as digits in base `2 ^ w`, then the digit of
index `n - 1` of the product of the two packed numbers is `∑ a_i * b_(n - 1 - i)`, provided that the
sums belonging to the digits up to this index are below the base.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

open Finset

noncomputable section

/-- The number with the digits `f 0, ..., f (n - 1)` in base `2 ^ w`. -/
def packFun (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * 2 ^ (w * i)

/-- The number with the digits of a list in base `2 ^ w`. -/
def packList (w : ℕ) : List ℕ → ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0 fun c _ r => Nat.add c (Nat.shiftLeft r w)

theorem packList_cons (w c : ℕ) (l : List ℕ) :
    packList w (c :: l) = c + packList w l * 2 ^ w := by
  have h : packList w (c :: l) = Nat.add c (Nat.shiftLeft (packList w l) w) := rfl
  rw [h, left_eq]
  rfl

theorem packList_eq (w : ℕ) (l : List ℕ) :
    packList w l = packFun w (fun i => l.getD i 0) l.length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    unfold packFun at ih ⊢
    rw [packList_cons, ih, List.length_cons, sum_range_succ', sum_mul, add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      change l.getD i 0 * 2 ^ (w * i) * 2 ^ w = (c :: l).getD (i + 1) 0 * 2 ^ (w * (i + 1))
      rw [List.getD_cons_succ, Nat.mul_succ, pow_add]
      ring
    · simp

/-- Digits below the base give a number below the power of the base. -/
theorem packFun_lt {w : ℕ} {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2 ^ w) :
    packFun w f n < 2 ^ (w * n) := by
  induction n with
  | zero => simp [packFun]
  | succ n ih =>
    have h1 := ih fun i hi => h i (hi.trans n.lt_succ_self)
    have h2 := h n n.lt_succ_self
    unfold packFun at h1 ⊢
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    calc _ < 2 ^ (w * n) + f n * 2 ^ (w * n) := Nat.add_lt_add_right h1 _
      _ = 2 ^ (w * n) * (f n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2

/-- The product of two packed numbers, up to a multiple of the power `n` of the base. -/
theorem packFun_mul (w : ℕ) (f g : ℕ → ℕ) (n : ℕ) : ∃ R, packFun w f n * packFun w g n
    = packFun w (fun s => ∑ i ∈ range (s + 1), f i * g (s - i)) n + R * 2 ^ (w * n) := by
  have hsplit : ∀ i ∈ range n, ∃ r, packFun w g n
      = ∑ j ∈ range (n - i), g j * 2 ^ (w * j) + r * 2 ^ (w * (n - i)) := by
    intro i hi
    have hi' : n = (n - i) + i := (Nat.sub_add_cancel (mem_range.mp hi).le).symm
    refine ⟨∑ j ∈ range i, g (n - i + j) * 2 ^ (w * j), ?_⟩
    unfold packFun
    conv_lhs => rw [hi']
    rw [sum_range_add, sum_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.mul_add, pow_add]
    ring
  choose! r hr using hsplit
  refine ⟨∑ i ∈ range n, f i * r i, ?_⟩
  have h1 : packFun w f n * packFun w g n
      = ∑ i ∈ range n, (∑ j ∈ range (n - i), f i * g j * 2 ^ (w * (i + j))
        + f i * r i * 2 ^ (w * n)) := by
    conv_lhs => rw [packFun, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h2 : 2 ^ (w * n) = 2 ^ (w * i) * 2 ^ (w * (n - i)) := by
      rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (mem_range.mp hi).le]
    rw [hr i hi, h2, Nat.mul_add, mul_sum]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [Nat.mul_add, pow_add]
      ring
    · ring
  rw [h1, sum_add_distrib, ← sum_mul]
  congr 1
  rw [← sum_range_diag_flip n fun i j => f i * g j * 2 ^ (w * (i + j))]
  unfold packFun
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))]

/-- **A sum of products as one digit of a product.** -/
theorem lane_dot {w n : ℕ} {f g : ℕ → ℕ}
    (h : ∀ s ≤ n, ∑ i ∈ range (s + 1), f i * g (s - i) < 2 ^ w) :
    lane w (packFun w f (n + 1) * packFun w g (n + 1)) n
      = ∑ i ∈ range (n + 1), f i * g (n - i) := by
  obtain ⟨R, hR⟩ := packFun_mul w f g (n + 1)
  have hlow := packFun_lt (w := w) (f := fun s => ∑ i ∈ range (s + 1), f i * g (s - i)) (n := n)
    fun s hs => h s hs.le
  set c := fun s => ∑ i ∈ range (s + 1), f i * g (s - i) with hc
  have h1 : packFun w c (n + 1) = packFun w c n + c n * 2 ^ (w * n) := sum_range_succ _ _
  have h2 : packFun w c (n + 1) + R * 2 ^ (w * (n + 1))
      = packFun w c n + (c n + R * 2 ^ w) * 2 ^ (w * n) := by
    rw [h1, Nat.mul_succ, pow_add]
    ring
  rw [hR, h2, lane_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h n le_rfl)]

/-- The same for lists of equal length. -/
theorem lane_dot_list {w n : ℕ} {a b : List ℕ} (ha : a.length = n + 1) (hb : b.length = n + 1)
    (h : ∀ s ≤ n, ∑ i ∈ range (s + 1), a.getD i 0 * b.getD (s - i) 0 < 2 ^ w) :
    lane w (packList w a * packList w b) n
      = ∑ i ∈ range (n + 1), a.getD i 0 * b.getD (n - i) 0 := by
  rw [packList_eq, packList_eq, ha, hb]
  exact lane_dot h

end

end QED.FourLoop.SetFourA.Num.Eval
end
