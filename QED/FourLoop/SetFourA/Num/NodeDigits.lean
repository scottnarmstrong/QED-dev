/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalLane
public import QED.FourLoop.SetFourA.Num.NodeTable
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operations on all digits of a packed number

`packFun W f n` is the number with the digits `f 0, …, f (n - 1)` in base `2 ^ W`. If all digits are
below `2 ^ W`, then bitwise operations with a mask act on every digit separately. From this follow
the rules for the operations of `NodeTable`: the separation of the signs (`above_packFun`), the
extraction of a group of digits (`group_packFun`), and the cutting of all digits
(`shift_land_packFun`).
-/

public section
namespace QED.FourLoop.SetFourA.Num.NodeTable
open Eval Finset

variable {W n : ℕ} {f g m : ℕ → ℕ}

theorem packFun_succ (W : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    packFun W f (n + 1) = 2 ^ (W * n) * f n + packFun W f n := by
  rw [packFun, sum_range_succ, ← packFun]
  ring

theorem packFun_congr (h : ∀ i < n, f i = g i) : packFun W f n = packFun W g n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

/-- The binary digits of a packed number. -/
theorem testBit_packFun (hW : 0 < W) : ∀ {n : ℕ}, (∀ i < n, f i < 2 ^ W) → ∀ j,
    (packFun W f n).testBit j = (decide (j / W < n) && (f (j / W)).testBit (j % W))
  | 0, _, j => by simp [packFun]
  | n + 1, h, j => by
    have hlt : packFun W f n < 2 ^ (W * n) := packFun_lt fun i hi => h i (by omega)
    rw [packFun_succ, Nat.testBit_two_pow_mul_add _ hlt]
    have hj : j < W * n ↔ j / W < n := by rw [Nat.div_lt_iff_lt_mul hW, mul_comm]
    by_cases hjn : j < W * n
    · rw [ite_eq_left hjn, testBit_packFun hW (fun i hi => h i (by omega))]
      have h₁ := hj.mp hjn
      simp [h₁, Nat.lt_succ_of_lt h₁]
    · rw [ite_eq_right hjn]
      have h₁ : n ≤ j / W := not_lt.mp fun h => hjn (hj.mpr h)
      rcases h₁.eq_or_lt with h₂ | h₂
      · have h₃ : j - W * n = j % W := by
          have := Nat.div_add_mod j W
          rw [← h₂] at this
          omega
        rw [h₃, h₂]
        simp
      · have h₃ : W ≤ j - W * n := by
          have h₄ := Nat.div_add_mod j W
          have h₅ : W * (n + 1) ≤ W * (j / W) := Nat.mul_le_mul_left W h₂
          rw [Nat.mul_add] at h₅
          omega
        have h₄ : f n < 2 ^ (j - W * n) :=
          (h n (Nat.lt_succ_self n)).trans_le (Nat.pow_le_pow_right two_pos h₃)
        rw [Nat.testBit_lt_two_pow h₄]
        have : ¬ j / W < n + 1 := by omega
        simp [this]

/-- A shift and a mask act on every digit, if the mask removes what comes from the next digit. -/
theorem shift_land_packFun (hW : 0 < W) {B : ℕ} (hB : B ≤ W) (hf : ∀ i < n, f i < 2 ^ W)
    (hm : ∀ i < n, m i < 2 ^ (W - B)) :
    Nat.land (Nat.shiftRight (packFun W f n) B) (packFun W m n) =
      packFun W (fun i => (f i >>> B) &&& m i) n := by
  have hm' : ∀ i < n, m i < 2 ^ W := fun i hi =>
    (hm i hi).trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le W B))
  refine Nat.eq_of_testBit_eq fun j => ?_
  change ((packFun W f n >>> B) &&& packFun W m n).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_packFun hW hf, testBit_packFun hW hm',
    testBit_packFun hW fun i hi => Nat.and_lt_two_pow _ (hm' i hi)]
  by_cases hj : j / W < n
  · rw [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hb : j % W < W - B
    · have h₁ : (B + j) / W = j / W ∧ (B + j) % W = B + j % W := by
        have h₂ := Nat.div_add_mod j W
        have h₃ : B + j = B + j % W + W * (j / W) := by omega
        have h₄ : B + j % W < W := by omega
        rw [h₃, Nat.add_mul_div_left _ _ hW, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h₄,
          Nat.mod_eq_of_lt h₄, zero_add]
        exact ⟨rfl, rfl⟩
      rw [h₁.1, h₁.2]
      simp [hj]
    · have h₁ : (m (j / W)).testBit (j % W) = false := Nat.testBit_lt_two_pow
        ((hm _ hj).trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hb)))
      simp [h₁]
  · simp [hj]

/-- A mask acts on every digit. -/
theorem land_packFun (hW : 0 < W) (hf : ∀ i < n, f i < 2 ^ W) (hm : ∀ i < n, m i < 2 ^ W) :
    Nat.land (packFun W f n) (packFun W m n) = packFun W (fun i => f i &&& m i) n := by
  simpa using shift_land_packFun hW (Nat.zero_le W) hf (by simpa using hm)

theorem ones_eq (hW : 0 < W) (n : ℕ) : ones W n = packFun W (fun _ => 1) n := by
  have h : 1 < 2 ^ W := Nat.one_lt_two_pow hW.ne'
  have e := Nat.geomSum_eq (m := 2 ^ W) h n
  rw [← pow_mul] at e
  rw [packFun]
  simp only [one_mul, pow_mul]
  rw [e]
  rfl

theorem packFun_mul_right (W : ℕ) (f : ℕ → ℕ) (n c : ℕ) :
    packFun W f n * c = packFun W (fun i => f i * c) n := by
  rw [packFun, packFun, sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem packFun_add (W : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    packFun W f n + packFun W g n = packFun W (fun i => f i + g i) n := by
  simp only [packFun, ← sum_add_distrib, add_mul]

theorem packFun_sub (h : ∀ i < n, g i ≤ f i) :
    packFun W f n - packFun W g n = packFun W (fun i => f i - g i) n := by
  have e : packFun W f n = packFun W (fun i => f i - g i) n + packFun W g n := by
    rw [packFun_add]
    exact packFun_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm
  rw [e, Nat.add_sub_cancel]

/-- **The separation of the signs.** -/
theorem above_packFun {B : ℕ} (hB : B + 1 ≤ W) (hf : ∀ i < n, f i < 2 ^ (B + 1)) :
    above B (packFun W (fun _ => 1) n) (packFun W f n) = packFun W (fun i => f i - 2 ^ B) n := by
  have hW : 0 < W := by omega
  have hf' : ∀ i < n, f i < 2 ^ W := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right two_pos hB)
  have hp : 0 < 2 ^ B := Nat.two_pow_pos B
  have e₁ := shift_land_packFun (m := fun _ => 1) hW (by omega : B ≤ W) hf'
    fun i _ => Nat.one_lt_two_pow (by omega)
  rw [above, force_eq, e₁]
  have e₂ : packFun W (fun i => (f i >>> B) &&& 1) n = packFun W (fun i => f i / 2 ^ B) n := by
    refine packFun_congr fun i hi => ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
    exact hf i hi
  rw [e₂]
  have e₃ : Nat.sub (Nat.shiftLeft (packFun W (fun i => f i / 2 ^ B) n) B)
      (packFun W (fun i => f i / 2 ^ B) n) =
        packFun W (fun i => f i / 2 ^ B * 2 ^ B - f i / 2 ^ B) n := by
    change packFun W (fun i => f i / 2 ^ B) n <<< B - _ = _
    rw [Nat.shiftLeft_eq, packFun_mul_right]
    exact packFun_sub fun i _ => Nat.le_mul_of_pos_right _ hp
  rw [e₃, land_packFun hW hf' fun i hi => (Nat.sub_le _ _).trans_lt
    ((Nat.div_mul_le_self _ _).trans_lt (hf' i hi))]
  refine packFun_congr fun i hi => ?_
  have h₁ : f i / 2 ^ B < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
    exact hf i hi
  rcases Nat.lt_or_ge (f i) (2 ^ B) with h₂ | h₂
  · rw [Nat.div_eq_of_lt h₂, Nat.sub_eq_zero_of_le h₂.le]
    simp
  · have h₃ : f i / 2 ^ B = 1 := le_antisymm (by omega) ((Nat.one_le_div_iff hp).mpr h₂)
    rw [h₃, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_sub_mod h₂, Nat.mod_eq_of_lt]
    have := hf i hi
    rw [pow_succ] at this
    omega

/-- The lower and the upper digits. -/
theorem packFun_split (W : ℕ) (f : ℕ → ℕ) (a c : ℕ) :
    packFun W f (a + c) = packFun W f a + 2 ^ (W * a) * packFun W (fun i => f (a + i)) c := by
  rw [packFun, sum_range_add, packFun, packFun, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.mul_add, pow_add]; ring

/-- **A group of digits.** -/
theorem group_packFun (hf : ∀ i < n, f i < 2 ^ W) {a c : ℕ} (h : a + c ≤ n) :
    Nat.mod (Nat.shiftRight (packFun W f n) (W * a)) (Nat.pow 2 (W * c)) =
      packFun W (fun i => f (a + i)) c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  change (packFun W f (a + c + d) >>> (W * a)) % 2 ^ (W * c) = _
  rw [Nat.shiftRight_eq_div_pow, add_assoc, packFun_split W f a (c + d),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (packFun_lt fun i hi => hf i (by omega)), zero_add, packFun_split W _ c d,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packFun_lt fun i hi => hf _ (by omega))]

end QED.FourLoop.SetFourA.Num.NodeTable
end
