/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.IntegralRows

/-!
# Move Bit Packing

How to pack and extract fixed-width digits for changes of variables.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveRowProof

/-- Packs a sequence of digits in fields of a given bit width. -/
def pack (W n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * 2 ^ (W * i)

/-- Extracts a digit of a given bit width at index `i`. -/
def digit (W x i : ℕ) : ℕ := x / 2 ^ (W * i) % 2 ^ W

/-- A packing of `n + 1` digits is the first digit plus the packing of the others shifted by one
field. -/
theorem pack_succ (W n : ℕ) (f : ℕ → ℕ) :
    pack W (n + 1) f = f 0 + pack W n (fun i => f (i + 1)) * 2 ^ W := by
  rw [pack, sum_range_succ', pack, Finset.sum_mul]
  simp only [mul_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.mul_succ, pow_add, mul_assoc]

/-- The packing depends only on the digits below `n`. -/
theorem pack_congr (W n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack W n f = pack W n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

/-- The packing of zeros is zero. -/
theorem pack_zero (W n : ℕ) : pack W n (fun _ => 0) = 0 := by simp [pack]

/-- The packing is additive in the digits. -/
theorem pack_add (W n : ℕ) (f g : ℕ → ℕ) :
    pack W n (fun i => f i + g i) = pack W n f + pack W n g := by
  simp only [pack, add_mul, sum_add_distrib]

/-- A common factor of all digits can be taken out of the packing. -/
theorem pack_mul (W n x : ℕ) (f : ℕ → ℕ) :
    pack W n (fun i => f i * x) = pack W n f * x := by
  rw [pack, pack, Finset.sum_mul]
  exact sum_congr rfl fun i _ => by ac_rfl

/-- A packing of `n` digits below `2 ^ W` is below `2 ^ (W * n)`. -/
theorem pack_lt (W n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ W) :
    pack W n f < 2 ^ (W * n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h0 := hf 0 (by omega)
    have h1 := ih (fun i => f (i + 1)) fun i hi => hf (i + 1) (by omega)
    rw [pack_succ, Nat.mul_succ, pow_add]
    exact calc
      _ < 2 ^ W + pack W n (fun i => f (i + 1)) * 2 ^ W := Nat.add_lt_add_right h0 _
      _ = (pack W n (fun i => f (i + 1)) + 1) * 2 ^ W := by rw [add_mul, one_mul, add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ h1

/-- The digit `i` of a packing of digits below `2 ^ W` is `f i` for `i < n`, and else zero. -/
theorem digit_pack (W n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ W) (i : ℕ) :
    digit W (pack W n f) i = if i < n then f i else 0 := by
  induction n generalizing f i with
  | zero => simp [digit, pack]
  | succ n ih =>
    have h0 := hf 0 (by omega)
    rw [pack_succ]
    cases i with
    | zero =>
      simp only [digit, mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
        Nat.zero_lt_succ, ite_true]
      exact Nat.mod_eq_of_lt h0
    | succ i =>
      simp only [digit, Nat.mul_succ, pow_add]
      rw [mul_comm (2 ^ (W * i)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
      simpa only [digit, Nat.succ_lt_succ_iff] using ih _ (fun j hj => hf (j + 1) (by omega)) i

/-- The lowest `k` fields of a packing are the packing of the first `k` digits. -/
theorem mod_pack (W n k : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ W) (hk : k ≤ n) :
    pack W n f % 2 ^ (W * k) = pack W k f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pack, sum_range_add]
  have h : (∑ i ∈ range j, f (k + i) * 2 ^ (W * (k + i))) =
      pack W j (fun i => f (k + i)) * 2 ^ (W * k) := by
    rw [pack, Finset.sum_mul]
    exact sum_congr rfl fun i _ => by rw [Nat.mul_add, pow_add]; ac_rfl
  rw [h, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (pack_lt W k f fun i hi => hf i (by omega))

/-- The number `ones W n` is the packing of `n` ones. -/
theorem ones_pack (W n : ℕ) (hW : 0 < W) : ones W n = pack W n (fun _ => 1) := by
  have hpos : 0 < 2 ^ W - 1 := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hW
    simp only [pow_zero] at this
    omega
  have h : pack W n (fun _ => 1) * (2 ^ W - 1) + 1 = 2 ^ (W * n) := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack, sum_range_succ, one_mul, ← pack, add_mul, add_assoc,
        add_comm (2 ^ (W * n) * (2 ^ W - 1)), ← add_assoc, ih, Nat.mul_succ, pow_add]
      calc
        _ = 2 ^ (W * n) * (1 + (2 ^ W - 1)) := by rw [mul_add, mul_one]
        _ = _ := by rw [add_comm 1, Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide) W))]
  change (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ hpos]

/-- The product of `ones W n` with `x` is the packing of `n` copies of `x`. -/
theorem repeated (W n x : ℕ) (hW : 0 < W) : ones W n * x = pack W n (fun _ => x) := by
  rw [ones_pack W n hW, ← pack_mul]
  exact pack_congr _ _ fun _ _ => one_mul _

/-- A digit of a bitwise "and" is the "and" of the digits. -/
theorem digit_land (W x y i : ℕ) :
    digit W (x &&& y) i = digit W x i &&& digit W y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < W <;>
    simp [digit, Nat.testBit_div_two_pow, hb]

/-- The bitwise "and" of `x` with a packing is the packing of the digitwise "and". -/
theorem land_pack (W n x : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ W) :
    x &&& pack W n f = pack W n (fun i => digit W x i &&& f i) := by
  induction n generalizing x f with
  | zero => simp [pack]
  | succ n ih =>
    have hx : x % 2 ^ W + x / 2 ^ W * 2 ^ W = x := by
      rw [mul_comm, add_comm, Nat.div_add_mod]
    conv_lhs => rw [← hx, pack_succ]
    rw [land_lane _ _ _ _ _ (Nat.mod_lt _ (by positivity)) (hf 0 (by omega)),
      ih _ _ (fun i hi => hf (i + 1) (by omega)), pack_succ]
    congr 1
    · simp [digit]
    · congr 1
      exact pack_congr _ _ fun i _ => by rw [digit, digit, Nat.mul_succ, pow_add,
          Nat.div_div_eq_div_mul, mul_comm (2 ^ W)]

/-- A number below `2 ^ (W * n)` is the packing of its first `n` digits. -/
theorem pack_unique (W n : ℕ) (x : ℕ) (hx : x < 2 ^ (W * n)) :
    pack W n (digit W x) = x := by
  induction n generalizing x with
  | zero => simpa [pack] using (show x = 0 by simp only [mul_zero, pow_zero] at hx; omega).symm
  | succ n ih =>
    rw [pack_succ]
    have h0 : digit W x 0 = x % 2 ^ W := by simp [digit]
    rw [h0]
    have h : (fun i => digit W x (i + 1)) = digit W (x / 2 ^ W) := by
      funext i
      rw [digit, digit, Nat.mul_succ, pow_add, Nat.div_div_eq_div_mul, mul_comm (2 ^ W)]
    rw [h, ih _ ?_, mul_comm, add_comm, Nat.div_add_mod]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rwa [Nat.mul_succ, pow_add] at hx)

/-- The sum of the digits times the powers of their fields over `List.range n` is the packing. -/
theorem pack_range (W n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map (fun i => f i * 2 ^ (W * i))).sum = pack W n f := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton, pack, sum_range_succ]

/-- The function `packD` is the packing in fields of four bits. -/
theorem packD_eq (n : ℕ) (f : ℕ → ℕ) : packD n f = pack 4 n f := by
  induction n generalizing f with
  | zero => simp [packD, pack]
  | succ n ih => rw [packD, pack_succ, ih]; congr 1; exact mul_comm _ _

/-- The digit in base `16` is the digit of four bits. -/
theorem digit4 (x i : ℕ) : digit 4 x i = dgt x i := by
  simp only [digit, dgt, pow_mul]
  rfl

end QED.FourLoop.GroupV.Relations.MoveRowProof
