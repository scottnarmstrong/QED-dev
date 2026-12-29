/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointTarget

/-!
# Checking the Laurent identity with integers

The target, table remainder and readout may use different denominators.
The multiplier four clears all the shell divisors, including the squares.
A finite list of relevant labels suffices when the three inputs vanish
outside that list.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- A denominator for each nonnegative order, common to the 283 entries of that order. -/
structure Weights where
  den : ℕ → ℤ
  nz : ∀ j, den j ≠ 0
  digit : ℕ → ℕ → ℤ

/-- The decoded weights. -/
def Weights.c (W : Weights) (i j : ℕ) : ℚ := W.digit i j / (W.den j : ℚ)

/-- Extend an array by zero at negative orders. -/
def atOrder (v : ℕ → ℤ) (j : ℤ) : ℤ := if j < 0 then 0 else v j.toNat

/-- Four times the coefficient of a label, using integers throughout. -/
def Family.scaled {n : ℕ} (D : Family n) (i : Fin n) (y : ℕ) : ℤ :=
  2 ^ (2 - D.power i) * ((D.terms i).map fun u => if u.1 = y then u.2.2 else 0).sum

/-- Checking an integer array and then decoding is equivalent to the rational convention. -/
theorem Family.cast_scaled {n : ℕ} (D : Family n) {i : Fin n} (y : ℕ) (hp : D.power i ≤ 2) :
    (D.scaled i y : ℚ) = 4 * D.q i y := by
  have h : (2 : ℚ) ^ (2 - D.power i) * D.den i = 4 := by
    rw [den, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hp]
    norm_num
  have hd : (D.den i : ℚ) ≠ 0 := by exact_mod_cast (D.family.pos i).ne'
  simp only [scaled, q, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_list_sum,
    List.map_map, Function.comp_def, apply_ite Int.cast, Int.cast_zero]
  rw [← mul_div_assoc, eq_div_iff hd, mul_right_comm, h]

namespace Reduction

variable {n : ℕ} (A : Reduction) (num : ℕ → List ℤ) (D : Family n)
  (f : Fin 857 → Fin n) (W : Weights)

/-- The cross multiplication to check, in stored order `k = j + N`. -/
def Cross (y k : ℕ) : Prop :=
  let j := (k : ℤ) - A.N
  let u := W.den j.toNat
  4 * u * A.table.Den * atOrder (fun q => (num y).getD q 0) j =
    4 * u * (A.table.g y).getD k 0 + ∑ i ∈ range 283,
      A.table.Den * atOrder (W.digit i) j * D.scaled (f (shellSlot i)) y

/-- Coverage of a finite collection of labels by the stored data. -/
def Support (K : Finset ℕ) : Prop :=
  ∀ y, Relations.LabOk y → Relations.zeroLab y = false → y ∉ K →
    num y = [] ∧ A.table.g y = [] ∧
      ∀ i ∈ range 283, ∀ u ∈ D.terms (f (shellSlot i)), u.1 ≠ y

/-- The order is in the stored window, even when a negative power is requested. -/
theorem order_eq (y k : ℕ) (hk : k < A.N + 5) :
    A.order y ((k : ℤ) - A.N) = ((A.table.g y).getD k 0 : ℚ) / A.table.Den := by
  rw [order, Relations.Stored.storedOrder, ite_eq_left (by omega), sub_add_cancel,
    Int.toNat_natCast]

/-- Exact decoding of one integer comparison with denominator four for the basis. -/
private theorem clear_denominators {u d g v : ℤ} {w b : ℕ → ℤ} {q : ℕ → ℚ}
    (hu : u ≠ 0) (hd : d ≠ 0) (hb : ∀ i, (b i : ℚ) = 4 * q i)
    (h : 4 * u * d * v = 4 * u * g + ∑ i ∈ range 283, d * w i * b i) :
    (v : ℚ) = g / (d : ℚ) + ∑ i ∈ range 283, w i / (u : ℚ) * q i := by
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h' := congrArg (fun a : ℤ => (a : ℚ)) h
  push_cast at h'
  apply mul_left_cancel₀ (show 4 * (u : ℚ) * d ≠ 0 by positivity)
  rw [h', mul_add, mul_sum]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
  · field_simp
  · rw [hb]
    field_simp

/-- Cross multiplications imply the rational statement at every nonzero label. -/
theorem seam_of_cross (hd : A.table.Den ≠ 0) (hp : ∀ i, D.power (f i) ≤ 2)
    (h : ∀ y, Relations.LabOk y → Relations.zeroLab y = false →
      ∀ k < A.N + 5, A.Cross num D f W y k) : A.Seam num D f W.c := by
  intro y hy hz k hk
  rw [A.order_eq y k hk]
  let j := (k : ℤ) - A.N
  have ht : polynomialOrder (num y) j = (atOrder (fun m => (num y).getD m 0) j : ℚ) := by
    by_cases hn : j < 0
    · simp [atOrder, polynomialOrder, hn, not_le.mpr hn]
    · simp [atOrder, polynomialOrder, hn, le_of_not_gt hn]
  have hw (i : ℕ) : coefficient W.c i j = atOrder (W.digit i) j / (W.den j.toNat : ℚ) := by
    by_cases hn : j < 0 <;> simp [atOrder, coefficient, Weights.c, hn]
  rw [ht]
  unfold j at hw
  simp_rw [hw]
  exact clear_denominators (W.nz _) hd (fun i => D.cast_scaled y (hp (shellSlot i)))
    (h y hy hz k hk)

/-- Outside the support all three contributions vanish. -/
theorem seam_of_support (hd : A.table.Den ≠ 0) (hp : ∀ i, D.power (f i) ≤ 2)
    {K : Finset ℕ} (hs : A.Support num D f K)
    (h : ∀ y ∈ K, Relations.LabOk y → Relations.zeroLab y = false →
      ∀ k < A.N + 5, A.Cross num D f W y k) : A.Seam num D f W.c := by
  apply A.seam_of_cross num D f W hd hp
  intro y hy hz k hk
  by_cases hK : y ∈ K
  · exact h y hK hy hz k hk
  obtain ⟨ht, hg, he⟩ := hs y hy hz hK
  have H (i : ℕ) (hi : i ∈ range 283) : D.scaled (f (shellSlot i)) y = 0 := by
    unfold Family.scaled
    exact mul_eq_zero_of_right _ (List.sum_eq_zero fun b hb => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
      exact ite_eq_right (he i hi u hu))
  dsimp only [Cross]
  rw [sum_eq_zero (fun i hi => by rw [H i hi, mul_zero])]
  simp [ht, hg, atOrder]

end Reduction

end QED.FourLoop.GroupV.OtherFive
