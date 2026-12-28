/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceBlade
public import QED.FourLoop.SetFour.TraceModel
import Mathlib.Tactic.Module

/-!
# Blades as numbers

A number below `128` is a blade: the antisymmetric product of the vectors `u 0, ..., u 6` whose
bits are set, in increasing order.

* `Blades.F`: the blade of a number;
* `mul_vec`: the antisymmetric product with one of the vectors from the right;
* `blade_mul`: the product with a slashed vector from the right;
* `sum_index`: the sum over an index whose unit vector is a factor.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

open QED.FourLoop.TraceModel (grade above)

/-! ### Lists of bits -/

/-- The bits of a blade in increasing order. -/
def bits (b : ℕ) : List ℕ := (List.range 7).filter fun j => b.testBit j

/-- The bits below `i`. -/
def lower (b i : ℕ) : List ℕ := (List.range i).filter fun j => b.testBit j

/-- The bits above `i`. -/
def upper (b i : ℕ) : List ℕ := (List.range 7).filter fun j => decide (i < j) && b.testBit j

theorem bits_split : ∀ i < 7, ∀ b < 128,
    bits b = lower b i ++ (if b.testBit i then [i] else []) ++ upper b i ∧
      (upper b i).length = above b i ∧
      (b.testBit i = false → b + 2 ^ i < 128 ∧ bits (b + 2 ^ i) = lower b i ++ [i] ++ upper b i) ∧
      (b.testBit i = true → 2 ^ i ≤ b ∧ bits (b - 2 ^ i) = lower b i ++ upper b i) := by
  decide +kernel

theorem length_bits : ∀ b < 128, (bits b).length = grade b := by decide +kernel

/-- For each element of a list: the number of elements after it, the element, and the others. -/
def cuts {α : Type*} : List α → List (ℕ × α × List α)
  | [] => []
  | a :: l => (l.length, a, l) :: (cuts l).map fun t => (t.1, t.2.1, a :: t.2.2)

theorem cuts_bits : ∀ b < 128, cuts (bits b) =
    (bits b).map fun j => (above b j, j, bits (b - 2 ^ j)) := by decide +kernel

/-! ### Antisymmetric products -/

variable {R : Type*} [CommRing R] {D : ℕ}

theorem wedge_append (l m : List (Fin D → R)) : wedge (l ++ m) = wedge l * wedge m := by
  simp only [wedge, List.map_append, List.prod_append]

theorem wedge_single (v : Fin D → R) : wedge [v] = vec v := by
  simp only [wedge, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem wedge_mul_vec (l : List (Fin D → R)) (v : Fin D → R) :
    wedge l * vec v = (-1 : R) ^ l.length • (vec v * wedge l) := by
  rw [← vec_mul_flip, flip_wedge, mul_smul_comm]

theorem flip_cut_wedge {α : Type*} (v : Fin D → R) (u : α → Fin D → R) (l : List α) :
    flip (cut v (wedge (l.map u))) = ((cuts l).map fun t =>
      ((-1) ^ t.1 * form R D v (u t.2.1)) • wedge (t.2.2.map u)).sum := by
  induction l with
  | nil => simp only [List.map_nil, wedge, List.prod_nil, cut_one, map_zero, cuts, List.sum_nil]
  | cons a l h =>
    rw [List.map_cons, wedge_cons, flip_cut_vec_mul, h, flip_wedge, cuts, List.map_cons,
      List.sum_cons, List.length_map, smul_smul, mul_comm, List.map_map]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, List.map_cons, wedge_cons, mul_smul_comm]

/-- The blade of a number. -/
def blade (u : ℕ → Fin D → R) (b : ℕ) : Ext R D := wedge ((bits b).map u)

variable (u : ℕ → Fin D → R)

/-- **The antisymmetric product with one of the vectors from the right.** -/
theorem blade_mul_vec {i b : ℕ} (hi : i < 7) (hb : b < 128) : blade u b * vec (u i) =
    if b.testBit i then 0 else (-1 : R) ^ above b i • blade u (b + 2 ^ i) := by
  obtain ⟨h1, h2, h3, -⟩ := bits_split i hi b hb
  have h : (upper b i).length = ((upper b i).map u).length := (List.length_map u).symm
  rw [blade, blade, h1]
  split_ifs with hs
  · rw [List.map_append, List.map_append, wedge_append, wedge_append, mul_assoc, wedge_mul_vec,
      List.map_cons, List.map_nil, wedge_single, mul_smul_comm, mul_assoc,
      vec_vec, mul_zero, smul_zero]
  · rw [(h3 (by simpa using hs)).2, List.append_nil, List.map_append, List.map_append,
      List.map_append, wedge_append, wedge_append, wedge_append, mul_assoc, wedge_mul_vec, ← h, h2,
      List.map_cons, List.map_nil, wedge_single, mul_smul_comm, mul_assoc]

/-- A blade with the factor `i`, which is put at the end. -/
theorem blade_eq_mul_vec {i b : ℕ} (hi : i < 7) (hb : b < 128) (h : b.testBit i = true) :
    blade u b = (-1 : R) ^ above b i • (blade u (b - 2 ^ i) * vec (u i)) := by
  obtain ⟨h1, h2, -, h3⟩ := bits_split i hi b hb
  have h5 : (upper b i).length = ((upper b i).map u).length := (List.length_map u).symm
  rw [blade, blade, h1, (h3 h).2, ite_eq_left h, List.map_append, List.map_append, List.map_append,
    wedge_append, wedge_append, wedge_append, mul_assoc, mul_assoc, wedge_mul_vec, ← h5, h2,
    List.map_cons, List.map_nil, wedge_single, mul_smul_comm, smul_smul, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul]

theorem flip_cut_blade {b : ℕ} (hb : b < 128) (v : Fin D → R) : flip (cut v (blade u b)) =
    ∑ j ∈ range 7, if b.testBit j then
      ((-1) ^ (above b j + 1) * ∑ a, v a * u j a) • blade u (b - 2 ^ j) else 0 := by
  rw [blade, flip_cut_wedge, cuts_bits b hb, List.map_map, bits, ← Finset.sum_filter]
  have h : ((range 7).filter fun j => b.testBit j = true) =
      ((List.range 7).filter fun j => b.testBit j).toFinset := by
    ext j
    simp
  rw [h, List.sum_toFinset _ (List.nodup_range.filter _)]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, form_apply, pow_succ, blade]
  congr 1
  ring

variable {A : Type*} [Ring A] [Algebra R A] (G : Gammas R A D) [Invertible (2 : R)]

/-- **The product of a blade with a slashed vector from the right.** -/
theorem blade_mul {b : ℕ} (hb : b < 128) (v : Fin D → R) :
    G.blade (blade u b) * G.slash v = G.blade (blade u b * vec v) +
      ∑ j ∈ range 7, if b.testBit j then
        ((-1) ^ (above b j + 1) * ∑ a, v a * u j a) • G.blade (blade u (b - 2 ^ j)) else 0 := by
  rw [Gammas.blade_mul_slash, rightOp_eq, map_add, flip_cut_blade u hb, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_smul]
  · rw [map_zero]

/-- The sum of `γ_ν a γ_ν` over `ν` for a blade. -/
theorem sum_around {b : ℕ} (hb : b < 128) : ∑ a, G.g a * G.blade (blade u b) * G.g a =
    ((-1) ^ (grade b + 1) * ((D : R) - (2 * grade b : ℕ))) • G.blade (blade u b) := by
  rw [blade, G.sum_blade, List.length_map, length_bits b hb, Nat.cast_mul, Nat.cast_ofNat]

/-- **The sum over an index whose unit vector is the factor `i`.** -/
theorem sum_index {i b : ℕ} (hi : i < 7) (hb : b < 128) (h : b.testBit i = true)
    (u : Fin D → ℕ → Fin D → R) (w : ℕ → Fin D → R) (h1 : ∀ a, u a i = Pi.single a 1)
    (h2 : ∀ a, ∀ j, j ≠ i → u a j = w j) : ∑ a, G.blade (blade (u a) b) * G.g a =
      ((-1) ^ (1 + above b i) * ((D : R) - (grade b - 1 : ℕ))) •
        G.blade (blade w (b - 2 ^ i)) := by
  obtain ⟨h3, h4, -, h5⟩ := bits_split i hi b hb
  have h6 (a) : blade (u a) (b - 2 ^ i) = blade w (b - 2 ^ i) := by
    rw [blade, blade, (h5 h).2]
    refine congrArg wedge (List.map_congr_left fun j hj => h2 a j ?_)
    rintro rfl
    rcases List.mem_append.mp hj with hj | hj
    · simp [lower] at hj
    · simp [upper] at hj
  have h7 : (bits (b - 2 ^ i)).length = grade b - 1 := by
    rw [← length_bits b hb, h3, (h5 h).2, ite_eq_left h]
    simp only [List.length_append, List.length_singleton]
    omega
  simp only [blade_eq_mul_vec _ hi hb h, h6, h1, map_smul, smul_mul_assoc, ← Finset.smul_sum]
  rw [blade, G.sum_open, List.length_map, h7, smul_smul]
  congr 1
  ring

end QED.FourLoop.TraceBlade.Code

end
