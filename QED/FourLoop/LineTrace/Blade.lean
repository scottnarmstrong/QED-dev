/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceModelCut

/-!
# Antisymmetric products of eleven vectors as numbers

The lowest eleven bits of a number are a blade: the antisymmetric product of the vectors
`u 0, ..., u 10` whose bits are set, in increasing order. A slashed vector may come from the left
or from the right.

* `bits`, `blade`: the letters and the antisymmetric product;
* `pas`: the number of letters that a factor passes when it comes from one of the two sides;
* `sideMul`: the product from one of the two sides;
* `side_vec`: the antisymmetric product with one of the vectors;
* `side_slash`: **the product with a slashed vector**;
* `sum_index`: the sum over an index whose unit vector is a letter;
* `sum_around`: the sum over an index around the product.
-/

@[expose] public section

open Finset QED.FourLoop.TraceBlade

namespace QED.FourLoop.LineTrace

/-! ### Lists of bits -/

/-- The letters of a blade in increasing order. -/
def bits (b : ℕ) : List ℕ := (List.range 11).filter fun j => b.testBit j

/-- The letters before the place `i`. -/
def low (b i : ℕ) : List ℕ := (List.range i).filter fun j => b.testBit j

/-- The letters after the place `i`. -/
def up (b i : ℕ) : List ℕ := (List.range' (i + 1) (10 - i)).filter fun j => b.testBit j

/-- The number of letters. -/
def grade (b : ℕ) : ℕ := (bits b).length

/-- The number of letters between the place `i` and the left end (`true`) or the right end. -/
def pas (side : Bool) (b i : ℕ) : ℕ := if side then (low b i).length else (up b i).length

/-- The numbers below `11` are those below `i`, then `i`, then the remaining ones above `i`. -/
theorem range_split {i : ℕ} (hi : i < 11) :
    List.range 11 = List.range i ++ i :: List.range' (i + 1) (10 - i) := by
  rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ,
    show 10 - i + 1 = 11 - i by omega]
  have h := List.range'_append (s := 0) (m := i) (n := 11 - i) (step := 1)
  rw [show 0 + 1 * i = i by omega, show i + (11 - i) = 11 by omega] at h
  exact h.symm

/-- The letters of a blade are those before the place `i`, then `i` if its bit is set, then those
after `i`. -/
theorem bits_split (b : ℕ) {i : ℕ} (hi : i < 11) :
    bits b = low b i ++ ((if b.testBit i then [i] else []) ++ up b i) := by
  rw [bits, range_split hi, List.filter_append, List.filter_cons, low, up]
  split_ifs <;> rfl

/-- The letters before the place `i` are the same for two numbers whose bits agree away from `i`. -/
theorem low_congr {b c i : ℕ} (h : ∀ j, j ≠ i → b.testBit j = c.testBit j) : low b i = low c i :=
  List.filter_congr fun j hj => h j (List.mem_range.mp hj).ne

/-- The letters after the place `i` are the same for two numbers whose bits agree away from `i`. -/
theorem up_congr {b c i : ℕ} (h : ∀ j, j ≠ i → b.testBit j = c.testBit j) : up b i = up c i :=
  List.filter_congr fun j hj => h j (by have := List.mem_range'_1.mp hj; omega)

/-- Two numbers with the same lowest eleven bits have the same letters. -/
theorem bits_congr {b c : ℕ} (h : ∀ j < 11, b.testBit j = c.testBit j) : bits b = bits c :=
  List.filter_congr fun j hj => h j (List.mem_range.mp hj)

/-- A number `j` is a letter of `b` if and only if `j < 11` and the bit `j` of `b` is set. -/
theorem mem_bits {b j : ℕ} : j ∈ bits b ↔ j < 11 ∧ b.testBit j = true := by
  rw [bits, List.mem_filter, List.mem_range]

/-- The letters of a blade are different from each other. -/
theorem nodup_bits (b : ℕ) : (bits b).Nodup := List.nodup_range.filter _

/-- The letters without the letter `i`, which stands after the letters `low b i`. -/
theorem bits_erase {b c i : ℕ} (hi : i < 11) (hb : b.testBit i = true) (hc : c.testBit i = false)
    (h : ∀ j, j ≠ i → c.testBit j = b.testBit j) :
    (bits b).erase i = bits c ∧ (bits b).idxOf i = (low b i).length := by
  have h1 : i ∉ low b i := fun h => by simp [low] at h
  rw [bits_split b hi, bits_split c hi, low_congr h, up_congr h, hb, hc]
  constructor
  · rw [List.erase_append_right _ h1]
    simp
  · rw [List.idxOf_append_of_notMem h1]
    simp

/-! ### Antisymmetric products -/

variable {R : Type*} [CommRing R] {D : ℕ}

/-- The contraction of a product of different letters with a vector. -/
theorem cut_wedge_letters (v : Fin D → R) (u : ℕ → Fin D → R) (l : List ℕ) (hl : l.Nodup) :
    cut v (wedge (l.map u)) = (l.map fun j =>
      ((-1) ^ l.idxOf j * form R D v (u j)) • wedge ((l.erase j).map u)).sum := by
  induction l with
  | nil => simp only [List.map_nil, wedge, List.prod_nil, cut_one, List.sum_nil]
  | cons a l h =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, wedge_cons, cut_vec_mul, h hl, List.map_cons, List.sum_cons,
      List.idxOf_cons_self, pow_zero, one_mul, List.erase_cons_head, sub_eq_add_neg, ← neg_mul,
      ← List.sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun j hj => ?_
    have hj' : a ≠ j := fun e => ha (e ▸ hj)
    rw [List.idxOf_cons_ne _ hj', List.erase_cons_tail (by simpa using hj'), List.map_cons,
      wedge_cons, mul_smul_comm, pow_succ, mul_neg_one, neg_mul, neg_mul, neg_smul, smul_neg]

variable (u : ℕ → Fin D → R)

/-- The antisymmetric product of the letters of a number. -/
def blade (b : ℕ) : Ext R D := wedge ((bits b).map u)

/-- The product of a concatenation of two lists of vectors is the product of the two products. -/
theorem wedge_append (l m : List (Fin D → R)) : wedge (l ++ m) = wedge l * wedge m := by
  simp only [wedge, List.map_append, List.prod_append]

/-- The product of a list with one vector is this vector in the exterior algebra. -/
theorem wedge_single (v : Fin D → R) : wedge [v] = vec v := by
  simp only [wedge, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- A vector that moves from the right of a product of `n` vectors to its left gives the sign `(-1)
^ n`. -/
theorem wedge_mul_vec (l : List (Fin D → R)) (v : Fin D → R) :
    wedge l * vec v = (-1 : R) ^ l.length • (vec v * wedge l) := by
  rw [← vec_mul_flip, flip_wedge, mul_smul_comm]

/-- A vector that moves from the left of a product of `n` vectors to its right gives the sign `(-1)
^ n`. -/
theorem vec_mul_wedge (l : List (Fin D → R)) (v : Fin D → R) :
    vec v * wedge l = (-1 : R) ^ l.length • (wedge l * vec v) := by
  rw [wedge_mul_vec, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The product of `x` with `y` from the left (`true`) or from the right. -/
def sideMul {A : Type*} [Mul A] (side : Bool) (x y : A) : A := if side then y * x else x * y

variable {u}

/-- **The antisymmetric product with a new letter.** -/
theorem side_vec (side : Bool) {b c i : ℕ} (hi : i < 11) (hb : b.testBit i = false)
    (hc : c.testBit i = true) (h : ∀ j, j ≠ i → c.testBit j = b.testBit j) :
    sideMul side (blade u b) (vec (u i)) = (-1 : R) ^ pas side b i • blade u c := by
  rw [blade, blade, bits_split b hi, bits_split c hi, low_congr h, up_congr h, hb, hc, sideMul, pas]
  simp only [ite_true, Bool.false_eq_true, ite_false, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, wedge_append, wedge_single]
  split_ifs
  · rw [← mul_assoc, vec_mul_wedge, List.length_map, smul_mul_assoc, mul_assoc]
  · rw [mul_assoc, wedge_mul_vec, List.length_map, mul_smul_comm]

/-- The antisymmetric product with a letter that is there is zero. -/
theorem side_vec_self (side : Bool) {b i : ℕ} (hi : i < 11) (hb : b.testBit i = true) :
    sideMul side (blade u b) (vec (u i)) = 0 := by
  rw [blade, bits_split b hi, hb, sideMul]
  simp only [ite_true, List.map_append, List.map_cons, List.map_nil, wedge_append, wedge_single]
  split_ifs
  · rw [← mul_assoc, vec_mul_wedge, smul_mul_assoc, mul_assoc, ← mul_assoc (vec (u i)) (vec (u i)),
      ExteriorAlgebra.ι_sq_zero, zero_mul, mul_zero, smul_zero]
  · rw [mul_assoc, mul_assoc, wedge_mul_vec, mul_smul_comm, vec_vec, smul_zero, mul_zero]

/-- The letter `i` taken out to the side. -/
theorem blade_eq_side (side : Bool) {b c i : ℕ} (hi : i < 11) (hb : b.testBit i = true)
    (hc : c.testBit i = false) (h : ∀ j, j ≠ i → c.testBit j = b.testBit j) :
    blade u b = (-1 : R) ^ pas side b i • sideMul side (blade u c) (vec (u i)) := by
  have h' (j) (hj : j ≠ i) : b.testBit j = c.testBit j := (h j hj).symm
  rw [side_vec side hi hc hb h', pas, pas, low_congr h, up_congr h, smul_smul, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul]

variable {A : Type*} [Ring A] [Algebra R A] (G : Gammas R A D)

/-- The contraction with a vector, as it occurs in the product from one side. -/
def sideCut (side : Bool) (v : Fin D → R) (x : Ext R D) : Ext R D :=
  if side then cut v x else flip (cut v x)

/-- The product of the matrix of an element of the exterior algebra with a slashed vector, from one
side, is the matrix of the wedge product plus the matrix of the contraction. -/
theorem side_blade_slash [Invertible (2 : R)] (side : Bool) (v : Fin D → R) (x : Ext R D) :
    sideMul side (G.blade x) (G.slash v) =
      G.blade (sideMul side x (vec v)) + G.blade (sideCut side v x) := by
  rw [sideMul, sideMul, sideCut]
  split_ifs
  · exact G.slash_mul_blade v x
  · rw [G.blade_mul_slash, rightOp_eq, map_add]

/-- The contraction of a blade with a vector. The number `out j` is the blade without the letter
`j`. -/
theorem sideCut_blade (side : Bool) (v : Fin D → R) (b : ℕ) (out : ℕ → ℕ)
    (h1 : ∀ j < 11, b.testBit j = true → (out j).testBit j = false)
    (h2 : ∀ j < 11, b.testBit j = true → ∀ k, k ≠ j → (out j).testBit k = b.testBit k) :
    sideCut side v (blade u b) = ∑ j ∈ range 11, if b.testBit j then
      ((-1) ^ (pas side b j + 1) * ∑ a, v a * u j a) • blade u (out j) else 0 := by
  have key : cut v (blade u b) = ∑ j ∈ range 11, if b.testBit j then
      ((-1) ^ ((low b j).length + 1) * ∑ a, v a * u j a) • blade u (out j) else 0 := by
    rw [blade, cut_wedge_letters v u _ (nodup_bits b), ← Finset.sum_filter]
    have h : ((range 11).filter fun j => b.testBit j = true) = (bits b).toFinset := by
      ext j
      rw [mem_filter, mem_range, List.mem_toFinset, mem_bits]
    rw [h, List.sum_toFinset _ (nodup_bits b)]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨hj, hs⟩ := mem_bits.mp hj
    obtain ⟨h3, h4⟩ := bits_erase hj hs (h1 j hj hs) (h2 j hj hs)
    rw [h3, h4, form_apply, blade, pow_succ]
    congr 1
    ring
  rw [sideCut]
  split_ifs with hs
  · subst hs
    exact key
  · rw [key, map_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    split_ifs with hb
    · have h3 : (bits (out j)).length = (low b j).length + (up b j).length := by
        rw [bits_split (out j) hj, h1 j hj hb, low_congr (h2 j hj hb), up_congr (h2 j hj hb)]
        simp
      rw [map_smul, blade, flip_wedge, List.length_map, h3, smul_smul, pas, ite_eq_right hs]
      congr 1
      have h4 : (-1 : R) ^ (low b j).length * (-1) ^ (low b j).length = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [pow_add _ (low b j).length (up b j).length, pow_succ, pow_succ]
      linear_combination (-(-1) ^ (up b j).length * ∑ a, v a * u j a) * h4
    · rw [map_zero]

end QED.FourLoop.LineTrace

end
