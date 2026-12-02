/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2HPL
public import QED.Polylog.HPLShuffle

/-!
# Shuffle expansion of the second radial expression
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

private theorem i5C2ShufflePair1 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [one] x * hpl [one] x = 2 * hpl [one, one] x := by
  have h := hpl_mul_hpl [one] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [one] x * hpl [one, one] x = 3 * hpl [one, one, one] x := by
  have h := hpl_mul_hpl [one] [one, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair3 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [one, one, one] x = hpl [zero, one, one, one] x + hpl [one, zero, one, one]
      x + hpl [one, one, zero, one] x + hpl [one, one, one, zero] x := by
  have h := hpl_mul_hpl [zero] [one, one, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair4 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [one, one] x = hpl [zero, one, one] x + hpl [one, zero, one] x + hpl [one,
      one, zero] x := by
  have h := hpl_mul_hpl [zero] [one, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair5 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [zero, one, one] x = 2 * hpl [zero, zero, one, one] x + hpl [zero, one,
      zero, one] x + hpl [zero, one, one, zero] x := by
  have h := hpl_mul_hpl [zero] [zero, one, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair6 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [one, zero, one] x = hpl [zero, one, zero, one] x + 2 * hpl [one, zero,
      zero, one] x + hpl [one, zero, one, zero] x := by
  have h := hpl_mul_hpl [zero] [one, zero, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair7 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [one, one, zero] x = hpl [zero, one, one, zero] x + hpl [one, zero, one,
      zero] x + 2 * hpl [one, one, zero, zero] x := by
  have h := hpl_mul_hpl [zero] [one, one, zero] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair8 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [one] x = hpl [zero, one] x + hpl [one, zero] x := by
  have h := hpl_mul_hpl [zero] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair9 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [zero, one] x = 2 * hpl [zero, zero, one] x + hpl [zero, one, zero] x := by
  have h := hpl_mul_hpl [zero] [zero, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair10 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [one, zero] x = hpl [zero, one, zero] x + 2 * hpl [one, zero, zero] x := by
  have h := hpl_mul_hpl [zero] [one, zero] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair11 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [zero, zero, one] x = 3 * hpl [zero, zero, zero, one] x + hpl [zero, zero,
      one, zero] x := by
  have h := hpl_mul_hpl [zero] [zero, zero, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair12 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [zero, one, zero] x = 2 * hpl [zero, zero, one, zero] x + 2 * hpl [zero,
      one, zero, zero] x := by
  have h := hpl_mul_hpl [zero] [zero, one, zero] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair13 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [one, zero, zero] x = hpl [zero, one, zero, zero] x + 3 * hpl [one, zero,
      zero, zero] x := by
  have h := hpl_mul_hpl [zero] [one, zero, zero] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair14 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [negOne] x * hpl [zero, zero, one] x = hpl [negOne, zero, zero, one] x + hpl [zero, negOne,
      zero, one] x + hpl [zero, zero, negOne, one] x + hpl [zero, zero, one, negOne] x := by
  have h := hpl_mul_hpl [negOne] [zero, zero, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair15 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [negOne] x * hpl [zero, one, zero] x = hpl [negOne, zero, one, zero] x + hpl [zero, negOne,
      one, zero] x + hpl [zero, one, negOne, zero] x + hpl [zero, one, zero, negOne] x := by
  have h := hpl_mul_hpl [negOne] [zero, one, zero] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair16 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [negOne] x * hpl [one, zero, zero] x = hpl [negOne, one, zero, zero] x + hpl [one, negOne,
      zero, zero] x + hpl [one, zero, negOne, zero] x + hpl [one, zero, zero, negOne] x := by
  have h := hpl_mul_hpl [negOne] [one, zero, zero] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair17 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, one] x * hpl [one, one] x = 3 * hpl [zero, one, one, one] x + 2 * hpl [one, zero,
      one, one] x + hpl [one, one, zero, one] x := by
  have h := hpl_mul_hpl [zero, one] [one, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair18 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, one] x * hpl [one] x = 2 * hpl [zero, one, one] x + hpl [one, zero, one] x := by
  have h := hpl_mul_hpl [zero, one] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair19 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, negOne] x * hpl [one] x = hpl [zero, negOne, one] x + hpl [zero, one, negOne] x +
      hpl [one, zero, negOne] x := by
  have h := hpl_mul_hpl [zero, negOne] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair20 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [zero, negOne, one] x = hpl [zero, negOne, zero, one] x + hpl [zero, negOne,
      one, zero] x + 2 * hpl [zero, zero, negOne, one] x := by
  have h := hpl_mul_hpl [zero] [zero, negOne, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair21 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [zero, one, negOne] x = 2 * hpl [zero, zero, one, negOne] x + hpl [zero,
      one, negOne, zero] x + hpl [zero, one, zero, negOne] x := by
  have h := hpl_mul_hpl [zero] [zero, one, negOne] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair22 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [one, zero, negOne] x = hpl [zero, one, zero, negOne] x + hpl [one, zero,
      negOne, zero] x + 2 * hpl [one, zero, zero, negOne] x := by
  have h := hpl_mul_hpl [zero] [one, zero, negOne] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair23 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, negOne] x * hpl [zero, one] x = hpl [zero, negOne, zero, one] x + 2 * hpl [zero,
      zero, negOne, one] x + 2 * hpl [zero, zero, one, negOne] x + hpl [zero, one, zero, negOne] x
      := by
  have h := hpl_mul_hpl [zero, negOne] [zero, one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair24 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [one] x * hpl [one, zero] x = hpl [one, zero, one] x + 2 * hpl [one, one, zero] x := by
  have h := hpl_mul_hpl [one] [one, zero] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair25 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, zero, one] x * hpl [one] x = 2 * hpl [zero, zero, one, one] x + hpl [zero, one,
      zero, one] x + hpl [one, zero, zero, one] x := by
  have h := hpl_mul_hpl [zero, zero, one] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair26 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, zero, negOne] x * hpl [one] x = hpl [zero, zero, negOne, one] x + hpl [zero, zero,
      one, negOne] x + hpl [zero, one, zero, negOne] x + hpl [one, zero, zero, negOne] x := by
  have h := hpl_mul_hpl [zero, zero, negOne] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair27 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, one, zero] x * hpl [one] x = hpl [zero, one, zero, one] x + 2 * hpl [zero, one, one,
      zero] x + hpl [one, zero, one, zero] x := by
  have h := hpl_mul_hpl [zero, one, zero] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair28 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, one, one] x * hpl [one] x = 3 * hpl [zero, one, one, one] x + hpl [one, zero, one,
      one] x := by
  have h := hpl_mul_hpl [zero, one, one] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair29 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, one, negOne] x * hpl [one] x = hpl [zero, one, negOne, one] x + 2 * hpl [zero, one,
      one, negOne] x + hpl [one, zero, one, negOne] x := by
  have h := hpl_mul_hpl [zero, one, negOne] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair30 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, negOne, zero] x * hpl [one] x = hpl [zero, negOne, zero, one] x + hpl [zero, negOne,
      one, zero] x + hpl [zero, one, negOne, zero] x + hpl [one, zero, negOne, zero] x := by
  have h := hpl_mul_hpl [zero, negOne, zero] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair31 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, negOne, one] x * hpl [one] x = 2 * hpl [zero, negOne, one, one] x + hpl [zero, one,
      negOne, one] x + hpl [one, zero, negOne, one] x := by
  have h := hpl_mul_hpl [zero, negOne, one] [one] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair32 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [one] x * hpl [one, zero, zero] x = hpl [one, zero, zero, one] x + hpl [one, zero, one,
      zero] x + 2 * hpl [one, one, zero, zero] x := by
  have h := hpl_mul_hpl [one] [one, zero, zero] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair33 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [one] x * hpl [one, zero, negOne] x = hpl [one, zero, negOne, one] x + hpl [one, zero, one,
      negOne] x + 2 * hpl [one, one, zero, negOne] x := by
  have h := hpl_mul_hpl [one] [one, zero, negOne] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair34 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [zero, zero, negOne] x = hpl [zero, zero, negOne, zero] x + 3 * hpl [zero,
      zero, zero, negOne] x := by
  have h := hpl_mul_hpl [zero] [zero, zero, negOne] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShufflePair35 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * hpl [zero, negOne, zero] x = 2 * hpl [zero, negOne, zero, zero] x + 2 * hpl
      [zero, zero, negOne, zero] x := by
  have h := hpl_mul_hpl [zero] [zero, negOne, zero] hx
  simp only [shuffle_cons_cons, shuffle_nil_left, shuffle_nil_right, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at h
  linear_combination h

private theorem i5C2ShuffleProduct1 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [one] x * (hpl [one] x * (hpl [one] x)) = 6 * hpl [one, one, one] x := by
  rw [i5C2ShufflePair1 hx]
  rw [← mul_left_comm 2 (hpl [one] x) (hpl [one, one] x)]
  rw [i5C2ShufflePair2 hx]
  ring

private theorem i5C2ShuffleProduct2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * (hpl [one] x * (hpl [one] x * (hpl [one] x))) = 6 * hpl [zero, one, one, one] x
      + 6 * hpl [one, zero, one, one] x + 6 * hpl [one, one, zero, one] x + 6 * hpl [one, one, one,
      zero] x := by
  rw [i5C2ShuffleProduct1 hx]
  rw [← mul_left_comm 6 (hpl [zero] x) (hpl [one, one, one] x)]
  rw [i5C2ShufflePair3 hx]
  ring

private theorem i5C2ShuffleProduct3 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * (hpl [one] x * (hpl [one] x)) = 2 * hpl [zero, one, one] x + 2 * hpl [one, zero,
      one] x + 2 * hpl [one, one, zero] x := by
  rw [i5C2ShufflePair1 hx]
  rw [← mul_left_comm 2 (hpl [zero] x) (hpl [one, one] x)]
  rw [i5C2ShufflePair4 hx]
  ring

private theorem i5C2ShuffleProduct4 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * (hpl [zero] x * (hpl [one] x * (hpl [one] x))) = 4 * hpl [zero, zero, one, one]
      x + 4 * hpl [zero, one, zero, one] x + 4 * hpl [zero, one, one, zero] x + 4 * hpl [one, zero,
      zero, one] x + 4 * hpl [one, zero, one, zero] x + 4 * hpl [one, one, zero, zero] x := by
  rw [i5C2ShuffleProduct3 hx]
  simp only [mul_add]
  rw [← mul_left_comm 2 (hpl [zero] x) (hpl [zero, one, one] x)]
  rw [← mul_left_comm 2 (hpl [zero] x) (hpl [one, zero, one] x)]
  rw [← mul_left_comm 2 (hpl [zero] x) (hpl [one, one, zero] x)]
  rw [i5C2ShufflePair5 hx, i5C2ShufflePair6 hx, i5C2ShufflePair7 hx]
  ring

private theorem i5C2ShuffleProduct5 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * (hpl [zero] x * (hpl [one] x)) = 2 * hpl [zero, zero, one] x + 2 * hpl [zero,
      one, zero] x + 2 * hpl [one, zero, zero] x := by
  rw [i5C2ShufflePair8 hx]
  simp only [mul_add]
  rw [i5C2ShufflePair9 hx, i5C2ShufflePair10 hx]
  ring

private theorem i5C2ShuffleProduct6 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * (hpl [zero] x * (hpl [zero] x * (hpl [one] x))) = 6 * hpl [zero, zero, zero,
      one] x + 6 * hpl [zero, zero, one, zero] x + 6 * hpl [zero, one, zero, zero] x + 6 * hpl
      [one, zero, zero, zero] x := by
  rw [i5C2ShuffleProduct5 hx]
  simp only [mul_add]
  rw [← mul_left_comm 2 (hpl [zero] x) (hpl [zero, zero, one] x)]
  rw [← mul_left_comm 2 (hpl [zero] x) (hpl [zero, one, zero] x)]
  rw [← mul_left_comm 2 (hpl [zero] x) (hpl [one, zero, zero] x)]
  rw [i5C2ShufflePair11 hx, i5C2ShufflePair12 hx, i5C2ShufflePair13 hx]
  ring

private theorem i5C2ShuffleProduct7 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [negOne] x * (hpl [zero] x * (hpl [zero] x * (hpl [one] x))) = 2 * hpl [negOne, zero, zero,
      one] x + 2 * hpl [negOne, zero, one, zero] x + 2 * hpl [negOne, one, zero, zero] x + 2 * hpl
      [zero, negOne, zero, one] x + 2 * hpl [zero, negOne, one, zero] x + 2 * hpl [zero, zero,
      negOne, one] x + 2 * hpl [zero, zero, one, negOne] x + 2 * hpl [zero, one, negOne, zero] x +
      2 * hpl [zero, one, zero, negOne] x + 2 * hpl [one, negOne, zero, zero] x + 2 * hpl [one,
      zero, negOne, zero] x + 2 * hpl [one, zero, zero, negOne] x := by
  rw [i5C2ShuffleProduct5 hx]
  simp only [mul_add]
  rw [← mul_left_comm 2 (hpl [negOne] x) (hpl [zero, zero, one] x)]
  rw [← mul_left_comm 2 (hpl [negOne] x) (hpl [zero, one, zero] x)]
  rw [← mul_left_comm 2 (hpl [negOne] x) (hpl [one, zero, zero] x)]
  rw [i5C2ShufflePair14 hx, i5C2ShufflePair15 hx, i5C2ShufflePair16 hx]
  ring

private theorem i5C2ShuffleProduct8 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero, one] x * (hpl [one] x * (hpl [one] x)) = 6 * hpl [zero, one, one, one] x + 4 * hpl
      [one, zero, one, one] x + 2 * hpl [one, one, zero, one] x := by
  rw [i5C2ShufflePair1 hx]
  rw [← mul_left_comm 2 (hpl [zero, one] x) (hpl [one, one] x)]
  rw [i5C2ShufflePair17 hx]
  ring

private theorem i5C2ShuffleProduct9 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * (hpl [zero, one] x * (hpl [one] x)) = 4 * hpl [zero, zero, one, one] x + 3 * hpl
      [zero, one, zero, one] x + 2 * hpl [zero, one, one, zero] x + 2 * hpl [one, zero, zero, one]
      x + hpl [one, zero, one, zero] x := by
  rw [i5C2ShufflePair18 hx]
  simp only [mul_add]
  rw [← mul_left_comm 2 (hpl [zero] x) (hpl [zero, one, one] x)]
  rw [i5C2ShufflePair5 hx, i5C2ShufflePair6 hx]
  ring

private theorem i5C2ShuffleProduct10 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * (hpl [zero] x * (hpl [zero, one] x)) = 6 * hpl [zero, zero, zero, one] x + 4 *
      hpl [zero, zero, one, zero] x + 2 * hpl [zero, one, zero, zero] x := by
  rw [i5C2ShufflePair9 hx]
  simp only [mul_add]
  rw [← mul_left_comm 2 (hpl [zero] x) (hpl [zero, zero, one] x)]
  rw [i5C2ShufflePair11 hx, i5C2ShufflePair12 hx]
  ring

private theorem i5C2ShuffleProduct11 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [zero] x * (hpl [zero, negOne] x * (hpl [one] x)) = hpl [zero, negOne, zero, one] x + hpl
      [zero, negOne, one, zero] x + 2 * hpl [zero, zero, negOne, one] x + 2 * hpl [zero, zero, one,
      negOne] x + hpl [zero, one, negOne, zero] x + 2 * hpl [zero, one, zero, negOne] x + hpl [one,
      zero, negOne, zero] x + 2 * hpl [one, zero, zero, negOne] x := by
  rw [i5C2ShufflePair19 hx]
  simp only [mul_add]
  rw [i5C2ShufflePair20 hx, i5C2ShufflePair21 hx, i5C2ShufflePair22 hx]
  ring

private theorem i5C2ShuffleProduct12 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    hpl [negOne] x * (hpl [zero] x * (hpl [zero, one] x)) = 2 * hpl [negOne, zero, zero, one] x +
      hpl [negOne, zero, one, zero] x + 2 * hpl [zero, negOne, zero, one] x + hpl [zero, negOne,
      one, zero] x + 2 * hpl [zero, zero, negOne, one] x + 2 * hpl [zero, zero, one, negOne] x +
      hpl [zero, one, negOne, zero] x + hpl [zero, one, zero, negOne] x := by
  rw [i5C2ShufflePair9 hx]
  simp only [mul_add]
  rw [← mul_left_comm 2 (hpl [negOne] x) (hpl [zero, zero, one] x)]
  rw [i5C2ShufflePair14 hx, i5C2ShufflePair15 hx]
  ring


private noncomputable def i5G2Products (x : ℝ) : ℝ :=
        ((-2 * x - 2) / (x - 1)) * (hpl [negOne] x * (hpl [zero] x * (hpl [zero] x * (hpl [one]
      x)))) +
        ((4 * x + 4) / (x - 1)) * (hpl [negOne] x * (hpl [zero] x * (hpl [zero, one] x))) +
        ((x + 2) / (x - 1)) * (hpl [zero] x * (hpl [zero] x * (hpl [zero] x * (hpl [one] x)))) +
        ((-2 * x - 4) / (x - 1)) * (hpl [zero] x * (hpl [zero] x * (hpl [zero, one] x))) +
        ((4) / (x - 1)) * (hpl [zero] x * (hpl [zero] x * (hpl [one] x))) +
        ((4) / (x - 1)) * (hpl [zero] x * (hpl [zero] x * (hpl [one] x * (hpl [one] x)))) +
        ((2 * x + 2) / (x - 1)) * (hpl [zero] x * (hpl [zero, negOne] x * (hpl [one] x))) +
        ((2) / (x - 1)) * (hpl [zero] x * (hpl [zero, negOne, zero] x)) +
        ((4) / (x - 1)) * (hpl [zero] x * (hpl [zero, negOne, one] x)) +
        ((-4) / (x - 1)) * (hpl [zero] x * (hpl [zero, zero, negOne] x)) +
        ((-2) / (x - 1)) * (hpl [zero] x * (hpl [zero, zero, one] x)) +
        ((-10) / (x - 1)) * (hpl [zero] x * (hpl [zero, one] x)) +
        ((-8) / (x - 1)) * (hpl [zero] x * (hpl [zero, one] x * (hpl [one] x))) +
        ((4) / (x - 1)) * (hpl [zero] x * (hpl [zero, one, negOne] x)) +
        ((-2) / (x - 1)) * (hpl [zero] x * (hpl [zero, one, zero] x)) +
        ((-4) / (x - 1)) * (hpl [zero] x * (hpl [zero, one, one] x)) +
        ((-x * π ^ 2 - 24 * x - 3 * π ^ 2 + 24) / (6 * x - 6)) * (hpl [zero] x * (hpl [one] x)) +
        (-4) * (hpl [zero] x * (hpl [one] x * (hpl [one] x))) +
        (-2) * (hpl [zero] x * (hpl [one] x * (hpl [one] x * (hpl [one] x)))) +
        ((2) / (x - 1)) * (hpl [zero] x * (hpl [one, zero] x)) +
        ((-12) / (x - 1)) * (hpl [zero] x * (hpl [one, zero, negOne] x)) +
        ((2) / (x - 1)) * (hpl [zero] x * (hpl [one, zero, zero] x)) +
        ((π ^ 2) / (6)) * (hpl [zero, negOne] x) +
        ((-4 * x - 4) / (x - 1)) * (hpl [zero, negOne] x * (hpl [zero, one] x)) +
        (2) * (hpl [zero, negOne, negOne, zero] x) +
        (4) * (hpl [zero, negOne, negOne, one] x) +
        (-3) * (hpl [zero, negOne, zero] x) +
        (-2) * (hpl [zero, negOne, zero] x * (hpl [one] x)) +
        (2) * (hpl [zero, negOne, zero, negOne] x) +
        (-1) * (hpl [zero, negOne, zero, zero] x) +
        (-2) * (hpl [zero, negOne, zero, one] x) +
        (-6) * (hpl [zero, negOne, one] x) +
        (-4) * (hpl [zero, negOne, one] x * (hpl [one] x)) +
        (4) * (hpl [zero, negOne, one, negOne] x) +
        (-2) * (hpl [zero, negOne, one, zero] x) +
        (-4) * (hpl [zero, negOne, one, one] x) +
        (6) * (hpl [zero, zero, negOne] x) +
        (4) * (hpl [zero, zero, negOne] x * (hpl [one] x)) +
        (-16) * (hpl [zero, zero, negOne, negOne] x) +
        (3) * (hpl [zero, zero, negOne, zero] x) +
        (8) * (hpl [zero, zero, zero, negOne] x) +
        (-1) * (hpl [zero, zero, zero, one] x) +
        (3) * (hpl [zero, zero, one] x) +
        (2) * (hpl [zero, zero, one] x * (hpl [one] x)) +
        (-1) * (hpl [zero, zero, one, zero] x) +
        (2) * (hpl [zero, zero, one, one] x) +
        ((x * π ^ 2 + 72 * x + 3 * π ^ 2 - 72) / (6 * x - 6)) * (hpl [zero, one] x) +
        (10) * (hpl [zero, one] x * (hpl [one] x)) +
        (4) * (hpl [zero, one] x * (hpl [one] x * (hpl [one] x))) +
        (-6) * (hpl [zero, one, negOne] x) +
        (-4) * (hpl [zero, one, negOne] x * (hpl [one] x)) +
        (4) * (hpl [zero, one, negOne, negOne] x) +
        (-2) * (hpl [zero, one, negOne, zero] x) +
        (-4) * (hpl [zero, one, negOne, one] x) +
        (3) * (hpl [zero, one, zero] x) +
        (2) * (hpl [zero, one, zero] x * (hpl [one] x)) +
        (-4) * (hpl [zero, one, zero, negOne] x) +
        (1) * (hpl [zero, one, zero, zero] x) +
        (4) * (hpl [zero, one, zero, one] x) +
        (6) * (hpl [zero, one, one] x) +
        (4) * (hpl [zero, one, one] x * (hpl [one] x)) +
        (-4) * (hpl [zero, one, one, negOne] x) +
        (4) * (hpl [zero, one, one, one] x) +
        (1 / 2 * π ^ 2 + 2 * zeta3) * (hpl [one] x) +
        ((π ^ 2) / (3)) * (hpl [one] x * (hpl [one] x)) +
        (-2) * (hpl [one] x * (hpl [one, zero] x)) +
        (12) * (hpl [one] x * (hpl [one, zero, negOne] x)) +
        (-2) * (hpl [one] x * (hpl [one, zero, zero] x)) +
        (1 / 6 * π ^ 2 - 4) * (hpl [one, zero] x) +
        (18) * (hpl [one, zero, negOne] x) +
        (-36) * (hpl [one, zero, negOne, negOne] x) +
        (10) * (hpl [one, zero, negOne, zero] x) +
        (8) * (hpl [one, zero, negOne, one] x) +
        (-3) * (hpl [one, zero, zero] x) +
        (22) * (hpl [one, zero, zero, negOne] x) +
        (-1) * (hpl [one, zero, zero, zero] x) +
        (-4) * (hpl [one, zero, zero, one] x) +
        (8) * (hpl [one, zero, one, negOne] x) +
        (-4) * (hpl [one, zero, one, zero] x) +
        (4) * (hpl [one, one, zero, one] x) +
        (-4) * (hpl [one, one, one, zero] x)

private theorem i5G2x_eq_products {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i5G2x x = i5G2Products x := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hx1' : x - 1 ≠ 0 := (sub_neg.mpr hx.2).ne
  unfold i5G2Products i5G2x i5K1x i5F0 i5K2x i13Be2x
  simp only [i5_Li₂_eq hx, i13_Li₂_neg_eq hx, i13_log_one_sub_eq hx, i13_log_one_add_eq hx,
    hpl_zero]
  field_simp
  ring

private theorem i5G2_products_eq_linear {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i5G2Products x = i5G2Linear x := by
  have hx1' : x - 1 ≠ 0 := (sub_neg.mpr hx.2).ne
  unfold i5G2Products
  rw [i5C2ShuffleProduct2 hx, i5C2ShuffleProduct4 hx, i5C2ShuffleProduct6 hx,
    i5C2ShuffleProduct7 hx, i5C2ShuffleProduct8 hx, i5C2ShuffleProduct9 hx,
    i5C2ShuffleProduct10 hx, i5C2ShuffleProduct3 hx, i5C2ShuffleProduct5 hx,
    i5C2ShuffleProduct11 hx, i5C2ShuffleProduct12 hx, i5C2ShufflePair18 hx, i5C2ShufflePair9
    hx, i5C2ShufflePair8 hx, i5C2ShufflePair23 hx, i5C2ShufflePair1 hx, i5C2ShufflePair24 hx,
    i5C2ShufflePair25 hx, i5C2ShufflePair26 hx, i5C2ShufflePair27 hx, i5C2ShufflePair28 hx,
    i5C2ShufflePair29 hx, i5C2ShufflePair30 hx, i5C2ShufflePair31 hx, i5C2ShufflePair32 hx,
    i5C2ShufflePair33 hx, i5C2ShufflePair10 hx, i5C2ShufflePair11 hx, i5C2ShufflePair34 hx,
    i5C2ShufflePair12 hx, i5C2ShufflePair5 hx, i5C2ShufflePair21 hx, i5C2ShufflePair35 hx,
    i5C2ShufflePair20 hx, i5C2ShufflePair13 hx, i5C2ShufflePair22 hx]
  unfold i5G2Linear
  field_simp
  ring

/-- The second radial expression expanded by the HPL shuffle identities. -/
theorem i5G2x_eq_linear {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i5G2x x = i5G2Linear x :=
  (i5G2x_eq_products hx).trans (i5G2_products_eq_linear hx)

end QED.ThreeLoopD
