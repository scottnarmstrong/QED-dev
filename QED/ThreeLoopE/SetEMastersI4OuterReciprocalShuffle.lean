/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalSum
public import QED.Polylog.HPLShuffle

/-!
# Set (e), master I₄: multiplying finite reciprocal word sums

Distributing products of coefficients and applying the word shuffle
gives the reciprocal word representation of a product.
-/

@[expose] public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Multiply a word with all words of a linear combination using their shuffles. -/
def I4ReciprocalSum.termMul (q : ℝ × List α) (v : I4ReciprocalSum α) : I4ReciprocalSum α :=
  v.flatMap fun p => (shuffle q.2 p.2).map fun w => (q.1 * p.1, w)

/-- Shuffle product of two finite combinations of reciprocal words. -/
def I4ReciprocalSum.mul (u v : I4ReciprocalSum α) : I4ReciprocalSum α :=
  u.flatMap fun q => I4ReciprocalSum.termMul q v

/-- Multiply every coefficient by the same real scalar. -/
def I4ReciprocalSum.scale (u : I4ReciprocalSum α) (c : ℝ) : I4ReciprocalSum α :=
  u.map fun q => (c * q.1, q.2)

variable [DecidableEq α] {r : α → ℝ} {a b : α}

theorem i4_reciprocal_sum_scale_value (u : I4ReciprocalSum α) (c x : ℝ) :
    (u.scale c).value r a b x = c * u.value r a b x := by
  simp only [I4ReciprocalSum.scale, I4ReciprocalSum.value, List.map_map, Function.comp_def,
    mul_assoc, List.sum_map_mul_left]

private theorem i4_reciprocal_sum_term_mul_value (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (q : ℝ × List α) (v : I4ReciprocalSum α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (I4ReciprocalSum.termMul q v).value r a b x =
      (q.1 * i4ReciprocalWord r a b q.2 x) * v.value r a b x := by
  induction v with
  | nil => simp [I4ReciprocalSum.termMul, I4ReciprocalSum.value]
  | cons p v ih =>
    change I4ReciprocalSum.value r a b
      (((shuffle q.2 p.2).map fun w => (q.1 * p.1, w)) ++ I4ReciprocalSum.termMul q v) x = _
    rw [i4_reciprocal_sum_append_value, ih]
    simp only [I4ReciprocalSum.value, List.map_map, Function.comp_def, List.sum_map_mul_left,
      List.map_cons, List.sum_cons, mul_add]
    rw [← i4_reciprocal_word_shuffle hinj hab hno q.2 p.2 hx]
    ring

theorem i4_reciprocal_sum_mul_value (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (u v : I4ReciprocalSum α) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (I4ReciprocalSum.mul u v).value r a b x = u.value r a b x * v.value r a b x := by
  induction u with
  | nil => simp [I4ReciprocalSum.mul, I4ReciprocalSum.value]
  | cons q u ih =>
    change I4ReciprocalSum.value r a b
      (I4ReciprocalSum.termMul q v ++ I4ReciprocalSum.mul u v) x = _
    rw [i4_reciprocal_sum_append_value, ih,
      i4_reciprocal_sum_term_mul_value hinj hab hno q v hx]
    simp only [I4ReciprocalSum.value, List.map_cons, List.sum_cons, add_mul]

end QED.ThreeLoopE

end
