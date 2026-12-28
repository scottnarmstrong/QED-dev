/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceModelBlade

/-!
# Terms that do not contribute to a trace

If at most `g` further vectors follow, a product of more than `g` vectors does not contribute to
the trace. `Null G τ g` is the space of all matrices with this property.

* `null_wedge`: products of more than `g` vectors are in it, for an even number of directions;
* `null_slash`: a slashed vector from the right lowers `g` by one;
* `null_around`: the sum over an index around a matrix keeps `g`.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.TraceBlade.Code

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] (G : Gammas R A D)
  [Invertible (2 : R)] (τ : A →ₗ[R] R)

/-- The matrices that have the trace zero with every antisymmetric product of at most `g`
vectors. -/
def Null (g : ℕ) : Submodule R A where
  carrier := {x | ∀ l : List (Fin D → R), l.length ≤ g → τ (x * G.blade (wedge l)) = 0}
  add_mem' hx hy l hl := by rw [add_mul, map_add, hx l hl, hy l hl, add_zero]
  zero_mem' l _ := by rw [zero_mul, map_zero]
  smul_mem' c x hx l hl := by rw [smul_mul_assoc, map_smul, hx l hl, smul_zero]

variable {G τ}

theorem null_mono {g h : ℕ} (hg : g ≤ h) {x : A} (hx : x ∈ Null G τ h) : x ∈ Null G τ g :=
  fun l hl => hx l (hl.trans hg)

/-- The trace of a matrix in this space is zero. -/
theorem trace_null {g : ℕ} {x : A} (hx : x ∈ Null G τ g) : τ x = 0 := by
  have h := hx [] (Nat.zero_le g)
  rwa [show G.blade (wedge []) = 1 from G.blade_one, mul_one] at h

omit [Invertible (2 : R)] in
theorem length_cuts {α : Type*} (l : List α) : ∀ t ∈ cuts l, t.2.2.length + 1 = l.length := by
  induction l with
  | nil => exact fun t ht => absurd ht List.not_mem_nil
  | cons a l h =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      simp only [List.length_cons, h s hs]

omit [Invertible (2 : R)] in
/-- The contraction of a product of vectors is a combination of shorter products. -/
theorem cut_wedge (v : Fin D → R) (l : List (Fin D → R)) : cut v (wedge l) = ((cuts l).map fun t =>
    ((-1) ^ t.1 * form R D v t.2.1 * (-1) ^ t.2.2.length) • wedge t.2.2).sum := by
  have h := flip_cut_wedge v id l
  rw [List.map_id] at h
  rw [← flip_flip (cut v (wedge l)), h, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, map_smul, List.map_id, flip_wedge, smul_smul, id_eq]

theorem mul_cut_wedge (y : A) (v : Fin D → R) (l : List (Fin D → R))
    (h : ∀ m : List (Fin D → R), m.length < l.length → τ (y * G.blade (wedge m)) = 0) :
    τ (y * G.blade (cut v (wedge l))) = 0 := by
  rw [cut_wedge, map_list_sum, List.map_map, ← List.sum_map_mul_left, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  simp only [Function.comp_apply, map_smul, mul_smul_comm]
  rw [h _ (by have := length_cuts l t ht; omega), smul_zero]

/-- **A slashed vector from the right.** -/
theorem null_slash {g : ℕ} {x : A} (hx : x ∈ Null G τ (g + 1)) (v : Fin D → R) :
    x * G.slash v ∈ Null G τ g := by
  intro l hl
  rw [mul_assoc, G.slash_mul_blade, mul_add, map_add,
    mul_cut_wedge x v l fun m hm => hx m (by omega), add_zero, ← wedge_cons]
  exact hx _ (by rw [List.length_cons]; omega)

/-- The matrix of an index from the right. -/
theorem null_index {g : ℕ} {x : A} (hx : x ∈ Null G τ (g + 1)) (a : Fin D) :
    x * G.g a ∈ Null G τ g := by
  rw [← G.slash_single]
  exact null_slash hx _

/-- **The sum over an index around a matrix.** -/
theorem null_around (hτ : ∀ x y, τ (x * y) = τ (y * x)) {g : ℕ} {x : A} (hx : x ∈ Null G τ g) :
    ∑ a, G.g a * x * G.g a ∈ Null G τ g := by
  intro l hl
  have h : τ ((∑ a, G.g a * x * G.g a) * G.blade (wedge l)) =
      τ (x * ∑ a, G.g a * G.blade (wedge l) * G.g a) := by
    rw [sum_mul, mul_sum, map_sum, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_assoc, mul_assoc, hτ]
    simp only [mul_assoc]
  rw [h, G.sum_blade, mul_smul_comm, map_smul, hx l hl, smul_zero]

/-- **A product of more than `g` vectors**, for an even number of directions. -/
theorem null_wedge [IsDomain R] [CharZero R] (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {g : ℕ} {l : List (Fin D → R)} (hl : g < l.length) : G.blade (wedge l) ∈ Null G τ g := by
  have h0 (l : List (Fin D → R)) (hl : 0 < l.length) : τ (G.blade (wedge l)) = 0 :=
    G.trace_blade τ hτ l hl.ne' (by
      rcases Nat.even_or_odd l.length with h | h
      · exact .inl h
      · exact .inr fun h1 => Nat.not_even_iff_odd.mpr h (by rw [h1]; exact hD))
  have key (n : ℕ) : ∀ m : List (Fin D → R), m.length ≤ n → ∀ l : List (Fin D → R),
      m.length < l.length → τ (G.blade (wedge l) * G.blade (wedge m)) = 0 := by
    induction n with
    | zero =>
      intro m hm l hl
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hm)
      rw [show G.blade (wedge []) = 1 from G.blade_one, mul_one]
      exact h0 l hl
    | succ n ih =>
      intro m hm l hl
      rcases m with _ | ⟨v, m⟩
      · rw [show G.blade (wedge []) = 1 from G.blade_one, mul_one]
        exact h0 l hl
      · rw [List.length_cons] at hm hl
        have h1 : G.blade (wedge (v :: m)) =
            G.slash v * G.blade (wedge m) - G.blade (cut v (wedge m)) := by
          rw [G.slash_mul_blade, wedge_cons, ← map_add, ← map_sub, add_sub_cancel_right]
        have h2 : G.blade (wedge l) * G.slash v = (-1 : R) ^ l.length • (G.blade (wedge (v :: l)) -
            G.blade (cut v (wedge l))) := by
          rw [G.blade_mul_slash, rightOp, flip_wedge, map_smul, mul_smul_comm, ← smul_sub,
            ← wedge_cons, map_smul, map_sub]
        rw [h1, mul_sub, map_sub, ← mul_assoc, h2, smul_mul_assoc, map_smul, sub_mul, map_sub,
          ih m (by omega) (v :: l) (by rw [List.length_cons]; omega),
          mul_cut_wedge _ v m fun k hk => ih k (by omega) l (by omega)]
        have h3 : τ (G.blade (cut v (wedge l)) * G.blade (wedge m)) = 0 := by
          rw [cut_wedge, map_list_sum, List.map_map, ← List.sum_map_mul_right, map_list_sum,
            List.map_map]
          refine List.sum_eq_zero fun z hz => ?_
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
          simp only [Function.comp_apply, map_smul, smul_mul_assoc]
          rw [ih m (by omega) _ (by have := length_cuts l t ht; omega), smul_zero]
        simp only [h3, sub_zero, smul_zero]
  exact fun m hm => key _ m le_rfl l (hm.trans_lt hl)

end QED.FourLoop.TraceBlade.Code

end
