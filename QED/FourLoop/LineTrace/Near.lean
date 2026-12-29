/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Matrix

/-!
# Matrices that do not contribute to a trace

`Null G τ g` contains the matrices with trace zero after a product with at most `g` slashed
vectors. The trace is cyclic, so the vectors may come from either side.

* `null_side`: a slashed vector from one of the two sides;
* `null_unitV`, `null_aroundV`: the same for the matrix of an index, and for a sum around;
* `cutS`: the blades of a state with at most `g` factors;
* `near_cutS`: the other blades do not contribute if at most `g` vectors follow.
-/

@[expose] public section

open Finset QED.FourLoop.TraceBlade QED.FourLoop.TraceBlade.Code
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace

/-- The part of a state with at most `g` factors in the blades. -/
noncomputable def cutS {C : Type*} [CommRing C] (g : ℕ) : State C →ₗ[C] State C :=
  Finsupp.linearCombination C fun c => if grade c ≤ g then .single c 1 else 0

variable {R : Type*} [CommRing R] {D : ℕ} {A : Type*} [Ring A] [Algebra R A] {G : Gammas R A D}
  {ι : R} {P : ℕ → Fin D → R} {β : ℕ → Fin D} [Invertible (2 : R)] {τ : A →ₗ[R] R}

/-- **A slashed vector from one of the two sides.** -/
theorem null_side (hτ : ∀ x y, τ (x * y) = τ (y * x)) (s : Bool) {g : ℕ} {x : A}
    (hx : x ∈ Null G τ (g + 1)) (v : Fin D → R) : sideMul s x (G.slash v) ∈ Null G τ g := by
  cases s
  · exact null_slash hx v
  · intro l hl
    change τ (G.slash v * x * G.blade (wedge l)) = 0
    rw [mul_assoc, hτ, mul_assoc, G.blade_mul_slash, rightOp, flip_wedge, map_smul, mul_smul_comm,
      ← smul_sub, ← wedge_cons, map_smul, mul_smul_comm, map_smul, map_sub, mul_sub, map_sub,
      hx _ (by rw [List.length_cons]; omega),
      mul_cut_wedge x v l fun m hm => hx m (by omega), sub_zero, smul_zero]

/-- The sum over an index around a matrix. -/
theorem null_aroundV (hτ : ∀ x y, τ (x * y) = τ (y * x)) {g : ℕ} {x : A} (hx : x ∈ Null G τ g) :
    ∑ a, G.slash (unitV ι a) * x * G.slash (unitV ι a) ∈ Null G τ g := by
  have h (a : Fin D) : G.slash (unitV ι a) * x * G.slash (unitV ι a) =
      (ι * ι) • (G.g a * x * G.g a) := by
    rw [unitV, map_smul, G.slash_single]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [h]
  rw [← smul_sum]
  exact (Null G τ g).smul_mem _ (null_around hτ hx)

/-- **The blades of high grade do not contribute.** -/
theorem near_cutS [IsDomain R] [CharZero R] (hD : Even D) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (g : ℕ) (S : State R) :
    stateVal G ι P β (cutS g S) - stateVal G ι P β S ∈ Null G τ g := by
  induction S using Finsupp.induction_linear with
  | zero => simp only [map_zero, sub_zero, zero_mem]
  | add S T hS hT =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem hS hT
  | single c x =>
    rw [cutS, Finsupp.linearCombination_single]
    split_ifs with h
    · rw [Finsupp.smul_single, smul_eq_mul, mul_one, sub_self]
      exact zero_mem _
    · rw [smul_zero, map_zero, zero_sub, stateVal_single]
      refine neg_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_))
      exact null_wedge hD hτ (by rw [List.length_map]; exact Nat.lt_of_not_le h)

end QED.FourLoop.LineTrace

end
