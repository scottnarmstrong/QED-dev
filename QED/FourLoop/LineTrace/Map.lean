/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Run

/-!
# Programs under a ring map

A program on states over a ring uses only the ring operations and the data. So the image of the
result under a ring map is the result of the same program for the image of the data.

* `Data.map`, `mapS`: the image of the data and of a state;
* `map_run`: **the image of the result**;
* `map_coeff`: the image of the coefficient of a word.
-/

@[expose] public section

open Finset
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace

variable {C C' : Type*} [CommRing C] [CommRing C'] (φ : C →+* C')

/-- The image of the data. -/
def Data.map (Δ : Data C) : Data C' := ⟨φ Δ.dim, fun i j => φ (Δ.gram i j), fun j => φ (Δ.inv j)⟩

/-- The image of a state. -/
noncomputable def mapS : State C →+ State C' := Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

/-- The image of a state with one code is the state with this code and the image of the
coefficient. -/
theorem mapS_single (c : ℕ) (x : C) : mapS φ (.single c x) = .single c (φ x) :=
  Finsupp.mapRange_single (hf := map_zero φ)

/-- The coefficient of the image of a state at a code is the image of the coefficient. -/
theorem mapS_apply (S : State C) (c : ℕ) : mapS φ S c = φ (S c) := rfl

/-- The image of a multiple of a state is the multiple of the image by the image of the factor. -/
theorem mapS_smul (x : C) (S : State C) : mapS φ (x • S) = φ x • mapS φ S := by
  ext c
  simp only [mapS_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]

/-- If the images of the values of `T` are the values of `T'`, then the linear extensions commute
with the ring map. -/
theorem mapS_lift {T : ℕ → State C} {T' : ℕ → State C'} (h : ∀ c, mapS φ (T c) = T' c)
    (S : State C) : mapS φ (lift T S) = lift T' (mapS φ S) := by
  induction S using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add S U hS hU => simp only [map_add, hS, hU]
  | single c x => rw [lift_single, mapS_smul, h, mapS_single, lift_single]

/-- The image of a state chosen by a condition is chosen by the same condition from the images. -/
theorem mapS_ite (p : Prop) [Decidable p] (S T : State C) :
    mapS φ (if p then S else T) = if p then mapS φ S else mapS φ T := by split_ifs <;> rfl

/-- A new letter is preserved by the ring map. -/
theorem map_newT (s : Bool) (i c : ℕ) : mapS φ (newT s i c) = newT s i c := by
  rw [newT, newT, mapS_ite, map_zero, mapS_single, map_pow, map_neg, map_one]

/-- The image of a contraction with the factor `x` is the contraction with the image of `x`. -/
theorem map_cutT (s : Bool) (j : ℕ) (x : C) (c : ℕ) :
    mapS φ (cutT s j x c) = cutT s j (φ x) c := by
  rw [cutT, cutT, mapS_ite, map_zero, mapS_single, map_mul, map_pow, map_neg, map_one]

/-- A contraction with a tag is preserved by the ring map. -/
theorem map_tagT (s : Bool) (j y c : ℕ) : mapS φ (tagT s j y c) = tagT s j y c := by
  rw [tagT, tagT, mapS_ite, map_zero, mapS_single, map_pow, map_neg, map_one]

/-- The image of the product of a code with a vector is the product with the images of the scalar
products. -/
theorem map_vecT (s : Bool) (v : List (ℕ × ℤ)) (x : ℕ → C) (c : ℕ) :
    mapS φ (vecT s v x c) = vecT s v (fun j => φ (x j)) c := by
  simp only [vecT, map_add, map_sum, map_list_sum, List.map_map, Function.comp_def, mapS_smul,
    map_intCast, map_newT, map_cutT, map_tagT]

/-- The product of a code with the matrix of a new index is preserved by the ring map. -/
theorem map_openT (s : Bool) (q c : ℕ) : mapS φ (openT s q c) = openT s q c := by
  simp only [openT, map_add, map_sum, map_newT, map_tagT]

/-- The image of the product with an open index is the same product with the images of the dimension
and of the scalar products. -/
theorem map_closeT (dim : C) (x : ℕ → ℕ → C) (s : Bool) (q c : ℕ) :
    mapS φ (closeT dim x s q c) = closeT (φ dim) (fun i j => φ (x i j)) s q c := by
  simp only [closeT, mapS_ite, map_zero, mapS_single, map_vecT, map_openT, map_mul, map_pow,
    map_neg, map_one, map_sub, map_natCast]

/-- The image of the sum around a code is the sum around it with the image of the dimension. -/
theorem map_aroundT (dim : C) (c : ℕ) : mapS φ (aroundT dim c) = aroundT (φ dim) c := by
  simp only [aroundT, mapS_single, map_mul, map_pow, map_neg, map_one, map_sub, map_natCast]

/-- Renaming an index is preserved by the ring map. -/
theorem map_moveT (p q c : ℕ) : mapS φ (moveT p q c) = moveT p q c := by
  rw [moveT, moveT, mapS_single, map_one]

/-- The ring map commutes with the restriction to blades with at most `g` factors. -/
theorem map_cutS (g : ℕ) (S : State C) : mapS φ (cutS g S) = cutS g (mapS φ S) := by
  rw [cutS_eq, cutS_eq]
  exact mapS_lift φ (fun c => by rw [mapS_ite, map_zero, mapS_single, map_one]) S

/-- The image of the value of a polynomial is the value of the polynomial at the image. -/
theorem map_polyAt (c : List ℤ) (x : C) : φ (polyAt c x) = polyAt c (φ x) := by
  induction c with
  | nil => exact map_zero φ
  | cons a c ih =>
    change φ (a + x * polyAt c x) = a + φ x * polyAt c (φ x)
    rw [map_add, map_mul, ih, map_intCast]

/-- The image of the scalar product of a vector with a generator is that scalar product for the
image of the data. -/
theorem map_dots (Δ : Data C) (v : List (ℕ × ℤ)) (j : ℕ) :
    φ (Δ.dots v j) = (Δ.map φ).dots v j := by
  simp only [Data.dots, Data.map, map_list_sum, List.map_map, Function.comp_def, map_mul,
    map_intCast]

/-- Taking the entry `i` of a list of states commutes with the ring map. -/
theorem getD_map (r : List (State C)) (i : ℕ) :
    (r.map (mapS φ)).getD i 0 = mapS φ (r.getD i 0) := by
  induction r generalizing i with
  | nil => exact (map_zero _).symm
  | cons S r ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- **The image of one instruction.** -/
theorem map_exec (Δ : Data C) (r : List (State C)) (a : Ins) :
    mapS φ (exec Δ r a) = exec (Δ.map φ) (r.map (mapS φ)) a := by
  cases a with
  | vec i s g v =>
    simp only [exec, getD_map, map_cutS, map_add]
    rw [mapS_lift φ fun c => map_vecT φ s v _ c]
    simp only [map_dots]
  | opn i s g q =>
    simp only [exec, getD_map, map_cutS]
    rw [mapS_lift φ fun c => map_openT φ s q c]
  | cls i s g q =>
    simp only [exec, getD_map, map_cutS]
    rw [mapS_lift φ fun c => map_closeT φ _ _ s q c]
    rfl
  | dia i g q =>
    simp only [exec, getD_map, map_cutS]
    rw [mapS_lift φ fun c => map_aroundT φ _ c]
    rfl
  | lin i c =>
    simp only [exec, getD_map, mapS_smul, map_polyAt]
    rfl
  | add i j => simp only [exec, getD_map, map_add]
  | div i j =>
    simp only [exec, getD_map, mapS_smul]
    rfl
  | ren i p q =>
    simp only [exec, getD_map]
    rw [mapS_lift φ fun c => map_moveT φ p q c]
  | drop i => exact map_zero _

/-- **The image of the result of a program.** -/
theorem map_run (Δ : Data C) (l : List Ins) (r : List (State C)) :
    (run Δ l r).map (mapS φ) = run (Δ.map φ) l (r.map (mapS φ)) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [run, List.foldl_cons, ← run, ih, run, run, List.foldl_cons]
    congr 1
    cases a with
    | drop i => rw [step, step, List.map_set, map_zero]
    | _ => simp only [step, List.map_cons, map_exec]

/-- The image of the coefficient of a term is its coefficient for the image of the data. -/
theorem map_coeff (Δ : Data C) (t : Term) : φ (t.coeff Δ) = t.coeff (Δ.map φ) := by
  simp only [Term.coeff, map_mul, map_list_prod, List.map_map, Function.comp_def, map_polyAt]
  rfl

end QED.FourLoop.LineTrace

end
