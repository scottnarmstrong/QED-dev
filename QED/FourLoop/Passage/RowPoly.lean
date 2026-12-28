/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowTable
import Mathlib.Tactic.Ring

/-!
# Lists of coefficients

The sum, the multiples and the product of polynomials that are given by the lists of their integer
coefficients. The value of such a polynomial is `evp`.

* `addL`, `scaleL`, `mulL`: the operations, which the kernel can evaluate;
* `evp_addL`, `evp_scaleL`, `evp_mulL`: their values;
* `pevp`: the value of a product of polynomials.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Packed

/-- The value of a product of polynomials. -/
noncomputable def pevp (F : List (List ℤ)) (x : ℝ) : ℝ := (F.map fun f => evp f x).prod

/-- The sum of two lists of coefficients. -/
def addL (l : List ℤ) : List ℤ → List ℤ := List.rec (fun l' => l')
  (fun x l ih l' => List.rec (x :: l) (fun y l' _ => Int.add x y :: ih l') l') l

/-- A multiple of a list. -/
def scaleL (c : ℤ) (l : List ℤ) : List ℤ := List.rec [] (fun x _ ih => Int.mul c x :: ih) l

/-- The product of two polynomials. -/
def mulL (l l' : List ℤ) : List ℤ :=
  List.rec [] (fun x _ ih => addL (scaleL x l') (0 :: ih)) l

theorem evp_scaleL (c : ℤ) (l : List ℤ) (u : ℝ) : evp (scaleL c l) u = c * evp l u := by
  induction l with
  | nil => simp [scaleL, evp]
  | cons x l ih =>
    change evp ((c * x) :: scaleL c l) u = _
    rw [evp_cons, ih, evp_cons]; push_cast; ring

theorem evp_addL (l l' : List ℤ) (u : ℝ) : evp (addL l l') u = evp l u + evp l' u := by
  induction l generalizing l' with
  | nil => simp [addL, evp]
  | cons x l ih =>
    cases l' with
    | nil => simp [addL, evp]
    | cons y l' =>
      change evp ((x + y) :: addL l l') u = _
      rw [evp_cons, ih, evp_cons, evp_cons]; push_cast; ring

theorem evp_mulL (l l' : List ℤ) (u : ℝ) : evp (mulL l l') u = evp l u * evp l' u := by
  induction l with
  | nil => simp [mulL, evp]
  | cons x l ih =>
    change evp (addL (scaleL x l') (0 :: mulL l l')) u = _
    rw [evp_addL, evp_scaleL, evp_cons, ih, evp_cons]; push_cast; ring

end QED.FourLoop.Passage.Packed
