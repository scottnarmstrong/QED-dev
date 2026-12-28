/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Solution.All
import all QED.FourLoop.LoopB.NumB.Solution.All

/-!
# All equations of the system

The certificates give the equations in the numbering of their functions, for the functions of a
list, and outside the zeros of the denominators, of the determinant and of the factors of the
solution.

* `rows_full`: the list has an equation for each of the functions of the row;
* `badPts`: the points `x` that are left out, a finite set;
* `rows_all`: **the stored equation of every function holds at `d = 4`** outside `badPts`. Only the
  functions of the row and their derivatives occur.
-/

public section

open QED.Algebra.RowCert (sideVal)
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB

variable {bad : Finset ℝ}

/-- An equation in other columns: the values of the functions and of the derivative are the same. -/
theorem rowForm_vanishes_congr {N a b : ℕ} {V W : ℝ → ℝ → ℕ → ℝ} {e : List ℤ} {m : Fin N → List ℤ}
    (h : (rowForm a e m).Vanishes bad V) (h1 : ∀ d x, V d x a = W d x b)
    (h2 : ∀ d x, ∀ j : Fin N, V d x j = W d x j) : (rowForm b e m).Vanishes bad W := by
  refine h.congr fun x₀ _ _ => Filter.Eventually.of_forall fun p => ?_
  simp only [Form.sum, rowForm, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn, h1]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ (h2 _ _ j))

/-- **There is an equation for every function.** -/
theorem rows_full : ∀ i : Fin N, (System.rows.any fun q => Nat.beq q.1 i) = true := by
  decide +kernel

/-- The points that are left out: the zeros of the denominators and of the determinant of the
solution, and of the factors of the 155 equations. -/
noncomputable def badPts : Finset ℝ := Solution.points

theorem side_eq (j : Fin N) : one (System.label (j.castLE System.le_K)) = one (label j) :=
  congrArg one (System.label_castLE j)

/-- The column of a function has its value. -/
theorem value_fun (d x : ℝ) (j : Fin N) :
    System.value d x j = extVal (fun j => one (label j)) N d x j := by
  refine (extVal_fun _ d x (j.castLE System.le_K)).trans (Eq.trans ?_ (extVal_fun _ d x j).symm)
  exact congrArg (fun S => fam (N := 1) (fun _ => S) (fun _ => 0) d x 0) (side_eq j)

/-- The column of a derivative has its value. -/
theorem value_slope (d x : ℝ) (i : Fin N) :
    System.value d x (System.K + i) = extVal (fun j => one (label j)) N d x (N + i) := by
  refine (extVal_slope _ System.le_K d x i).trans (Eq.trans ?_ (extVal_slope _ le_rfl d x i).symm)
  exact congrArg (fun S => (sideVal (lab d x) x ((d : ℂ) - 4) (Families.slopeSide S)).re)
    (side_eq i)

/-- **The system at `d = 4`**: the stored equation of every function holds. -/
theorem rows_all (hb : badPts ⊆ bad) (i : Fin N) :
    (rowForm (N + i) (Row.eqLead i) (Row.eqCoef i)).Vanishes bad
      (extVal (fun j => one (label j)) N) :=
  rowForm_vanishes_congr (System.rows_ok hb i (rows_full i)) (fun d x => value_slope d x i)
    value_fun

end QED.FourLoop.LoopB.NumB
