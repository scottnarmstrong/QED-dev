/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolStored
public import QED.FourLoop.LoopC.NumC.Long.Labels

/-!
# All equations of the longer system

The solution gives the equations in the numbering of its functions, for the functions of a list,
and outside a finite set of points.

* `long_rows_full`: the list has an equation for each of the functions;
* `longBad`: the points `x` that are left out, a finite set;
* `long_all`: **the stored equation of every function holds at `d = 4`** outside `longBad`. Only
  these functions and their derivatives occur.
-/

public section

open QED.Algebra.RowCert (sideVal)
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC

variable {bad : Finset ℝ}

/-- An equation in other columns, where the functions and the derivative have the same values. -/
private theorem rowForm_vanishes_congr {n a b : ℕ} {V W : ℝ → ℝ → ℕ → ℝ} {e : List ℤ}
    {m : Fin n → List ℤ} (h : (rowForm a e m).Vanishes bad V) (h1 : ∀ d x, V d x a = W d x b)
    (h2 : ∀ d x, ∀ j : Fin n, V d x j = W d x j) : (rowForm b e m).Vanishes bad W := by
  refine h.congr fun x₀ _ _ => Filter.Eventually.of_forall fun p => ?_
  simp only [Form.sum, rowForm, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn, h1]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ (h2 _ _ j))

/-- **There is an equation for every function.** -/
theorem long_rows_full : ∀ i : Fin Long.N, (Solution.rows.any fun q => Nat.beq q.1 i) = true := by
  decide +kernel

/-- The points that are left out: those of the solution, and `3`, because the equations of two
further functions have a denominator that vanishes at `x = 3`. -/
noncomputable def longBad : Finset ℝ := insert 3 Solution.badPts

theorem long_le_K : Long.N ≤ Solution.K := by decide

theorem long_label_castLE :
    ∀ i : Fin Long.N, Solution.label (i.castLE long_le_K) = Long.label i := by
  decide +kernel

theorem long_side_eq (j : Fin Long.N) :
    NumberB.one (Solution.label (j.castLE long_le_K)) = NumberB.one (Long.label j) :=
  congrArg NumberB.one (long_label_castLE j)

/-- The column of a function has its value. -/
theorem long_value_fun (d x : ℝ) (j : Fin Long.N) :
    Solution.value d x j = extVal (fun j => NumberB.one (Long.label j)) Long.N d x j := by
  refine (extVal_fun _ d x (j.castLE long_le_K)).trans (Eq.trans ?_ (extVal_fun _ d x j).symm)
  exact congrArg (fun S => fam (N := 1) (fun _ => S) (fun _ => 0) d x 0) (long_side_eq j)

/-- The column of a derivative has its value. -/
theorem long_value_slope (d x : ℝ) (i : Fin Long.N) :
    Solution.value d x (Solution.K + i) =
      extVal (fun j => NumberB.one (Long.label j)) Long.N d x (Long.N + i) := by
  refine (extVal_slope _ long_le_K d x i).trans (Eq.trans ?_ (extVal_slope _ le_rfl d x i).symm)
  exact congrArg (fun S => (sideVal (lab d x) x ((d : ℂ) - 4) (Families.slopeSide S)).re)
    (long_side_eq i)

/-- **The system at `d = 4`**: the stored equation of every function holds. -/
theorem long_all (hb : longBad ⊆ bad)
    (i : Fin Long.N) :
    (rowForm (Long.N + i) (Long.eqLead i) (Long.eqCoef i)).Vanishes bad
      (extVal (fun j => NumberB.one (Long.label j)) Long.N) :=
  rowForm_vanishes_congr (Solution.rows_ok ((Finset.subset_insert _ _).trans hb)
    i (long_rows_full i))
    (fun d x => long_value_slope d x i) long_value_fun

end QED.FourLoop.LoopC.NumC

end
