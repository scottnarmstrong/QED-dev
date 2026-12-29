/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.PathEnds
public import QED.FourLoop.GroupV.EndBoundTable

/-!
# Explicit bounds of the functions of the path of @@NAME@@ on the legs

They come from the table `fnBnd` and are the premises of `RowFromZeroTests.row` and
`RowToInfinityTests.row` about the functions.
-/

open QED.FourLoop.Passage (BoundedOnLeg BoundedFrom)

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@

/-- All @@NF@@ functions have a bound. -/
theorem fnBnd_pathFunction_ne_zero : ∀ i : Fin @@NF@@, fnBnd (pathFunction i) ≠ 0 := by decide +kernel

/-- The table bounds the functions of the path. -/
theorem fnBnd_pathFunction (i : Fin @@NF@@) : FnBnd (pathFunction i) (fnBnd (pathFunction i)) :=
    fnBnd_spec (pathFunction_lt i) (fnBnd_pathFunction_ne_zero i)

/-- **The legs before `t = 1`**: `t ^ edgePow |G_i| ≤ fnBnd i`. -/
theorem boundedOnLeg_before_one {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    BoundedOnLeg pathValue (fun i => edgePow (pathFunction i))
        (fun i => fnBnd (pathFunction i)) a b := fun t h1 h2 i => by
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  rw [Rat.cast_natCast]
  exact (fnBnd_pathFunction i).near t (ha.trans_lt h1) (h2.le.trans hb)

/-- **The finite legs after `t = 1`**: `|G_i| ≤ fnBnd i * b ^ numPow`. -/
theorem boundedOnLeg_after_one {a b : ℚ} (ha : 1 ≤ a) :
    BoundedOnLeg pathValue (fun _ => 0)
        (fun i => fnBnd (pathFunction i) * b ^ numPow (pathFunction i)) a b := fun t h1 h2 i => by
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rw [pow_zero, one_mul]
  push_cast
  exact (fnBnd_pathFunction i).le_on (ha.trans h1.le) h2.le

/-- **The leg to infinity**: `|G_i| ≤ fnBnd i * t ^ numPow`. -/
theorem boundedFrom_after_one {a : ℚ} (ha : 1 ≤ a) :
    BoundedFrom pathValue (fun i => numPow (pathFunction i)) (fun i => fnBnd (pathFunction i)) a :=
        fun t h1 i => by
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rw [Rat.cast_natCast]
  exact (fnBnd_pathFunction i).far t (ha.trans h1.le)

end QED.FourLoop.GroupV.@@NS@@
