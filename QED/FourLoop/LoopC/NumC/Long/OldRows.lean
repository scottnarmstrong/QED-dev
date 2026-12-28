/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.Relations

/-!
# Equations of the row from the longer system

Some functions of the row have an equation with further functions in the longer system. Their
equations in the row follow from it and from the relations of the functions.

* `derived`: the data of these equations;
* `old_vanish`: **the equations of the row** for the functions of `oldForms`, from the equations
  `newForms` and the condition `PointZero`.
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Long

open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The equation of the function 93. -/
def eq93 : DerivedData where
  f := formAt 93 oldForms
  g := [2]
  fac := (2, [])
  mul := [
    ([-1], 93), ([4], 451), ([-1], 454)]

/-- The equation of the function 102. -/
def eq102 : DerivedData where
  f := formAt 102 oldForms
  g := [-1, 1]
  fac := (1, [[-1, 1]])
  mul := [
    ([-1], 102), ([1], 446), ([1, -1], 450)]

/-- The equation of the function 104. -/
def eq104 : DerivedData where
  f := formAt 104 oldForms
  g := [0, 1]
  fac := (1, [[0, 1]])
  mul := [
    ([0, -1], 104), ([0, 1, 1], 446), ([1, -1], 448), ([-2, 2], 449), ([0, -1, 1], 450)]

/-- The equation of the function 122. -/
def eq122 : DerivedData where
  f := formAt 122 oldForms
  g := [1]
  fac := (1, [])
  mul := [
    ([-2], 122), ([1], 455)]

/-- The equation of the function 124. -/
def eq124 : DerivedData where
  f := formAt 124 oldForms
  g := [4]
  fac := (4, [])
  mul := [
    ([-1], 124), ([1], 451)]

/-- The equation of the function 135. -/
def eq135 : DerivedData where
  f := formAt 135 oldForms
  g := [0, 0, 1]
  fac := (1, [[0, 1], [0, 1]])
  mul := [
    ([-1], 135), ([1], 447)]

/-- The equation of the function 140. -/
def eq140 : DerivedData where
  f := formAt 140 oldForms
  g := [1]
  fac := (1, [])
  mul := [
    ([-2], 140), ([0, -1], 446)]

/-- The derived equations with the numbers of their functions. -/
def derived : List (ℕ × DerivedData) := [
  (93, eq93), (102, eq102), (104, eq104), (122, eq122), (124, eq124), (135, eq135), (140, eq140)]

theorem derived_ok : (derived.all fun r =>
    r.2.ok 64 32 (Nat.add N N) badList known) = true := by
  decide +kernel

/-- Every form of `oldForms` is derived. -/
theorem oldForms_eq : oldForms = derived.map fun r => (r.1, r.2.f) := rfl

/-- **Equations of the row from the longer system.** The function `i` has a form in `oldForms`. -/
theorem old_vanish {bad : Finset ℝ} (hb : Stored.badSet badList ⊆ bad)
    (h : ∀ q ∈ newForms, (rowForm (N + q.1) (Leg.eqLead sys q.1)
      fun j : Fin N => Leg.eqCoef sys q.1 j).Vanishes bad (extVal (fun j => one (label j)) N))
    (hx : PointZero) (i : Fin NumC.N) (hi : (oldForms.any fun q => Nat.beq q.1 i) = true) :
    (rowForm (NumC.N + i) (Row.eqLead i) (Row.eqCoef i)).Vanishes bad
      (extVal (fun j => one (NumC.label j)) NumC.N) := by
  have h1 := known_vanish hb (forms_vanish newForms_ok h) hx
  have h2 : ∀ q ∈ oldForms, q.2.Vanishes bad (extVal (fun j => one (label j)) N) := by
    rw [oldForms_eq]
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    exact DerivedData.vanishes (List.all_eq_true.1 derived_ok r hr) hb h1
  have h3 := stored_vanishes (N := NumC.N) oldForms_ok (.of_forall h2) hi
  refine h3.congr fun x₀ _ _ => Filter.Eventually.of_forall fun p => ?_
  have h4 (j : Fin NumC.N) : extVal (fun j => one (label j)) N p.1 p.2 j =
      extVal (fun j => one (NumC.label j)) NumC.N p.1 p.2 j := by
    refine (extVal_fun _ p.1 p.2 (j.castLE le_N)).trans (.trans ?_ (extVal_fun _ p.1 p.2 j).symm)
    simp only [fam, label_castLE]
  have h5 : extVal (fun j => one (label j)) N p.1 p.2 (N + i) =
      extVal (fun j => one (NumC.label j)) NumC.N p.1 p.2 (NumC.N + i) := by
    refine (extVal_slope _ le_rfl p.1 p.2 (i.castLE le_N)).trans
      (.trans ?_ (extVal_slope _ le_rfl p.1 p.2 i).symm)
    simp only [Fin.castLE_rfl, id, label_castLE]
  simp only [Form.sum, rowForm, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
  refine congrArg₂ _ (congrArg _ h5) (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg _ (h4 j)

end

end QED.FourLoop.LoopC.NumC.Long

end
