/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Join.LinkDisc
public import QED.FourLoop.SetThree.Num.Join.LinkInf
public import QED.FourLoop.SetThree.Num.Join.LinkInner
public import QED.FourLoop.SetThree.Num.Join.LinkZero
public import QED.FourLoop.SetThree.Num.NumbersData
import Mathlib.Tactic.NormNum

/-!
# Group III, decimals: the integral of the closed system

`system_quadrature` has no hypotheses: for each finite set `S` of excluded points, the integral of
an admitted solution of the closed system is `numValue` up to `10 ^ (-50)`. No enclosures of the
solution at single points are used, so the list of the boxes is empty.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

open Final

/-- **The stored numbers fit together**, and they are those of the rows at the singular points. -/
theorem numData_links : numData.Links where
  right59 := right59
  right16 := right16
  right63 := right63
  right31 := right31
  right1 := right1
  at40 := at40
  at38 := at38
  length63 := length63
  length1 := length1
  empty4 := empty4
  weight4 := weight4
  empty40 := emptyInf
  empty38 := emptyZero
  ones40 := onesInf
  ones38 := onesZero
  one := linkUnit1
  three := linkUnit3
  six := linkUnit6
  far := linkFar
  sixteen := link16
  oneA := link1a
  oneB := link1b
  weightInf := linkWeightInf
  rowsInf r hr := by
    simp only [numData, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf0_0⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf1_0⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf1_1⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf1_2⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf2_0⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf2_1⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf2_2⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf2_3⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf2_4⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf3_1⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf3_2⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf3_3⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf3_4⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, linkInf3_5⟩
  rowLast := linkLast
  weightZero := linkWeightZero
  rowsZero r hr := by
    simp only [numData, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by norm_num, linkZero0_0⟩
    · exact ⟨by norm_num, by norm_num, linkZero1_0⟩
    · exact ⟨by norm_num, by norm_num, linkZero1_1⟩
    · exact ⟨by norm_num, by norm_num, linkZero2_0⟩
    · exact ⟨by norm_num, by norm_num, linkZero2_1⟩
    · exact ⟨by norm_num, by norm_num, linkZero2_2⟩

/-- **The integral of the closed system** with `50` decimals, for each finite set `S` of excluded
points. -/
theorem system_quadrature (S : Finset ℝ) :
    (system S).Quadrature System.startValue [] numValue (10 ^ (-((50 : ℕ) : ℤ))) :=
  numData.quadrature numData_up numData_down numData_conditions numData_links numData_system S

end QED.FourLoop.SetThree.Num
end
