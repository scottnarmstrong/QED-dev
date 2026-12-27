/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyNumbers
public import QED.FourLoop.SetThree.Num.FinStep.LevLink
public import QED.FourLoop.SetThree.Num.FinStep.Orders
public import QED.FourLoop.SetThree.Num.FinStep.PairCerts
public import QED.FourLoop.SetThree.Num.FinStep.RedA0.G2
public import QED.FourLoop.SetThree.Num.FinStep.RedA0.G3
public import QED.FourLoop.SetThree.Num.FinStep.RedA0.G4
public import QED.FourLoop.SetThree.Num.FinStep.RedA0.G5
public import QED.FourLoop.SetThree.Num.FinStep.RedA0.G6
public import QED.FourLoop.SetThree.Num.FinStep.RedA1.G1
public import QED.FourLoop.SetThree.Num.FinStep.RedA1.G2
public import QED.FourLoop.SetThree.Num.FinStep.RedA1.G3
public import QED.FourLoop.SetThree.Num.FinStep.RedA1.G4
public import QED.FourLoop.SetThree.Num.FinStep.RedC0.G1
public import QED.FourLoop.SetThree.Num.FinStep.RedC0.G2
public import QED.FourLoop.SetThree.Num.FinStep.RedC0.G3
public import QED.FourLoop.SetThree.Num.FinStep.RedC0.G4
public import QED.FourLoop.SetThree.Num.FinStep.RedC0.G5
public import QED.FourLoop.SetThree.Num.FinStep.RedC0.G6
public import QED.FourLoop.SetThree.Num.FinStep.RedC0.G7
public import QED.FourLoop.SetThree.Num.FinStep.RedC0.G8
public import QED.FourLoop.SetThree.Num.FinStep.RedC1.G1
public import QED.FourLoop.SetThree.Num.FinStep.RedC1.G2
public import QED.FourLoop.SetThree.Num.FinStep.RedC1.G3
public import QED.FourLoop.SetThree.Num.FinStep.RedC1.G4
public import QED.FourLoop.SetThree.Num.FinStep.RedC1.G5
public import QED.FourLoop.SetThree.Num.FinStep.SpecRed
public import QED.FourLoop.SetThree.Num.FinStep.SpecSlope
import Mathlib.Tactic.FinCases

/-!
# Fifty decimals of group III

`coefficientIII_near` has no hypotheses: the coefficient of group III is `numValue` with an error of
at most `10 ^ (-50)`. The parts are

* `levHolds`: the labels in the certificates by the integrals `cols`;
* `redHolds_all`, `slopeHolds_all`: the masters and their derivatives by these integrals;
* `pairsHold_of`: the bare densities of the pairs by these integrals;
* `slopeOrder_all`, `vertexOrder_all`: the closed system, from finite checks;
* `system_quadrature`: the integral of the closed system.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- **The reductions of all masters** to the integrals `cols`. -/
theorem redHolds_all (hL : LevHolds) : ∀ b, RedHolds b := by
  intro b
  fin_cases b
  · exact red0_holds
  · exact red1_holds
  · exact red2_holds
  · exact red3_holds
  · exact red4_holds
  · exact red5_holds
  · exact red6_holds
  · exact red7_holds
  · exact red8_holds
  · exact red9_holds
  · exact red10_holds
  · exact red11_holds
  · exact redHolds_12 hL
  · exact redHolds_13 hL
  · exact redHolds_14 hL
  · exact redHolds_15 hL
  · exact redHolds_16 hL
  · exact redHolds_17 hL
  · exact redHolds_18 hL
  · exact redHolds_19 hL
  · exact redHolds_20 hL
  · exact redHolds_21 hL
  · exact redHolds_22 hL
  · exact redHolds_23 hL
  · exact redHolds_24 hL
  · exact redHolds_25 hL
  · exact redHolds_26 hL
  · exact redHolds_27 hL
  · exact redHolds_28 hL
  · exact redHolds_29 hL
  · exact redHolds_30 hL
  · exact redHolds_31 hL
  · exact redHolds_32 hL
  · exact redHolds_33 hL
  · exact redHolds_34 hL
  · exact red35_holds
  · exact redHolds_36 hL
  · exact redHolds_37 hL
  · exact red38_holds
  · exact redHolds_39 hL
  · exact redHolds_40 hL
  · exact redHolds_41 hL
  · exact redHolds_42 hL
  · exact redHolds_43 hL
  · exact redHolds_44 hL
  · exact redHolds_45 hL
  · exact redHolds_46 hL
  · exact redHolds_47 hL
  · exact red48_holds
  · exact redHolds_49 hL
  · exact redHolds_50 hL
  · exact redHolds_51 hL
  · exact redHolds_52 hL
  · exact redHolds_53 hL
  · exact red54_holds
  · exact redHolds_55 hL
  · exact redHolds_56 hL
  · exact redHolds_57 hL
  · exact redHolds_58 hL
  · exact redHolds_59 hL
  · exact redHolds_60 hL
  · exact redHolds_61 hL
  · exact red62_holds
  · exact red63_holds
  · exact redHolds_64 hL
  · exact redHolds_65 hL
  · exact redHolds_66 hL
  · exact redHolds_67 hL
  · exact redHolds_68 hL
  · exact redHolds_69 hL
  · exact red70_holds
  · exact red71_holds
  · exact redHolds_72 hL
  · exact redHolds_73 hL
  · exact redHolds_74 hL
  · exact redHolds_75 hL
  · exact red76_holds
  · exact red77_holds
  · exact redHolds_78 hL
  · exact redHolds_79 hL
  · exact red80_holds
  · exact red81_holds
  · exact redHolds_82 hL
  · exact red83_holds
  · exact redHolds_84 hL
  · exact redHolds_85 hL
  · exact red86_holds
  · exact red87_holds
  · exact red88_holds
  · exact red89_holds
  · exact red90_holds

/-- **The reductions of the derivatives of all masters** to the integrals `cols`. -/
theorem slopeHolds_all (hL : LevHolds) : ∀ a, SlopeHolds a := by
  intro a
  fin_cases a
  · exact slope0_holds
  · exact slope1_holds
  · exact slope2_holds
  · exact slope3_holds
  · exact slope4_holds
  · exact slope5_holds
  · exact slope6_holds
  · exact slope7_holds
  · exact slope8_holds
  · exact slope9_holds
  · exact slope10_holds
  · exact slope11_holds
  · exact slope12_holds
  · exact slope13_holds
  · exact slopeHolds_14 hL
  · exact slopeHolds_15 hL
  · exact slopeHolds_16 hL
  · exact slope17_holds
  · exact slopeHolds_18 hL
  · exact slopeHolds_19 hL
  · exact slopeHolds_20 hL
  · exact slopeHolds_21 hL
  · exact slopeHolds_22 hL
  · exact slopeHolds_23 hL
  · exact slopeHolds_24 hL
  · exact slopeHolds_25 hL
  · exact slopeHolds_26 hL
  · exact slopeHolds_27 hL
  · exact slopeHolds_28 hL
  · exact slopeHolds_29 hL
  · exact slopeHolds_30 hL
  · exact slopeHolds_31 hL
  · exact slopeHolds_32 hL
  · exact slopeHolds_33 hL
  · exact slope34_holds
  · exact slopeHolds_35 hL
  · exact slopeHolds_36 hL
  · exact slopeHolds_37 hL
  · exact slopeHolds_38 hL
  · exact slopeHolds_39 hL
  · exact slopeHolds_40 hL
  · exact slopeHolds_41 hL
  · exact slopeHolds_42 hL
  · exact slopeHolds_43 hL
  · exact slopeHolds_44 hL
  · exact slopeHolds_45 hL
  · exact slopeHolds_46 hL
  · exact slopeHolds_47 hL
  · exact slope48_holds
  · exact slope49_holds
  · exact slope50_holds
  · exact slope51_holds
  · exact slopeHolds_52 hL
  · exact slopeHolds_53 hL
  · exact slopeHolds_54 hL
  · exact slopeHolds_55 hL
  · exact slopeHolds_56 hL
  · exact slopeHolds_57 hL
  · exact slopeHolds_58 hL
  · exact slopeHolds_59 hL
  · exact slope60_holds
  · exact slope61_holds
  · exact slope62_holds
  · exact slope63_holds
  · exact slopeHolds_64 hL
  · exact slopeHolds_65 hL
  · exact slopeHolds_66 hL
  · exact slopeHolds_67 hL
  · exact slopeHolds_68 hL
  · exact slopeHolds_69 hL
  · exact slopeHolds_70 hL
  · exact slope71_holds
  · exact slopeHolds_72 hL
  · exact slopeHolds_73 hL
  · exact slopeHolds_74 hL
  · exact slopeHolds_75 hL
  · exact slope76_holds
  · exact slopeHolds_77 hL
  · exact slopeHolds_78 hL
  · exact slopeHolds_79 hL
  · exact slopeHolds_80 hL
  · exact slopeHolds_81 hL
  · exact slopeHolds_82 hL
  · exact slope83_holds
  · exact slopeHolds_84 hL
  · exact slopeHolds_85 hL
  · exact slopeHolds_86 hL
  · exact slopeHolds_87 hL
  · exact slopeHolds_88 hL
  · exact slopeHolds_89 hL
  · exact slopeHolds_90 hL

end FinStep

open FinStep

/-- **The derivatives of the masters by the masters**, for the closed system. -/
theorem slopeOrder (a : Fin 91) : SlopeOrder a :=
  slopeOrder_all (redHolds_all levHolds) (slopeHolds_all levHolds) a

/-- **The vertex by the masters**, for the closed system. -/
theorem vertexOrder : VertexOrder :=
  vertexOrder_all (redHolds_all levHolds) (pairsHold_of levHolds)

/-- **Fifty decimals of group III.** -/
theorem coefficientIII_near : |coefficientIII - numValue| ≤ 10 ^ (-((50 : ℕ) : ℤ)) :=
  coefficientIII_decimals_of_orders vertexOrder slopeOrder

end QED.FourLoop.SetThree.Num
end
