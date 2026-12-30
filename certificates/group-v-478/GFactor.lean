/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.GFourSum
public import QED.Build478.FinalGroupV

/-! # The electron's g-factor through four loops

Joins `landeFactor_through_four_loops_of_groupV` with the proved bound for group V. It needs the
compiled files of the 478 diagrams. Run it from the root of the repository, after the build of
`QED.Build478.WholeSumFinal`:

  lake build QED.Textbook.GFourSum
  lake env lean certificates/group-v-478/GFactor.lean
-/

open QED.WickModel QED.Graded QED.FourLoop QED.FourLoop.GroupV QED.OneLoop
open QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem

namespace QED.GradedProof.Lande

/-- **The electron's g-factor through four loops**, with no hypothesis about any group of diagrams.
The four-loop coefficient `A` exists, is unique and lies in the stated interval, and for every
nonzero charge and positive electron mass `g = 2 * (1 + F₂(0))` holds with the corrections of one to
four loops, in the nested limits of the regulators. -/
public theorem electron_landeFactor_through_four_loops :
    ∃ A : ℝ, IsOrderNineCoefficient A ∧ (∀ B, IsOrderNineCoefficient B → B = A) ∧
      |A - (-1.9122457649264455741526471674398300088200)| ≤ 987060001 / 10 ^ 40 ∧
      (-0.32847896557919380 < QED.TwoLoop.a1Four ∧
        QED.TwoLoop.a1Four < -0.32847896557919376) ∧
      (1.1812414565871995 < QED.ThreeLoop.a1SixLR ∧
        QED.ThreeLoop.a1SixLR < 1.1812414565872003) ∧
      ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m →
        IsLandeFactorThrough P₀ (Fin.elim0 : Fin 0 → ℝ) 4
          (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
            P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
            P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR +
            P₀.e ^ 8 / (256 * Real.pi ^ 8) * A)) :=
  landeFactor_through_four_loops_of_groupV groupV_coefficient_near_518.2

end QED.GradedProof.Lande

#print axioms QED.GradedProof.Lande.electron_landeFactor_through_four_loops
