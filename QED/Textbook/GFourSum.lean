/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.AllOrders
public import QED.Textbook.GFourHeadline
public import QED.GradedProof.Lande.HeadlineFourPauli

/-! # The electron's g-factor through four loops, given the bound for group V

The bound for group V, the last hypothesis here, is the theorem `groupV_coefficient_near_518`. Its
proof uses generated files that are not in Git, so the two are joined outside this folder.
-/

public section

open QED.WickModel QED.Graded QED.FourLoop QED.FourLoop.GroupV QED.OneLoop

namespace QED.GradedProof.Lande

/-- **The electron's g-factor through four loops.** Assume the proved bound for the sum of the 518
diagrams of group V. The four-loop coefficient `A` of the Pauli value `F₂(0)` exists, is unique and
lies in the stated interval, and the two- and three-loop coefficients lie in theirs. For every
nonzero charge and positive electron mass, the magnetic response of the renormalized on-shell
scattering amplitude through four loops gives `g = 2 * (1 + F₂(0))` with the four corrections, in
the nested limits of the regulators. Nothing is assumed about the counterterms
(`QED.GradedProof.Bridge.counterterms_exist_unique`). -/
theorem landeFactor_through_four_loops_of_groupV
    (hV : ∀ a, IsGroupVCoefficient a →
      |a - (-2.176866027739540077443259355895893938670255434563835178860934744602)| ≤
        1 / 10 ^ 50) :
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
  landeFactor_through_four_loops
    (fun P hp => QED.GradedProof.Bridge.counterterms_exist_unique P hp 4)
    (electron_pauli_through_four_loops_of_groupV hV)

end QED.GradedProof.Lande

end
