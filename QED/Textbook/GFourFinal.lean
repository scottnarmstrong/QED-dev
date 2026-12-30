/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.AllOrders
public import QED.Textbook.GFour

/-! # The electron's g-factor through four loops, given the four-loop coefficient -/

@[expose] public section

open QED.WickModel QED.Graded QED.FourLoop QED.OneLoop

namespace QED.GradedProof.Lande

/-- **The electron's Landé factor through four loops.** Let `A` be the coefficient of
`e ^ 8 / (256 * π ^ 8)` in the Pauli value `F₂(0)`. For every nonzero charge and positive electron
mass, the magnetic response of the renormalized on-shell scattering amplitude through four loops
gives `g = 2 * (1 + F₂(0))` with the four corrections, in the nested limits of the regulators. The
counterterms through order `e ^ 8` exist and are unique (`counterterms_exist_unique`), so that
nothing about them is assumed here. -/
theorem landeFactor_through_four_loops_of_coefficient {A : ℝ} (hA : IsOrderNineCoefficient A)
    (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) :
    IsLandeFactorThrough P₀ (Fin.elim0 : Fin 0 → ℝ) 4
      (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
        P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
        P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR +
        P₀.e ^ 8 / (256 * Real.pi ^ 8) * A)) :=
  landeFactor_through_four_loops_of hA
    (fun P hp => (QED.GradedProof.Bridge.counterterms_exist_unique P hp 4).1) P₀ he hm

end QED.GradedProof.Lande

end
