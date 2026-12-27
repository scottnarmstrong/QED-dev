/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedAssembly
public import QED.FourLoop.SetOneD.Num.StartWords

/-!
# The certificates of the reduction

`certificates`: the statement `Certificates` for `reduction ρ z`, without hypotheses on relations or
derivatives. The relations between the integrals which it needs are proved: `masterEquations` for
the derivatives of the old labels, `wordEquationAll` for the loops with two photons, and
`parts_low` for the other loops.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- **The four sums in terms of the masters**, near `d = 4`. -/
theorem parts_reduction (ρ : ℝ → ℝ) (z : ℝ) : (reduction ρ z).Parts oneTableD :=
  parts_of ρ z masterEquations wordEquationAll

/-- **The certificates** of the reduction. -/
theorem certificates (ρ : ℝ → ℝ) (z : ℝ) (E₂ : Fin 8 → Comb) (E₁ : List (Letter 1) → Comb)
    (F₁ F₂ : Comb) : Certificates (reduction ρ z) oneTableD E₂ E₁ F₁ F₂ [] [] :=
  certificates_of ρ z E₂ E₁ F₁ F₂ masterEquations wordEquationAll

end QED.FourLoop.QuenchedLoop.Num.Red
