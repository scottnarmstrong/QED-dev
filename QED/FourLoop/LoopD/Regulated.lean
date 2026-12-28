/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.Products
public import QED.FourLoop.SetFour.InnerRegulators

/-!
# Group IV(d): the products with photon regulators

* `fracR`: a product at complex momenta in four dimensions, with the regulated propagator
  `photonReg μ Λ s` in place of `s⁻¹` for each photon line `s`;
* `sumR`: the combination of these products.

These are definitions only.
-/

@[expose] public section

open QED.DimReg.FormalTrace
open QED.FourLoop.LoopC (Term)
open QED.FourLoop.InnerLight (photonReg)

namespace QED.FourLoop.LoopD

/-- **A product with photon regulators**: for each photon line `s` different from zero the factor
`s⁻¹` is replaced by `photonReg μ Λ s`. -/
noncomputable def fracR (μ Λ : ℝ) (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ)
    (τ : List (Factor LoopC.Mom) × Term) : ℂ :=
  fracV F 4 m τ * ∏ n : Fin 4, (lineD F m n * photonReg μ Λ (lineD F m n))

/-- **The combination of the products with photon regulators.** -/
noncomputable def sumR (μ Λ : ℝ) (m : Fin 5 → Fin 4 → ℂ) : ℂ :=
  combine 4 fun F => fracR μ Λ F m

end QED.FourLoop.LoopD

end
