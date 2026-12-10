/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionCutoff

/-!
# Pointwise cancellation after fraction integration by parts

The rational weight times the simple moments cancels against the
second term in the derivative of the anchored boundary product.
-/

public section

namespace QED.ThreeLoopE

/-- Only the double moments and derivatives of the simple moments remain in the density. -/
theorem i1AdjustedFractionDensity_eq (v : Fin 2 → ℝ) (z A : ℝ) :
    i1AdjustedFractionDensity v z A =
      i1FourRatioJacob (Fin.cons A v) z * (i1AdjacentRatioPoint (Fin.cons A v,z) 0)^3 *
        i1FourPhotonDoubleSum (i1FourRatioElectron (Fin.cons A v) z) -
      deriv (i1FourFractionSimple v z) A *
        (i1FourFractionWeightPrim v z A -
          i1FourFractionWeightPrim v z (i1AdjacentRatioThreshold (v 0) (v 1) z)) := by
  unfold i1AdjustedFractionDensity i1FourRatioDensity i1FractionBoundaryDerivative
  unfold i1FourFractionSimple i1FourFractionWeight
  rw [show @Fin.cons 2 (fun _ => ℝ) A v 1 = v 0 by rfl,
    show @Fin.cons 2 (fun _ => ℝ) A v 2 = v 1 by rfl]
  ring

end QED.ThreeLoopE
