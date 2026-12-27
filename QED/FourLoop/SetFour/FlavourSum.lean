/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.RegDecouple
public import QED.FourLoop.SetFour.InnerEpsTilt

/-!
# The sum over the masses of a closed loop

* `sum_flavors_eq_pvValue`: the sum of a real function of the loop mass over the electron and the
  two Pauli-Villars fields, with their coefficients, is `pvValue`.
* `sum_flavors_ofReal_eq_pvValue`: the same sum in `ℂ`.

Both hold for every function, so they do not depend on the group.
-/

@[expose] public section

namespace QED.FourLoop

open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical)

/-- **The sum over the masses of a closed loop** is the Pauli-Villars combination. -/
theorem sum_flavors_eq_pvValue {X : Params} (h : Physical X) (A : ℝ → ℝ → ℝ → ℝ) :
    ∑ f, (flavors X).coeff f * A X.mγ X.Λ ((flavors X).mass f) =
      ChainProof.RegDecouple.pvValue X.m A X.mγ X.Λ X.M₁ X.M₂ := by
  rw [← ChainProof.RegDecouple.flavourSum_eq_pvValue h.hm h.h₁ h.h₂ h.ha h.hb,
    Fintype.sum_sum_type, Fin.sum_univ_three]
  simp [flavors, Lepton.leptonFlavors, Params.loopCoeff, Params.mass]

/-- The sum over the masses of a closed loop, in `ℂ`. -/
theorem sum_flavors_ofReal_eq_pvValue {X : Params} (h : Physical X) (A : ℝ → ℝ → ℝ → ℝ) :
    ∑ f, ((flavors X).coeff f : ℂ) * (A X.mγ X.Λ ((flavors X).mass f) : ℂ) =
      (ChainProof.RegDecouple.pvValue X.m A X.mγ X.Λ X.M₁ X.M₂ : ℂ) := by
  rw [← sum_flavors_eq_pvValue h]
  push_cast
  rfl

end QED.FourLoop

end
