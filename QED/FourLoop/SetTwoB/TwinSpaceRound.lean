/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceChain
import Mathlib.Tactic.Linarith

/-!
# Rounded numbers for a passage

The integral of a passage may be replaced by a nearby number if the bound of the error is enlarged.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Value

/-- **Another number for the integral**, with a larger bound of the error. -/
theorem Passage.round {u v : ℚ} {A w A' w' : Fin 54 → ℚ} {e e' J J' ε ε' : ℚ}
    (h : Passage u v A w e A' w' e' J ε) (t : |J - J'| + ε ≤ ε') :
    Passage u v A w e A' w' e' J' ε' := fun h0 => by
  obtain ⟨h1, h2⟩ := h h0
  refine ⟨h1, (abs_sub_le _ (J : ℝ) _).trans ?_⟩
  have h3 := (Rat.cast_le (K := ℝ)).mpr t
  push_cast at h3
  linarith

end QED.ChainPilot.Twin.Space.Value

end
