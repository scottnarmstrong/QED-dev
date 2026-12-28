/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.TargetRows0
public import QED.FourLoop.LoopA.TargetLimit
public import QED.FourLoop.LoopA.Equations
public import QED.FourLoop.LoopA.EquationData
public import QED.FourLoop.LoopA.MassAnalytic

/-!
# The light-by-light coefficient with a heavy photon as a combination of the 57 functions

* `target_eq`: the coefficient `heavyLbl T`, for every `T > 0`.
-/

public section

namespace QED.FourLoop.LoopA

open Set
open QED.FourLoop.Passage (evp)
open QED.FourLoop.LoopA.Families

/-- The denominator of the target, without its constant factor. -/
def tgtDen : List ℤ := [0, 0, 8, -6, 1]

theorem evp_tgtDen (T : ℝ) : evp tgtDen T = T ^ 2 * (T - 2) * (T - 4) := by
  simp only [tgtDen, QED.FourLoop.Passage.evp_cons, QED.FourLoop.Passage.evp_nil]
  push_cast
  ring

/-- **The target as a combination of the functions.** -/
theorem target_eq {T : ℝ} (hT : 0 < T) :
    (tgtFactor : ℝ) * (T ^ 2 * (T - 2) * (T - 4)) * heavyLbl T =
      ∑ j : Fin 57, evp (tgtNum j) T * fn T j := by
  have h := target_eq_of_cert (H := heavyLbl) (analyticOnNhd_heavyLbl.continuousOn) (k := 48)
    (by decide) Target.tgt_ok Target.ready
    (fun T hT => tendsto_own_target rfl rfl hT) (F := [1, 2, 2, 2, 4, 4, 4, 4])
    (r := [0, 0, 0, 0, 103680, 155520]) (by decide +kernel)
    (f := QED.FourLoop.Passage.Packed.scaleL tgtFactor tgtDen) (n := tgtNum) (by decide +kernel) hT
  rw [QED.FourLoop.Passage.Packed.evp_scaleL, evp_tgtDen] at h
  exact_mod_cast h

end QED.FourLoop.LoopA

end
