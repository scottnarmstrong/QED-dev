/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.WickModel.IsOnePI
import QED.TotalProof.LblBound
import QED.TotalProof.LeptonMuonTau

/-!
# Provider for `QED.ThreeLoop.exists_isOrderSevenPauliLimit_muon_tau`

Proves (HMμτ) (decision D-72), from `QED/TotalProof/LeptonMuonTau.lean` and the bounds of the
light-by-light term in `QED/TotalProof/LblBound.lean`.
The export uses the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/

public section

open QED.WickModel (Params IsOnePI)

namespace QED.Provider.ThreeLoop

open QED.ThreeLoop

/-- (HMμτ), with implicit data binders and `by assumption` hypotheses (decision D-13). -/
theorem exists_isOrderSevenPauliLimit_muon_tau {P₀ : Params} {mμ mτ : ℝ}
    (he : P₀.e ≠ 0 := by assumption) (hm : 0 < P₀.m := by assumption)
    (hμ : P₀.m / mμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181 := by assumption)
    (hτ : P₀.m / mτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604 := by assumption) :
    ∃ A ∈ Set.Ioo (1.181233 : ℝ) 1.181235, IsOrderSevenPauliLimit P₀ ![mμ, mτ]
      (fun C _ => IsOnePI C) A :=
  TotalProof.exists_isOrderSevenPauliLimit_muon_tau_of_lbl TotalProof.lblLepton_bounds
    P₀ mμ mτ he hm hμ hτ

end QED.Provider.ThreeLoop

end
