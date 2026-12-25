/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.WickModel.IsOnePI
import QED.TotalProof.LeptonAssembly
import QED.TotalProof.LeptonDPauliLimit

/-!
# Provider for `QED.ThreeLoop.exists_isOrderSevenPauliLimit_lepton`

Proves (HM₆) (decision D-72), from `QED/TotalProof/LeptonDPauliLimit.lean` (light-by-light diagrams)
and `QED/TotalProof/LeptonAssembly.lean` (all diagrams), with the light-by-light term `lblLepton`.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/

public section

open QED.WickModel (Params IsOnePI)

namespace QED.Provider.ThreeLoop

open QED.ThreeLoop

/-- (HM₆) **The sixth-order coefficient of the electron with heavy leptons.** -/
theorem exists_isOrderSevenPauliLimit_lepton :
    ∃ L : ℝ → ℝ, ∀ (n : ℕ) (P₀ : Params) (mH : Fin n → ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      (∀ ℓ, P₀.m < mH ℓ) →
      IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ IsSetD C)
          (a1SixSetD + ∑ ℓ, L (P₀.m / mH ℓ)) ∧
        IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C)
          (a1SixLR + ∑ ℓ, (a2SixVac (P₀.m / mH ℓ) + L (P₀.m / mH ℓ)) +
            ∑ ℓ, ∑ ℓ' ∈ Finset.Ioi ℓ, a3Six (P₀.m / mH ℓ) (P₀.m / mH ℓ')) :=
  ⟨TotalProof.lblLepton, fun _ P₀ mH he hm hmH =>
    ⟨TotalProof.LeptonD.isOrderSevenPauliLimit_setD_ratio P₀ mH he hm hmH,
      TotalProof.isOrderSevenPauliLimit_lepton P₀ mH he hm hmH⟩⟩

end QED.Provider.ThreeLoop

end
