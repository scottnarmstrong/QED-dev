/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.ThreeLoop.A1SixSetA
public import QED.Frozen.ThreeLoop.A1SixSetC
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.ThreeLoop.IsSetC
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.VPChain.A1SixSetB
public import QED.Frozen.VPChain.IsVPChain
public import QED.TotalProof.LeptonShape
import QED.TotalProof.LeptonEMain
import QED.TotalProof.LeptonInt
import QED.TotalProof.LeptonTotal

/-!
# The three-loop coefficient with heavy leptons, from the sets (a) to (d)

The coefficient of (HM₆) (decision D-72), conditional on the limits of the sets (a), (b), (c) and
(d) with heavy leptons. The set (e), the split of the vertex and the algebra of the coefficients are
proved.
-/

public section

open QED.WickModel (Params IsOnePI)

namespace QED.TotalProof

open QED.ThreeLoop

/-- (HM₆) for one choice of parameters, from the limits of the sets (a) to (d). -/
theorem isOrderSevenPauliLimit_lepton_of_sets {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) (L : ℝ → ℝ)
    (hA : IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ IsSetA C)
      (a1SixSetA + ∑ ℓ, setAHeavy (P₀.m / mH ℓ)))
    (hB : IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C)
      (VPChain.a1SixSetB + ∑ ℓ, 2 * setBPair 1 (P₀.m / mH ℓ) +
        ∑ ℓ, ∑ ℓ', setBPair (P₀.m / mH ℓ) (P₀.m / mH ℓ')))
    (hC : IsOrderSevenPauliShareLimit P₀ mH (fun C g => IsOnePI C ∧ IsSetC C g)
      (fun D s => D.withLevel 1 (fun _ => s) (D.d₃ 1))
      (a1SixSetC + ∑ ℓ, setCHeavy (P₀.m / mH ℓ)))
    (hD : IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ IsSetD C)
      (a1SixSetD + ∑ ℓ, L (P₀.m / mH ℓ))) :
    IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C)
      (a1SixLR + ∑ ℓ, (a2SixVac (P₀.m / mH ℓ) + L (P₀.m / mH ℓ)) +
        ∑ ℓ, ∑ ℓ' ∈ Finset.Ioi ℓ, a3Six (P₀.m / mH ℓ) (P₀.m / mH ℓ')) := by
  rw [← targetSum (fun ℓ => P₀.m / mH ℓ) L
    (fun ℓ => LeptonInt.a2SixVac_eq_sets (P₀.m / mH ℓ)) LeptonInt.a3Six_eq_setBPair
    LeptonInt.setBPair_comm]
  exact targetTotal P₀ mH he hm hmH _ _ _ _ _ hA hB hC hD
    (isOrderSevenPauliShareLimit_setE P₀ mH he hm hmH)

end QED.TotalProof

end
