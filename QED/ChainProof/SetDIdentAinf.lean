/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDIdent
public import QED.ChainProof.SetDModelFinal
public import QED.ChainProof.SetDPauliValue
public import QED.Frozen.ThreeLoop.A1SixSetD
import QED.ChainProof.SetDLinkBounds
import QED.ChainProof.SetDModelMass

/-!
# The massless-photon set (d) value at the electron mass

The value of the merged integral in `QED/ChainProof/SetDIdent.lean` and the identity
`ainf_one_eq_merged` give the closed form of `Ainf` on the diagonal. The domination
`SdMergedDominated` is an explicit hypothesis.
-/

public section

open Complex QED.ChainProof.SetDPauli

namespace QED.ChainProof.SetDModel

/-- **The massless-photon set (d) value at the electron mass**, under the domination
hypothesis. -/
theorem ainf_eq_a1SixSetD (hdom : SdMergedDominated) {m : ℝ} (hm : 0 < m) :
    Ainf (m := m) m = QED.ThreeLoop.a1SixSetD := by
  have h := ainf_one_eq_merged.trans (integral_sdMerged_eq hdom)
  rw [ainf_mass_scaling hm, QED.ChainProof.SetDLink.a1SixSetD_eq_JN]
  exact ofReal_injective (mul_left_cancel₀ (by norm_num) h)

end QED.ChainProof.SetDModel
