/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndSpectral
public import QED.ChainProof.SetCKRegSum
import QED.ChainProof.SetCRegBndMainAE
import QED.ChainProof.SetCRegBndLim
import QED.ChainProof.SetCRegKKScl

/-!
# The regulator piece of set (c)

The fixed-spectral-mass limit and the almost-everywhere bound together
supply the regulator input of the Pauli limit theorem.
-/

public section

open QED.WickModel (Params)
open QED.ChainProof.SetCK

namespace QED.ChainProof.SetCRegDisp

/-- The regulator kernel has the Stage K limit and an almost-everywhere spectral bound. -/
theorem isRegPieceAE_setCKerRe (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) :
    IsRegPieceAE (setCKerRe P₀ (uBD P₀)) setCKKernelPairSum :=
  isRegPieceAE_of_centered_main_of_isKKCancelGe P₀ he hm (isKKCancelGe P₀ he hm)
    (tendsto_setCKerRe_kernelPairSum P₀ he hm) (exists_hMain P₀ he hm)

end QED.ChainProof.SetCRegDisp
