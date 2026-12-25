/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertCheck

/-!
# The kernel checks of the certificate for `partA`
-/

public section

namespace QED.TotalProof.Lbl.Cert

open CertExpr

theorem check_pairA :
    isZero (int 4 * pairA - int 2048 * divE fieldAx fieldAy) = true := by decide +kernel

theorem check_derAx : (polyDer 6 fieldAx).isSome = true := by decide +kernel

theorem check_derAy : (polyDer 7 fieldAy).isSome = true := by decide +kernel

theorem check_fluxXA : isZero (fluxX fieldAx) = true := by decide +kernel

theorem check_fluxYA : isZero (fluxY fieldAy) = true := by decide +kernel

theorem check_fluxZA : isZero (fluxZ fieldAx fieldAy) = true := by decide +kernel

end QED.TotalProof.Lbl.Cert

end
