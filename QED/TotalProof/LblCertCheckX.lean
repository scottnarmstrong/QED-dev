/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertCheck

/-!
# The kernel checks of the certificate for `angleTerm`
-/

public section

namespace QED.TotalProof.Lbl.Cert

open CertExpr

theorem check_pairX :
    isZero (int 2 * pairX - int 16384 * divE fieldXx fieldXy) = true := by decide +kernel

theorem check_derXx : (polyDer 6 fieldXx).isSome = true := by decide +kernel

theorem check_derXy : (polyDer 7 fieldXy).isSome = true := by decide +kernel

theorem check_fluxXX : isZero (fluxX fieldXx) = true := by decide +kernel

theorem check_fluxYX : isZero (fluxY fieldXy) = true := by decide +kernel

theorem check_fluxZX : isZero (fluxZ fieldXx fieldXy) = true := by decide +kernel

end QED.TotalProof.Lbl.Cert

end
