/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblCertCheck

/-!
# The kernel checks of the certificate for `partO`
-/

public section

namespace QED.TotalProof.Lbl.Cert

open CertExpr

theorem check_pairO :
    isZero (int 2 * pairO - int 4096 * divE fieldOx fieldOy) = true := by decide +kernel

theorem check_derOx : (polyDer 6 fieldOx).isSome = true := by decide +kernel

theorem check_derOy : (polyDer 7 fieldOy).isSome = true := by decide +kernel

theorem check_fluxXO : isZero (fluxX fieldOx) = true := by decide +kernel

theorem check_fluxYO : isZero (fluxY fieldOy) = true := by decide +kernel

theorem check_fluxZO : isZero (fluxZ fieldOx fieldOy) = true := by decide +kernel

end QED.TotalProof.Lbl.Cert

end
