/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.IBPCertPoly
public import QED.ThreeLoopE.SetECertF3hFamily
public import QED.ThreeLoopE.SetECertF3iFamily
public import QED.ThreeLoopE.SetECertF3jFamily

/-!
# Scaleless terms in the set (e) projection

The coefficients are specialized at d = 4. The labels use the conventions of
the corresponding QED/ThreeLoopE/SetECertF3*Family.lean data. For each family
these tables give the terms in the survey Laurent data that are absent from
the certificate target. Every listed label falls in a declared zero sector.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.Algebra.IBPCert

/-- The omitted scaleless Laurent terms for f3h, specialized at d = 4. -/
@[expose] def f3hScalelessRemainder : LinComb := [
    ([-1, 0, 1, 4, 1, 0, 0, 0, 0], [-768]),
    ([-1, 1, 0, 4, 0, 1, 0, 0, 0], [-768]),
    ([-1, 1, 1, 3, 0, 1, 0, 0, 0], [256]),
    ([-1, 1, 1, 3, 1, 0, 0, 0, 0], [256]),
    ([-1, 1, 1, 4, 0, 0, 0, 0, 0], [768]),
    ([-1, 1, 1, 4, 0, 1, 0, 0, 0], [-1536]),
    ([-1, 1, 1, 4, 1, 0, 0, 0, 0], [-1536]),
    ([0, 0, 1, 3, 1, 0, 0, 0, 0], [1536]),
    ([0, 0, 1, 3, 2, 0, -1, 0, 0], [-256]),
    ([0, 0, 1, 3, 2, 0, 0, 0, 0], [384]),
    ([0, 0, 1, 4, 1, 0, 0, 0, 0], [1920]),
    ([0, 1, 0, 3, 0, 1, 0, 0, 0], [1536]),
    ([0, 1, 0, 3, 0, 2, 0, -1, 0], [-256]),
    ([0, 1, 0, 3, 0, 2, 0, 0, 0], [384]),
    ([0, 1, 0, 4, 0, 1, 0, 0, 0], [1920]),
    ([0, 1, 1, 2, 0, 1, 0, 0, 0], [-512]),
    ([0, 1, 1, 2, 0, 2, 0, -1, 0], [128]),
    ([0, 1, 1, 2, 0, 2, 0, 0, 0], [-128]),
    ([0, 1, 1, 2, 1, 0, 0, 0, 0], [-512]),
    ([0, 1, 1, 2, 2, 0, -1, 0, 0], [128]),
    ([0, 1, 1, 2, 2, 0, 0, 0, 0], [-128]),
    ([0, 1, 1, 3, 0, 0, 0, 0, 0], [-1024]),
    ([0, 1, 1, 3, 0, 1, 0, -1, 0], [-256]),
    ([0, 1, 1, 3, 0, 1, 0, 0, 0], [1408]),
    ([0, 1, 1, 3, 0, 2, 0, -1, 0], [-512]),
    ([0, 1, 1, 3, 0, 2, 0, 0, 0], [768]),
    ([0, 1, 1, 3, 1, 0, -1, 0, 0], [-256]),
    ([0, 1, 1, 3, 1, 0, 0, 0, 0], [1408]),
    ([0, 1, 1, 3, 2, 0, -1, 0, 0], [-512]),
    ([0, 1, 1, 3, 2, 0, 0, 0, 0], [768]),
    ([0, 1, 1, 4, 0, 0, 0, 0, 0], [-1920]),
    ([0, 1, 1, 4, 0, 1, 0, 0, 0], [3840]),
    ([0, 1, 1, 4, 1, 0, 0, 0, 0], [3840]),
    ([1, -1, 1, 3, 2, 0, 0, 0, 0], [-128]),
    ([1, 0, 1, 2, 1, 0, 0, 0, 0], [-512]),
    ([1, 0, 1, 2, 2, 0, -1, 0, 0], [128]),
    ([1, 0, 1, 2, 2, 0, 0, 0, 0], [-128]),
    ([1, 0, 1, 3, 1, 0, 0, 0, 0], [384]),
    ([1, 0, 1, 3, 2, 0, -1, 0, 0], [-512]),
    ([1, 0, 1, 3, 2, 0, 0, 0, 0], [1280]),
    ([1, 1, -1, 3, 0, 2, 0, 0, 0], [-128]),
    ([1, 1, 0, 2, 0, 1, 0, 0, 0], [-512]),
    ([1, 1, 0, 2, 0, 2, 0, -1, 0], [128]),
    ([1, 1, 0, 2, 0, 2, 0, 0, 0], [-128]),
    ([1, 1, 0, 3, 0, 1, 0, 0, 0], [384]),
    ([1, 1, 0, 3, 0, 2, 0, -1, 0], [-512]),
    ([1, 1, 0, 3, 0, 2, 0, 0, 0], [1280]),
    ([1, 1, 1, 2, 0, 1, 0, -1, 0], [512]),
    ([1, 1, 1, 2, 0, 1, 0, 0, 0], [128]),
    ([1, 1, 1, 2, 0, 2, 0, -2, 0], [-128]),
    ([1, 1, 1, 2, 0, 2, 0, -1, 0], [256]),
    ([1, 1, 1, 2, 1, 0, -1, 0, 0], [512]),
    ([1, 1, 1, 2, 1, 0, 0, 0, 0], [128]),
    ([1, 1, 1, 2, 2, 0, -2, 0, 0], [-128]),
    ([1, 1, 1, 2, 2, 0, -1, 0, 0], [256]),
    ([1, 1, 1, 3, 0, 0, 0, 0, 0], [-896]),
    ([1, 1, 1, 3, 0, 1, 0, -1, 0], [1152]),
    ([1, 1, 1, 3, 0, 1, 0, 0, 0], [512]),
    ([1, 1, 1, 3, 0, 2, 0, -1, 0], [512]),
    ([1, 1, 1, 3, 1, 0, -1, 0, 0], [1152]),
    ([1, 1, 1, 3, 1, 0, 0, 0, 0], [512]),
    ([1, 1, 1, 3, 2, 0, -1, 0, 0], [512])]

/-- The omitted scaleless Laurent terms for f3i, specialized at d = 4. -/
@[expose] def f3iScalelessRemainder : LinComb := [
    ([-1, 1, 1, 3, 0, 0, 1, 0, 0], [-512]),
    ([-1, 1, 1, 3, 1, 0, 0, 0, 0], [-512]),
    ([0, 0, 1, 2, 0, 2, 0, 0, 0], [-512]),
    ([0, 1, 0, 2, 0, 2, 0, 0, 0], [-512]),
    ([0, 1, 1, 2, 0, 0, 1, 0, 0], [1024]),
    ([0, 1, 1, 2, 0, 0, 2, 0, -1], [-256]),
    ([0, 1, 1, 2, 0, 0, 2, 0, 0], [512]),
    ([0, 1, 1, 2, 1, 0, 0, 0, 0], [1024]),
    ([0, 1, 1, 2, 2, 0, 0, -1, 0], [-256]),
    ([0, 1, 1, 2, 2, 0, 0, 0, 0], [512]),
    ([0, 1, 1, 3, 0, 0, 1, 0, 0], [1280]),
    ([0, 1, 1, 3, 1, 0, 0, 0, 0], [1280]),
    ([1, 0, 1, 0, 1, 2, 0, 0, 0], [512]),
    ([1, 0, 1, 2, 0, 2, 0, 0, 0], [-1280]),
    ([1, 0, 1, 2, 2, 0, 0, 0, 0], [-384]),
    ([1, 1, 0, 0, 0, 2, 1, 0, 0], [512]),
    ([1, 1, 0, 2, 0, 0, 2, 0, 0], [-384]),
    ([1, 1, 0, 2, 0, 2, 0, 0, 0], [-1280]),
    ([1, 1, 1, 1, 0, 0, 2, 0, 0], [256]),
    ([1, 1, 1, 1, 2, 0, 0, 0, 0], [256]),
    ([1, 1, 1, 2, 0, 0, 1, 0, 0], [896]),
    ([1, 1, 1, 2, 0, 0, 2, 0, -1], [-256]),
    ([1, 1, 1, 2, 0, 0, 2, 0, 0], [1024]),
    ([1, 1, 1, 2, 1, 0, 0, 0, 0], [896]),
    ([1, 1, 1, 2, 2, 0, 0, -1, 0], [-256]),
    ([1, 1, 1, 2, 2, 0, 0, 0, 0], [1024])]

/-- The f3j certificate already contains the full Laurent expansion. -/
@[expose] def f3jScalelessRemainder : LinComb := []

/-- Each retained remainder label belongs to a zero sector. -/
theorem f3hScalelessRemainder_zero :
    (f3hScalelessRemainder.all fun term => SetECert.f3h.zeroPred term.1) = true := by
  decide +kernel

/-- Each retained remainder label belongs to a zero sector. -/
theorem f3iScalelessRemainder_zero :
    (f3iScalelessRemainder.all fun term => SetECert.f3i.zeroPred term.1) = true := by
  decide +kernel

/-- Each retained remainder label belongs to a zero sector. -/
theorem f3jScalelessRemainder_zero :
    (f3jScalelessRemainder.all fun term => SetECert.f3j.zeroPred term.1) = true := by
  decide +kernel

end QED.ThreeLoopE.SetETrace
