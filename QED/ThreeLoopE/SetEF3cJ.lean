/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCert
public import QED.DimReg.LineVal
public import QED.ThreeLoopE.SetECertF3cFamily
public import QED.ThreeLoopE.SetEF3cJet9

/-!
# The value function of `f3c`

`f3cJ` is the value of the integrals of `f3c` at integer labels: the continued Lee–Pomeransky
integral in the Minkowski sign, on the lines 1–8 if the ninth power is nonpositive, and on the
lines 1, 2, 4–9 if the ninth power is positive and the third one nonpositive. At the other labels,
which the certificates do not use, it is `0` by convention.

* `f3cJ_of_ninth`: the value at labels with nonpositive ninth power.
-/

public section

open Complex QED.Algebra.IBPCert QED.DimReg QED.DimReg.F3cJet QED.DimReg.LineCont
open QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f3c`.** -/
@[expose] noncomputable def f3cJ : (Fin f3c.nProp → ℤ) → ℂ → ℂ := fun n d =>
  if vecGet n 8 ≤ 0 then f3cSplit9.jet.certVal n d
  else if vecGet n 2 ≤ 0 then f3cPSplit9.jet.certVal n d else 0

/-- At labels with nonpositive ninth power `f3cJ` is the value over the lines 1–8. -/
theorem f3cJ_of_ninth {n : Fin f3c.nProp → ℤ} (h : vecGet n 8 ≤ 0) (d : ℂ) :
    f3cJ n d = f3cSplit9.jet.certVal n d := ite_eq_left h

end QED.ThreeLoopE
