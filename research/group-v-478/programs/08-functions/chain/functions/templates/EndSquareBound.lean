/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndExplicit

/-!
@@head@@-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace @@NS@@

@@regions@@/-- The certificate of the bound of the function @@fn@@. -/
def squareCert@@fn@@ : FastLab NumSquare :=
@@cert@@

@@checks@@/-- **The bound of the function @@fn@@.** -/
theorem bnd@@fn@@ : SquareBnd @@fn@@ @@B@@ :=
  squareBnd_of_regions squareCert@@fn@@
@@numbers@@
    (by decide +kernel)
@@proof@@

end @@NS@@
