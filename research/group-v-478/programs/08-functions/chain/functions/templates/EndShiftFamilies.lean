/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndHosts

/-!
# Families of @@NAME@@ with shifted loop momenta

`shiftSecs`: the families; their checks are in the files that follow.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace @@NS@@

/-- The families with shifted loop momenta. -/
def shiftSecs : List Sec := [
@@families@@]

end @@NS@@
