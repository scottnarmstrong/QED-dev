/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextLabels
public import QED.FourLoop.GroupV.Relations.TableFunctions
public import QED.FourLoop.GroupV.Relations.CompactRecords

/-!
# Rows of a segment, 2816 bits

The rows of one segment of a 22-order table, with their multipliers. The steps for the places of a
label follow in the files `NextTableFunctionsOne.lean` and so on.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Next

/-- the rows of a segment -/
structure HC (T : Tr) where
  h0 : Row T
  h1 : Row T
  h2 : Row T
  h3 : Row T
  h4 : Row T
  h5 : Row T
  h6 : Row T
  h7 : Row T
  h8 : Row T
  h9 : Row T
  h10 : Row T
  h11 : Row T
  h12 : Row T
  h13 : Row T
  h14 : Row T
  h15 : Row T
  h16 : Row T
  h17 : Row T
  h18 : Row T
  h19 : Row T
  h20 : Row T
  h21 : Row T
  h22 : Row T
  h23 : Row T
  h24 : Row T
  h25 : Row T
  h26 : Row T
  h27 : Row T
  h28 : Row T
  h29 : Row T
  h30 : Row T
  h31 : Row T

end QED.FourLoop.GroupV.Relations.Next
