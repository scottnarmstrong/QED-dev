/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.WideFiles

/-!
# Equal ranges of closing rows, 1728 bits

`SameR F J a b l h` says that for `l ≤ j < h` the record `a + j` of the file `F` and the record
`b + j` of the file `J` have the same labels and the same multipliers. This does not depend on the
size of the multipliers, so there is one definition for all sizes, in `Relations`. The theorem that
proves it for one record (`SameR.one`) does depend on the size: its hypotheses are the certificates
of the two files.

This file exists only because of the program `TableLoader.lean`. Its commands `closing_ties` and
`joined_tables` take a theorem `SameR.x` from the wide library if the name `SameR` exists there, and
from `Relations` otherwise. Without the second name below they take the theorem for 688 bits, and
Lean refuses the closing rows of every wide table. The files with the closing rows of the wide
tables import this file; nothing else needs it.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Wide

/-- The closing rows of two files agree on a range of records: the definition of `Relations`, under
a second name in the wide library. -/
abbrev SameR := QED.FourLoop.GroupV.Relations.SameR

end QED.FourLoop.GroupV.Relations.Wide
