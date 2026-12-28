/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.RowTable

/-!
# The relations of the families 5, 6 and 7 as rows, at mass 1

The tables `one5`, `one6`, `one7` with the conditions of the soundness theorem for certificates
by rows. The mass in the closed loop is `1`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

row_table one5 5 false

row_table one6 6 false

row_table one7 7 false

end QED.FourLoop.LoopB.Families
