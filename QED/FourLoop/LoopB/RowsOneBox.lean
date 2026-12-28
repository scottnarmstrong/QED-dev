/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.RowTable

/-!
# The relations of the families 0, 1 and 2 as rows, at mass 1

The tables `one0`, `one1`, `one2` with the conditions of the soundness theorem for certificates
by rows. The mass in the closed loop is `1`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

row_table one0 0 false

row_table one1 1 false

row_table one2 2 false

end QED.FourLoop.LoopB.Families
