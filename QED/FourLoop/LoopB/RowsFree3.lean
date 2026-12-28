/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.RowTable

/-!
# The relations of the families 6 and 7 as rows, for each mass

The tables `free6`, `free7` with the conditions of the soundness theorem for certificates
by rows. The square of the mass in the closed loop is the first variable.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

row_table free6 6 true

row_table free7 7 true

end QED.FourLoop.LoopB.Families
