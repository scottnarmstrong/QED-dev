/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.RowTable

/-!
# The relations of the families 4 and 5 as rows, for each mass

The tables `free4`, `free5` with the conditions of the soundness theorem for certificates
by rows. The square of the mass in the closed loop is the first variable.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

row_table free4 4 true

row_table free5 5 true

end QED.FourLoop.LoopB.Families
