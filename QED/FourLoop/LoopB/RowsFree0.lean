/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.RowTable

/-!
# The relations of the families 0 and 1 as rows, for each mass

The tables `free0`, `free1` with the conditions of the soundness theorem for certificates
by rows. The square of the mass in the closed loop is the first variable.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Families

row_table free0 0 true

row_table free1 1 true

end QED.FourLoop.LoopB.Families
