/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.RowTable.A0
public import QED.FourLoop.SetThree.Num.RowTable.A1
public import QED.FourLoop.SetThree.Num.RowTable.C0
public import QED.FourLoop.SetThree.Num.RowTable.C1

/-!
# All rows with a certificate

`rowTable` is the list of the rows that the assembly uses. Each of them holds outside the points of
`badSet`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num

/-- **The rows.** -/
noncomputable def rowTable : List Row := rowsA0 ++ rowsA1 ++ rowsC0 ++ rowsC1

/-- **Every row of the table holds.** -/
theorem rowTable_holds : ∀ r ∈ rowTable, r.Holds prob badSet := by
  intro r hr
  simp only [rowTable, List.mem_append] at hr
  rcases hr with ((hr | hr) | hr) | hr
  · exact rowsA0_holds r hr
  · exact rowsA1_holds r hr
  · exact rowsC0_holds r hr
  · exact rowsC1_holds r hr

end QED.FourLoop.SetThree.Num
