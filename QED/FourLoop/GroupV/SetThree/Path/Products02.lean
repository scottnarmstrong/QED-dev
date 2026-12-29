/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Columns
public import QED.FourLoop.GroupV.SetThree.Path.ProductRows
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.Limits01
public import QED.FourLoop.GroupV.SetThree.Path.Limits02

/-!
# Products of the rows of the path of set 3 with the change of columns: the rows 58 to 126

The kernel checks for each row that its products with the 438 new columns have the limits of the
table `Limits`, by the test of `RowProducts`. The numbers in a theorem are the bits of a digit, the
number of powers of `z` for which there is room, and the largest power of `d - 4` in the
denominators of the columns.
-/

-- one theorem after the other: together they would need more than 14 GB
set_option Elab.async false

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Products

open QED.Algebra.RatCert.Replay RowFactors Columns

theorem products58 :
    checkProducts factors groups 432 124 4 ProductRows.row58 Limits.row58 = true := by
  decide +kernel

theorem products59 :
    checkProducts factors groups 432 82 4 ProductRows.row59 Limits.row59 = true := by
  decide +kernel

theorem products60 :
    checkProducts factors groups 432 102 4 ProductRows.row60 Limits.row60 = true := by
  decide +kernel

theorem products61 :
    checkProducts factors groups 432 82 4 ProductRows.row61 Limits.row61 = true := by
  decide +kernel

theorem products62 :
    checkProducts factors groups 432 82 4 ProductRows.row62 Limits.row62 = true := by
  decide +kernel

theorem products63 :
    checkProducts factors groups 432 129 4 ProductRows.row63 Limits.row63 = true := by
  decide +kernel

theorem products64 :
    checkProducts factors groups 432 82 4 ProductRows.row64 Limits.row64 = true := by
  decide +kernel

theorem products65 :
    checkProducts factors groups 432 82 4 ProductRows.row65 Limits.row65 = true := by
  decide +kernel

theorem products66 :
    checkProducts factors groups 432 82 4 ProductRows.row66 Limits.row66 = true := by
  decide +kernel

theorem products67 :
    checkProducts factors groups 432 82 4 ProductRows.row67 Limits.row67 = true := by
  decide +kernel

theorem products68 :
    checkProducts factors groups 432 84 4 ProductRows.row68 Limits.row68 = true := by
  decide +kernel

theorem products69 :
    checkProducts factors groups 432 82 4 ProductRows.row69 Limits.row69 = true := by
  decide +kernel

theorem products70 :
    checkProducts factors groups 432 92 4 ProductRows.row70 Limits.row70 = true := by
  decide +kernel

theorem products71 :
    checkProducts factors groups 432 82 4 ProductRows.row71 Limits.row71 = true := by
  decide +kernel

theorem products72 :
    checkProducts factors groups 432 96 4 ProductRows.row72 Limits.row72 = true := by
  decide +kernel

theorem products73 :
    checkProducts factors groups 432 95 4 ProductRows.row73 Limits.row73 = true := by
  decide +kernel

theorem products74 :
    checkProducts factors groups 432 96 4 ProductRows.row74 Limits.row74 = true := by
  decide +kernel

theorem products75 :
    checkProducts factors groups 432 97 4 ProductRows.row75 Limits.row75 = true := by
  decide +kernel

theorem products76 :
    checkProducts factors groups 432 96 4 ProductRows.row76 Limits.row76 = true := by
  decide +kernel

theorem products77 :
    checkProducts factors groups 432 97 4 ProductRows.row77 Limits.row77 = true := by
  decide +kernel

theorem products78 :
    checkProducts factors groups 432 102 4 ProductRows.row78 Limits.row78 = true := by
  decide +kernel

theorem products79 :
    checkProducts factors groups 432 104 4 ProductRows.row79 Limits.row79 = true := by
  decide +kernel

theorem products80 :
    checkProducts factors groups 432 91 4 ProductRows.row80 Limits.row80 = true := by
  decide +kernel

theorem products81 :
    checkProducts factors groups 432 104 4 ProductRows.row81 Limits.row81 = true := by
  decide +kernel

theorem products82 :
    checkProducts factors groups 432 99 4 ProductRows.row82 Limits.row82 = true := by
  decide +kernel

theorem products83 :
    checkProducts factors groups 432 91 4 ProductRows.row83 Limits.row83 = true := by
  decide +kernel

theorem products84 :
    checkProducts factors groups 432 94 4 ProductRows.row84 Limits.row84 = true := by
  decide +kernel

theorem products85 :
    checkProducts factors groups 432 86 4 ProductRows.row85 Limits.row85 = true := by
  decide +kernel

theorem products86 :
    checkProducts factors groups 432 93 4 ProductRows.row86 Limits.row86 = true := by
  decide +kernel

theorem products87 :
    checkProducts factors groups 432 90 4 ProductRows.row87 Limits.row87 = true := by
  decide +kernel

theorem products88 :
    checkProducts factors groups 432 113 4 ProductRows.row88 Limits.row88 = true := by
  decide +kernel

theorem products89 :
    checkProducts factors groups 432 106 4 ProductRows.row89 Limits.row89 = true := by
  decide +kernel

theorem products90 :
    checkProducts factors groups 432 108 4 ProductRows.row90 Limits.row90 = true := by
  decide +kernel

theorem products91 :
    checkProducts factors groups 432 107 4 ProductRows.row91 Limits.row91 = true := by
  decide +kernel

theorem products92 :
    checkProducts factors groups 432 107 4 ProductRows.row92 Limits.row92 = true := by
  decide +kernel

theorem products93 :
    checkProducts factors groups 432 82 4 ProductRows.row93 Limits.row93 = true := by
  decide +kernel

theorem products94 :
    checkProducts factors groups 432 82 4 ProductRows.row94 Limits.row94 = true := by
  decide +kernel

theorem products95 :
    checkProducts factors groups 432 93 4 ProductRows.row95 Limits.row95 = true := by
  decide +kernel

theorem products96 :
    checkProducts factors groups 432 88 4 ProductRows.row96 Limits.row96 = true := by
  decide +kernel

theorem products97 :
    checkProducts factors groups 432 100 4 ProductRows.row97 Limits.row97 = true := by
  decide +kernel

theorem products98 :
    checkProducts factors groups 432 100 4 ProductRows.row98 Limits.row98 = true := by
  decide +kernel

theorem products99 :
    checkProducts factors groups 432 86 4 ProductRows.row99 Limits.row99 = true := by
  decide +kernel

theorem products100 :
    checkProducts factors groups 432 90 4 ProductRows.row100 Limits.row100 = true := by
  decide +kernel

theorem products101 :
    checkProducts factors groups 432 90 4 ProductRows.row101 Limits.row101 = true := by
  decide +kernel

theorem products102 :
    checkProducts factors groups 432 104 4 ProductRows.row102 Limits.row102 = true := by
  decide +kernel

theorem products103 :
    checkProducts factors groups 432 82 4 ProductRows.row103 Limits.row103 = true := by
  decide +kernel

theorem products104 :
    checkProducts factors groups 432 93 4 ProductRows.row104 Limits.row104 = true := by
  decide +kernel

theorem products105 :
    checkProducts factors groups 432 92 4 ProductRows.row105 Limits.row105 = true := by
  decide +kernel

theorem products106 :
    checkProducts factors groups 432 86 4 ProductRows.row106 Limits.row106 = true := by
  decide +kernel

theorem products107 :
    checkProducts factors groups 432 93 4 ProductRows.row107 Limits.row107 = true := by
  decide +kernel

theorem products108 :
    checkProducts factors groups 432 82 4 ProductRows.row108 Limits.row108 = true := by
  decide +kernel

theorem products109 :
    checkProducts factors groups 432 90 4 ProductRows.row109 Limits.row109 = true := by
  decide +kernel

theorem products110 :
    checkProducts factors groups 432 83 4 ProductRows.row110 Limits.row110 = true := by
  decide +kernel

theorem products111 :
    checkProducts factors groups 432 82 4 ProductRows.row111 Limits.row111 = true := by
  decide +kernel

theorem products112 :
    checkProducts factors groups 432 87 4 ProductRows.row112 Limits.row112 = true := by
  decide +kernel

theorem products113 :
    checkProducts factors groups 432 91 4 ProductRows.row113 Limits.row113 = true := by
  decide +kernel

theorem products114 :
    checkProducts factors groups 432 84 4 ProductRows.row114 Limits.row114 = true := by
  decide +kernel

theorem products115 :
    checkProducts factors groups 432 87 4 ProductRows.row115 Limits.row115 = true := by
  decide +kernel

theorem products116 :
    checkProducts factors groups 432 84 4 ProductRows.row116 Limits.row116 = true := by
  decide +kernel

theorem products117 :
    checkProducts factors groups 432 95 4 ProductRows.row117 Limits.row117 = true := by
  decide +kernel

theorem products118 :
    checkProducts factors groups 432 82 4 ProductRows.row118 Limits.row118 = true := by
  decide +kernel

theorem products119 :
    checkProducts factors groups 432 97 4 ProductRows.row119 Limits.row119 = true := by
  decide +kernel

theorem products120 :
    checkProducts factors groups 432 96 4 ProductRows.row120 Limits.row120 = true := by
  decide +kernel

theorem products121 :
    checkProducts factors groups 432 92 4 ProductRows.row121 Limits.row121 = true := by
  decide +kernel

theorem products122 :
    checkProducts factors groups 432 97 4 ProductRows.row122 Limits.row122 = true := by
  decide +kernel

theorem products123 :
    checkProducts factors groups 432 97 4 ProductRows.row123 Limits.row123 = true := by
  decide +kernel

theorem products124 :
    checkProducts factors groups 432 99 4 ProductRows.row124 Limits.row124 = true := by
  decide +kernel

theorem products125 :
    checkProducts factors groups 432 97 4 ProductRows.row125 Limits.row125 = true := by
  decide +kernel

theorem products126 :
    checkProducts factors groups 432 82 4 ProductRows.row126 Limits.row126 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
