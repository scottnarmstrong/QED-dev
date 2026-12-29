/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows07Part0
public import QED.FourLoop.GroupV.Path.CutGroupsSound

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for the rows 2, 3, 439, 440, 441 and 442 in the groups 92 to 125: in each group of columns
the sum of the coefficients times the values of the labels is a multiple of the stored row. The
names of the tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows07

-- one theorem after the other: each gives its memory back before the next one starts
set_option Elab.async false

/-- The stored values and the rows in the columns of the group 92. -/
theorem group92 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 92 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 93. -/
theorem group93 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 93 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 94. -/
theorem group94 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 94 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 95. -/
theorem group95 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 95 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 96. -/
theorem group96 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 96 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 97. -/
theorem group97 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 97 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 98. -/
theorem group98 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 98 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 99. -/
theorem group99 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 99 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 100. -/
theorem group100 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 100 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 101. -/
theorem group101 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 101 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 102. -/
theorem group102 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 102 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 103. -/
theorem group103 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 103 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 104. -/
theorem group104 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 104 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 105. -/
theorem group105 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 105 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 106. -/
theorem group106 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 106 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 107. -/
theorem group107 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 107 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 108. -/
theorem group108 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 108 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 109. -/
theorem group109 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 109 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 110. -/
theorem group110 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 110 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 111. -/
theorem group111 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 111 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 112. -/
theorem group112 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 112 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 113. -/
theorem group113 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 113 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 114. -/
theorem group114 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 114 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 115. -/
theorem group115 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 115 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 116. -/
theorem group116 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 116 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 117. -/
theorem group117 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 117 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 118. -/
theorem group118 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 118 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 119. -/
theorem group119 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 119 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 120. -/
theorem group120 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 120 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 121. -/
theorem group121 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 121 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 122. -/
theorem group122 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 122 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 123. -/
theorem group123 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 123 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 124. -/
theorem group124 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 124 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

/-- The stored values and the rows in the columns of the group 125. -/
theorem group125 : chosenInGroup Common.factors RowFactors.factors params labelTree labelChoice
    chosenRows visited 125 = true := chosenInGroup_of_cut chosen shape (by decide +kernel)

end QED.FourLoop.GroupV.SetThree.Path.Rows07

end
