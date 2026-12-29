/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.SetThree.Path.Sectors46
public meta import QED.FourLoop.GroupV.Path.EliminationText

/-!
# Elimination in sectors of the path of set 3

For each sector the relations in blocks, with the operations of the elimination modulo a prime. The
command `path_elimination` of `EliminationText.lean` reads them. The last theorem for each sector is
`result`: if the labels that it takes from other sectors have their stored values, then the stored
labels of the sector have theirs.
-/

@[expose] public section

set_option linter.style.longLine false

open QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1974

path_elimination "
B
r43
B
r46
B
r47
B
r48
B
r49
B
r50
B
r51
B
r52
B
r56
B
r57
B
r58
B
r59
B
r74
B
r106
B
r108
B
r109
B
r5
r6 0:1
B
r16
r17 0:1
B
r22
r23 0:1
B
r35
r38 0:1
B
r71
r72 0:1
B
r7
r107 0:1
r114 0:2147483646 1:8388610
B
r4
r69
r99
r39
r2 3:1
r40
r64
r65 1:1
r110
r18
r77
r78
r61 11:306858278
r86
r79
r62 14:306858278
r80
r63 16:306858278
r103
r117
r8 9:2147483646
r9
r19
r21 5:2147483646
r29
r34
r36 4:1073741823
r37 25:1
r33
r31 28:1
r25
r44 0:2147483646 27:1073741823 28:1073741825 30:1
r60
r70 14:2147483646
r84
r93
r101 16:2147483646
r100 36:2147483646
r24
r105 21:1
r116 8:1227170962 9:920312684
r73
r27 38:2147483646
r41 22:1073741823 23:1073741824 24:1073741824 29:2147483646 38:1073741824 42:1073741824
r0
r20 38:2147483646 44:1
r30 0:2147483646 30:1 45:8388608
r42 26:2147483646 31:2147483646 43:2147483646 46:1
r28 44:2147483646 45:8388610
r98 33:2147483646 46:613585481 47:2147483646
r91 47:1069547520
r97 11:2147483646 46:1533898166
r81 41:2147483646 47:1073741824
r83 47:1073741823
r94
r15
r95 10:2146959370 55:1073479685
r68
r75
r104 47:1073741823
r76
r66 46:1533898166 51:2147483646
r85 47:2143289342
r92 47:1073741823 60:2146959370
r102 18:2147483646 19:2147483646
r118 39:1073741823 59:1073741822 64:1073741825
r112 1:1 47:1073741824 65:2147483646
r115 17:1073741823 20:1073741824 35:1 37:1073741824 40:1073676288 47:1610645503 54:920312684 55:153429139 60:524277 63:1073741824
r1 47:1073741824
r67 41:2147483646 47:2147483646 68:1
r3 0:1 44:1 45:2147483645 47:2147483646 48:1 69:2147483645
r82 47:1073741824 68:2147483646 70:1069547519
r13 58:262138 68:1 70:1073741825 71:1227170963
r10 69:2147483646
r88 47:1073741823 70:2143289343 73:1
r87 69:1 73:1
r96 12:1073741823 18:1 19:2147483646 61:1073741824 64:1 66:1 68:2147483646 69:1073741825 70:1075838975 74:920312684 75:1073741824
r111 7:1073741824 12:1073741823 32:1073741823 41:1073741824 52:1073741824 53:1073741824 61:1073741824 68:2147483646 70:1612709887 74:920312684 75:1073741824 76:2147483646
r89 58:2146959370 69:2147483646 70:1073741823 73:1
r12 10:524276 55:262139 56:1 58:2147221508 60:2147221508 67:1 69:1242178852 78:1073741824
r113 6:1073741824 13:1 15:1073741823 34:1 49:1073741824 50:920312684 62:2147483646 63:1073741824 76:1 77:1073807359
r90 69:2147483646
r11 69:1
r14 47:1073741825 60:262138 62:1 69:1 77:1 82:2147221508
B
r26
B
r32
B
r122
B
r119
r120 0:2147483646
B
r45
r121 0:1
B
r123
r126 0:1
B
r53
r129 0:1
B
r125
r128 0:2147483646
B
r55
r131 0:2147483646
B
r54
r127 0:2147483646
r130 1:2147483646
r124 2:2147483646
"

/-- **The relations of the sector with host 1, mask 1974 determine its labels.** -/
theorem elimination : EliminationTest labelCount labelBound labelTable relations blocks where
  order := by decide +kernel
  labels := labels_eq
  relations := relations_eq
  le := by decide +kernel

/-- The stored labels of the sector, and the labels that it takes from other sectors. -/
theorem link : LinkTest labelCount labelBound labelTable relations sources storedLabels exported
    incoming where
  sources := sources_eq
  table := table_eq
  numbers := by decide +kernel
  exported := exported_eq
  incoming := incoming_eq

/-- **The result of the sector with host 1, mask 1974.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_1974

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_2004

path_elimination "
B
r8
B
r24
B
r0
B
r25
B
r26
B
r27
B
r28
B
r30
B
r63
B
r66
B
r79
B
r84
B
r87
B
r92
B
r96
B
r97
B
r3
B
r102
B
r112
B
r115
B
r116
B
r118
B
r121
B
r155
B
r170
B
r171
B
r172
B
r173
B
r177
B
r178
B
r182
B
r183
B
r186
B
r188
B
r194
B
r195
B
r197
B
r200
B
r209
B
r213
B
r214
B
r215
B
r222
B
r6
r23 0:1227170963
B
r19
r68 0:1227170963
B
r22
r69 0:1687327305
B
r38
r123 0:1227170963
B
r40
B
r53
r130 0:1687327305
B
r56
r131 0:1124884870
B
r111
r226 0:1227021169
B
r132
r152 0:3
r187 0:2147483646
B
r174
B
r191
B
r31
r35
r75
r80
r156
r159
r7
r15
r4
r29
r32
r33
r57
r60
r64
r85
r86
r88
r89
r90
r93
r113
r114
r117
r119
r120 23:2147483646
r122 24:2147483646
r154 6:2147483646
r157
r161
r175
r176
r179
r180
r181
r184
r185 28:1
r190
r193 34:2147483646
r13
r81
r82
r91
r158
r160
r163
r70
r95 17:2147483646 40:2147483646
r134 37:2147483646
r141
r189 27:2147483646
r153
r199 33:2147483646
r202 11:2147352576
r201 25:1 38:2147483646 43:1 49:1 53:2147483646
r12
r192 4:2147483646 43:2147483646
r144 50:2147483646 56:2147483646
r198 5:1073741823
r36
r72 15:2 19:2147483645 46:2147483645
r2
r136 48:2 51:2147483645 57:1
r140 10:2147352576 44:2147483646 58:2147483646
r196 36:2147483646
r14 55:1
r94 3:2147483646 40:2147483646
r139
r99 7:1 18:2147483646 39:2147352576
r77
r73 3:1 41:2 60:1 61:1 69:1
r137 5:1073741824 29:3 62:1073741824
r138 65:2147483646
r204 1:2147352576 57:8388609
r135 4:2 57:2147483646
r142 65:1
r162 72:1 75:2130640636
r205 54:2147352576
r34 45:2147483646 65:2147483646 75:2130640637 76:2147483646
r10
r203 21:2147483646 30:1 57:1 59:1 64:2147483646 73:2147483646 79:1
r1 20:2 57:2147352576 61:8388610
r78 42:2147483645 57:2147352576 61:2147483646 66:2147483646 81:2147483646
r71 3:1 42:2 57:131073 66:1 69:1 81:1 82:1077936128
r74 66:2147483646 70:2147483646 79:2147352576 82:2147483645 83:2
r98 2:1 12:1227152237 13:1227152237 14:1227152237 16:1 39:2147352574 47:2147483646 68:2147483646 75:2113797627 82:2143289343 84:1073741823
r208 67:2147483646 78:1 79:1 85:1033826168
r9 44:2147483645 79:8388609 80:1073676288
r143 56:2147483645 58:2147483645 79:2147483646 80:1073676288 87:2147483646
r37 45:2147483646 54:131073 55:1 65:2147483646 67:1 77:1 78:2147483646 85:8388607 88:2126446849
r11 41:2147483645 63:2147482623 66:1 70:2 71:1024 74:2147483135 79:131585 82:4 83:2147483643 84:1 88:2147483135
r133 5:1 56:2 58:2 80:1073807360 87:2147221498 88:2126380539 89:262150 90:1840101046
r206 0:1 22:2147483645 26:1 31:2 32:1 35:1 52:2147483645 76:1 85:1109463175 86:1 88:10485633 90:307382601 91:1610678270
r207 9:2147352576 55:1 76:1 85:1109463175 86:1 88:1088421760 91:537001981 92:307120426
B
r5
B
r16
B
r58
B
r59
B
r61
B
r62
B
r65
B
r17
r67 0:1227170963
B
r18
B
r20
B
r21
B
r216
B
r39
r124 0:1227170963
B
r50
B
r164
B
r41
r125 0:1227170963
B
r42
B
r46
B
r49
B
r43
r126 0:1227170963
B
r44
r127 0:1227170963
B
r48
B
r45
r128 0:1227170963
B
r47
B
r51
r129 0:1687327305
B
r52
B
r54
B
r55
B
r103
r223 0:1840662821
B
r104
B
r105
B
r106
r224 0:1533841995
B
r107
B
r109
B
r110
B
r108
r225 0:1533841995
B
r83
r76 0:2147483646
r101 1:1073741824
B
r100
B
r145
r146 0:1
r212 1:1073741823
r211 2:2147483646
r210 3:1
B
r147
B
r148
B
r166
B
r165
B
r167
r168
r217 0:1
r218
r150 2:2147483646 3:1
r151
r169 4:1
r149 4:1 5:2147483646 6:1
r221 5:1 6:2147483646 7:1
r219 1:2147483646 7:1 8:2147483646
B
r220
"

/-- **The relations of the sector with host 1, mask 2004 determine its labels.** -/
theorem elimination : EliminationTest labelCount labelBound labelTable relations blocks where
  order := by decide +kernel
  labels := labels_eq
  relations := relations_eq
  le := by decide +kernel

/-- The stored labels of the sector, and the labels that it takes from other sectors. -/
theorem link : LinkTest labelCount labelBound labelTable relations sources storedLabels exported
    incoming where
  sources := sources_eq
  table := table_eq
  numbers := by decide +kernel
  exported := exported_eq
  incoming := incoming_eq

/-- **The result of the sector with host 1, mask 2004.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_2004

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_2005

path_elimination "
B
r9
B
r16
B
r32
B
r34
B
r37
B
r0
B
r6
B
r7
B
r35
B
r38
B
r39
B
r41
B
r45
B
r48
B
r51
B
r53
B
r57
B
r60
B
r74
B
r80
B
r83
B
r86
B
r87
B
r3
B
r21
B
r26
B
r89
B
r91
B
r8
B
r18
B
r40
B
r50
B
r52
B
r62
B
r92
B
r10
r11 0:2139095039
B
r14
B
r17
B
r42
B
r43
B
r46
B
r49
B
r54
B
r55
B
r58
B
r61
B
r71
r75
r78
r88
r69
r76
r77
r84
r72
r85 0:2147483646 5:2147483646
r15 9:1
r65
r4
r67 12:1
r70 12:2147483646 13:1073741824
r68 0:1 12:1 13:1073741823 14:1227170963
r82 11:1073741823
r2
r64
r63 0:1 8:2 18:1
r66 0:1 6:2 10:2147483646 16:2147483645 17:1 18:1
r1 7:2 9:1 17:8388610 19:1
r73 8:2147483645 17:2147483646 19:1 21:2114059778
B
r5
B
r12
B
r13
B
r19
B
r20
B
r22
B
r23
B
r24
B
r25
B
r27
B
r28
B
r44
B
r47
B
r56
B
r59
B
r79
B
r81
B
r90
B
r30
r31
r33
r29 0:2147483646 2:2147483646
r36 0:1 3:1
"

/-- **The relations of the sector with host 1, mask 2005 determine its labels.** -/
theorem elimination : EliminationTest labelCount labelBound labelTable relations blocks where
  order := by decide +kernel
  labels := labels_eq
  relations := relations_eq
  le := by decide +kernel

/-- The stored labels of the sector, and the labels that it takes from other sectors. -/
theorem link : LinkTest labelCount labelBound labelTable relations sources storedLabels exported
    incoming where
  sources := sources_eq
  table := table_eq
  numbers := by decide +kernel
  exported := exported_eq
  incoming := incoming_eq

/-- **The result of the sector with host 1, mask 2005.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_2005

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_2006

path_elimination "
B
r35
B
r59
B
r61
B
r63
B
r84
B
r85
B
r86
B
r87
B
r88
B
r89
B
r90
B
r91
B
r92
B
r98
B
r116
B
r124
B
r0
r31 0:2147483646
B
r30
B
r34
B
r6
r27 0:1227170963
B
r36
B
r129
B
r22
r75 0:1687327305
B
r37
r141 0:1227170963
B
r40
r144 0:1227170963
B
r42
r146 0:1227170963
B
r54
r158 0:1124884870
B
r56
r160 0:1227170963
B
r125
r126 0:1
B
r80
r105 0:1073741823
r106 0:1
r58
r60
r62
r64
r65
r113
r140
r5
r104
r7
r23
r28
r76
r83
r96
r99
r107
r108
r110
r122 10:2147483646
r93
r95
r101
r114
r102
r119 22:2147483134
r117 9:1 16:2147483646 22:256
r100
r109
r133
r132 6:1227152237 11:1 13:1 17:2 21:1 27:1 32:2147483646
r4
r15 34:2147483646
r13 35:16843010
r131 35:2130640637 36:1
r82 35:50529029
r94 37:2147483646
r11 34:1 35:2113797627 38:1
r111 35:16843010 40:1073807359
r14 10:1 22:512 26:1227170962 28:1 31:1227170962 34:920312685 35:275465907 36:1227170962
r79
r1
r78 44:2147483646
r2 43:2147483646 45:2130640637
r3 14:1 45:33686020 46:512
r10 45:16843010 46:2147483391 47:1073741824
r77 46:512 47:1073741823
r103 35:2130640637 40:1073676287 41:1 42:2147483646 43:1 45:1519479879 46:2147483137 47:1179721
r135 34:2147483646 46:2147483391 47:1073741824 48:2147483646
r134 1:2 5:306820827 7:1227152237 8:1 11:1 12:1 19:2 27:1 34:2147483646 43:2147483646 46:255 47:1073741823 48:2147483646 50:1 51:920312684
r24 43:2147483646 46:255 47:1069547519 50:1
r9 0:1 43:1 46:2147483392 47:1 50:2147483646 52:1
r97 33:1 40:1 46:2147483135 47:1073741824 51:1227170962
r130 3:1227152237 4:1227152237 15:1 18:1 20:1 23:1 24:1 25:1 35:2130640637 36:1 37:2147483646 44:2147483646 46:2147483391 49:1 54:306820827 55:1
r8 44:1 45:2113797627 46:256 49:2147483646 54:1840662820 55:2147483646 56:1
r81 45:33686019 46:2147483391 49:1 55:1840662821 56:920312684 57:1
B
r25
B
r26
B
r29
B
r32
B
r33
B
r67
B
r68
B
r112
B
r115
B
r118
B
r120
B
r121
B
r123
B
r17
r70 0:1227170963
B
r18
r71 0:1227170963
B
r19
r72 0:1227170963
B
r127
B
r20
r73 0:1227170963
B
r21
r74 0:1227170963
B
r128
B
r38
r142 0:1227170963
B
r39
r143 0:1227170963
B
r41
r145 0:1227170963
B
r43
r147 0:1227170963
B
r44
r148 0:1227170963
B
r46
r150 0:1227170963
B
r47
r151 0:1227170963
B
r49
r153 0:1687327305
B
r50
r154 0:1687327305
B
r51
r155 0:1687327305
B
r52
r156 0:1687327305
B
r53
r157 0:1687327305
B
r55
r159 0:1227170963
B
r57
r161 0:1227170963
B
r12
r66
r136 0:1
r137 1:131419743 2:306820826
B
r45
r149 0:1227170963
B
r16
r69
r138 0:1
r139 1:1139451695 2:306820826
B
r48
r152 0:1227170963
"

/-- **The relations of the sector with host 1, mask 2006 determine its labels.** -/
theorem elimination : EliminationTest labelCount labelBound labelTable relations blocks where
  order := by decide +kernel
  labels := labels_eq
  relations := relations_eq
  le := by decide +kernel

/-- The stored labels of the sector, and the labels that it takes from other sectors. -/
theorem link : LinkTest labelCount labelBound labelTable relations sources storedLabels exported
    incoming where
  sources := sources_eq
  table := table_eq
  numbers := by decide +kernel
  exported := exported_eq
  incoming := incoming_eq

/-- **The result of the sector with host 1, mask 2006.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_2006

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_2021

path_elimination "
B
r0
B
r1
B
r2
B
r3
B
r4
B
r5
B
r6
B
r7
B
r8
B
r9
B
r10
B
r11
B
r14
B
r15
B
r16
B
r17
B
r18
B
r19
B
r20
B
r21
B
r22
B
r23
B
r24
B
r25
B
r26
B
r27
B
r28
B
r31
B
r32
B
r33
B
r34
B
r35
B
r36
B
r37
B
r38
B
r39
B
r40
B
r41
B
r42
B
r43
B
r44
B
r45
B
r46
B
r47
B
r12
r13 0:33686020
B
r29
r30 0:33686020
"

/-- **The relations of the sector with host 1, mask 2021 determine its labels.** -/
theorem elimination : EliminationTest labelCount labelBound labelTable relations blocks where
  order := by decide +kernel
  labels := labels_eq
  relations := relations_eq
  le := by decide +kernel

/-- The stored labels of the sector, and the labels that it takes from other sectors. -/
theorem link : LinkTest labelCount labelBound labelTable relations sources storedLabels exported
    incoming where
  sources := sources_eq
  table := table_eq
  numbers := by decide +kernel
  exported := exported_eq
  incoming := incoming_eq

/-- **The result of the sector with host 1, mask 2021.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_2021

end
