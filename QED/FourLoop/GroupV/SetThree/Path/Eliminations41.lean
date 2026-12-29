/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.SetThree.Path.Sectors41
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

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1342

path_elimination "
B
r94
B
r102
B
r103
B
r127
B
r3
r4 0:1
B
r75
B
r11
r14 0:1
B
r74
B
r78
B
r12
r15 0:1
B
r21
r22 0:1
B
r40
r43 0:1
B
r41
r44 0:1
B
r49
r50 0:1
B
r52
r53 0:1
B
r55
r56 0:1
B
r104
r140 0:2147483646
B
r80
r19
r96 1:1
r31
r62
r69
r83
r90
r60
r63
r27
r95 1:1 2:1
r98
r84
r33 3:2147483646
r1
r32 3:2147483646 14:1 15:2
r35
r34 16:1073741824 17:2147483646
r81
r88
r91
r25
r61
r65
r10
r28 10:2147483646 18:2 22:1
r72 4:2146959370
r87
r89
r85 28:1
r86 6:2147483646
r9 6:2147483646 29:2147483646 30:1073741824
r93 13:1
r68 23:2146959370
r82 24:1
r70 5:1073741823 21:1 27:1
r71 36:2147483646
r64 23:524277
r18 0:2147483646 4:524276 5:1 19:2147483646 23:2147221508 35:1 37:2147483646
r5 10:1 22:2147483646
r26
r0 10:1 22:2147483646 41:2147483646
r29 22:1 41:1 42:1
r30 26:1 41:2 42:2 43:1073741823
r92 38:2147483646 44:1608515583
r17 9:1227170963 23:262138 24:1 25:2147483646 39:1 40:304367762 42:1843115885 43:1378142482 44:419570761
r6 13:2147483646
r20 7:1 47:1
r97 8:1073741823 11:1 12:2147483646 13:1994054508 33:1073741824 46:2147483646 47:1994054507 48:2099772567
r2 24:1 44:536870912 45:306858278
r8 7:2147483646 44:1073741823 46:2 47:1 48:33423869 50:651990376
r66 20:2 24:2147483646 32:2 34:1 45:1840625368 48:2114059779 50:2147483392 51:1457089517
r67 45:1840625369 50:2147483134 51:766695387 52:2147483645
B
r110
B
r114
B
r118
B
r131
B
r135
B
r138
B
r59
r73 0:1
B
r77
B
r76
r79
r99 0:1515378325
r7 1:1 2:1
r100 2:2147483646 3:1073741823
B
r16
r23 0:2147483646
r13
r24
r101 2:2147352572 3:306858278
B
r120
B
r142
r141 0:1
r143 0:2147483646
r42 0:2147483646
r144 0:2 3:2
B
r45
B
r57
r58 0:1
B
r38
r107
r121
r130
r36 3:1
r137
r37
r132 6:1
r129 6:1 7:1
r134
r106
r123
r111
r105
r46 0:1073741823 1:1227170963 13:2147483646
r108
r113 15:1073741824
r115
r117 10:2146959370
r125
r116
r136 4:1073741824 5:2147483646 17:1 18:1 20:2147483646
r47 2:2147483646 10:524276 11:2147483646 14:2 19:1 21:1
r112 13:1 15:153429139 22:1994073234
r133 8:1073741824 9:2147483646 12:1073741824 13:1073741824 15:1150456393 16:1073741824 22:1994073234 23:1845024853
B
r109
B
r119
B
r126
B
r139
B
r51
r128 0:2147483646
B
r54
B
r39
r124 0:1
r122 1:1073741824
r48 2:2147483646
"

/-- **The relations of the sector with host 1, mask 1342 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 1342.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_1342

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1374

path_elimination "
B
r0
B
r61
B
r62
B
r76
B
r115
B
r116
B
r137
B
r1
r27 0:1227170963
B
r10
r55 0:1227170963
B
r12
B
r73
B
r74
B
r75
B
r11
r56 0:1227170963
B
r130
B
r13
r57 0:1687327305
B
r136
B
r38
r108 0:1687327305
B
r40
B
r131
B
r132
B
r157
B
r39
r109 0:1687327305
B
r135
B
r41
r110 0:1124884870
B
r102
r176 0:1124884870
B
r133
r134 0:1
B
r156
B
r155
B
r154
B
r4
r28 0:1
r29 0:2147483646
r30 1:1 2:2147483646
B
r2
B
r17
r59 0:1227170963
B
r25
B
r44
r112 0:1687327305
B
r52
B
r33
r127 0:2147352576
r35
r142
r7
r16
r19
r20
r31
r53
r54
r58
r68
r72
r78
r80
r9
r32
r86
r104
r105
r111
r120
r129
r6
r22
r92
r94 25:2147483646
r45
r46
r66
r70
r93 11:1227152237 14:1 15:1
r119 22:2147483646
r51
r121
r122
r125
r43
r126
r118
r128
r65
r138 39:2147483646
r139 17:2147483646
r148 19:1227152237 33:1 35:1
r8
r15 46:1
r23
r64
r69
r153 40:2147483646
r83 48:2147483646
r88
r147
r149 54:2147483646
r67 5:2147352576 42:1227170963
r81 52:2147483646
r18 18:2147483646
r85 52:2147483646 57:2147483646
r84 9:1227152237 12:1 30:1
r77 47:2147483646 49:2147483646
r123
r141
r144 45:1 54:2147483646
r146 51:2147483645
r151 20:306820827 37:2 62:2
r161 21:1227152237 44:1 63:1
r63 48:1
r50
r124 36:1227170963
r162
r160
r3 67:1 72:2147483646
r24
r79 46:2147483646 47:1 48:2147483646 50:2 68:1 74:2147483646
r71 4:2147352576 16:131073 49:1 50:2147483645 74:2 75:1
r87 10:306820827 13:920312685 24:1 31:2 49:2147483646 50:2 53:2147483646 74:2147483646 76:1
r91 26:1 27:1 32:2147483646 46:2147483646 47:1 52:1 59:1 60:2147483646 68:1 75:920312685 77:2147483646
r26 18:1 53:2147483646 58:2147483646 74:1 77:2
r82 6:2147352576 7:131073 53:1 74:2147483646 77:1 78:1 79:920312684
r145 79:1532718445
r150
r49 28:1227170963 29:1227170962 65:1227170962 76:1532718445 78:613585481 79:916118267 80:1531538724 81:1227170963 82:920312685
r152 80:1073741824 81:2147483646
r14 61:2147483646 68:1
r34 34:1 43:2147483645 75:1531538724 76:2143289343
r140 17:1 22:2 75:1533898166 85:1069547519 86:1
r159 54:2 55:2 64:2147483645 69:1227170962 71:1 73:2147483646 78:1533898166 79:1533898166 83:1 85:1069547519 86:1227170962 87:2147483646
r5 66:1 80:1073741824 82:2147483646 84:2147483646
r42 69:1227170963 75:613585481 86:2147483646 88:1073709054 89:1073774594
r117 90:1397860089
r143 8:2147352576 16:2147483646 23:2 38:1 41:1 42:1228350683 56:1228350683 61:1012311970 68:1228350683 70:1 75:1533898166 85:1077936128 87:920312686 88:1 90:671066028 91:1661246330
B
r89
B
r21
r60 0:1227170963
B
r90
B
r36
r106 0:1227170963
B
r37
r107 0:1227170963
B
r47
r113 0:1227170963
B
r48
r114 0:1687327305
B
r158
B
r95
r170 0:1227170963
B
r96
r171 0:1227170963
B
r97
r172 0:1227170963
B
r98
r173 0:1227170963
B
r99
r174 0:1687327305
B
r101
B
r100
r175 0:1687327305
B
r103
r177 0:1687327305
B
r163
r178 0:1533841995
B
r164
r179 0:1533841995
B
r167
B
r165
r180 0:1533841995
B
r166
r181 0:1533841995
B
r168
r182 0:1227021169
B
r169
r183 0:1227021169
"

/-- **The relations of the sector with host 1, mask 1374 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 1374.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_1374

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1375

path_elimination "
B
r0
B
r1
B
r5
B
r11
B
r12
B
r13
B
r27
B
r28
B
r29
B
r4
r32 0:1
r33 0:2147483646
r34 1:1 2:2147483646
B
r2
B
r17
B
r25
B
r31
B
r57
B
r58
B
r72
B
r39
r81 0:2147352576
r41
r86
r3
r8
r16
r20
r37
r83
r10
r38
r62
r77
r19
r46
r45
r50
r71
r70
r78
r80
r76
r82
r53
r84 21:2147483646
r95 22:2147483646
r9
r15 27:1
r69 19:1 27:2147483646 28:1
r23
r52
r55
r63 30:2147483646
r66
r91
r92 35:2147483646
r54 6:2147352576 24:1227170963
r88 13:1 35:1
r90 26:2147483645
r51 30:1
r61 33:1 40:1
r59 28:2147483646 31:2147483646
r7 12:1 34:2147483646
r64 33:2147483646 41:1
r49
r79 20:1227170963
r98
r97
r96 11:1 48:1
r24
r60 27:2147483646 28:1 30:2147483646 32:2 40:1 50:2147483646
r22 18:1 29:1 33:1 44:1 51:920312685
r56 5:2147352576 10:131073 31:1 32:2147483645 50:2 51:1
r65 31:1 32:2147483645 34:1 50:1 53:2147483646
r18 12:2147483646 43:2147483646 50:2147483646 54:2
r26 4:2147352576 7:131073 34:1 50:2147483646 52:1 55:1227170963
r6 55:614765202
r93
r47 14:1227170962 15:1227170963 39:1227170962 52:613585481 53:1532718445 54:613585481 55:1231365380 56:1531538724 57:1227170963 58:920312685
r94 56:1073741824 57:2147483646
r14 40:1 42:2147483646
r40 17:1 25:2147483645 51:1531538724 53:2143289343
r85 11:1 13:2 51:1533898166 61:1069547519 62:1
r48 35:2 36:2 38:2 45:1227170962 47:1 49:1 52:1533898166 54:1533898166 55:613585481 59:1 61:1069547519 62:1227170962 63:2147483646
r44 45:1227170963 51:613585481 62:2147483646 64:1073709054
r75
r87 8:2147352576 9:2 10:2147483646 16:1 23:1 24:1228350683 37:1228350683 40:1228350683 42:1012311970 46:1 51:1533898166 61:1077936128 63:920312686 64:1 66:351615843
r89 56:1073741823 58:1 60:1 65:280112261 66:1159320150 67:1630288003
B
r21
B
r30
B
r42
B
r43
B
r67
r35
r73 1:131073
B
r36
B
r68
B
r74
"

/-- **The relations of the sector with host 1, mask 1375 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 1375.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_1375

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1391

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
r6
B
r7
B
r9
B
r10
B
r13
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
r4
r5 0:33686020
B
r20
r22 0:33686020
B
r21
r23 0:33686020
B
r8
r12 0:33686020
r11 1:2147483391
"

/-- **The relations of the sector with host 1, mask 1391 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 1391.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_1391

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1406

path_elimination "
B
r5
B
r0
r1 0:1
B
r12
B
r15
B
r2
r6 0:1
B
r3
r7 0:1
B
r11
B
r13
B
r14
B
r4
r8
r10 0:1073676288 1:1073741824
B
r9
B
r17
r16 0:1
r18 0:2147483646 1:1
B
r19
"

/-- **The relations of the sector with host 1, mask 1406 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 1406.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_1406

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1462

path_elimination "
B
r25
B
r45
B
r65
B
r70
B
r135
B
r156
B
r157
B
r168
B
r178
B
r192
B
r194
B
r4
r5 0:1
B
r14
r18 0:1
B
r15
B
r19
B
r16
r20 0:1
B
r32
r33 0:1
B
r43
r44 0:1
B
r46
B
r47
B
r55
r59 0:1
B
r56
r60 0:1
B
r57
r61 0:1
B
r68
r69 0:1
B
r84
r87 0:1
B
r85
B
r88
B
r86
r89 0:1
B
r154
r158 0:1
B
r155
B
r159
B
r42
r2
r35 1:2147352576
r36
r3 2:2147483646
r30
r34
r1
r38 5:1 6:306858277 7:2147483646
r31 6:2147483646 8:1610645503
r37 8:536838144 9:1
r40 2:1 4:1 10:1
r0 3:2147483646 11:256
r41 11:2147483391 12:1
r39 3:2147483646 10:2147483646 11:2147483646 13:2147483646
B
r24
r137
r120
r12
r74
r80
r112
r146
r114
r147 8:2147483646
r6 1:2147483646
r9
r13
r75
r79
r11
r104
r76 16:1
r102
r105 18:2147483646
r107
r93 3:2147352576
r117
r116
r119
r122
r123 25:1
r129
r133 26:1073741824
r134
r136
r141 0:1
r143
r150 7:2147483646
r81
r90 15:2147483646
r78 5:1073741823 35:2147483646
r95 35:2147483645
r97 36:2
r92 38:1
r73 38:1 39:306858278
r98 36:2 37:2147483646
r106 12:1 18:1 20:1 38:1 39:2147483646
r94 34:2147483646 42:1073741824
r109 42:1073741824 43:2147483646
r83 42:1073741824 43:1 44:2147483646
r111 34:306858278 42:1073741824 43:306858277 44:1
r96 5:1073741823 11:1073741824 14:1073741824 15:306858277 35:2147483646 36:2147483646
r99 36:2147483645 37:1
r108 3:131071 4:2147483645 19:1073741823 21:2147483646 39:1 40:1
r139 17:1073741824 40:1073741823 41:1073741824
r82 39:2147483646
r100 41:1073741823 48:2146959370
r113
r7 28:1
r110 4:1 8:2147483646 9:1 13:2147483646 21:1 34:1840625369 39:2147483646 40:1073741823 42:1073741822 43:1840625369 45:1 49:1
r124 9:2147483646 55:1431655765
r152 26:1073741823 46:2147483646 51:2147483646 54:1073741823 55:1073741823
r127 2:1 24:2147483646 53:2147483646
r115 53:1 55:715827882
r118 27:1
r121 22:1 53:2147483646 59:1
r26 58:2147483646 59:1 61:2147483646
r149 36:2 38:2147483646 62:1073741823
r144 23:1 63:715827883
r151 33:2147483646 56:2147483646 57:1431655766 64:2097347844
r140 52:1994054508
r145 6:2147483646
r148 52:1994054508 60:1073741823 61:1073741822 64:25067901 65:1073741825 66:2147483645 67:1601472961
r103 6:2147483646 17:1073741824 40:1073741823 41:1073741824 67:1
r142 10:2147483646 31:1 32:1 46:2147483646 51:2147483646 66:2147483646
r77 30:2147483646
r22 71:1
r8 50:2 70:1048554 71:1962938366 72:1
r138 29:1 30:306858277 71:8388610 72:2147483646 73:880756770
B
r10
B
r23
B
r27
B
r91
B
r101
B
r125
B
r126
B
r128
B
r130
B
r131
B
r132
B
r182
B
r21
r28 0:2147483646
r17
r29
r153 2:2147352572 3:306858278
B
r170
r174
r50
r164
r162
r48 2:2147352576
r172
r52
r169
r163 7:1 8:2147483646
r49 4:2147483645
r175 3:1 4:1 6:1 7:3 8:2147483644 9:2147483644 10:1073741824
r173 5:1431655765 7:1 8:2147483646 9:2147483646 10:664684836 11:715827882
B
r51
B
r54
B
r176
B
r177
B
r179
B
r180
B
r53
r171 0:1
B
r181
B
r66
r196 0:2147483646
r166 1:2
r197 0:2
r198 2:1
r64 3:2147483646 4:1
r165 4:2147483646 5:1
r193 5:2147483646
r195 6:1
B
r67
B
r199
B
r200
B
r161
r184
r185
r187
r58
r167
r188
r62
r63
r160 7:2147352576
r183 9:2147483646
r191 7:2147352576 8:2147483646 10:1
r186 5:1 10:1533941857 11:1329369672
r189 11:715827882
r190 4:1 6:2147483646 11:715827883 13:2
B
r71
B
r72
"

/-- **The relations of the sector with host 1, mask 1462 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 1462.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_1462

end
