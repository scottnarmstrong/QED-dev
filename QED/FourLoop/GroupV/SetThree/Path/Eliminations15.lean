/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.SetThree.Path.Sectors15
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

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1016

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
r12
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
r29
B
r30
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
r53
B
r54
B
r55
B
r56
B
r57
B
r58
B
r59
B
r60
B
r61
B
r62
B
r63
B
r64
B
r65
B
r66
B
r67
B
r68
B
r69
B
r70
B
r71
B
r72
B
r73
B
r74
B
r75
B
r76
B
r77
B
r78
B
r79
B
r80
B
r81
B
r82
B
r83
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
r93
B
r94
B
r95
B
r96
B
r97
B
r98
B
r99
B
r100
B
r101
B
r102
B
r103
B
r104
B
r105
B
r106
B
r107
B
r108
B
r109
B
r110
B
r111
B
r112
B
r113
B
r114
B
r115
B
r116
B
r117
B
r118
B
r119
B
r120
B
r121
B
r122
B
r123
B
r124
B
r125
B
r126
B
r127
B
r128
B
r129
B
r130
B
r131
B
r132
B
r133
B
r134
B
r135
B
r136
B
r137
B
r138
B
r139
B
r140
B
r141
B
r142
B
r143
B
r144
B
r145
B
r146
B
r147
B
r148
B
r149
B
r150
B
r151
B
r152
B
r153
B
r154
B
r155
B
r156
B
r157
B
r158
B
r159
B
r160
B
r161
B
r162
B
r163
B
r164
B
r165
B
r166
B
r167
B
r168
B
r169
B
r170
B
r171
B
r172
B
r173
B
r174
B
r175
B
r176
B
r177
B
r178
B
r179
B
r180
B
r181
B
r182
B
r183
B
r184
B
r185
B
r186
B
r187
B
r188
B
r189
B
r190
B
r191
B
r192
B
r193
B
r194
B
r195
B
r196
B
r197
B
r198
B
r199
B
r200
B
r201
B
r202
B
r203
B
r204
B
r205
B
r206
B
r207
B
r208
"

/-- **The relations of the sector with host 0, mask 1016 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1016.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1016

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1017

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
r12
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
r29
B
r30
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
r53
B
r54
B
r55
B
r56
B
r57
B
r58
B
r59
B
r60
B
r61
B
r62
B
r63
B
r64
B
r65
B
r66
B
r67
B
r68
B
r69
B
r70
B
r71
B
r72
B
r73
B
r74
B
r75
B
r76
B
r77
B
r78
B
r79
B
r80
B
r81
B
r82
B
r83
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
r93
B
r94
B
r95
B
r96
B
r97
B
r98
B
r99
"

/-- **The relations of the sector with host 0, mask 1017 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1017.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1017

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1018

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
"

/-- **The relations of the sector with host 0, mask 1018 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1018.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1018

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1020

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
r12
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
r20
B
r21
B
r22
B
r23
"

/-- **The relations of the sector with host 0, mask 1020 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1020.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1020

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1375

path_elimination "
B
r0
B
r1
B
r2
B
r3
"

/-- **The relations of the sector with host 0, mask 1375 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1375.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1375

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1404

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
r10
B
r11
B
r14
B
r15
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
r30
B
r31
B
r32
B
r33
B
r24
r25 0:2147483646
r26
r27 1:2147483645 2:2
B
r28
B
r29
B
r57
B
r58
B
r60
B
r61
B
r64
B
r65
B
r66
B
r67
B
r9
r13
r17
r53
r54
r55
r101
r102 3:131071 5:1
r12
r56
r59
r16 10:1
r63 0:1 1:4 2:131073 4:1 9:1 11:2147483646
r103 6:1 7:1073741824
r52 8:2147352576 13:1389563663
r62 8:131073 12:1 13:757919984 14:306858278
B
r34
B
r35
B
r37
B
r38
B
r41
B
r42
B
r44
B
r49
B
r50
B
r51
B
r71
B
r72
B
r89
B
r91
B
r104
B
r105
B
r97
r68
r99 1:131073
B
r98
r69
r100 1:131073
B
r70
B
r95
r96
r36
r43
r85
r86 2:1073741823
r83
r90
r81 7:1227170963
r82
r94 2:1073741824 5:1227170963 6:920312685
r39 0:2 1:1
r45
r40 12:1687327305
r46 6:1 10:2147483646 13:1073676287
r84 3:1073741824 9:1 11:1073741823 14:920462485
r92 3:1073741823 9:2147483646 11:1687327305 12:613585481 14:1227021162 15:1
r93 4:1227170963 13:2147483645 14:524300 15:1665277782 16:577338012
B
r73
B
r75
B
r78
B
r106
B
r107
B
r109
B
r111
B
r124
B
r125
B
r47
r87 0:1840662821
B
r48
r88 0:2147483645
B
r122
r123
r74
r77
r114
r117
r118 2:2147483646
r115
r121 2:1 6:1227170963 7:920312685
r76 0:3 1:1
r79
r80 7:1 8:2147483646
r120 5:1227170963 11:1840662820
r113 10:1227170963 11:1840662820 12:536903679
r116 3:1431655765 4:1431655765 9:715827882 12:178946048 13:818101491
r119 3:715827882 4:715827882 9:1124884870 10:1840712752 12:1968537599 13:1329382156 14:1226646686
B
r108
B
r110
B
r112
B
r126
B
r127
B
r128
"

/-- **The relations of the sector with host 0, mask 1404 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1404.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1404

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1405

path_elimination "
B
r0
B
r1
B
r4
B
r5
B
r2
r3 0:2147483646
B
r6
B
r7
B
r9
B
r10
B
r12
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
r8
r19 0:1073741823
B
r11
B
r18
"

/-- **The relations of the sector with host 0, mask 1405 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1405.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1405

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1464

path_elimination "
B
r0
B
r5
B
r6
B
r7
B
r8
B
r27
r28 0:2147483646
r29 1:2147483646
B
r30
B
r1
r25
r26 0:131073
r31 2:2147483646
r32 1:2147483646
r4 3:2147483646 4:2147483646
r35 5:2146959370
r36 6:2147483646
B
r2
B
r3
B
r9
B
r11
B
r17
B
r22
B
r23
B
r24
B
r33
B
r34
B
r37
B
r65
r70
r74
r12
r18 0:1 1:1
r119
r120
r121
r124
r127
r143
r144
r145
r152
r153
r134 14:1227170963
r154
r135 16:1227170963
r155
r136 18:1227170963
r80 12:1
r56
r38
r103 9:1227170963
r57
r106
r87
r107
r125
r102 28:1227170963
r150
r151 10:715827882 30:1431655765
r97
r133 13:1227170963
r82
r83
r42 32:1
r115
r105
r108
r109
r110
r111
r16
r112 43:2147483644
r123 37:2147483646 41:2147483646
r126 43:2147483646 44:2147483646
r50 23:2147483646 43:909564636 45:2147483646 46:2147483646
r49 42:1 43:8388609
r101 8:1227170963 21:2147483645
r55 21:2
r94
r100 7:1227170963
r148 33:1073807359
r13
r53 54:1
r15
r116 25:2147483646
r98 5:1227170963
r122 40:2147483646
r48 21:2147483645 49:2147483646 56:2147483646 59:2147483646
r99 6:1227170963
r14
r10 56:1 62:1
r114
r113 55:2147483646 57:1 63:1073741823
r117 61:1073676288
r118 27:2147483646 52:1073676288 54:1069481725
r47 51:1 56:8388608
r54 32:2147483646 54:2139095037
r66 2:1 3:2 4:1 62:2
r85 22:1 48:1073741823 50:1610612735 56:1610612735 62:1608515583 70:269484032
r44 11:1
r40 72:1509118235
r95 55:1 63:1073741824 70:1071644671
r96 54:2 70:1073741823 74:2147483645
r41 54:2147483646 64:1073741824 70:536870912 75:1879048159
r46 39:1 56:2147483646 62:8388607 72:870752823 73:2147483645 74:2 75:1073742080
r52 38:1 55:2147483646 70:1608515584 75:805306144
r129 76:2147483646 78:1073741824
r149 31:1 33:357892096 34:715827882 53:1431655765 77:1789569706 78:1789569706 79:715827882
r130 76:2147483646 80:3
r131 26:1073741823 35:2147483646 68:536870912 69:1073741823 70:1609564159 71:1 72:870752822 73:1077936124 74:1073741824 75:402653264 76:1069547519 77:538968062 80:3 81:1
r132 77:357913941 78:1430257663 79:1431655765 80:1 81:1431655765 82:1800798379
B
r19
B
r20
B
r21
B
r39
B
r43
B
r45
B
r51
B
r58
B
r60
B
r61
B
r62
B
r63
B
r64
B
r67
B
r68
B
r69
B
r71
B
r72
B
r73
B
r75
B
r76
B
r77
B
r78
B
r79
B
r81
B
r84
B
r86
B
r104
B
r140
B
r59
r128 0:1533841995
B
r91
r159 0:1840662821
B
r89
r138 0:1
r157 1:1840662821
B
r141
B
r92
r160 0:1533841995
B
r146
r88 0:1
r137 1:2147483646
r156 2:1840662821
B
r147
r90 0:1
r139 1:2147483644
r158 2:1840662821
B
r93
r142 0:1
r161 1:1533841995
"

/-- **The relations of the sector with host 0, mask 1464 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1464.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1464

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1465

path_elimination "
B
r0
B
r5
B
r11
B
r26
B
r127
B
r136
B
r159
B
r177
B
r7
r8
r9 1:1
r10 0:1 1:1
B
r160
B
r36
r272
r275
r185
r279
r1
r16
r20
r24
r39
r42
r68
r70
r71
r114
r115
r131 15:1
r140
r161
r162
r165
r182
r188
r192
r193
r222
r233
r237
r247
r19
r38
r63
r22
r234
r137
r139 17:1 32:1
r164 18:2147483646 19:2 20:1
r166 9:1
r167 37:1073741823
r163
r242
r243
r246
r248
r232 43:1227170963
r258
r80
r257
r251
r250
r57 12:1 13:1
r259
r6
r260 51:2147483646
r267
r3
r23
r241
r37 52:2147483646
r40
r116 59:1
r168 36:1 38:2 39:2147483646 58:2147352572
r184
r190
r73 7:2 8:8388609 26:2147483646 28:2 33:2
r124
r15 14:2147483646 16:2 55:8388609
r280
r211 11:2
r212
r283 62:2147483646
r287 62:2147483646
r253 49:1
r256
r277
r281
r290
r291
r292 63:262142
r293
r276 22:2 63:2147352572 78:1073741824
r75
r295 81:2147483646
r296 24:2147221505
r297 23:2147221505
r77
r294 79:2147483646 83:2147483646 84:2 85:2139095039
r194 81:2147483645 82:2147483645 86:2147483646
r78
r187 75:1 85:8388607 88:2147483646
r52 5:1 61:1533898166
r43 61:613585481 90:1
r50 61:1533898166 90:2 91:2147483646
r263
r265 35:131071 92:538935168
r96
r191
r239
r230 56:1
r231 56:1 64:2147483646
r252
r255 98:1073741823
r278 69:1073741824 74:1 80:1 85:1073741824 88:1073741824
r286 63:131071
r284 70:2147483646 71:1
r2
r108 105:1
r18
r65
r262
r268 54:1073741824 94:2147483646
r288 76:2147483646 96:2147483646 103:1 108:2139095038
r289 77:1073741823 89:536838144 102:1073676288 103:2147483644 108:1073676288 111:1073741825
r227
r282 104:1
r285 21:2 62:1 114:2147483646
r270
r273
r62
r209 67:1 118:2147483645
r271 117:2147483646 118:2139095038 119:2147483646
r274 50:1 68:1073741823 108:8388609 116:2147483646 118:2147483645 119:2147483646 120:2147483646
r236 31:393213
r110 105:1
r48 30:1 55:2147352576 92:1610645503
r123
r129 105:2147483646 125:2
r245 97:2147483646 98:2147483646 99:1073741823 107:1073741823
r254 100:2147483646 101:2
r249 72:1073741824 73:1073741823 95:1227170962 113:1314844756 121:184235125 128:1073741823
r113 34:1 107:2 123:1
r225 41:1 108:2 127:1073741823
r101 42:1 56:2147483646 113:1227170962 127:2147483646
r13 29:1 107:1
r269 53:1 58:1 94:1 123:131075 124:2147483646
r128 65:2147483646 66:1073741824 106:2147483646 123:1073741823
r45 10:2 30:1 55:131075 58:2147483646 92:1610645503
r41 136:1814752760
r4 59:1 137:2147483646
r44 136:332730887 137:1 138:1
r261 59:2147483646 93:2147483646 105:2147352576 137:1 138:2147483646 139:1880047809
r264 124:1 136:332730886 138:8388610 139:1336131965 140:1
r266 60:1073741824 93:1073741824 106:1073676286 109:1073741823 110:1 134:1 135:1431655766 136:392750874 137:1073741823 138:1073741823 139:1467359134 140:1073741823 141:2118769371
r32 105:2147483646 125:1 135:1431655764 141:1968324598
r74 6:2 25:2147483645 143:1073741822
r221 133:1073741824 143:1067450366 144:1073741823
r60 57:2 145:1073741824
r94 31:2147090428 122:1227170963 143:1755915302 144:1073741824 145:1227105745
r240 143:1610612736 144:1073741824 145:536870848 146:1073741824
r235 40:2 57:2 133:2147483646 145:2147483263 146:2147483646 148:2
r67 27:2147483645 107:8388609 108:2147221505 145:1073741952 149:1
r238 121:71311377 145:2147483519 148:2147483645 150:1574924280
r244 29:2147483646 107:2147483646 121:1647253384 145:2147483391 148:2 150:1860695097 151:522218880
B
r12
B
r14
B
r17
B
r21
B
r27
B
r28
B
r29
B
r30
B
r31
B
r35
B
r46
B
r47
B
r49
B
r55
B
r56
B
r58
B
r59
B
r61
B
r64
B
r66
B
r69
B
r72
B
r76
B
r81
B
r82
B
r83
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
r92
B
r93
B
r95
B
r97
B
r98
B
r99
B
r102
B
r103
B
r104
B
r105
B
r107
B
r109
B
r111
B
r112
B
r117
B
r119
B
r120
B
r121
B
r122
B
r125
B
r126
B
r130
B
r132
B
r133
B
r134
B
r135
B
r138
B
r143
B
r145
B
r146
B
r147
B
r156
B
r157
B
r169
B
r170
B
r171
B
r172
B
r173
B
r174
B
r175
B
r176
B
r178
B
r179
B
r180
B
r181
B
r183
B
r186
B
r189
B
r195
B
r196
B
r197
B
r198
B
r199
B
r200
B
r201
B
r202
B
r203
B
r204
B
r205
B
r206
B
r207
B
r208
B
r210
B
r213
B
r214
B
r215
B
r216
B
r217
B
r218
B
r219
B
r220
B
r223
B
r224
B
r226
B
r228
B
r229
B
r141
r51
r148 1:131073
B
r54
B
r53
B
r142
B
r149
B
r25
r34
r33
r154 2:1
r151 3:2147483646
r150 4:2147483646
r153 3:1
r155 6:2147483646
r158 0:131075 5:1 7:2
r152 8:1
r118 1:1 9:2147483646
r144 10:1840662821
B
r79
B
r91
B
r100
B
r106
"

/-- **The relations of the sector with host 0, mask 1465 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1465.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1465

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1466

path_elimination "
B
r2
B
r0
r1 0:2143289343
B
r3
r4 0:71442705
B
r5
"

/-- **The relations of the sector with host 0, mask 1466 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1466.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1466

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1467

path_elimination "
B
r0
B
r3
B
r6
B
r8
B
r9
B
r14
B
r17
B
r19
B
r1
r2 0:16843010
B
r4
B
r15
B
r5
r7 0:2143289343
B
r16
B
r18
B
r10
r11 0:71442705
B
r12
r13 0:2147483646
"

/-- **The relations of the sector with host 0, mask 1467 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1467.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1467

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1469

path_elimination "
B
r0
B
r3
B
r5
B
r16
B
r28
r29 0:1
B
r1
r30 0:2147483645
r31 1:2147483646
B
r2
B
r4
B
r7
B
r10
B
r17
B
r18
B
r23
B
r24
B
r27
B
r34
B
r8
r90
r43
r6
r12
r19
r40
r48
r68
r77
r79 0:1
r92
r39 11:2147483645
r94
r14
r67
r73
r74 15:1
r76
r33
r38
r45
r98
r101 22:2147483646
r65
r58 23:1073741822
r87 12:1610612735
r102
r104 7:2147352576
r105
r110
r26
r55
r57
r69 15:1 18:1
r88
r96 27:2147483646
r11
r15
r36
r93 13:2147483646 37:1 38:1
r99 35:1
r103
r9
r22
r71 10:2147483646 16:2147483645 17:2147483646 31:1
r20 31:1 45:536838144
r75 16:2147483646 31:1 46:2147483646
r70 4:2147352576 8:1 9:1 38:2 45:536838144 46:1 47:262839488
r72 14:2147483646 17:2147483646 18:2147483646 47:1271002507
r42 6:2147221505 37:8388607 47:1098747109
r47 47:879626824 50:2147483646
r97 47:1928363362 51:2147483646
r25 14:1 47:438240570
r89 47:1536987679
r95 41:2147483645 50:1840625369 51:2147483646 52:2147483646
r106 29:2147483646 38:2147483646 40:1 42:306858277 47:1050459240 49:305547483
r85 21:1227170963 36:920312685 39:1533898166 41:1227170962 44:1073741823 47:964181681 49:921885570 50:701259275 56:766949083
r60 3:1 30:2147483646 32:1 34:1533898166 37:920312685 38:2147483646 39:1227170963 40:1073741824 42:1227170962 47:1357916661 49:38987082 53:1533898166 55:2147483646 56:613585481
r78 5:2147483646 45:1610645503 46:1 47:438240570 53:2147483646
r109 19:1 47:219120285 55:2147483646 59:1077936128
r91 20:1227170962 28:1840625370 48:2146303926 51:1 54:1
r100 33:1073741824 37:1077936128 47:1623115378 48:1610612735 52:1073741823 54:1073741823 61:1073741823
r86 45:1610612735 47:1008031952 50:1227170963 51:1 61:1073741823 62:1606514484
r107 45:536870912 47:920331410 57:2147483645 58:2147483645 59:1225335843 60:2114059779 62:23363261 63:2090334800
r108 25:1 26:2147483646 43:1073741823 45:267386880 47:810181480 48:2146435071 61:1879031807 62:1922047811 63:1073741824 64:723961917
B
r13
B
r21
B
r32
B
r35
B
r37
B
r41
B
r44
B
r46
B
r49
B
r50
B
r51
B
r52
B
r53
B
r54
B
r56
B
r59
B
r61
B
r62
B
r63
B
r64
B
r66
B
r80
B
r81
B
r82
B
r83
B
r84
"

/-- **The relations of the sector with host 0, mask 1469 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1469.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1469

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1528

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
r12
B
r15
B
r19
B
r24
B
r30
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
r53
B
r56
B
r99
B
r101
B
r116
B
r117
B
r159
B
r183
B
r200
B
r201
B
r211
B
r214
B
r219
B
r220
B
r41
r43
r36
r44 2:1
r40 3:1
r42 4:2147483646
r38 3:1 5:2147483646
r39 3:2147483646 5:1 6:1
r47 7:2147483646
B
r37
B
r45
B
r46
B
r48
B
r118
B
r120
B
r122
B
r126
B
r131
B
r136
B
r137
B
r138
B
r139
B
r140
B
r142
B
r144
B
r148
B
r160
B
r170
B
r161
r49
r171 1:131073
B
r50
B
r51
B
r52
B
r162
B
r163
B
r164
B
r172
B
r173
B
r174
B
r141
r143
r145
r147
r14
r65
r69
r74
r76
r79
r88
r93
r95
r96
r97 11:2147483646
r98 9:2147483646
r121
r128
r155
r156
r158
r252
r255
r259
r272
r273
r275
r276
r277
r279
r16
r132
r18
r25
r29
r78
r92
r282
r129 18:2147352576 37:1
r135 16:1073741823
r146
r257
r283 17:131075 31:1
r278 26:1 29:2147483646 42:2147483646
r11 34:2147221505
r238
r241 8:2147352576
r72
r242 6:2147352576
r280 27:1
r21
r127 32:2147352576 43:1073741824
r149 43:1073741823 51:1
r133
r125 40:2147483646 53:2147483646
r248
r55 15:2147090434 34:8388608
r237 12:2147221505 32:8388609 47:262142
r244 10:2147352576
r264 7:131075 23:1 58:1
r267
r17
r28
r119 33:2147352576
r134 38:1073741823 42:1 49:1 51:2 63:2
r151 53:1 63:1
r247
r61 66:1227170963
r250 14:2147221505 56:2147483645 60:2147483641 62:8388608 66:2147483645
r251 21:2147483644
r23
r58 13:2147221505 33:8388609 35:262142 62:1
r243 5:2147352576
r254 35:131071 41:1 55:1 70:2139095038
r274 45:1073741824
r22
r20 62:2147352576
r152 39:1 44:1073741824 70:131071 76:1073741824
r281 28:1 38:1073741824 76:2
r13 39:2 62:131073 76:1 78:1227170962
r83 41:2147483645 61:1
r261 46:1 47:2147483643 55:2147483646 70:2139095038 79:1608515583
r263 72:1
r27 20:1 40:1 53:1 54:1 59:66847736 61:2 64:1227170962 75:2 78:1227170962
r249 61:1 80:2147483646 83:269467584
r63 50:1 55:2147483645
r86 50:1 82:1610645503 85:2147483646
r239 75:8388609 79:1073741823
r266 71:1073741824 75:2147483646 79:536870912 87:1073741824
r67 75:2147483646 79:1073741824 87:1
r258 4:2 22:2147483645 36:131071 70:2147483645 73:2147483645 79:4194304 80:2147483646 85:2147483646
r246 24:1 36:2147483645 61:2147483646 74:2147483646 80:1 82:1073741823 83:269500480 84:757919985 86:2006320464 88:1 89:1831661807 90:1768523655
r123 52:1 65:1 75:131075 78:920312685
r130 19:1 51:1073741824 52:2147483646 65:2147483646 75:2147352572 77:1 78:1840756443 79:2147483646 92:757919985
r262 48:1 85:1 93:1168479500
r265 57:1073741824 81:2147483646 93:1563243897
r81 25:1 50:2147483646 81:2147483646 82:1610579967 85:1 86:757919985 92:514645853 93:760410383 94:442098145 95:3932309
r90 30:131073 81:2147483646 93:1563243897 94:1073741823 95:255 96:536838145
r245 30:2147352576 95:2147483390 96:1610645502 97:970959244
B
r26
B
r54
B
r57
B
r59
B
r60
B
r62
B
r64
B
r66
B
r68
B
r70
B
r71
B
r73
B
r75
B
r77
B
r80
B
r82
B
r84
B
r85
B
r87
B
r89
B
r91
B
r94
B
r100
B
r102
B
r103
B
r104
B
r105
B
r106
B
r107
B
r108
B
r109
B
r110
B
r111
B
r112
B
r113
B
r114
B
r115
B
r124
B
r150
B
r153
B
r154
B
r157
B
r165
B
r166
B
r167
B
r168
B
r169
B
r175
B
r176
B
r177
B
r178
B
r179
B
r180
B
r181
B
r182
B
r184
B
r186
B
r189
B
r192
B
r193
B
r194
B
r197
B
r198
B
r199
B
r202
B
r204
B
r207
B
r210
B
r212
B
r215
B
r218
B
r221
B
r222
B
r223
B
r224
B
r225
B
r226
B
r227
B
r228
B
r229
B
r230
B
r231
B
r232
B
r233
B
r234
B
r235
B
r236
B
r240
B
r253
B
r256
B
r260
B
r268
B
r269
B
r270
B
r271
B
r285
B
r292
B
r293
B
r300
B
r301
B
r185
r284
r286
r287
r297
r302
r303
r304
r305
r187
r203
r213
r295 3:1 9:2147483645
r205
r308 0:1073741824 4:2147483646 5:2147483646 7:2147483646 10:131073
r294 2:1 10:2
r306 1:1073741824 11:2147483646 15:1610579967
r289 11:1 15:1610645503
r307 9:2147352574 12:1610579967 13:1610579968 16:2 17:884196293
r290 18:1
r298 18:2147483646 19:1227170963
r309 6:2147483646 8:2147483646 12:1610579967 13:1610579968 14:2 15:1073676287 17:884196293 19:1227170962 20:1073807358
B
r188
B
r195
B
r196
B
r206
B
r217
B
r208
r291 0:2147352576
r299 0:131073 1:1
r216 2:1
r190
r288
r296 3:1073741824 4:131069 5:306858277
B
r191
B
r209
"

/-- **The relations of the sector with host 0, mask 1528 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1528.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1528

end
