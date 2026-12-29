/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.SetThree.Path.Sectors20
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

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1717

path_elimination "
B
r30
B
r46
B
r77
B
r87
B
r141
B
r143
B
r151
B
r169
B
r177
B
r188
B
r190
B
r193
B
r195
B
r223
B
r11
r12 0:2147483646
B
r14
B
r15
B
r18
r19 0:2147483646
B
r33
r34 0:2147483646
B
r38
B
r39
B
r40
B
r47
r48 0:2147483646
B
r76
B
r52
r53 0:2147483646
B
r61
B
r62
B
r58
r59 0:2147483646
B
r67
r68 0:2147483646
B
r70
B
r71
B
r83
r84 0:2147483646
B
r85
B
r86
B
r88
r89 0:2147483646
B
r91
r92 0:2147483646
B
r167
r168 0:2147483646
B
r170
B
r171
B
r189
B
r194
B
r175
r176 0:2147483646
B
r178
B
r179
B
r180
r181 0:2147483646
B
r199
B
r185
r186 0:2147483646
B
r191
r192 0:2147483646
B
r197
B
r198
B
r0
r2 0:1
r1 1:1073807359
r36 1:1073807359 2:1452586405
r37 3:1
B
r41
B
r106
B
r107
B
r130
B
r131
B
r7
r28 0:1
r27 1:1073807359
r163 1:1073807359 2:1452586405
r164 3:1
B
r165
B
r3
r5
r35 0:1 1:2147483646
r44 2:2147483646
r4
r32 2:1 3:1227170963 4:2
r42 5:1073807359
r31 6:1227170962
r43 0:1 5:2147483645 6:1227170962 7:1
B
r45
B
r144
B
r145
B
r146
B
r22
r148 0:1
r149 1:2147483646
B
r220
B
r75
r221 0:1
r222 1:2147483646
B
r6
r16
r20
r94
r99
r120 4:2147483646
r121 4:1
r124 6:1
r132 1:2147483646
r166 0:1
r8
r13
r119 4:1
r123
r125 6:1
r25 14:2147483646
r161 2:2147483646 3:2 7:1 15:1073741823
r126 4:1
r140
r157
r93 1:1 8:1227170963 9:1610645503
r29 18:1 20:1073807359
r103
r104
r154 13:1 23:1
r114 23:2147483645
r90 21:2147221497
r100
r98
r162 16:1431655764 28:1
r23 19:1
r152 30:1
r113
r109
r116 32:2147483646
r122 2:1073741823
r127
r108 1:1 2:1 20:2147483646 36:306858277
r128 3:1 26:536903679 36:306858277 37:1610645502
r129 5:2147483646 27:2147483646 28:2147483646 29:536838144 31:1593933570 35:1 36:1840625370 37:1
r155 5:2147483646 11:2147483646 28:2147483646 29:536838144 31:1627357439 37:1 38:1840625370
r153 4:2147483646 12:2147483646 17:1 31:16711934 39:2147483646 40:1
r110
r24 10:1
r111 22:2147483646 33:2147483646
r9
r112 25:1
r97 22:1
r115 25:2147483646 45:131071 47:2147483645
r156 4:2147483646 24:1073741823 34:1 41:2147483646 43:100271606 44:1 45:973535751 46:1346747167 47:1619752513 48:182003563
B
r10
B
r17
B
r21
B
r26
B
r96
B
r101
B
r102
B
r105
B
r117
B
r118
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
r142
B
r147
B
r95
B
r150
B
r158
B
r159
B
r160
B
r213
B
r216
B
r72
r218 0:2147483645
B
r73
r219 0:2147483646
B
r74
B
r54
r60
r69
r215 1:1073741823
r217 0:1
r205 1:1073741824 2:1 4:1073741823
B
r63
B
r64
B
r65
r204
r214
r206 0:2147483646
r49
r207 1:1 4:2147483645
r209
r208 5:131071 6:1073807359
r50 6:1073741823 7:1227152237
r210 4:131071 7:306820827 8:1
B
r51
B
r55
B
r56
B
r57
B
r66
B
r82
B
r211
B
r212
B
r225
B
r78
r79 0:2147483646
B
r80
B
r81
B
r172
r182
r224 0:1 1:1
r226 0:2147483646
B
r173
B
r174
B
r183
B
r184
B
r187
B
r196
B
r200
r201 0:2147483646
B
r202
B
r203
"

/-- **The relations of the sector with host 0, mask 1717 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1717.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1717

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1718

path_elimination "
B
r40
B
r46
B
r1
r2 0:2147483646
B
r4
B
r5
B
r35
B
r13
r14 0:2147483646
B
r18
B
r20
B
r16
r17 0:2147483646
B
r26
r27 0:1
B
r28
B
r29
B
r8
r0 0:2147483646
r9 1:2147483646
B
r3
r36 0:1
B
r30
B
r34
B
r39
B
r15
r51 0:1073741824
B
r50
r10 0:2147483646
r53 1:2
r49 2:2147483646
r52 1:2147483646 3:1073741823
B
r11
B
r12
B
r19
B
r21
B
r22
B
r23
r24 0:2147483646
B
r43
r55 0:1
B
r44
B
r45
B
r47
B
r48
B
r32
r38 0:1
r33
r37 0:2147483646 2:2147483646
r41
r6 4:2147483646
r31 3:2147483646 5:2147483646
r42 1:2147483646 5:1 6:1
B
r7
B
r25
r54 0:1
"

/-- **The relations of the sector with host 0, mask 1718 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1718.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1718

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1719

path_elimination "
B
r18
B
r27
B
r32
B
r36
B
r37
B
r60
B
r66
B
r79
B
r80
B
r81
B
r82
B
r86
B
r87
B
r89
B
r105
B
r116
B
r11
r12 0:2147483646
B
r153
B
r14
r15 0:2147483646
B
r28
r29 0:2147483646
B
r51
r52 0:2147483646
B
r57
r58 0:2147483646
B
r64
r65 0:2147483646
B
r109
r112 0:2147483646
B
r140
r141 0:2147483646
B
r45
r46
r47 0:2 1:1
B
r0
r2 0:1
r1 1:1073807359
r34 1:1073807359 2:1452586405
r35 3:1
B
r33
B
r38
B
r96
B
r97
B
r108
B
r3
r39 0:1
B
r98
B
r13
r115 0:1073741824
B
r93
B
r117
B
r144
B
r53
r154 0:1431655765
B
r139
B
r155
B
r4
r41
r42
r5 2:2147483646
r40 3:2147483646
r43 0:1 3:1
r7 5:1
r44 6:2147483646
B
r16
r119 0:1
B
r19
r118 0:2147483646
B
r30
B
r59
r160 0:1073741824
B
r17
r121
r122
r20 2:2147483646
r133 0:1 3:2
r120 3:2147483645 4:1
B
r31
B
r124
B
r21
r123 0:1
B
r61
r162 0:1
B
r67
r161 0:2147483645
B
r92
r6
r8
r111
r114
r130
r95
r127 3:1 6:1
r107 0:1
r99
r9
r24
r131 2:2147483646 11:2147483646
r22 5:1
r23 1:1 10:2147483646
r125 13:1 14:2147483645
r94 9:2147483646
r101 6:2147483646
r104 10:131071 16:1
r129 0:2147483646 7:1073741823 14:1073676288 17:1073741824 18:2147483646
r90 10:131071
r100 20:2
r91 8:2147483646 11:1 15:2130771712
r128 11:2147483646 15:16711935 22:1
r126 0:2147483646 4:2147483646 8:2147483646 12:1 14:1073676288 15:66847738 19:2147483646 20:2147483645 21:1073741824 22:1073741442 23:254
B
r10
B
r142
B
r143
B
r145
B
r169
B
r170
B
r176
B
r102
r103 0:1
B
r106
B
r110
r134
r113
r25 2:2147483646
r132 3:1073741823
B
r74
r181 0:306858278
r182 1:1
B
r54
r55
r75 0:1 1:2147483646
B
r56
B
r157
B
r158
B
r156
r62
r159 1:2147483645
B
r63
B
r76
B
r83
B
r84
B
r85
B
r88
B
r73
r138
r152 1:1073741824
r137 0:1073741824 2:2147483646
r179 0:1073741823 3:1
B
r166
B
r180
B
r135
r136
r49
r149 0:1 2:2147352572
r48 0:2147483646 3:2146959370
r148 1:1 3:1073479685 4:1
B
r50
B
r71
r72 0:2147483646
B
r150
r151 0:1073741824
B
r165
r175 0:1
B
r186
r26
r68
r147
r177
r178
r188
r189 0:2147483646 2:2147483645
r168
r185 4:1 8:1
r69
r167
r164 11:1
r171 11:2147483646
r146 3:1 11:1 13:2147483645
r172 10:2147352572
r77 6:1
r183 16:1
r78 1:1 10:1
r184 5:2147483646 7:1 15:1073741824 17:167119342 18:1813113892
r163 12:1
r174 14:1 20:2147483646
r173 8:2147483646 10:2147352576 20:2147483646 21:429496729
r187 9:2147483646 18:2147352576 19:2147483646 20:1052889933 21:858993458 22:2137057702
B
r70
"

/-- **The relations of the sector with host 0, mask 1719 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1719.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1719

end
