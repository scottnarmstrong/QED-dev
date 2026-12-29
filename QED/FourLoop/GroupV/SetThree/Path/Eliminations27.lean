/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.SetThree.Path.Sectors27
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

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_383

path_elimination "
B
r3
B
r7
B
r2
B
r8
B
r23
B
r24
B
r15
B
r18
B
r44
B
r45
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
r6
r28 0:2147483645
r29 0:1 1:1
r32 1:2147483645 2:2147352576
r94 0:2139095039
r95 1:2139095038
r98 4:1 5:1
r25 1:2147483646
r46
r11
r12
r73
r35
r36
r78
r81
r74
r82
r84
r85
r87
r79
r41
r91
r88
r92
r38
r93
r0 0:1
r96 6:2147483646 28:1
r70 0:2147483645 29:2139192960
r5
r10 2:8388607
r58
r59
r60
r72 3:1 30:1
r71 36:1
r17
r20
r42
r75 40:1431655764
r80 40:1 41:3
r48 39:2147483646
r49
r76
r14
r16
r37 47:551570116
r86 42:2147483646
r19 38:2147483646
r33
r90 51:2147483646
r89 50:2147483645 52:1
r77 45:2147483646
r51 43:2147483645
r54
r47
r83 45:1 54:2
r53 39:1 43:2
r34 46:1 58:2147483646
r13 53:16777217
r62
r1 1:2147483646 37:2147483646
r26 63:1
r50 44:2147483645 64:1224680447
r56 44:1 64:1228350683 65:1
r55 60:33423868 64:613585481 65:2147483646
r52
r4
r63 35:1073741824 61:1 62:1073741824 69:1073741823
r57 64:1533898166 66:1 67:1 68:1826338158
r61 31:1 33:2147483646 34:1 38:2 53:2130706430 59:1 70:1
r97 2:1 29:1065385856
r9 59:2147483646 69:1
r27 1:2147483646 63:2147483646 74:16777215
r31 2:1 29:8355967 63:1 74:2130706432 75:1409373015
r30 2:1 63:2147483646 74:2130706432 75:22369961 76:131070
r99 32:1 66:2147352576 75:2119520940 76:8224514 77:67372039
B
r21
B
r22
B
r40
B
r39
B
r43
"

/-- **The relations of the sector with host 1, mask 383 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 383.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_383

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_414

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
r28
B
r29
B
r32
B
r34
B
r35
B
r37
B
r38
B
r40
B
r41
B
r42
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
r94
B
r95
B
r98
B
r99
B
r102
B
r104
B
r105
B
r106
B
r108
B
r109
B
r111
B
r113
B
r114
B
r116
B
r117
B
r118
B
r120
B
r123
B
r125
B
r126
B
r127
B
r128
B
r130
B
r132
B
r134
B
r135
B
r136
B
r137
B
r140
B
r141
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
r27
r30 0:16711934
B
r31
r33 0:694897242
B
r36
r39 0:694897242
B
r44
r45 0:694897242
B
r93
r96 0:2147483391
B
r97
r100 0:2130771713
B
r101
r103 0:694897242
B
r107
r110 0:16711934
B
r112
r115 0:694897242
B
r119
r121 0:16843010
B
r122
r124 0:2147483391
B
r129
r131 0:16711934
B
r133
B
r138
B
r139
B
r142
"

/-- **The relations of the sector with host 1, mask 414 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 414.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_414

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_415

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
r22
B
r25
B
r28
B
r30
B
r31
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
r50
B
r52
B
r54
B
r21
r23 0:16711934
B
r24
r26 0:694897242
B
r27
r29 0:2147483391
B
r32
r33 0:694897242
B
r49
r51 0:16711934
B
r53
r55 0:694897242
"

/-- **The relations of the sector with host 1, mask 415 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 415.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_415

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_431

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
r35
B
r37
B
r40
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
r50
B
r52
B
r53
B
r54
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
r63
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
r114
B
r116
B
r118
B
r120
B
r122
B
r123
B
r125
B
r126
B
r127
B
r128
B
r130
B
r132
B
r135
B
r137
B
r139
B
r140
B
r141
B
r142
B
r144
B
r145
B
r147
B
r148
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
r168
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
B
r209
B
r210
B
r211
B
r212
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
r34
r36 0:16711934
B
r39
B
r49
B
r38
r41 0:694897242
B
r48
r51 0:2147483391
B
r55
r56 0:694897242
B
r62
r64 0:694897242
B
r113
r115 0:2147483391
B
r117
B
r119
B
r129
B
r131
B
r134
B
r121
r124 0:16711934
B
r138
B
r133
r136 0:256
B
r143
r146 0:16711934
B
r149
r150 0:694897242
B
r167
r169 0:16711934
B
r170
r171 0:694897242
"

/-- **The relations of the sector with host 1, mask 431 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 431.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_431

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_445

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
r31
B
r33
B
r34
B
r35
B
r36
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
r30
r32 0:16711934
B
r37
"

/-- **The relations of the sector with host 1, mask 445 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 445.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_445

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_446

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
"

/-- **The relations of the sector with host 1, mask 446 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 446.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_446

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_447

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
r35
B
r37
B
r38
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
r34
r36 0:16711934
B
r39
"

/-- **The relations of the sector with host 1, mask 447 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 447.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_447

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_478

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
r32
B
r33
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
r60
B
r61
B
r63
B
r65
B
r66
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
r75
B
r76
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
r86
B
r87
B
r90
B
r91
B
r93
B
r94
B
r96
B
r97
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
r31
r34 0:16711934
B
r59
r62 0:2147483391
B
r88
B
r85
B
r64
r67 0:2130771713
B
r92
B
r89
B
r74
r77 0:16711934
B
r95
B
r98
r99 0:694897242
"

/-- **The relations of the sector with host 1, mask 478 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 478.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_478

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_479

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
"

/-- **The relations of the sector with host 1, mask 479 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 479.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_479

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_493

path_elimination "
B
r0
B
r1
B
r2
"

/-- **The relations of the sector with host 1, mask 493 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 493.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_493

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_495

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

/-- **The relations of the sector with host 1, mask 495 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 495.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_495

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_508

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
r27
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
r61
B
r62
B
r64
B
r66
B
r67
B
r70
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
r26
r28 0:694897242
B
r60
r63 0:16711934
B
r80
B
r65
r68 0:694897242
B
r69
r71 0:694897242
B
r72
r74 0:694897242
"

/-- **The relations of the sector with host 1, mask 508 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 508.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_508

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_509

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
"

/-- **The relations of the sector with host 1, mask 509 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 509.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_509

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_510

path_elimination "
B
r0
B
r1
B
r2
"

/-- **The relations of the sector with host 1, mask 510 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 510.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_510

end
