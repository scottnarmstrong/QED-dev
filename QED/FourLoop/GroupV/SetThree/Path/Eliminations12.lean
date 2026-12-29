/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.SetThree.Path.Sectors12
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

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_763

path_elimination "
B
r8
B
r34
B
r35
B
r37
B
r58
B
r41
B
r59
B
r52
B
r75
B
r80
B
r82
B
r83
B
r84
B
r86
B
r117
B
r91
B
r152
r0
r15
r18
r25
r27
r62
r7
r17
r33
r20
r32 1:2130771713
r50
r61 2:8388609
r21
r22 4:1227170963
r67
r36
r66
r71
r68
r73
r69 21:1227170963
r85
r101
r26
r110
r16
r121
r99 3:2147483646
r127
r138 13:2147483645
r105
r142
r107
r65 8:8388609
r88
r4
r19
r125
r132 10:8388609
r40
r139
r141 35:2147483646 42:2147483646
r143
r146 40:2147483646 44:2147483646
r153
r6 5:8388607
r13
r70 18:1840662821
r31 7:2147483646
r120
r122
r133
r51 37:1840662821
r60
r76
r90 10:2 15:2147483646 17:2147483646 32:1 37:920331410
r97
r95 26:2147483646
r126 39:1
r11
r124 12:1 52:2147483646 61:8388610
r9 12:2147483645 52:1 60:2147483646 61:2122317816 62:2147483646
r57 30:1227170963 62:920312685
r104 57:2147483646
r140
r144
r134 53:2147483646
r136
r64 6:2 13:1 69:1073741824
r137 53:2147483646
r63
r130 49:920312684 70:1073741823 72:536870912
r147 16:2147483646 19:920312684 22:2147483646 23:2147483646 38:920331410 40:1 67:1
r145 49:131073
r24 14:1840662821
r72 20:1840662821
r118
r108 78:1
r151 53:2147483646 68:2147483646 72:1073741824
r149 47:2147483646 56:2147483646 80:2147483645
r3
r135 72:1073741823
r81 11:2139095038 46:2147483645 73:2147483645 83:1840625368
r53 54:131073 55:1227170964
r92 27:1 81:8487297
r94
r103
r106
r113 7:2147483646
r129 51:1
r148
r155 11:2139095038
r2
r5 37:1840662821
r14 94:8388609
r23 38:1840662821
r55
r116 50:2147483646 94:2147483646 95:1687327305
r131 31:1227170962 33:1227170963 35:920312685 66:1 77:920312684 93:2147483646 97:657422378
r114 9:1
r93 27:1 87:1 96:1
r96 96:2147483646
r39
r54 51:2147483646 104:1389794484
r1 82:1
r109 48:2147483646 81:2138996350 86:1 102:2147483646
r111 25:1 59:1 81:2113797627 96:2147483646 107:257
r154 43:1073741823 45:1073741823 49:1073807360 71:2147483646 74:1073741824 75:1073741823 77:2070736309 83:2147483646 84:1073741823 92:1073741824 97:1549852785 100:1073741824 101:1072693247 102:653581202 103:1573147537 108:535826400
r44 63:1610612735 82:2147483646
r156 36:2147483646
r12 61:2147483646 104:1452586405
r43
r102 34:1533898166 38:1840662821 78:613585481 79:1227152237 82:1228350683 97:2147483646
r123 41:1 112:2139095037
r38 28:613585481 64:613585481 85:1533898166 95:1227170963 110:920312685 115:1227170962
r45 63:1610612735 113:1
r46 110:2147483646 117:1
r89 8:2 24:1227170963 29:920312685 76:920312684 94:2147483646 95:197266036 99:2147483646 103:1227170962 109:714431147 118:660437075
r115 58:2147483646 65:2147483646 76:920312684 88:2147483646 89:1 95:968475073 96:1 97:1227170963 103:2147483646 109:714431147 114:1227170963 118:1179008574
r98 94:1 111:1533898166 118:1841936164 119:1 120:1
r10 94:2 95:920312684 110:1 117:2147483646 118:1227170963
r87 90:1 96:1 97:920312684 103:1227170963 108:1839511186 111:613585481 114:920312684 122:832484335
r100 103:306858277 111:613585481 118:1533898166 119:2147483646 120:2147483646 121:262150 122:1772074984 123:533397135
r119 41:1 51:1 115:2147483646 116:938804285 117:623462389 122:1872636152 123:1130835606 124:657741030
r128 41:2147483646 52:1 82:2147483645 91:1 98:131071 104:757689163 105:1 106:131071 112:16777220 113:2147483645 116:938804285 117:623462389 122:1269276422 123:1801494789 124:258427690 125:1522406858
B
r30
B
r29
B
r47
B
r48
B
r49
B
r77
B
r79
B
r78
B
r150
B
r74
B
r28
r112 0:2147483646
B
r42
r56 0:2147483646
"

/-- **The relations of the sector with host 0, mask 763 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 763.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_763

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_766

path_elimination "
B
r0
B
r1
B
r12
B
r13
B
r14
B
r15
B
r23
B
r25
B
r33
B
r34
B
r2
r3 0:1
B
r38
B
r8
B
r11
B
r39
B
r40
B
r41
B
r42
B
r4
r6 0:1
B
r43
B
r5
r7 0:1
B
r9
r10 0:1
B
r16
r21 0:1
B
r17
r22 0:1
B
r18
r24 0:1
B
r28
r30 0:1
B
r37
B
r31
r32 0:1
B
r44
r45 0:1
B
r46
B
r47
B
r19
r26
r48 0:1073676288 1:1073741824
B
r29
B
r35
B
r20
r27
r49 0:1073676288 1:1073741824
B
r36
"

/-- **The relations of the sector with host 0, mask 766 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 766.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_766

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_826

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

/-- **The relations of the sector with host 0, mask 826 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 826.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_826

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_827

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
"

/-- **The relations of the sector with host 0, mask 827 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 827.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_827

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_831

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
"

/-- **The relations of the sector with host 0, mask 831 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 831.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_831

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_855

path_elimination "
B
r27
B
r30
B
r0
r7 0:1
B
r3
B
r2
B
r4
B
r6
B
r5
B
r8
B
r13
B
r14
B
r18
B
r20
B
r21
B
r22
B
r24
B
r25
B
r1
B
r12
B
r15
B
r19
B
r23
B
r26
B
r28
B
r29
B
r31
B
r32
B
r33
B
r10
r36 0:2147483644
B
r11
r37 0:2147483645
B
r17
r35 0:1
B
r16
r9 0:1431655765
r34 0:1 1:2147483644
"

/-- **The relations of the sector with host 0, mask 855 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 855.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_855

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_859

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
"

/-- **The relations of the sector with host 0, mask 859 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 859.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_859

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_863

path_elimination "
B
r0
B
r1
B
r2
"

/-- **The relations of the sector with host 0, mask 863 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 863.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_863

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_884

path_elimination "
B
r2
B
r3
B
r43
B
r44
B
r45
B
r47
B
r48
B
r49
B
r123
B
r124
B
r140
B
r144
B
r146
B
r357
B
r364
B
r365
B
r366
B
r369
B
r370
B
r371
B
r372
B
r373
B
r374
B
r375
B
r376
B
r532
B
r555
B
r574
B
r576
B
r579
B
r581
B
r582
B
r583
B
r585
B
r0
r37 0:1
B
r327
B
r1
r39 0:2147483646
B
r4
B
r153
B
r5
r6 0:1073807359
B
r8
r127 0:2147483645
B
r9
r131 0:2147483646
B
r11
r135 0:2147483646
B
r14
B
r18
B
r23
r121 0:1
B
r27
r32 0:2147483645
B
r330
B
r347
B
r28
r33 0:2147483645
B
r38
r40 0:2147483645
B
r41
B
r42
B
r50
B
r51
B
r362
B
r363
B
r54
r272 0:2147483645
B
r57
r279 0:2147483646
B
r62
r293 0:2147483646
B
r71
r308 0:2147483646
B
r210
B
r235
B
r229
B
r95
r331 0:2147483645
B
r94
B
r109
r348 0:2147483645
B
r108
B
r126
r367 0:2147483645
B
r125
B
r130
B
r133
B
r132
r368 0:2147483645
B
r128
B
r22
r7 0:1073741824
r120 0:1 1:2147483645
B
r129
B
r533
B
r53
r271 0:2147483644
B
r82
r263 0:1
B
r24
r10 0:1
r122 0:1 1:2147483646
B
r13
B
r17
B
r25
B
r26
B
r107
B
r119
B
r118
B
r321
B
r322
B
r323
B
r56
r275 0:2147483645
B
r61
r289 0:2147483645
B
r70
r304 0:2147483645
B
r84
r265 0:1
B
r87
r268 0:1
B
r91
r270 0:1
B
r224
B
r256
B
r253
B
r158
r512 0:2147483645
B
r164
r518 0:2147483645
B
r174
r527 0:2147483645
B
r81
r52 0:1431655765
r262 0:1 1:2147483644
B
r155
r510 0:2147483643
B
r83
r55 0:1073741824
r264 0:1 1:2147483645
B
r157
r511 0:2147483644
B
r187
r503 0:1
B
r497
B
r378
r716 0:2147483644
B
r86
r60 0:1073741824
r267 0:1 1:2147483645
B
r163
r517 0:2147483644
B
r190
r506 0:1
B
r386
r720 0:2147483644
B
r463
r465 0:1
B
r90
r69 0:1073741824
r269 0:1 1:2147483645
B
r173
r526 0:2147483644
B
r194
r509 0:1
B
r469
B
r401
r722 0:2147483644
B
r186
r156 0:1431655765
r502 0:1 1:2147483644
B
r377
r715 0:2147483643
B
r189
r162 0:1431655765
r505 0:1 1:2147483644
B
r713
B
r385
r719 0:2147483643
B
r384
B
r193
r172 0:1431655765
r508 0:1 1:2147483644
B
r400
r721 0:2147483643
B
r428
r714 0:2147483643
B
r29
r30 0:2147483646
r31
r34 1:2147483645 2:2
B
r35
B
r36
B
r46
B
r333
B
r335
B
r337
B
r338
B
r339
B
r341
B
r343
B
r350
B
r354
B
r358
B
r223
r255 0:1
r252 1:1
r220 1:2147483646 2:1
B
r259
B
r99
r103
r113 1:1
r110 2:1
r96 2:2147483646 3:1
B
r117
B
r536
B
r546
B
r577
B
r578
B
r100
r104
r114 1:1
r111 2:1
r97 2:2147483646 3:1
B
r559
B
r567
B
r325
r328 0:1
B
r199
r208
r233 1:1
r227 2:1
r197 2:2147483646 3:1
B
r243
B
r200
r209
r234 1:1
r228 2:1
r198 2:2147483646 3:1
B
r244
B
r440
r449
r477 1:1
r472 2:1
r437 2:2147483646 3:1
B
r441
r450
r478 1:1
r473 2:1
r438 2:2147483646 3:1
B
r464
r468
r496 1:1
r494 2:1
r462 2:2147483646 3:1
B
r539
r541 0:1
r548 1:1073741823
r309 2:2147483646
r564
r568
r560
r288 6:1227170963
r274 4:1533898166 5:613585481
r280 3:1533898166 8:2147483646
r294 2:1 3:1227170963 9:2147352576
r535 1:1073741824 4:1227170963 5:920312685 8:2 10:1
B
r281
B
r282
B
r12
r16
r20
r101
r102
r105
r324
r326 3:131071 5:1
r15
r106
r112
r19 10:1
r116 0:1 1:4 2:131073 4:1 9:1 11:2147483646
r329 6:1 7:1073741824
r98 8:2147352576 13:1389563663
r115 8:131073 12:1 13:757919984 14:306858278
B
r21
B
r152
B
r296
B
r311
B
r315
B
r319
B
r552
B
r562
B
r570
B
r584
B
r59
r284 0:2147483646
B
r516
B
r85
r58 0:1
r266 0:1 1:2147483646
B
r160
r513 0:2147483645
B
r381
r718 0:2147483645
B
r188
r159 0:1073741824
r504 0:1 1:2147483645
B
r380
r717 0:2147483644
B
r587
r797 0:2147483644
B
r422
r379 0:1431655765
r712 0:1 1:2147483644
B
r586
r796 0:2147483643
B
r143
r345 0:2147352576
r346 1:2147483646
r151 2:2147483646
r344 3:1
r150 4:1533898166
B
r580
B
r230
r245
r248
r72
r214
r204
r201 0:1
r66 5:1 6:1073676287
r63 1:1 2:1
r75 6:1073807359 8:2147483646
r211 3:1 9:1
r236 3:2147483646 6:2147483646 9:920312684 10:2146959348
r239 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r251
B
r507
B
r519
B
r79
r218 0:1840662821
B
r320
B
r231
r246
r249
r73
r215
r205
r202 0:1
r67 5:1 6:1073676287
r64 1:1 2:1
r76 6:1073807359 8:2147483646
r212 3:1 9:1
r237 3:2147483646 6:2147483646 9:920312684 10:2146959348
r240 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r522
B
r254
r260
r261
r92
r226
r222
r221 0:1
r89 5:1 6:1073676287
r88 1:1 2:1
r93 6:1073807359 8:2147483646
r225 3:1 9:1
r257 3:2147483646 6:2147483646 9:920312684 10:2146959348
r258 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r475
r487
r490
r176
r455
r446
r443 0:1
r169 5:1 6:1073676287
r166 1:1 2:1
r179 6:1073807359 8:2147483646
r452 3:1 9:1
r480 3:2147483646 6:2147483646 9:920312684 10:2146959348
r483 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r495
r500
r501
r195
r471
r467
r466 0:1
r192 5:1 6:1073676287
r191 1:1 2:1
r196 6:1073807359 8:2147483646
r470 3:1 9:1
r498 3:2147483646 6:2147483646 9:920312684 10:2146959348
r499 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r669
r689
r695
r402
r642
r627
r621 0:1
r393 5:1 6:1073676287
r387 1:1 2:1
r408 6:1073807359 8:2147483646
r636 3:1 9:1
r674 3:2147483646 6:2147483646 9:920312684 10:2146959348
r680 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r670
r690
r696
r403
r643
r628
r622 0:1
r394 5:1 6:1073676287
r388 1:1 2:1
r409 6:1073807359 8:2147483646
r637 3:1 9:1
r675 3:2147483646 6:2147483646 9:920312684 10:2146959348
r681 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r417
r651 0:1840662821
B
r671
r691
r697
r404
r644
r629
r623 0:1
r395 5:1 6:1073676287
r389 1:1 2:1
r410 6:1073807359 8:2147483646
r638 3:1 9:1
r676 3:2147483646 6:2147483646 9:920312684 10:2146959348
r682 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r701
r708
r710
r429
r663
r658
r656 0:1
r426 5:1 6:1073676287
r424 1:1 2:1
r431 6:1073807359 8:2147483646
r661 3:1 9:1
r703 3:2147483646 6:2147483646 9:920312684 10:2146959348
r705 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r434
r666 0:1840662821
B
r761
r782
r789
r602
r749
r730
r723 0:1
r595 5:1 6:1073676287
r588 1:1 2:1
r609 6:1073807359 8:2147483646
r742 3:1 9:1
r763 3:2147483646 6:2147483646 9:920312684 10:2146959348
r770 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r762
r783
r790
r603
r750
r731
r724 0:1
r596 5:1 6:1073676287
r589 1:1 2:1
r610 6:1073807359 8:2147483646
r743 3:1 9:1
r764 3:2147483646 6:2147483646 9:920312684 10:2146959348
r771 4:1227170963 5:920312685 7:2147483646 10:920312684 11:536903679
B
r442
r474
r486
r489
r175
r454
r445
r439 1:1
r168 6:1 7:1073676287
r165 2:1 3:1
r178 7:1073807359 9:2147483646
r451 4:1 10:1
r479 4:2147483646 7:2147483646 10:920312684 11:2146959348
r482 5:1227170963 6:920312685 8:2147483646 11:920312684 12:536903679
B
r514
B
r515
B
r520
B
r521
B
r524
B
r529
B
r182
r458 0:1840662821
B
r247
r250
r65
r74
r206
r216
r217 2:1073741823
r207
r242 2:1073741824 6:1227170963 7:920312685
r68 0:2 1:1
r77
r78 7:1 8:2147483646
r241 5:1227170963 11:1533841993
r203 10:1687327305 11:1840662820 12:1342193663
r213 3:1073741824 4:1 9:1073741823 12:268419072 13:306820826
r238 3:1073741823 4:2147483646 9:1687327305 10:613585481 12:1879064575 13:1840662821 14:1226646686
B
r232
B
r523
B
r525
B
r528
B
r530
B
r80
r219 0:1840662821
B
r531
B
r145
r334
r340
r353 2:1227170963
r336 1:1
r342 4:1073741823
r147 5:2147483646
r351
r139 7:1227170963
r359 0:1
r355 9:1073741823
r349 10:2147483646
r134 11:1533898166
r136 6:1533898166 12:2147483646
r141 5:1 6:1227170963 9:1073741824 13:2147352576
r332 4:1073741824 10:1 11:1227170963 12:2 14:1
B
r137
B
r138
B
r142
B
r148
B
r149
B
r154
B
r352
B
r356
B
r360
B
r361
B
r303
r538
r545
r563 2:1227170963
r540 1:1
r547 4:1073741823
r305 5:2147483646
r557
r287 7:1227170963
r573 0:1
r565 9:1073741823
r556 10:2147483646
r273 11:1533898166
r276 6:1533898166 12:2147483646
r290 5:1 6:1227170963 9:1073741824 13:2147352576
r534 4:1073741824 10:1 11:1227170963 12:2 14:1
B
r277
B
r278
B
r291
B
r292
B
r306
B
r307
B
r558
B
r566
B
r784
r791
r590
r604
r732
r751
r756 2:1073741823
r737
r777 2:1073741824 6:1227170963 7:920312685
r597 0:2 1:1
r611
r616 7:1 8:2147483646
r772 5:1227170963 11:1533841993
r725 10:1687327305 11:1840662820 12:1342193663
r744 3:1073741824 4:1 9:1073741823 12:268419072 13:306820826
r765 3:1073741823 4:2147483646 9:1687327305 10:613585481 12:1879064575 13:1840662821 14:1226646686
B
r785
r792
r591
r605
r733
r752
r757 2:1073741823
r738
r778 2:1073741824 6:1227170963 7:920312685
r598 0:2 1:1
r612
r617 7:1 8:2147483646
r773 5:1227170963 11:1533841993
r726 10:1687327305 11:1840662820 12:1342193663
r745 3:1073741824 4:1 9:1073741823 12:268419072 13:306820826
r766 3:1073741823 4:2147483646 9:1687327305 10:613585481 12:1879064575 13:1840662821 14:1226646686
B
r786
r793
r592
r606
r734
r753
r758 2:1073741823
r739
r779 2:1073741824 6:1227170963 7:920312685
r599 0:2 1:1
r613
r618 7:1 8:2147483646
r774 5:1227170963 11:1533841993
r727 10:1687327305 11:1840662820 12:1342193663
r746 3:1073741824 4:1 9:1073741823 12:268419072 13:306820826
r767 3:1073741823 4:2147483646 9:1687327305 10:613585481 12:1879064575 13:1840662821 14:1226646686
B
r693
r699
r383
r406
r646
r649 2:1073741823
r634
r673
r625 7:1227170963
r631
r687 2:1073741824 5:1227170963 6:920312685
r391 0:2 1:1
r412
r397 12:1687327305
r415 6:1 10:2147483646 13:1073676287
r640 3:1073741824 9:1 11:1073741823 14:920462485
r678 3:1073741823 9:2147483646 11:1687327305 12:613585481 14:1227021162 15:1
r684 4:1227170963 13:2147483645 14:524300 15:1665277782 16:577338012
B
r419
r653 0:1840662821
B
r421
r655 0:2147483645
B
r788
r795
r594
r608
r736
r755
r760 2:2147483646
r741
r781 2:1 6:1227170963 7:920312685
r601 0:3 1:1
r615
r620 7:1 8:2147483646
r776 5:1227170963 11:1840662820
r729 10:1227170963 11:1840662820 12:536903679
r748 3:1431655765 4:1431655765 9:715827882 12:178946048 13:818101491
r769 3:715827882 4:715827882 9:1124884870 10:1840712752 12:1968537599 13:1329382156 14:1226646686
B
r709
r711
r423
r430
r664
r665 2:1073741823
r660
r702
r657 7:1227170963
r659
r707 2:1073741824 5:1227170963 6:920312685
r425 0:2 1:1
r432
r427 12:1687327305
r433 6:1 10:2147483646 13:1073676287
r662 3:1073741824 9:1 11:1073741823 14:920462485
r704 3:1073741823 9:2147483646 11:1687327305 12:613585481 14:1227021162 15:1
r706 4:1227170963 13:2147483645 14:524300 15:1665277782 16:577338012
B
r435
r667 0:1840662821
B
r436
r668 0:2147483645
B
r488
r491
r161
r177
r456
r457 2:1073741823
r448
r476
r444 7:1227170963
r447
r485 2:1073741824 5:1227170963 6:920312685
r181
r167 0:2 1:1
r180
r170 13:1687327305
r171 6:1 10:2147483646 14:1073676287
r453 3:1073741824 9:1 12:1073741823 15:920462485
r481 3:1073741823 9:2147483646 12:1687327305 13:613585481 15:1227021162 16:1
r484 4:1227170963 14:2147483645 15:524300 16:1665277782 17:577338012
B
r492
B
r493
B
r183
r459 0:1840662821
B
r184
r460 0:2147483645
B
r185
r461 0:1840662821
B
r694
r700
r392
r407
r632
r647
r650 2:2147483646
r635
r688 2:1 6:1227170963 7:920312685
r398 0:3 1:1
r413
r416 7:1 8:2147483646
r685 5:1227170963 11:1840662820
r626 10:1227170963 11:1840662820 12:536903679
r641 3:1431655765 4:1431655765 9:715827882 12:178946048 13:818101491
r679 3:715827882 4:715827882 9:1124884870 10:1840712752 12:1968537599 13:1329382156 14:1226646686
B
r692
r698
r382
r405
r645
r648 2:1073741823
r633
r672
r624 7:1227170963
r630
r686 2:1073741824 5:1227170963 6:920312685
r414
r390 0:2 1:1
r411
r396 13:1687327305
r399 6:1 10:2147483646 14:1073676287
r639 3:1073741824 9:1 12:1073741823 15:920462485
r677 3:1073741823 9:2147483646 12:1687327305 13:613585481 15:1227021162 16:1
r683 4:1227170963 14:2147483645 15:524300 16:1665277782 17:577338012
B
r418
r652 0:1840662821
B
r420
r654 0:2147483645
B
r787
r794
r593
r607
r735
r754
r759 2:2147483646
r740
r780 2:1 6:1227170963 7:920312685
r600 0:3 1:1
r614
r619 7:1 8:2147483646
r775 5:1227170963 11:1840662820
r728 10:1227170963 11:1840662820 12:536903679
r747 3:1431655765 4:1431655765 9:715827882 12:178946048 13:818101491
r768 3:715827882 4:715827882 9:1124884870 10:1840712752 12:1968537599 13:1329382156 14:1226646686
B
r300
r542
r571
r297 2:1227170963
r543 1:1
r544
r550 4:2147483646
r312 4:2147483646 6:2147483646
r283
r285
r295 7:1533898166 9:2147483646
r301
r572 5:1
r314
r310
r316 8:2147483646 11:2147483646
r561 10:131071
r569
r537 10:2147352574 16:1
r553 0:2147483646 6:2147483646 14:2147483646
r549 19:2147483646
r551 5:2147483646 14:2147483646 15:131071 18:1073676288 19:1073676286 20:1
B
r286
B
r298
B
r299
B
r302
B
r313
B
r317
B
r575
B
r318
r554 0:1840662821
"

/-- **The relations of the sector with host 0, mask 884 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 884.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_884

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_885

path_elimination "
B
r0
B
r1
B
r2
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
r16
B
r19
B
r20
B
r21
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
r39
B
r40
B
r43
B
r46
B
r56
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
r73
B
r74
B
r75
B
r85
B
r88
B
r89
B
r90
B
r95
B
r97
B
r98
B
r99
B
r100
B
r3
r4 0:2147483646
B
r17
B
r18
B
r23
B
r51
B
r54
B
r96
B
r10
r13 0:2147483646
B
r41
B
r42
B
r48
B
r11
r14 0:2147483646
B
r49
B
r87
B
r93
B
r12
r50 0:1073741823
B
r15
B
r22
B
r32
r35 0:2147483646
B
r64
B
r67
B
r82
B
r86
B
r91
B
r92
B
r33
r36 0:2147483646
B
r65
B
r68
B
r83
B
r102
B
r34
r84 0:1073741823
B
r37
B
r38
B
r47
B
r66
B
r69
B
r70
B
r44
r45 0:2147483646
B
r76
B
r77
B
r105
B
r52
r55 0:2147483646
B
r53
B
r94
B
r57
r58 0:2147483646
B
r71
r72 0:2147483646
B
r80
r104 0:1
B
r81
r106 0:1
B
r78
r79
r101 0:131071 1:1
r103 2:2147483646
"

/-- **The relations of the sector with host 0, mask 885 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 885.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_885

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_887

path_elimination "
B
r2
B
r10
B
r24
B
r25
B
r26
B
r35
B
r36
B
r45
B
r0
r11 0:1
B
r6
B
r7
B
r8
B
r1
r12 0:2147483646
B
r34
B
r3
r27 0:1073741824
B
r16
B
r18
B
r4
r28 0:1
B
r17
B
r19
B
r31
B
r32
B
r33
B
r42
B
r43
B
r44
B
r5
r30 0:2147483646
B
r9
r29 0:2
B
r22
B
r23
B
r13
r37 0:1431655765
B
r14
r38 0:1073741824
B
r15
r39 0:1
B
r20
r40 0:3
B
r21
r41 0:2
"

/-- **The relations of the sector with host 0, mask 887 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 887.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_887

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_888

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
"

/-- **The relations of the sector with host 0, mask 888 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 888.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_888

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_889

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
"

/-- **The relations of the sector with host 0, mask 889 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 889.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_889

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_891

path_elimination "
B
r0
B
r1
B
r2
"

/-- **The relations of the sector with host 0, mask 891 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 891.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_891

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_892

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
"

/-- **The relations of the sector with host 0, mask 892 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 892.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_892

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_893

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
"

/-- **The relations of the sector with host 0, mask 893 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 893.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_893

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_923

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
"

/-- **The relations of the sector with host 0, mask 923 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 923.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_923

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_944

path_elimination "
B
r5
B
r7
B
r8
B
r10
B
r783
B
r834
B
r0
r41 0:1
B
r28
B
r37
B
r6
r9 0:1073741823
r11 1:1
B
r12
B
r33
r44 0:1073741823
r48 1:1
B
r49
B
r50
B
r434
B
r440
B
r443
B
r100
B
r457
B
r460
B
r135
B
r719
B
r724
B
r727
B
r245
B
r748
B
r752
B
r314
B
r34
r35 0:2147483646
r36 1:2147483646
B
r435
B
r4
r1
r29
r32 1:131073
r38 3:2147483646
r39 2:2147483646
r45
r46
r47 0:2147483646 4:2147483646 5:2147483646 6:1840625369 7:306858278
B
r2
B
r3
B
r30
B
r31
B
r40
B
r42
B
r43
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
r127
B
r128
B
r417
B
r431
B
r92
B
r450
B
r455
B
r120
B
r692
B
r715
B
r238
B
r733
B
r743
B
r280
B
r24
r91
r94
r89 1:1 2:1
r96
r97
r101
r103
r105
r123
r131
r237 3:2143289342
r240 3:1073741824
r235 11:1073741824 12:1
r411
r87 5:1 14:1
r412 3:1073807359
r418
r86 4:1073741824 17:1
r241 18:1069547519
r242 15:2143289342 18:2147483646
r421 15:1073807359 17:2147483645
r414 3:2147483646 4:1 15:1073676287 17:2 18:2147483645 21:1
r98 22:2147483646
r402 22:1
r409 24:2147483646
r437
r438
r451
r114 9:1073741824 28:1
r115 29:1073741824
r13 6:1073741824 29:1073741823 30:1
r77 31:1069547519
r458
r129 10:1073741824 33:1
r307 34:1069547519
r683 15:1073741824
r233 18:1073741824 20:1073741824 36:1
r684 13:1073807359
r694 18:1073741824
r232 19:1431655765 39:1
r698 18:1069547520 37:1073807359 39:2147483644
r687 13:2147483646 18:1073741824 19:1 37:1073676287 39:3 40:2147483644 41:1
r243 18:1073741824 42:2147483646
r664 18:2143289342 42:1
r676 31:1073807359 34:1073741824 44:2147483646
r720 29:1069547519
r734 29:1073741824
r272 46:1431655765 47:1
r273 31:1073741824 48:1073741824
r57 32:1431655765 48:1073741823 49:1
r206 50:2143289343
r549 50:1073741824
r173 51:536870912 52:1
r749 34:1073741824
r304 35:1431655765 54:1
r23
r66
r108
r110
r112
r454
r439 61:1227170963
r436
r17
r80 31:1073741824
r25
r64
r72
r78 31:2147483646
r99
r119
r117
r133
r137 7:2147483645
r184
r181
r194
r207 50:1073741822
r210 50:1073741824
r239
r90 3:1073741823
r144 3:1073741823
r151 56:2147352576
r341 31:2143289342
r26
r265
r266
r276 31:1073676288 34:1069547518
r281
r295
r104
r308 34:2147483646
r106
r441 24:1 72:2147483646 93:2
r442 94:1
r116
r14 0:1 96:1
r16 97:1073741823
r19 97:1073741823
r67 89:1 90:1073741824 99:4194304
r578 100:1069547519
r633 100:1073741824
r187 101:1431655765 102:1
r81 97:1073741824 98:1
r65 98:1
r254 98:2147483646
r79 97:1073741823
r296 99:1
r82 99:8388609
r361 99:8388609
r70 98:2147483646
r61 67:1073741824 98:4194305 111:1
r191 112:1073741824
r177 76:1431655765 112:1072343722 113:1
r553 114:1073807359
r213 112:1073741824
r277 13:1073741823 112:1073807359
r327 13:1073741823 31:1073741824
r182 112:2147483646
r249 31:2143289342
r725 31:1073676288 34:1073741823 44:1 88:2147483646 120:2
r405 24:1
r428 122:1
r250 97:2143289342 98:1
r410
r447 125:1
r252 98:8388609
r274 97:1073741824
r58 31:1073741824 69:1073741824 97:1071644671 128:1
r211 112:1073741823 129:1073741824
r208 129:2147483646
r329 31:1 65:2147483645 97:1073741824 98:2147483646 124:1 127:2147483646
r403
r445 24:2147483646 25:1 59:131071 93:2147352576
r446 26:2147483646 91:2
r404
r453
r510 50:2143289342
r511 112:1073741823 129:2143289342
r514 112:1069547519
r539
r425 22:2147483646 23:2147483646 133:1 136:2147483646
r429
r579 100:2147483646
r582 103:2147483646 114:2147483646 138:1
r598 50:1073741825 79:2147483644 112:1073741824 129:1073741824
r623 50:2143289342
r520 50:1073741824 103:2147483646 147:1227170963
r624 129:2143289342
r627 112:2143289342
r634
r188 100:1073741824 144:1073741824 151:1
r524 112:1073741824 140:1 150:1227170963
r433
r452 28:2147483645
r550 129:1073741824
r174 50:1073741824 78:1431655765 129:1072343722 156:1
r568 50:1073741824 51:1 52:4 53:2147483643 114:2147483646 138:1 145:2147483646 148:1 157:1073676287
r592 50:2143289344 52:2147483643 145:1 157:1073807359 158:1
r667 18:1 31:1073676288 44:1
r710 18:2143289341 160:1
r255 31:1073741824 84:1227170963 100:2147483646 161:613585481
r671 3:1073741823
r674
r558
r689 15:1073741823
r665 3:1073741823 15:2143289342
r666 3:1069547519
r686
r703 3:1073741824 15:1073741824 18:1 42:2147483645 43:2147483645 167:1 168:2147483646
r718
r672 99:131071 171:1227170963
r728 44:2147483646 45:1 86:131071
r711 15:2143289341
r713 3:2143289341
r736 29:1069547519 47:2147483644
r732 29:1 31:1073676288 46:1 47:3 48:2147483644 121:2147483646 176:1227170963
r313 31:1069547520 48:1073741825 49:2147483644 129:1073807359 176:1533898166 177:1073741824
r289 31:1073741824 32:1 48:1073741822 49:3 50:2147483644 112:2147483646 120:1 129:1073676287 176:613585481 177:1073741823 178:1
r305 100:2147483646 112:2147483646 120:1 162:1073807359 177:1073741823 178:1 179:1073807359
r746 34:1073741824 35:1 54:3 55:2147483644 88:1 173:1 178:2147483645 179:2147352576 180:131071
r750 34:1069547520 54:2147483644 180:2147352576 181:1
r88 85:2147352576
r138 96:2147483646
r625
r628
r630
r631
r652
r264
r22
r15 85:8388609 191:2
r153 66:2147352576
r261 99:2147483646 109:1 110:1227170963 171:2103646750
r270 85:2147483646 190:2147483646 191:2139095037
r342 97:2143289342 174:1533898166
r751
r747 34:1 92:1 182:2147483645 197:1227170963
r726 74:2147483646 97:1073676288
r729 74:2139095037 87:131071 132:2147352576
r677 97:1073807359
r459 33:2147483645
r456 10:1 33:2 34:2147483645 72:1 134:1 202:1227170963
r124 6:1 29:2147483646 30:2 31:2147483645 97:1073676287 98:2 155:613585481
r130 83:1 93:1 97:1073807359 98:2 99:2 123:1073741824
r134 29:1 30:2147483645 97:1073807359 155:1533898166 205:1
r448 9:1 28:2 29:2147483645 94:2147483646 155:1227170963 206:2
r185
r278
r344 98:8388610 175:1533898166
r332 209:2147483646
r279
r525 186:1227170963
r515
r337 212:2147483646
r350
r347 89:2147483645 99:8388610
r356 98:2147483645 99:2147483646
r282 98:2147483646 99:2147483645
r73 109:1 194:2147483646 218:2147483646 219:1
r527 187:1227170963
r517
r537 189:1227170963
r430
r84
r125 0:1 96:1 97:2147483646 184:1
r183
r189
r69 165:1 228:1
r68 99:2147483646 108:1 216:1
r195
r209
r260
r147
r422 14:2147483646
r432
r426 143:2147483646
r419 133:1 143:1 237:1
r427
r413 154:2147483646
r449 27:1 137:1 207:2147483646
r149 193:2147483646 224:613585481
r222
r542
r544
r343
r258 98:2147483646 175:613585481 210:1227170963
r283
r284
r346
r360 249:2147483646
r363
r340 215:2147483646 250:2147483646
r263 225:1 233:2147483645 252:1
r331 97:1073741824
r554
r600 129:1073741824
r555
r601 256:2147483646
r212
r605 258:2147483646
r556
r609 112:1073741824
r557
r214
r610 262:2147483645
r614 264:2147483646
r586 140:1 153:2147483646
r613
r618 266:2147483646
r336 98:2147483646
r696 168:1
r326 98:8388607 111:2147483645
r546 243:2147483646
r362
r561
r563
r669
r707 278:1
r712 279:1
r673
r675 164:1073741823
r678
r679
r566
r163
r635 165:2147483646
r649 285:2147483646
r204 223:2147483646 288:2147483646
r640 277:2147483646
r646
r534 291:1
r717 3:1
r716 169:2147483646
r700
r234 15:1073741824 166:1 295:1
r699 15:1069547520 36:2147483645
r705 15:1073741824
r697
r695 3:1073741824 167:1 298:1
r708 3:1073741824
r701 3:1069547520 12:2147483645
r706 280:2147483645 296:1389794486 299:2147483646
r709
r420 136:1
r423 2:2147483646
r668 15:1 97:1073676288 174:1227170963
r714 303:2147483646
r685 3:1073741824
r244 170:2147483646 172:2147483646 293:2147483646 302:1 309:1
r774
r780
r190
r786
r788 312:2147483646
r93 80:1 169:1
r75 225:1073741824 250:1 251:2147483646
r21
r408 70:1 154:1
r415 5:1 14:1 15:2147483646 133:1 142:2147483646 235:1 296:632105321
r521 129:1073741824 139:1 146:1 149:1227170963 152:2147483646 230:2097152
r328 13:2147483646 112:131071 117:2147483645 255:2147483646 271:2147483646 316:1073741823
r670 3:1 98:131071 170:2147483646 175:1227170963
r256 97:1073741824 132:1 174:613585481 196:1227170963 230:2147483646 307:613585481
r359 248:2147483646
r262 275:1227170963
r444 71:1 94:1 95:2147483646 135:1 142:1 226:131071 241:1
r143 73:2147483646
r118 91:1
r126 8:1 58:1 60:2147483646 73:1 98:2 126:1533898166 327:1533898166 328:920312686
r145 3:1073741823 81:2147483646 234:2147483646 242:2147483646
r152 224:613585481 283:1 331:2147483646
r693 80:1 169:1 294:1 316:2147483646
r132 64:2147352576
r406 142:1 143:1
r589 221:2147483646 270:1227170963
r608 77:2147483645
r611 112:1 116:2147483645
r595
r552
r176 232:1 340:1
r607 261:715827882
r626
r523 343:1
r638 276:2147483646
r644
r532 346:1
r682 183:1073741824 191:2147352576 282:2147483646 319:1610612736
r95 70:1 154:1 236:2147483646 240:1 306:1
r71
r192
r178 112:1073741824 119:1073741824 351:1
r596 112:2143289344 113:2147483644 352:1073807359
r572 76:1 112:2143289343 113:3 114:2147483644 352:1073676287 353:1
r193
r179 227:1 355:1
r690 3:1073741824 11:1 12:2 13:2147483645 168:1 170:1 272:2147483646 323:1
r691
r702 13:131071 38:2147483645 300:2147483646 301:2147483646 316:1 357:1840662821
r236 3:1073741824 163:1 358:1
r275
r317 97:1069547520 128:2147483645
r321 361:2147483646
r306 98:2147483646 124:1 230:2147483646 316:1073741823
r310 127:1 247:2147483646 273:1 322:920312684 357:613566756 359:1533898166 364:1
r688 3:1073741824 15:1 18:1 20:1 36:2 37:2147483645 167:1 297:1 320:4194305 324:131071 360:2147483646
r290 31:1 69:1 97:2143289343 98:2147483646 124:1 128:2 129:2147483645 132:2147483646 362:1
r292 67:1 98:8388609 111:2 112:2147483645 127:1 273:1 367:2147483646
r602 112:1073741823 129:1073741824 130:2147483646 368:1610612735
r345
r551
r175 129:1073741824 131:1073741824 371:1
r593 129:2143289344 156:2147483644 372:131071
r597 114:1073938430 115:2147483644 257:2147483646 263:2147483646 268:306820826 321:1073807359 352:1073807359 353:306820826 354:1840662821
r583 112:1073741824 139:1 152:2147483646 230:2097152 321:1073807359 352:2147483646 374:920312684
r569 50:1073741825 78:1 112:1073741824 129:1069547520 146:2147483646 156:3 157:2147483644 352:2147483646 372:2147352574 373:1
r575 75:1 77:2 336:2147483646 354:2147483646 368:1452399432 376:1
r594 341:1073938430 371:2147483645
r20
r83 318:1 379:8388609
r74 318:2147483646 325:2147483646 379:2147483646 380:1
r604 259:2147483646 356:1073676288 377:1840662821
r522 185:1227170963 229:2147483646
r512
r62 98:2147483646 105:1 350:1
r59 97:1073741824 107:1 361:1
r629
r219
r201 290:2147483646 388:1073741824
r251
r309 390:1
r257 246:1227170963 390:1
r312 233:1 250:1
r333 97:1073741824 98:1 104:2147483646
r335 68:2147483646
r338 98:2147483646 106:2147483646
r424 3:1073807359 16:2147483646 238:2147483646 239:2147483646
r513
r528 188:1227170963
r518
r590 399:2147483646
r612 231:2147483646
r615 265:2147483646
r571 232:1 339:1 341:2147483646
r616
r407 224:1227170963
r416 1:1 2:1 3:2147483646 136:1 305:2147483646 406:1
r680 281:2147483646 332:1 335:1069547519 379:2147352576 397:1065353214 406:1073741824 407:1065353214
r704 3:1073741824 163:1 304:2147483646 308:2147483646 320:1077936128 333:1 358:1 360:2147483646 397:1077936127 406:1073741824 407:158784292
r681 224:1228350683 284:2 286:2147483646 319:1077936128 330:1073676288 348:2147483645 349:2139095039 406:1086324735 407:1829915062 408:2
r330 350:2147483646
r339 253:2
r259 370:1227170963
r570 129:1 131:1 341:1073545214 356:2147483646 371:2 372:2147483645 378:1 385:1073741824 386:1069547521
r576 208:1 231:1 401:2147483646
r580 165:1 228:1 229:2147483646 287:1
r599 351:2147483645 356:131071 385:2143289343
r584 229:2147483646 356:2147483646 382:1 384:1 386:1832274211 417:1073741824
r587 213:2147483646 269:1227170963 368:1073741824 369:2 377:2147483645 385:312232303 386:624464606 414:2147483645 415:2147483645
r18
r294 57:1 68:1 368:1073741823 386:2147483646 395:1 396:1 420:8388610
r603 355:2147483646
r217
r199 345:2147483646 423:1
r253
r107 64:131073 91:1 226:1 334:1 379:2 420:2147483643
r269 66:2147483646 192:1 195:2 318:2147483646 420:16777218 426:1788171605
r311 412:1 425:1 426:714429781 427:2147483070
r60 245:1 254:1073741823 274:2 275:1179721 317:2 326:1069547520 370:1533898166 379:4177920 380:1069547520 381:8388608 393:2147483645 396:2147483646 412:8388608 413:1073741824 421:2 425:4194304 426:1251297962 427:529530846 428:2139095039
r63 141:1 244:1 246:1228350683 370:613585481 392:1069547519 394:1608515583 413:1073741823 420:16809985 423:2147483646 425:1073741823 426:538968064 427:936378223 429:1040055804
r334 211:1073741823 253:2147483646 391:1 411:1073741824 420:2139095038 426:1430956714 427:1342177664 428:1073741824 430:2130771713
r291 97:1073741824 107:1 361:1 363:1 386:2147483646 394:1073741823 420:2139095041 426:1789569706 427:805306144 429:2130640637
r573 112:1073741824 119:1073741824 351:1 352:2147483646 356:1073676287 368:536870912 369:1 385:1073741824 386:1073741824 414:2147483646 415:2147483646 417:1073741824 420:2147467265 426:700416 427:270532416 432:2143289342
r293 98:2147483646 105:1 350:1 385:2147483646 411:1 426:2146085546 427:1610612671 429:2113797627
r606 260:2147483646 404:2147483644 432:4194302 434:2145386495
r574 227:1 355:1 356:2147483646 422:1 434:2145386496 435:1
r516 434:1608515583
r526 387:1227170963 434:687547501
r784 311:2147483646 313:1 344:1069547519 387:613585481 398:1069547519 404:1069547519 416:2796203 430:359312042 431:5592406 432:1074449066 434:1146978870 435:1072343722 437:1075139925 438:1072343722
r180 292:1073741823 314:1 315:2 347:1069547520 387:1533898166 388:1073741823 389:2 393:1073741824 395:1073741824 399:2147483645 400:2147483646 402:2 403:1 421:1073741823 423:1069547520 424:8388608 426:1252698794 427:805306576 428:536870912 429:8421505 430:536870912 431:1077936128 433:2147483645 434:988966344 436:2147483645 437:1 438:1069547521 439:857312457
r585 342:1 398:1 405:1431655765 416:715827882 422:1431655765 430:1062600534 431:1431655764 432:1072343722 434:1968526677 435:1431655765 437:715827882 439:2004598237 440:1272195454
r588 436:2147483646 437:1 439:428656230 440:1870174124 441:986659987
r621 267:2147483646 405:1 433:1840662821 434:999723557 440:1541293026 441:252633832 442:2006441073
B
r27
B
r109
B
r111
B
r113
B
r136
B
r139
B
r140
B
r142
B
r146
B
r148
B
r150
B
r155
B
r156
B
r157
B
r159
B
r165
B
r166
B
r167
B
r168
B
r171
B
r172
B
r267
B
r268
B
r271
B
r297
B
r298
B
r299
B
r300
B
r301
B
r302
B
r303
B
r315
B
r318
B
r319
B
r322
B
r323
B
r325
B
r348
B
r349
B
r351
B
r352
B
r353
B
r354
B
r355
B
r357
B
r358
B
r367
B
r368
B
r369
B
r370
B
r76
B
r374
B
r375
B
r377
B
r378
B
r379
B
r381
B
r382
B
r383
B
r384
B
r385
B
r386
B
r387
B
r389
B
r394
B
r395
B
r399
B
r581
B
r654
B
r655
B
r721
B
r742
B
r722
B
r811
B
r463
B
r815
B
r819
B
r820
B
r821
B
r872
B
r473
B
r873
B
r474
B
r874
B
r475
B
r85
r388 0:1840662821
B
r371
B
r102
r141 0:2147483646
B
r122
r160 0:2147483646
B
r170
B
r164
B
r121
r154 0:2147483646
B
r158
B
r169
B
r161
r162 0:2147483646
B
r227
r659 0:1840662821
B
r229
r661 0:1533841995
B
r246
r316 0:2147483644
B
r247
r320 0:2147483645
B
r248
r324 0:2147483646
B
r286
r373 0:2147483645
B
r376
B
r372
r380 0:2147483646
B
r390
B
r397
r398 0:2147483646
B
r519
r620 0:2147483646
B
r529
B
r215
r559
r636 1:2147483646
r197 0:1 2:2147483646
r530 0:1 3:2147483646
r642 4:1840662821
B
r540
B
r224
r656 0:1840662821
B
r216
r560
r637 1:2147483646
r198 0:1 2:2147483646
r531 0:1 3:2147483646
r643 4:1840662821
B
r541
B
r225
r657 0:1840662821
B
r218
r562
r639 1:2147483646
r200 0:1073741824 2:2147483646
r533 0:1 3:2147483645
r645 4:1840662821
B
r543
B
r226
r658 0:1840662821
B
r221
r565
r648 1:2147483646
r203 0:1 2:2147483646
r536 0:1 3:2147483646
r651 4:1840662821
B
r545
B
r548
B
r228
r660 0:1533841995
B
r231
r663 0:1840662821
B
r730
r735
r737 1:2147483645
r739 2:1
r740
r738 0:2147483645 4:2147483646
r741 3:1 5:2147483646
B
r287
r731
r744 1:2147483646
r285 0:1 2:2147483646
r723 0:1 3:2147483646
r745 4:1840662821
B
r364
B
r365
B
r366
B
r392
B
r393
B
r400
B
r401
B
r288
r391 0:2147483646
B
r396
B
r186
r196
r591
r617 1:2147483646
r577 0:1 1:1 3:1
r619 2:2147483646 3:2147483646
r632 3:2147483646 5:2147483646
r622 3:1 4:2147483646 6:1
B
r220
r564
r641 1:715827882
r202 0:1 2:2147483644
r535 0:1 3:2147483646
r647 4:1840662821
B
r223
r567
r650 1:2147483646
r205 0:1 2:2147483646
r538 0:1 3:2147483646
r653 4:1840662821
B
r547
B
r230
r662 0:1533841995
B
r468
r469
r471
r477
r464 0:1431655765 3:1
r479
r754
r755
r822
r753 8:1
r823
r461 6:1431655765 10:1
r824
r462 7:1073741824 12:1
r831 8:2147483643 11:131071
r808 4:2147483646 8:4 9:2147483643 11:2147352574 14:1
r491 15:2147483646
r762 15:1
r839 4:2147483646 14:1 15:2147483646 17:1
r863 14:2147483646 18:1
r795 4:1073807359 19:2147483646
r492
r493
r763
r764
r841 15:2147483644 16:2147483644
r845 21:2147483645
r846
r466 27:1
r867
r868
r767 30:1227170963
r758
r870
r757
r760
r855 22:2147483645
r766 29:1227170963 34:1
r769 33:1227170963 35:1 36:2147483646
r797
r844
r847 24:1 28:2147483646
r833 12:2147483645
r810 7:1 12:2 13:2147483645 26:715827882 28:2147483646 42:1
r865 41:1
r829 35:1 38:2147483646 43:2147483644
r853
r840 4:1073938430 19:2147483644 20:2147483644 46:2147483646
r856 28:1073938430 40:2147483645 44:2147483644
r861
r852 5:2147483645
r796
r465 1:1073741824 51:1
r838 3:2147483644 52:131071
r813 0:1 3:3 4:2147483644 52:2147352574 53:1
r826 34:1 37:2147483646 53:1 54:2147483646
r809 6:1 10:3 11:2147483644 13:1073545214 25:1073741823 52:2147483646
r843 23:1 52:2147483646
r864 47:1073741823 52:1073676288 55:1994073234 57:1
r832 10:2147483644 13:1073938430 58:1073807360
r817 2:1 5:2 36:1 43:2147483644 45:2147483646 54:2147483646 56:2 58:2147352574 59:2
r827 31:1073807359 32:1073807360 43:1073938430
r814 1:1 28:1073545214 43:2147483644 51:2 52:2147483645 61:2147483646
r842 28:1073938430 51:2147483645 62:1
r854 39:2147483645 48:2147483646 49:2147483646 60:1840662821 62:2147483646 63:1840662821
B
r756
r837 0:2147483643
B
r765
B
r759
r851 0:2147483644
B
r768
B
r761
r860 0:2147483645
B
r770
B
r495
r799
r876 1:2147483646
r482 0:1 2:2147483646
r772 0:1 3:2147483646
r882 4:1840662821
B
r496
r800
r877 1:2147483646
r483 0:1 2:2147483646
r773 0:1 3:2147483646
r883 4:1840662821
B
r498
r802
r879 1:2147483646
r485 0:1073741824 2:2147483646
r776 0:1 3:2147483645
r885 4:1840662821
B
r785
B
r504
r895 0:1840662821
B
r501
r805
r888 1:2147483646
r488 0:1 2:2147483646
r779 0:1 3:2147483646
r891 4:1840662821
B
r787
B
r505
r896 0:1533841995
B
r476
r467 0:1
r825
r835 0:2147483643
r812 0:4 1:2147483643 3:1
r836 2:2147483643 3:2147483646
r866 3:2147483646 5:2147483646
r849 3:1 4:2147483646 6:1
B
r494
r798
r875 1:2147483646
r481 0:1 2:2147483646
r771 0:1 3:2147483646
r881 4:1840662821
B
r470
r478
r828
r848 1:2147483644
r816 0:1 1:3 3:1
r850 2:2147483644 3:2147483646
r869 3:2147483646 5:2147483646
r858 3:1 4:2147483646 6:1
B
r497
r801
r878 1:2147483646
r484 0:1073741824 2:2147483646
r775 0:1 3:2147483645
r884 4:1840662821
B
r500
r804
r887 1:2147483646
r487 0:1 2:2147483646
r778 0:1 3:2147483646
r890 4:1840662821
B
r472
r480
r830
r857 1:2147483645
r818 0:1 1:2 3:1
r859 2:2147483645 3:2147483646
r871 3:2147483646 5:2147483646
r862 3:1 4:2147483646 6:1
B
r499
r803
r880 1:715827882
r486 0:1 2:2147483644
r777 0:1 3:2147483646
r886 4:1840662821
B
r502
r806
r889 1:2147483646
r489 0:1 2:2147483646
r781 0:1 3:2147483646
r892 4:1840662821
B
r789
B
r791
B
r793
B
r506
r897 0:1533841995
B
r503
r807
r893 1:2147483644
r490 0:1 2:715827882
r782 0:1 3:2147483646
r894 4:1840662821
B
r790
B
r507
r898 0:1840662821
B
r508
r792 0:1
r899 1:1840662821
B
r509
r794 0:1
r900 1:1840662821
"

/-- **The relations of the sector with host 0, mask 944 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 944.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_944

end
