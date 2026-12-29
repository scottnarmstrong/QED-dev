/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.SetThree.Path.Sectors52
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

namespace QED.FourLoop.GroupV.SetThree.Path.Sector3_1965

path_elimination "
B
r38
B
r100
B
r108
B
r109
B
r126
B
r131
B
r194
B
r198
B
r228
B
r133
r40
r123
r129
r135 3:2147483646
r125 0:1 3:2147483646 4:1
r124 2:2147483646
r130
r31
r35
r32 5:1073741824 9:2147483646
r33 1:1
r132 1:2147483646
r127 12:2147483646
r0
r128 7:1 8:2147483645 11:2147483646 13:1
r37 2:1 15:2147483646
r134 13:2147483646
r36 9:2147483646 15:1073741824 16:1533898166 17:613585481
r136 6:1 10:2 14:2147483645 16:1 18:2147482619
B
r1
B
r81
B
r23
r18
r82
r91
r26
r120
r121 0:1
r99
r8
r92
r93
r94
r12
r89
r101
r20
r80
r162 12:2147483646
r19
r28 0:1
r30
r225 20:71442705
r39
r34
r104
r13 18:1227170962 24:1
r114
r111 26:1
r88
r118
r97 29:2147483646
r119
r96
r98 28:2147483646 31:2147483646
r10 25:1073807359
r24
r95
r102
r113 32:1
r115
r122 19:1
r116 40:1073807359
r7
r184 35:1
r112 39:1 42:2147483646
r3
r14 14:1
r105
r85
r79
r110
r25 43:142885410 50:1810100656
r106 16:1
r15 37:1 52:1
r107 15:1
r87 15:1
r86 16:1
r83 13:1 17:2113797627 34:1 46:2147483646 47:2147483646 53:2147483646 56:1
r117
r29 40:1073676287 41:1
r21 17:2113797627 27:2147483646 32:1 36:1 38:2147483646 44:2147483646 58:2147483646
r9
r11 30:1 42:2147483646 45:2147483646 61:2147483646
r90 45:2147483646
r5 23:1 49:2147483135 63:512
r84 44:2147483646 55:1 57:1 62:1073741824 63:1073741823 64:4194304
r2 33:1 49:257 60:1 62:1073741824 63:1073741824 64:1077936128
r4 22:1
r16 54:1 65:2147483646 66:1 67:1086324736
r6 67:1073741824
r103 67:1073741823 69:71442705
B
r17
B
r22
B
r27
B
r142
B
r155
B
r51
B
r156
B
r52
B
r158
B
r159
B
r160
B
r161
B
r173
B
r174
B
r178
B
r179
B
r60
B
r180
B
r62
B
r181
B
r182
B
r183
B
r64
B
r190
B
r67
B
r195
B
r196
B
r197
B
r199
B
r200
B
r204
B
r208
B
r71
B
r217
B
r42
r43
r57
r137
r139
r148 0:2147483646 3:1
r167 4:2147483646
r171 2:2147483646
r186 0:2147483646 3:1 5:2147483646
r45 0:1227170963 5:1 8:1
r54 9:1073807359
r168 10:2147483646
r41 6:2147483646 7:2147483646 11:2147483646
r164 12:1073741823
r138 13:2147483646
r141 0:1227170963 5:1 9:2147483646 14:306858277
r211 1:2147483646
r206 16:1
r143 10:1
r46
r187
r146 17:2147483646
r48
r188 4:1 22:1
r150 4:1 23:1073807359
r153 2:1 24:2147483646
r191 2:1 24:2147483646 25:2147483646
r50 23:2147483646 24:1 25:1227170963 26:1
B
r47
B
r49
B
r73
B
r149
B
r163
B
r205
B
r209
B
r72
B
r56
r152 0:1
r145 1:1
B
r169
B
r170
B
r74
r214 0:1
r210 1:1
B
r44
r157 0:1227170962
r165
r53 2:2147483646
r166 3:2147483646
B
r59
B
r55
r144 0:1
r140
r189 2:1
r151 3:2147483646
B
r147
r58
r192 1:1
r154 2:2147483646
B
r172
B
r175
B
r66
r202 0:1840662821
B
r177
B
r63
r224 0:1
r221 1:1
r69 2:2147483646
B
r65
r201 0:1840662821
B
r176
B
r61
r223 0:1
r220 1:1
r68 2:2147483646
B
r77
B
r185
r70
r203 1:1
r193 2:2147483646
B
r75
r226 0:1
r215 1:2147483646
r207
r218 3:1
r212 2:1 4:1
B
r213
r227 0:1
r216 1:2147483646
B
r222
B
r78
B
r76
r219 0:1
"

/-- **The relations of the sector with host 3, mask 1965 determine its labels.** -/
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

/-- **The result of the sector with host 3, mask 1965.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector3_1965

end
