/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.SetThree.Path.Sector0_1788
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

namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1788

path_elimination "
B
r0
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
r13
B
r16
B
r17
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
r74
B
r77
B
r78
B
r81
B
r82
B
r83
B
r86
B
r88
B
r89
B
r92
B
r95
B
r96
B
r97
B
r99
B
r100
B
r101
B
r106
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
r124
B
r125
B
r126
B
r127
B
r129
B
r130
B
r131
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
r226
B
r1
r2 0:16843010
B
r11
r12 0:71442705
B
r14
r15 0:16843010
B
r18
r19 0:16843010
B
r23
B
r33
B
r34
B
r128
B
r134
B
r149
B
r162
B
r60
r61 0:1828300941
B
r65
r66 0:71442705
B
r67
r68 0:16843010
B
r72
r73 0:71442705
B
r87
B
r192
B
r202
B
r75
r76 0:16843010
B
r90
B
r91
B
r193
B
r203
B
r79
r80 0:16843010
B
r98
B
r93
r94 0:16843010
B
r102
r103 0:142885410
B
r104
r105 0:71442705
B
r107
r108 0:16843010
B
r120
r121 0:71442705
B
r132
B
r122
r123 0:16843010
B
r133
B
r142
B
r143
r145 0:71442705
B
r144
B
r146
r148 0:16843010
B
r147
B
r150
B
r171
r172 0:71442705
B
r173
B
r174
r175 0:71442705
B
r176
B
r180
r181 0:1828300941
B
r197
B
r185
r186 0:71442705
B
r199
B
r210
B
r187
r188 0:16843010
B
r200
B
r218
B
r189
r190 0:16843010
B
r194
B
r195
B
r204
B
r228
B
r211
r213 0:1828300941
B
r212
B
r219
r221 0:71442705
B
r220
B
r222
r224 0:16843010
B
r223
B
r229
r231 0:71442705
B
r230
B
r232
r234 0:16843010
B
r233
B
r235
B
r236
B
r237
B
r8
r10 0:142885410
r9 1:16843010
B
r57
r59 0:1509118235
r58 1:71442705
B
r62
r64 0:142885410
r63 1:16843010
B
r69
r71 0:142885410
r70 1:16843010
B
r84
B
r85
B
r191
B
r201
B
r177
r179 0:1509118235
r178 1:71442705
B
r196
B
r182
r184 0:142885410
r183 1:16843010
B
r198
B
r205
B
r206
r209 0:1509118235
r208 1:71442705
B
r207
B
r214
r217 0:142885410
r216 1:16843010
B
r215
B
r225
B
r227
"

/-- **The relations of the sector with host 0, mask 1788 determine its labels.** -/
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

/-- **The result of the sector with host 0, mask 1788.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1788

end
