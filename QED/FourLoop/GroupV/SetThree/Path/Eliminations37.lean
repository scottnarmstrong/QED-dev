/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.SetThree.Path.Sectors37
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

namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_951

path_elimination "
B
r27
B
r30
B
r57
B
r58
B
r59
B
r60
B
r63
B
r64
B
r73
B
r86
B
r9
r10 0:2147483646
B
r15
r16 0:2147483646
B
r18
r19 0:2147483646
B
r24
r25 0:2147483646
B
r46
r47 0:2147483646
B
r48
r49 0:2147483646
B
r50
r51 0:2147483646
B
r55
r56 0:2147483646
B
r61
r62 0:2147483646
B
r65
r66 0:2147483646
B
r68
r69 0:2147483646
B
r75
B
r81
r82 0:2147483646
B
r92
r93 0:2147483646
B
r0
r2 0:1
r1 1:1073807359
r29 1:1073676286 2:2105595150
B
r32
B
r28
r31 0:2147483646
B
r3
B
r34
B
r26
B
r38
B
r71
B
r5
r35
r36 0:2147483646 1:2147483646
B
r80
r84 0:2147483646
B
r85
B
r83
r87 0:2147483646
B
r20
B
r70
r74 0:1
r72 1:2147483646
B
r11
B
r4
r13 0:1
r12 1:1073807359
r77 1:1073676286 2:2105595150
B
r33
r39 0:1
B
r37
B
r17
r78 0:2147483646
r76 1:2147483646
B
r14
B
r79
B
r67
B
r90
B
r88
r21
r22
r89 1:2147483646 2:2147483646
B
r97
r6
r41
r42 1:2 2:2147483644
r94
r40 4:1
r91 3:536838144 5:1612709888
r96 3:178946048 6:1
B
r7
B
r8
B
r23
B
r95
B
r99
r43
r44
r98 1:1073807359 2:2147483646
r100 0:2147483646 3:2
B
r45
B
r102
B
r52
r101 0:1073741823
B
r53
B
r54
"

/-- **The relations of the sector with host 1, mask 951 determine its labels.** -/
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

/-- **The result of the sector with host 1, mask 951.** -/
theorem result : SectorResult Common.factors Common.templates Common.changes Common.zeroSectors
    exported incoming :=
  accepted.result elimination link

end QED.FourLoop.GroupV.SetThree.Path.Sector1_951

end
