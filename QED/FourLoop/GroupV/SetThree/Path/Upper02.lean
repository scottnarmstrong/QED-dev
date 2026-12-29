/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.UpperTests
public import QED.FourLoop.GroupV.SetThree.PathTables
public import QED.FourLoop.GroupV.SetThree.Path.UpperCommon
public meta import QED.FourLoop.GroupV.Path.UpperText

/-!
# Eliminated rows of the path of set 3: from row 1 to row 432

The rows 1, 33, 35 to 38, 41, 47, 49, 50, 59, 61, 62, 64 to 66, 135, 136, 138 to 141, 143, 144,
146, 147, 149 to 155, 157, 158, 165, 166, 168, 169, 172, 173, 175, 177 to 180, 182, 183, 185 to
187, 194, 195, 198 to 203, 279 to 285, 287 to 293, 300, 301, 303, 305, 306, 343 to 348, 359, 368,
369, 371, 374, 377, 378, 404, 429 and 431, 432 along the path, in this order: 0 to 433 are
functions, 434 to 437 relations between the usual integrals, and from 438 on the slopes of the
functions. These rows contain only integrals that remain, so there are no relations, and the
records have the rows themselves. The names are explained in `UpperText.lean`, the tests in
`UpperTests.lean`.
-/

public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.Path.Upper02

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path QED.FourLoop.GroupV.SetThree

path_upper_relations "
l L0 0 100880704953874295  l L1 1 100880704954857319  l L2 2 100880704954922854  l L3 3 100880704954988390  l L4 4 100880704955971430  l L5 5 100880704970651495  l L6 6 100880704971700070  l L7 7 100880705205532519  l L8 8 100880705206515559  l L9 9 100880705206515575  l L10 10 100880705221326695  l L11 11 100880709232064359  l L12 12 100880709233047399  l L13 13 100880709233047415  l L14 14 100880709248841575  l L15 15 100880709249890150  l L16 16 100880773672367975  l L17 17 100880773672433510  l L18 18 100880773674399590  l L19 19 100880773925005159  l L20 20 100880773925988199  l L21 21 100880773926053734  l L22 22 100880777951541095  l L23 23 100880777952589670  l L24 24 100880778220955495
l L25 25 100880778221021030  l L26 26 100880842376050535  l L27 27 100880842644481895  l L28 28 100880842645464935  l L29 29 100880842645530470  l L30 30 100881735729248119  l L31 31 100881735729313655  l L32 32 100881735730231159  l L33 33 100881735730296695  l L34 34 100881735745107830  l L35 35 100881735746025319  l L36 36 100881735746025335  l L37 37 100881735998666615  l L38 38 100881739756762999  l L39 39 100881739756828519  l L40 40 100881739756828534  l L41 41 100881739756828535  l L42 42 100881739771574135  l L43 43 100881739771639670  l L44 44 100881739772557159  l L45 45 100881739772557175  l L46 46 100881739773540215  l L47 47 100881739773605734  l L48 48 100881739774654310  l L49 49 100881739790382950
l L50 50 100881804181272439  l L51 51 100881804197066599  l L52 52 100881804197066615  l L53 53 100881804198049639  l L54 54 100881804198115174  l L55 55 100881804198180710  l L56 56 100881804199163750  l L57 57 100881804213843815  l L58 58 100881804214892390  l L59 59 100881804448720759  l L60 60 100881804448724839  l L61 61 100881804448724855  l L62 62 100881804449703799  l L63 63 100881804449707879  l L64 64 100881804449769319  l L65 65 100881804449773414  l L66 66 100881804449773415  l L67 67 100881804449773431  l L68 68 100881804449834854  l L69 69 100881804465502055  l L70 70 100881804465502071  l L71 71 100881804466480999  l L72 72 100881804466546534  l L73 73 100881804466612070  l L74 74 100881804467595110
l L75 75 100881804483323750  l L76 76 100881804717156199  l L77 77 100881804717156215  l L78 78 100881804717160295  l L79 79 100881804718139255  l L80 80 100881804718204774  l L81 81 100881808475256679  l L82 82 100881808475322215  l L83 83 100881808476239719  l L84 84 100881808476305254  l L85 85 100881808492033895  l L86 86 100881808493016935  l L87 87 100881808493082470  l L88 88 100881808743688039  l L89 89 100881808743692135  l L90 90 100881808743692151  l L91 91 100881808744671079  l L92 92 100881808744740710  l L93 93 100881808761448295  l L94 94 100882834990266214  l L95 95 100882839016798054  l L96 96 100882839285233510
O
"

path_upper_rows 0 "
F 0 0,1  F 1 2;1  F 2 1;1  F 3 2;3  F 4 1;2  F 5 1;3  F 6 0;1  F 7 -2;1  F 8 -1;1  F 9 -1;2  F 10 -1;3  F 11 -3;1  F 12 1,1  F 13 3,1  F 14 -1,1  F 15 -5,1  F 16 -9,1  F 17 8,1  F 18 -7,22,1  F 19 -3,3;-10,6;9,3  F 20 -1,-1;1,3  F 21 0,-2;1,3  F 22 0,2;5,1  F 23 -2;3,1  F 24 0,4;1,2,1
F 25 -1,1;0,2  F 26 -12,-96,90,300,196,60,6;10,-29,27,-363,-275,-36,2;50,174,-68,-76,180,-30,-6;39,153,-109,225,-24,30,-2;9,36,-34,80,-71,12  F 27 1,1,-1,-1;-2,5,4,1  F 28 0,-4;1,2,1  F 29 3;2
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804465502055:0,0,1 69
B 0 2 1
c 0 0 100881804465502055 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704970651495:0,0,1 5
B 0 2 1
c 0 0 100880704970651495 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880709248841575:0,0,1 14
B 0 2 1
c 0 0 100880709248841575 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881735729248119:0,0,1 30
B 0 2 1
c 0 0 100881735729248119 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881735729313655:0,0,1 31
B 0 2 1
c 0 0 100881735729313655 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881735730296695:0,0,1 33
B 0 2 1
c 0 0 100881735730296695 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881735746025319:0,0,1 35
B 0 2 1
c 0 0 100881735746025319 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804197066599:0,0,1 51
B 0 2 1
c 0 0 100881804197066599 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804213843815:0,0,1 57
B 0 2 1
c 0 0 100881804213843815 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808492033895:0,0,1 85
B 0 2 1
c 0 0 100881808492033895 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804448720759:0,0,1 59
B 0 2 1
c 0 0 100881804448720759 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804717156215:0,0,1 77
B 0 2 1
c 0 0 100881804717156215 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804448724839:0,0,1 60
B 0 2 1
c 0 0 100881804448724839 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804449773415:0,0,1 66
B 0 2 1
c 0 0 100881804449773415 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804717160295:0,0,1 78
B 0 2 1
c 0 0 100881804717160295 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808743692135:0,0,1 89
B 0 2 1
c 0 0 100881808743692135 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880705206515575:0,0,1 9
B 0 2 1
c 0 0 100880705206515575 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880709233047415:0,0,1 13
B 0 2 1
c 0 0 100880709233047415 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880705205532519:0,0,1 7
B 0 2 1
c 0 0 100880705205532519 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880709232064359:0,0,1 11
B 0 2 1
c 0 0 100880709232064359 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880777951541095:0,0,1 22
B 0 2 1
c 0 0 100880777951541095 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880842376050535:0,0,1 26
B 0 2 1
c 0 0 100880842376050535 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880705221326695:0,0,1 10
B 0 2 1
c 0 0 100880705221326695 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880773672367975:0,0,1 16
B 0 2 1
c 0 0 100880773672367975 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704954857319:0,0,1 1
B 0 2 1
c 0 0 100880704954857319 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704954922854:0,0,1 2
B 0 2 1
c 0 0 100880704954922854 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704954988390:0,0,1 3
B 0 2 1
c 0 0 100880704954988390 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704955971430:0,0,1 4
B 0 2 1
c 0 0 100880704955971430 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704971700070:0,0,1 6
B 0 2 1
c 0 0 100880704971700070 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880709249890150:0,0,1 15
B 0 2 1
c 0 0 100880709249890150 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880773674399590:0,0,1 18
B 0 2 1
c 0 0 100880773674399590 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739756828535:0,0,1 41
B 0 2 1
c 0 0 100881739756828535 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739773540215:0,0,1 46
B 0 2 1
c 0 0 100881739773540215 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739772557159:0,0,1 44
B 0 2 1
c 0 0 100881739772557159 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881735998666615:0,0,1 37
B 0 2 1
c 0 0 100881735998666615 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881735745107830:0,0,1 34
B 0 2 1
c 0 0 100881735745107830 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804181272439:0,0,1 50
B 0 2 1
c 0 0 100881804181272439 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808475256679:0,0,1 81
B 0 2 1
c 0 0 100881808475256679 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808475322215:0,0,1 82
B 0 2 1
c 0 0 100881808475322215 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804198049639:0,0,1 53
B 0 2 1
c 0 0 100881804198049639 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808493016935:0,0,1 86
B 0 2 1
c 0 0 100881808493016935 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804198115174:0,0,1 54
B 0 2 1
c 0 0 100881804198115174 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804198180710:0,0,1 55
B 0 2 1
c 0 0 100881804198180710 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804199163750:0,0,1 56
B 0 2 1
c 0 0 100881804199163750 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804214892390:0,0,1 58
B 0 2 1
c 0 0 100881804214892390 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808493082470:0,0,1 87
B 0 2 1
c 0 0 100881808493082470 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804718139255:0,0,1 79
B 0 2 1
c 0 0 100881804718139255 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804449707879:0,0,1 63
B 0 2 1
c 0 0 100881804449707879 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804449769319:0,0,1 64
B 0 2 1
c 0 0 100881804449769319 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804717156199:0,0,1 76
B 0 2 1
c 0 0 100881804717156199 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808743688039:0,0,1 88
B 0 2 1
c 0 0 100881808743688039 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804449773414:0,0,1 65
B 0 2 1
c 0 0 100881804449773414 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808744740710:0,0,1 92
B 0 2 1
c 0 0 100881808744740710 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804466480999:0,0,1 71
B 0 2 1
c 0 0 100881804466480999 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808761448295:0,0,1 93
B 0 2 1
c 0 0 100881808761448295 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804466546534:0,0,1 72
B 0 2 1
c 0 0 100881804466546534 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804466612070:0,0,1 73
B 0 2 1
c 0 0 100881804466612070 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804467595110:0,0,1 74
B 0 2 1
c 0 0 100881804467595110 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804483323750:0,0,1 75
B 0 2 1
c 0 0 100881804483323750 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880705206515559:0,0,1 8
B 0 2 1
c 0 0 100880705206515559 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880709233047399:0,0,1 12
B 0 2 1
c 0 0 100880709233047399 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880773925005159:0,0,1 19
B 0 2 1
c 0 0 100880773925005159 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880842644481895:0,0,1 27
B 0 2 1
c 0 0 100880842644481895 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880777952589670:0,0,1 23
B 0 2 1
c 0 0 100880777952589670 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880773672433510:0,0,1 17
B 0 2 1
c 0 0 100880773672433510 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739756762999:0,0,1 38
B 0 2 1
c 0 0 100881739756762999 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739756828519:0,0,1 39
B 0 2 1
c 0 0 100881739756828519 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739756828534:0,0,1 40
B 0 2 1
c 0 0 100881739756828534 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739771639670:0,0,1 43
B 0 2 1
c 0 0 100881739771639670 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739773605734:0,0,1 47
B 0 2 1
c 0 0 100881739773605734 1 - 1 1
P 8 2 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739773605734:0,0,-1|100882834990266214:0,0,1|100882839016798054:0,0,-1|100882839285233510:0,0,1;1,0,-1 47;94;95;96
B 0 2 2
c 0 0 100881739773605734 1 - -1 1  c 0 0 100882834990266214 1 - 1 1  c 0 0 100882839016798054 1 - -1 1  c 0 0 100882839285233510 1 - 1,-1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739774654310:0,0,1 48
B 0 2 1
c 0 0 100881739774654310 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739790382950:0,0,1 49
B 0 2 1
c 0 0 100881739790382950 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808476239719:0,0,1 83
B 0 2 1
c 0 0 100881808476239719 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808476305254:0,0,1 84
B 0 2 1
c 0 0 100881808476305254 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808744671079:0,0,1 91
B 0 2 1
c 0 0 100881808744671079 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804449834854:0,0,1 68
B 0 2 1
c 0 0 100881804449834854 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804718204774:0,0,1 80
B 0 2 1
c 0 0 100881804718204774 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880773925988199:0,0,1 20
B 0 2 1
c 0 0 100880773925988199 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880778220955495:0,0,1 24
B 0 2 1
c 0 0 100880778220955495 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880842645464935:0,0,1 28
B 0 2 1
c 0 0 100880842645464935 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880773926053734:0,0,1 21
B 0 2 1
c 0 0 100880773926053734 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880778221021030:0,0,1 25
B 0 2 1
c 0 0 100880778221021030 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880842645530470:0,0,1 29
B 0 2 1
c 0 0 100880842645530470 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804465502071:0,0,1 70
B 0 2 1
c 0 0 100881804465502071 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704953874295:0,0,1 0
B 0 2 1
c 0 0 100880704953874295 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881735746025335:0,0,1 36
B 0 2 1
c 0 0 100881735746025335 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804197066615:0,0,1 52
B 0 2 1
c 0 0 100881804197066615 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804448724855:0,0,1 61
B 0 2 1
c 0 0 100881804448724855 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804449773431:0,0,1 67
B 0 2 1
c 0 0 100881804449773431 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808743692151:0,0,1 90
B 0 2 1
c 0 0 100881808743692151 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739772557175:0,0,1 45
B 0 2 1
c 0 0 100881739772557175 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881739771574135:0,0,1 42
B 0 2 1
c 0 0 100881739771574135 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881735730231159:0,0,1 32
B 0 2 1
c 0 0 100881735730231159 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881804449703799:0,0,1 62
B 0 2 1
c 0 0 100881804449703799 1 - 1 1
J 0 97
K 0 18446744073709551616
"

/-- The columns of the part 0. -/
theorem columns0 : ColumnsTest vector relation 0 0 0 2 (part 0) (start 0)
    (start 1) (used 0) (used 1) (used' 0) (used' 1) :=
  ⟨by decide +kernel, vectors0, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 0. -/
theorem rows0 : ∀ g < 95, rowHolds (params g) g (row g) (record 0 g) label (part 0) (start 0) =
    true := by decide +kernel

/-- **All relations are true.** -/
theorem relations : ∀ k < 0, RelationsTest Common.templates UpperCommon.changes Common.zeroSectors
    label relation (sources k) (first k) (first (k + 1)) := by
  intro k hk
  exact absurd hk (Nat.not_lt_zero k)

/-- The lists have all relations. -/
theorem first_eq : first 0 = 0 ∧ first 0 = 0 := by decide +kernel

/-- The shape of the rows. -/
theorem shape : ∀ g < 95, rowShape 0 0 2 (params g) label (start 1) (row g) = true := by
  decide +kernel

/-- The multipliers are small. -/
theorem multipliers : ∀ g < 95, ∀ i ≤ 0 / 200,
    multipliersSmall (params g) g vector (200 * i) 200 = true := by decide +kernel

/-- The labels increase. -/
theorem keys : ∀ j < 1, keysIncreasing label (low (j + 1)) (start (j + 1) - start j) (start j)
    (low j) = true := by decide +kernel

/-- All positive terms of the relations are used. -/
theorem allUsed : used 1 = entryCount (fun r => (relation r).p) 0 0 := by decide +kernel

/-- All negative terms of the relations are used. -/
theorem allUsed' : used' 1 = entryCount (fun r => (relation r).n) 0 0 := by decide +kernel

/-- **The rows are eliminated.** -/
theorem upper : UpperTest label vector relation 0 0 0 2 params 95 row 1 part record
    low start used used' where
  shape := shape
  multipliers := multipliers
  keys := keys
  low_le := by decide +kernel
  columns j hj := by
    interval_cases j
    · exact columns0
  rows g hg j hj := by
    interval_cases j
    · exact rows0 g hg
  first := by decide +kernel
  allUsed := allUsed
  allUsed' := allUsed'

/-- The row 1. -/
theorem side0 : sidesAgree (params 0) (pathRow 1) (row 0).side = true := by decide +kernel

/-- The row 33. -/
theorem side1 : sidesAgree (params 1) (pathRow 33) (row 1).side = true := by decide +kernel

/-- The row 35. -/
theorem side2 : sidesAgree (params 2) (pathRow 35) (row 2).side = true := by decide +kernel

/-- The row 36. -/
theorem side3 : sidesAgree (params 3) (pathRow 36) (row 3).side = true := by decide +kernel

/-- The row 37. -/
theorem side4 : sidesAgree (params 4) (pathRow 37) (row 4).side = true := by decide +kernel

/-- The row 38. -/
theorem side5 : sidesAgree (params 5) (pathRow 38) (row 5).side = true := by decide +kernel

/-- The row 41. -/
theorem side6 : sidesAgree (params 6) (pathRow 41) (row 6).side = true := by decide +kernel

/-- The row 47. -/
theorem side7 : sidesAgree (params 7) (pathRow 47) (row 7).side = true := by decide +kernel

/-- The row 49. -/
theorem side8 : sidesAgree (params 8) (pathRow 49) (row 8).side = true := by decide +kernel

/-- The row 50. -/
theorem side9 : sidesAgree (params 9) (pathRow 50) (row 9).side = true := by decide +kernel

/-- The row 59. -/
theorem side10 : sidesAgree (params 10) (pathRow 59) (row 10).side = true := by decide +kernel

/-- The row 61. -/
theorem side11 : sidesAgree (params 11) (pathRow 61) (row 11).side = true := by decide +kernel

/-- The row 62. -/
theorem side12 : sidesAgree (params 12) (pathRow 62) (row 12).side = true := by decide +kernel

/-- The row 64. -/
theorem side13 : sidesAgree (params 13) (pathRow 64) (row 13).side = true := by decide +kernel

/-- The row 65. -/
theorem side14 : sidesAgree (params 14) (pathRow 65) (row 14).side = true := by decide +kernel

/-- The row 66. -/
theorem side15 : sidesAgree (params 15) (pathRow 66) (row 15).side = true := by decide +kernel

/-- The row 135. -/
theorem side16 : sidesAgree (params 16) (pathRow 135) (row 16).side = true := by decide +kernel

/-- The row 136. -/
theorem side17 : sidesAgree (params 17) (pathRow 136) (row 17).side = true := by decide +kernel

/-- The row 138. -/
theorem side18 : sidesAgree (params 18) (pathRow 138) (row 18).side = true := by decide +kernel

/-- The row 139. -/
theorem side19 : sidesAgree (params 19) (pathRow 139) (row 19).side = true := by decide +kernel

/-- The row 140. -/
theorem side20 : sidesAgree (params 20) (pathRow 140) (row 20).side = true := by decide +kernel

/-- The row 141. -/
theorem side21 : sidesAgree (params 21) (pathRow 141) (row 21).side = true := by decide +kernel

/-- The row 143. -/
theorem side22 : sidesAgree (params 22) (pathRow 143) (row 22).side = true := by decide +kernel

/-- The row 144. -/
theorem side23 : sidesAgree (params 23) (pathRow 144) (row 23).side = true := by decide +kernel

/-- The row 146. -/
theorem side24 : sidesAgree (params 24) (pathRow 146) (row 24).side = true := by decide +kernel

/-- The row 147. -/
theorem side25 : sidesAgree (params 25) (pathRow 147) (row 25).side = true := by decide +kernel

/-- The row 149. -/
theorem side26 : sidesAgree (params 26) (pathRow 149) (row 26).side = true := by decide +kernel

/-- The row 150. -/
theorem side27 : sidesAgree (params 27) (pathRow 150) (row 27).side = true := by decide +kernel

/-- The row 151. -/
theorem side28 : sidesAgree (params 28) (pathRow 151) (row 28).side = true := by decide +kernel

/-- The row 152. -/
theorem side29 : sidesAgree (params 29) (pathRow 152) (row 29).side = true := by decide +kernel

/-- The row 153. -/
theorem side30 : sidesAgree (params 30) (pathRow 153) (row 30).side = true := by decide +kernel

/-- The row 154. -/
theorem side31 : sidesAgree (params 31) (pathRow 154) (row 31).side = true := by decide +kernel

/-- The row 155. -/
theorem side32 : sidesAgree (params 32) (pathRow 155) (row 32).side = true := by decide +kernel

/-- The row 157. -/
theorem side33 : sidesAgree (params 33) (pathRow 157) (row 33).side = true := by decide +kernel

/-- The row 158. -/
theorem side34 : sidesAgree (params 34) (pathRow 158) (row 34).side = true := by decide +kernel

/-- The row 165. -/
theorem side35 : sidesAgree (params 35) (pathRow 165) (row 35).side = true := by decide +kernel

/-- The row 166. -/
theorem side36 : sidesAgree (params 36) (pathRow 166) (row 36).side = true := by decide +kernel

/-- The row 168. -/
theorem side37 : sidesAgree (params 37) (pathRow 168) (row 37).side = true := by decide +kernel

/-- The row 169. -/
theorem side38 : sidesAgree (params 38) (pathRow 169) (row 38).side = true := by decide +kernel

/-- The row 172. -/
theorem side39 : sidesAgree (params 39) (pathRow 172) (row 39).side = true := by decide +kernel

/-- The row 173. -/
theorem side40 : sidesAgree (params 40) (pathRow 173) (row 40).side = true := by decide +kernel

/-- The row 175. -/
theorem side41 : sidesAgree (params 41) (pathRow 175) (row 41).side = true := by decide +kernel

/-- The row 177. -/
theorem side42 : sidesAgree (params 42) (pathRow 177) (row 42).side = true := by decide +kernel

/-- The row 178. -/
theorem side43 : sidesAgree (params 43) (pathRow 178) (row 43).side = true := by decide +kernel

/-- The row 179. -/
theorem side44 : sidesAgree (params 44) (pathRow 179) (row 44).side = true := by decide +kernel

/-- The row 180. -/
theorem side45 : sidesAgree (params 45) (pathRow 180) (row 45).side = true := by decide +kernel

/-- The row 182. -/
theorem side46 : sidesAgree (params 46) (pathRow 182) (row 46).side = true := by decide +kernel

/-- The row 183. -/
theorem side47 : sidesAgree (params 47) (pathRow 183) (row 47).side = true := by decide +kernel

/-- The row 185. -/
theorem side48 : sidesAgree (params 48) (pathRow 185) (row 48).side = true := by decide +kernel

/-- The row 186. -/
theorem side49 : sidesAgree (params 49) (pathRow 186) (row 49).side = true := by decide +kernel

/-- The row 187. -/
theorem side50 : sidesAgree (params 50) (pathRow 187) (row 50).side = true := by decide +kernel

/-- The row 194. -/
theorem side51 : sidesAgree (params 51) (pathRow 194) (row 51).side = true := by decide +kernel

/-- The row 195. -/
theorem side52 : sidesAgree (params 52) (pathRow 195) (row 52).side = true := by decide +kernel

/-- The row 198. -/
theorem side53 : sidesAgree (params 53) (pathRow 198) (row 53).side = true := by decide +kernel

/-- The row 199. -/
theorem side54 : sidesAgree (params 54) (pathRow 199) (row 54).side = true := by decide +kernel

/-- The row 200. -/
theorem side55 : sidesAgree (params 55) (pathRow 200) (row 55).side = true := by decide +kernel

/-- The row 201. -/
theorem side56 : sidesAgree (params 56) (pathRow 201) (row 56).side = true := by decide +kernel

/-- The row 202. -/
theorem side57 : sidesAgree (params 57) (pathRow 202) (row 57).side = true := by decide +kernel

/-- The row 203. -/
theorem side58 : sidesAgree (params 58) (pathRow 203) (row 58).side = true := by decide +kernel

/-- The row 279. -/
theorem side59 : sidesAgree (params 59) (pathRow 279) (row 59).side = true := by decide +kernel

/-- The row 280. -/
theorem side60 : sidesAgree (params 60) (pathRow 280) (row 60).side = true := by decide +kernel

/-- The row 281. -/
theorem side61 : sidesAgree (params 61) (pathRow 281) (row 61).side = true := by decide +kernel

/-- The row 282. -/
theorem side62 : sidesAgree (params 62) (pathRow 282) (row 62).side = true := by decide +kernel

/-- The row 283. -/
theorem side63 : sidesAgree (params 63) (pathRow 283) (row 63).side = true := by decide +kernel

/-- The row 284. -/
theorem side64 : sidesAgree (params 64) (pathRow 284) (row 64).side = true := by decide +kernel

/-- The row 285. -/
theorem side65 : sidesAgree (params 65) (pathRow 285) (row 65).side = true := by decide +kernel

/-- The row 287. -/
theorem side66 : sidesAgree (params 66) (pathRow 287) (row 66).side = true := by decide +kernel

/-- The row 288. -/
theorem side67 : sidesAgree (params 67) (pathRow 288) (row 67).side = true := by decide +kernel

/-- The row 289. -/
theorem side68 : sidesAgree (params 68) (pathRow 289) (row 68).side = true := by decide +kernel

/-- The row 290. -/
theorem side69 : sidesAgree (params 69) (pathRow 290) (row 69).side = true := by decide +kernel

/-- The row 291. -/
theorem side70 : sidesAgree (params 70) (pathRow 291) (row 70).side = true := by decide +kernel

/-- The row 292. -/
theorem side71 : sidesAgree (params 71) (pathRow 292) (row 71).side = true := by decide +kernel

/-- The row 293. -/
theorem side72 : sidesAgree (params 72) (pathRow 293) (row 72).side = true := by decide +kernel

/-- The row 300. -/
theorem side73 : sidesAgree (params 73) (pathRow 300) (row 73).side = true := by decide +kernel

/-- The row 301. -/
theorem side74 : sidesAgree (params 74) (pathRow 301) (row 74).side = true := by decide +kernel

/-- The row 303. -/
theorem side75 : sidesAgree (params 75) (pathRow 303) (row 75).side = true := by decide +kernel

/-- The row 305. -/
theorem side76 : sidesAgree (params 76) (pathRow 305) (row 76).side = true := by decide +kernel

/-- The row 306. -/
theorem side77 : sidesAgree (params 77) (pathRow 306) (row 77).side = true := by decide +kernel

/-- The row 343. -/
theorem side78 : sidesAgree (params 78) (pathRow 343) (row 78).side = true := by decide +kernel

/-- The row 344. -/
theorem side79 : sidesAgree (params 79) (pathRow 344) (row 79).side = true := by decide +kernel

/-- The row 345. -/
theorem side80 : sidesAgree (params 80) (pathRow 345) (row 80).side = true := by decide +kernel

/-- The row 346. -/
theorem side81 : sidesAgree (params 81) (pathRow 346) (row 81).side = true := by decide +kernel

/-- The row 347. -/
theorem side82 : sidesAgree (params 82) (pathRow 347) (row 82).side = true := by decide +kernel

/-- The row 348. -/
theorem side83 : sidesAgree (params 83) (pathRow 348) (row 83).side = true := by decide +kernel

/-- The row 359. -/
theorem side84 : sidesAgree (params 84) (pathRow 359) (row 84).side = true := by decide +kernel

/-- The row 368. -/
theorem side85 : sidesAgree (params 85) (pathRow 368) (row 85).side = true := by decide +kernel

/-- The row 369. -/
theorem side86 : sidesAgree (params 86) (pathRow 369) (row 86).side = true := by decide +kernel

/-- The row 371. -/
theorem side87 : sidesAgree (params 87) (pathRow 371) (row 87).side = true := by decide +kernel

/-- The row 374. -/
theorem side88 : sidesAgree (params 88) (pathRow 374) (row 88).side = true := by decide +kernel

/-- The row 377. -/
theorem side89 : sidesAgree (params 89) (pathRow 377) (row 89).side = true := by decide +kernel

/-- The row 378. -/
theorem side90 : sidesAgree (params 90) (pathRow 378) (row 90).side = true := by decide +kernel

/-- The row 404. -/
theorem side91 : sidesAgree (params 91) (pathRow 404) (row 91).side = true := by decide +kernel

/-- The row 429. -/
theorem side92 : sidesAgree (params 92) (pathRow 429) (row 92).side = true := by decide +kernel

/-- The row 431. -/
theorem side93 : sidesAgree (params 93) (pathRow 431) (row 93).side = true := by decide +kernel

/-- The row 432. -/
theorem side94 : sidesAgree (params 94) (pathRow 432) (row 94).side = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Upper02
