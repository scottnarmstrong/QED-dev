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
# Eliminated rows of the path of set 3: from row 4 to row 433

The rows 4, 51, 52, 67, 93, 156, 159 to 164, 167, 170, 171, 174, 181, 184, 188 to 193, 196, 197,
204 to 240, 286, 294, 296 to 299, 302, 304, 307 to 317, 373, 389, 415, 420, 422, 423, 430 and 433
along the path, in this order: 0 to 433 are functions, 434 to 437 relations between the usual
integrals, and from 438 on the slopes of the functions. These rows contain only integrals that
remain, so there are no relations, and the records have the rows themselves. The names are
explained in `UpperText.lean`, the tests in `UpperTests.lean`.
-/

public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.Path.Upper04

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path QED.FourLoop.GroupV.SetThree

path_upper_relations "
l L0 0 100881808761513830  l L1 1 100881812770223975  l L2 2 100881872900749175  l L3 3 100881872916543335  l L4 4 100881872917526375  l L5 5 100881872917591910  l L6 6 100881873168197479  l L7 7 100881873168201575  l L8 8 100881873169246055  l L9 9 100881873169250150  l L10 10 100881873186023270  l L11 11 100881877194733415  l L12 12 100881877195781990  l L13 13 100881941887674215  l L14 14 100882835240871799  l L15 15 100882835240937335  l L16 16 100882835241854839  l L17 17 100882835241920374  l L18 18 100882835241920375  l L19 19 100882835509307255  l L20 20 100882835510290295  l L21 21 100882839268390775  l L22 22 100882839283201911  l L23 23 100882839285167991  l L24 24 100882839535839095
l L25 25 100882839536822135  l L26 26 100882903708694375  l L27 27 100882903708694391  l L28 28 100882903960348519  l L29 29 100882903961331559  l L30 30 100882903961335655  l L31 31 100882903961397094  l L32 32 100882903961401190  l L33 33 100882903977129831  l L34 34 100882904228783975  l L35 35 100882972680873830  l L36 36 100883934752499575  l L37 37 100883934753482615  l L38 38 100884003471976295  l L39 39 172939334062143335  l L40 40 172939334078003062  l L41 41 172939334331561847  l L42 42 172939398485735286  l L43 43 172939398487635575  l L44 44 172939398487635815  l L45 45 172939398487701095  l L46 46 172939398487701350  l L47 47 172939398487766631  l L48 48 172939398504412775  l L49 49 172939398504478310
l L50 50 172939398505526886  l L51 51 172939398521189991  l L52 52 172939398521255526  l L53 53 172939467206125415  l L54 54 172939467222902631  l L55 55 172939471501092711  l L56 56 172939535925602151  l L57 57 172940497999329126  l L58 58 172940566717753191  l L59 59 244995893012952951  l L60 60 244995893013935991  l L61 61 244995893014001511  l L62 62 244995893014067046  l L63 63 244995893030713191  l L64 64 244995893030778726  l L65 65 244995893031827302  l L66 66 244995893047555942  l L67 67 244995897308903271  l L68 68 244995957690103671  l L69 69 244995957705832311  l L70 70 244995957706815351  l L71 71 244995957706880887  l L72 72 244995957706946423  l L73 73 244995957723658103  l L74 74 244995961733412711
l L75 75 244995961733412727  l L76 76 244995961733478246  l L77 77 244995966028380007  l L78 78 244995966028445542  l L79 79 244996030452954982  l L80 80 244996988498048871  l L81 81 244996992524580711  l L82 82 244996992524580727  l L83 83 244996992525563751  l L84 84 244996992525629286  l L85 85 244996992526677862  l L86 86 244996996820596582  l L87 87 244997057217525607  l L88 88 244997061244057447  l L89 89 244997061245106022  l L90 90 244998092036208487  l L91 91 244998092037257062
O
"

path_upper_rows 0 "
F 0 0,1  F 1 2;1  F 2 1;1  F 3 2;3  F 4 1;2  F 5 1;3  F 6 0;1  F 7 -2;1  F 8 -1;1  F 9 -1;2  F 10 -1;3  F 11 -3;1  F 12 1,1  F 13 3,1  F 14 -1,1  F 15 -5,1  F 16 -9,1  F 17 8,1  F 18 -7,22,1  F 19 -3,3;-10,6;9,3  F 20 -1,-1;1,3  F 21 0,-2;1,3  F 22 0,2;5,1  F 23 -2;3,1  F 24 0,4;1,2,1
F 25 -1,1;0,2  F 26 -12,-96,90,300,196,60,6;10,-29,27,-363,-275,-36,2;50,174,-68,-76,180,-30,-6;39,153,-109,225,-24,30,-2;9,36,-34,80,-71,12  F 27 1,1,-1,-1;-2,5,4,1  F 28 0,-4;1,2,1  F 29 3;2
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882903977129831:0,0,1 33
B 0 2 1
c 0 0 100882903977129831 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881872916543335:0,0,1 3
B 0 2 1
c 0 0 100881872916543335 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882903708694375:0,0,1 26
B 0 2 1
c 0 0 100882903708694375 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881873168201575:0,0,1 7
B 0 2 1
c 0 0 100881873168201575 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939467222902631:0,0,1 54
B 0 2 1
c 0 0 172939467222902631 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882839285167991:0,0,1 23
B 0 2 1
c 0 0 100882839285167991 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882835240871799:0,0,1 14
B 0 2 1
c 0 0 100882835240871799 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882835240937335:0,0,1 15
B 0 2 1
c 0 0 100882835240937335 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882835241920375:0,0,1 18
B 0 2 1
c 0 0 100882835241920375 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882835509307255:0,0,1 19
B 0 2 1
c 0 0 100882835509307255 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882839535839095:0,0,1 24
B 0 2 1
c 0 0 100882839535839095 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100883934752499575:0,0,1 36
B 0 2 1
c 0 0 100883934752499575 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881872900749175:0,0,1 2
B 0 2 1
c 0 0 100881872900749175 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881812770223975:0,0,1 1
B 0 2 1
c 0 0 100881812770223975 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881877194733415:0,0,1 11
B 0 2 1
c 0 0 100881877194733415 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881872917526375:0,0,1 4
B 0 2 1
c 0 0 100881872917526375 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881872917591910:0,0,1 5
B 0 2 1
c 0 0 100881872917591910 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882903961335655:0,0,1 30
B 0 2 1
c 0 0 100882903961335655 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881873168197479:0,0,1 6
B 0 2 1
c 0 0 100881873168197479 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882903960348519:0,0,1 28
B 0 2 1
c 0 0 100882903960348519 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881873169246055:0,0,1 8
B 0 2 1
c 0 0 100881873169246055 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882904228783975:0,0,1 34
B 0 2 1
c 0 0 100882904228783975 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881941887674215:0,0,1 13
B 0 2 1
c 0 0 100881941887674215 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100884003471976295:0,0,1 38
B 0 2 1
c 0 0 100884003471976295 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881873169250150:0,0,1 9
B 0 2 1
c 0 0 100881873169250150 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882903961401190:0,0,1 32
B 0 2 1
c 0 0 100882903961401190 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881808761513830:0,0,1 0
B 0 2 1
c 0 0 100881808761513830 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881873186023270:0,0,1 10
B 0 2 1
c 0 0 100881873186023270 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939334331561847:0,0,1 41
B 0 2 1
c 0 0 172939334331561847 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939334062143335:0,0,1 39
B 0 2 1
c 0 0 172939334062143335 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939334078003062:0,0,1 40
B 0 2 1
c 0 0 172939334078003062 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398485735286:0,0,1 42
B 0 2 1
c 0 0 172939398485735286 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398487635575:0,0,1 43
B 0 2 1
c 0 0 172939398487635575 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398487635815:0,0,1 44
B 0 2 1
c 0 0 172939398487635815 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939467206125415:0,0,1 53
B 0 2 1
c 0 0 172939467206125415 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939471501092711:0,0,1 55
B 0 2 1
c 0 0 172939471501092711 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939535925602151:0,0,1 56
B 0 2 1
c 0 0 172939535925602151 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172940566717753191:0,0,1 58
B 0 2 1
c 0 0 172940566717753191 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398487701095:0,0,1 45
B 0 2 1
c 0 0 172939398487701095 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398487766631:0,0,1 47
B 0 2 1
c 0 0 172939398487766631 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398487701350:0,0,1 46
B 0 2 1
c 0 0 172939398487701350 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172940497999329126:0,0,1 57
B 0 2 1
c 0 0 172940497999329126 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398521189991:0,0,1 51
B 0 2 1
c 0 0 172939398521189991 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398504478310:0,0,1 49
B 0 2 1
c 0 0 172939398504478310 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398505526886:0,0,1 50
B 0 2 1
c 0 0 172939398505526886 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398521255526:0,0,1 52
B 0 2 1
c 0 0 172939398521255526 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995957706946423:0,0,1 72
B 0 2 1
c 0 0 244995957706946423 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995957723658103:0,0,1 73
B 0 2 1
c 0 0 244995957723658103 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995893013935991:0,0,1 60
B 0 2 1
c 0 0 244995893013935991 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995961733412727:0,0,1 75
B 0 2 1
c 0 0 244995961733412727 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995893014001511:0,0,1 61
B 0 2 1
c 0 0 244995893014001511 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995893030713191:0,0,1 63
B 0 2 1
c 0 0 244995893030713191 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995893030778726:0,0,1 64
B 0 2 1
c 0 0 244995893030778726 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995893031827302:0,0,1 65
B 0 2 1
c 0 0 244995893031827302 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995893047555942:0,0,1 66
B 0 2 1
c 0 0 244995893047555942 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244996988498048871:0,0,1 80
B 0 2 1
c 0 0 244996988498048871 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244997057217525607:0,0,1 87
B 0 2 1
c 0 0 244997057217525607 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244996992525563751:0,0,1 83
B 0 2 1
c 0 0 244996992525563751 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244996992525629286:0,0,1 84
B 0 2 1
c 0 0 244996992525629286 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244996992526677862:0,0,1 85
B 0 2 1
c 0 0 244996992526677862 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244996996820596582:0,0,1 86
B 0 2 1
c 0 0 244996996820596582 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244997061245106022:0,0,1 89
B 0 2 1
c 0 0 244997061245106022 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244998092037257062:0,0,1 91
B 0 2 1
c 0 0 244998092037257062 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882839268390775:0,0,1 21
B 0 2 1
c 0 0 100882839268390775 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882835241854839:0,0,1 16
B 0 2 1
c 0 0 100882835241854839 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882835510290295:0,0,1 20
B 0 2 1
c 0 0 100882835510290295 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882839536822135:0,0,1 25
B 0 2 1
c 0 0 100882839536822135 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100883934753482615:0,0,1 37
B 0 2 1
c 0 0 100883934753482615 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882835241920374:0,0,1 17
B 0 2 1
c 0 0 100882835241920374 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100881877195781990:0,0,1 12
B 0 2 1
c 0 0 100881877195781990 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882903961331559:0,0,1 29
B 0 2 1
c 0 0 100882903961331559 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882903961397094:0,0,1 31
B 0 2 1
c 0 0 100882903961397094 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882972680873830:0,0,1 35
B 0 2 1
c 0 0 100882972680873830 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995957706880887:0,0,1 71
B 0 2 1
c 0 0 244995957706880887 1 - 1 1
P 8 2 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995957690103671:0,0,-1|244995957705832311:0,0,1|244995957706815351:0,0,-1|244995957706880887:0,0,1;1,0,-1 68;69;70;71
B 0 2 2
c 0 0 244995957690103671 1 - -1 1  c 0 0 244995957705832311 1 - 1 1  c 0 0 244995957706815351 1 - -1 1  c 0 0 244995957706880887 1 - 1,-1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995897308903271:0,0,1 67
B 0 2 1
c 0 0 244995897308903271 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995961733412711:0,0,1 74
B 0 2 1
c 0 0 244995961733412711 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995966028380007:0,0,1 77
B 0 2 1
c 0 0 244995966028380007 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995893014067046:0,0,1 62
B 0 2 1
c 0 0 244995893014067046 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995961733478246:0,0,1 76
B 0 2 1
c 0 0 244995961733478246 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995966028445542:0,0,1 78
B 0 2 1
c 0 0 244995966028445542 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244996030452954982:0,0,1 79
B 0 2 1
c 0 0 244996030452954982 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882903708694391:0,0,1 27
B 0 2 1
c 0 0 100882903708694391 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244996992524580727:0,0,1 82
B 0 2 1
c 0 0 244996992524580727 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244995893012952951:0,0,1 59
B 0 2 1
c 0 0 244995893012952951 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244996992524580711:0,0,1 81
B 0 2 1
c 0 0 244996992524580711 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244997061244057447:0,0,1 88
B 0 2 1
c 0 0 244997061244057447 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 244998092036208487:0,0,1 90
B 0 2 1
c 0 0 244998092036208487 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100882839283201911:0,0,1 22
B 0 2 1
c 0 0 100882839283201911 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 172939398504412775:0,0,1 48
B 0 2 1
c 0 0 172939398504412775 1 - 1 1
J 0 92
K 0 18446744073709551616
"

/-- The columns of the part 0. -/
theorem columns0 : ColumnsTest vector relation 0 0 0 2 (part 0) (start 0)
    (start 1) (used 0) (used 1) (used' 0) (used' 1) :=
  ⟨by decide +kernel, vectors0, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rows in the columns of the part 0. -/
theorem rows0 : ∀ g < 90, rowHolds (params g) g (row g) (record 0 g) label (part 0) (start 0) =
    true := by decide +kernel

/-- **All relations are true.** -/
theorem relations : ∀ k < 0, RelationsTest Common.templates UpperCommon.changes Common.zeroSectors
    label relation (sources k) (first k) (first (k + 1)) := by
  intro k hk
  exact absurd hk (Nat.not_lt_zero k)

/-- The lists have all relations. -/
theorem first_eq : first 0 = 0 ∧ first 0 = 0 := by decide +kernel

/-- The shape of the rows. -/
theorem shape : ∀ g < 90, rowShape 0 0 2 (params g) label (start 1) (row g) = true := by
  decide +kernel

/-- The multipliers are small. -/
theorem multipliers : ∀ g < 90, ∀ i ≤ 0 / 200,
    multipliersSmall (params g) g vector (200 * i) 200 = true := by decide +kernel

/-- The labels increase. -/
theorem keys : ∀ j < 1, keysIncreasing label (low (j + 1)) (start (j + 1) - start j) (start j)
    (low j) = true := by decide +kernel

/-- All positive terms of the relations are used. -/
theorem allUsed : used 1 = entryCount (fun r => (relation r).p) 0 0 := by decide +kernel

/-- All negative terms of the relations are used. -/
theorem allUsed' : used' 1 = entryCount (fun r => (relation r).n) 0 0 := by decide +kernel

/-- **The rows are eliminated.** -/
theorem upper : UpperTest label vector relation 0 0 0 2 params 90 row 1 part record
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

/-- The row 4. -/
theorem side0 : sidesAgree (params 0) (pathRow 4) (row 0).side = true := by decide +kernel

/-- The row 51. -/
theorem side1 : sidesAgree (params 1) (pathRow 51) (row 1).side = true := by decide +kernel

/-- The row 52. -/
theorem side2 : sidesAgree (params 2) (pathRow 52) (row 2).side = true := by decide +kernel

/-- The row 67. -/
theorem side3 : sidesAgree (params 3) (pathRow 67) (row 3).side = true := by decide +kernel

/-- The row 93. -/
theorem side4 : sidesAgree (params 4) (pathRow 93) (row 4).side = true := by decide +kernel

/-- The row 156. -/
theorem side5 : sidesAgree (params 5) (pathRow 156) (row 5).side = true := by decide +kernel

/-- The row 159. -/
theorem side6 : sidesAgree (params 6) (pathRow 159) (row 6).side = true := by decide +kernel

/-- The row 160. -/
theorem side7 : sidesAgree (params 7) (pathRow 160) (row 7).side = true := by decide +kernel

/-- The row 161. -/
theorem side8 : sidesAgree (params 8) (pathRow 161) (row 8).side = true := by decide +kernel

/-- The row 162. -/
theorem side9 : sidesAgree (params 9) (pathRow 162) (row 9).side = true := by decide +kernel

/-- The row 163. -/
theorem side10 : sidesAgree (params 10) (pathRow 163) (row 10).side = true := by decide +kernel

/-- The row 164. -/
theorem side11 : sidesAgree (params 11) (pathRow 164) (row 11).side = true := by decide +kernel

/-- The row 167. -/
theorem side12 : sidesAgree (params 12) (pathRow 167) (row 12).side = true := by decide +kernel

/-- The row 170. -/
theorem side13 : sidesAgree (params 13) (pathRow 170) (row 13).side = true := by decide +kernel

/-- The row 171. -/
theorem side14 : sidesAgree (params 14) (pathRow 171) (row 14).side = true := by decide +kernel

/-- The row 174. -/
theorem side15 : sidesAgree (params 15) (pathRow 174) (row 15).side = true := by decide +kernel

/-- The row 181. -/
theorem side16 : sidesAgree (params 16) (pathRow 181) (row 16).side = true := by decide +kernel

/-- The row 184. -/
theorem side17 : sidesAgree (params 17) (pathRow 184) (row 17).side = true := by decide +kernel

/-- The row 188. -/
theorem side18 : sidesAgree (params 18) (pathRow 188) (row 18).side = true := by decide +kernel

/-- The row 189. -/
theorem side19 : sidesAgree (params 19) (pathRow 189) (row 19).side = true := by decide +kernel

/-- The row 190. -/
theorem side20 : sidesAgree (params 20) (pathRow 190) (row 20).side = true := by decide +kernel

/-- The row 191. -/
theorem side21 : sidesAgree (params 21) (pathRow 191) (row 21).side = true := by decide +kernel

/-- The row 192. -/
theorem side22 : sidesAgree (params 22) (pathRow 192) (row 22).side = true := by decide +kernel

/-- The row 193. -/
theorem side23 : sidesAgree (params 23) (pathRow 193) (row 23).side = true := by decide +kernel

/-- The row 196. -/
theorem side24 : sidesAgree (params 24) (pathRow 196) (row 24).side = true := by decide +kernel

/-- The row 197. -/
theorem side25 : sidesAgree (params 25) (pathRow 197) (row 25).side = true := by decide +kernel

/-- The row 204. -/
theorem side26 : sidesAgree (params 26) (pathRow 204) (row 26).side = true := by decide +kernel

/-- The row 205. -/
theorem side27 : sidesAgree (params 27) (pathRow 205) (row 27).side = true := by decide +kernel

/-- The row 206. -/
theorem side28 : sidesAgree (params 28) (pathRow 206) (row 28).side = true := by decide +kernel

/-- The row 207. -/
theorem side29 : sidesAgree (params 29) (pathRow 207) (row 29).side = true := by decide +kernel

/-- The row 208. -/
theorem side30 : sidesAgree (params 30) (pathRow 208) (row 30).side = true := by decide +kernel

/-- The row 209. -/
theorem side31 : sidesAgree (params 31) (pathRow 209) (row 31).side = true := by decide +kernel

/-- The row 210. -/
theorem side32 : sidesAgree (params 32) (pathRow 210) (row 32).side = true := by decide +kernel

/-- The row 211. -/
theorem side33 : sidesAgree (params 33) (pathRow 211) (row 33).side = true := by decide +kernel

/-- The row 212. -/
theorem side34 : sidesAgree (params 34) (pathRow 212) (row 34).side = true := by decide +kernel

/-- The row 213. -/
theorem side35 : sidesAgree (params 35) (pathRow 213) (row 35).side = true := by decide +kernel

/-- The row 214. -/
theorem side36 : sidesAgree (params 36) (pathRow 214) (row 36).side = true := by decide +kernel

/-- The row 215. -/
theorem side37 : sidesAgree (params 37) (pathRow 215) (row 37).side = true := by decide +kernel

/-- The row 216. -/
theorem side38 : sidesAgree (params 38) (pathRow 216) (row 38).side = true := by decide +kernel

/-- The row 217. -/
theorem side39 : sidesAgree (params 39) (pathRow 217) (row 39).side = true := by decide +kernel

/-- The row 218. -/
theorem side40 : sidesAgree (params 40) (pathRow 218) (row 40).side = true := by decide +kernel

/-- The row 219. -/
theorem side41 : sidesAgree (params 41) (pathRow 219) (row 41).side = true := by decide +kernel

/-- The row 220. -/
theorem side42 : sidesAgree (params 42) (pathRow 220) (row 42).side = true := by decide +kernel

/-- The row 221. -/
theorem side43 : sidesAgree (params 43) (pathRow 221) (row 43).side = true := by decide +kernel

/-- The row 222. -/
theorem side44 : sidesAgree (params 44) (pathRow 222) (row 44).side = true := by decide +kernel

/-- The row 223. -/
theorem side45 : sidesAgree (params 45) (pathRow 223) (row 45).side = true := by decide +kernel

/-- The row 224. -/
theorem side46 : sidesAgree (params 46) (pathRow 224) (row 46).side = true := by decide +kernel

/-- The row 225. -/
theorem side47 : sidesAgree (params 47) (pathRow 225) (row 47).side = true := by decide +kernel

/-- The row 226. -/
theorem side48 : sidesAgree (params 48) (pathRow 226) (row 48).side = true := by decide +kernel

/-- The row 227. -/
theorem side49 : sidesAgree (params 49) (pathRow 227) (row 49).side = true := by decide +kernel

/-- The row 228. -/
theorem side50 : sidesAgree (params 50) (pathRow 228) (row 50).side = true := by decide +kernel

/-- The row 229. -/
theorem side51 : sidesAgree (params 51) (pathRow 229) (row 51).side = true := by decide +kernel

/-- The row 230. -/
theorem side52 : sidesAgree (params 52) (pathRow 230) (row 52).side = true := by decide +kernel

/-- The row 231. -/
theorem side53 : sidesAgree (params 53) (pathRow 231) (row 53).side = true := by decide +kernel

/-- The row 232. -/
theorem side54 : sidesAgree (params 54) (pathRow 232) (row 54).side = true := by decide +kernel

/-- The row 233. -/
theorem side55 : sidesAgree (params 55) (pathRow 233) (row 55).side = true := by decide +kernel

/-- The row 234. -/
theorem side56 : sidesAgree (params 56) (pathRow 234) (row 56).side = true := by decide +kernel

/-- The row 235. -/
theorem side57 : sidesAgree (params 57) (pathRow 235) (row 57).side = true := by decide +kernel

/-- The row 236. -/
theorem side58 : sidesAgree (params 58) (pathRow 236) (row 58).side = true := by decide +kernel

/-- The row 237. -/
theorem side59 : sidesAgree (params 59) (pathRow 237) (row 59).side = true := by decide +kernel

/-- The row 238. -/
theorem side60 : sidesAgree (params 60) (pathRow 238) (row 60).side = true := by decide +kernel

/-- The row 239. -/
theorem side61 : sidesAgree (params 61) (pathRow 239) (row 61).side = true := by decide +kernel

/-- The row 240. -/
theorem side62 : sidesAgree (params 62) (pathRow 240) (row 62).side = true := by decide +kernel

/-- The row 286. -/
theorem side63 : sidesAgree (params 63) (pathRow 286) (row 63).side = true := by decide +kernel

/-- The row 294. -/
theorem side64 : sidesAgree (params 64) (pathRow 294) (row 64).side = true := by decide +kernel

/-- The row 296. -/
theorem side65 : sidesAgree (params 65) (pathRow 296) (row 65).side = true := by decide +kernel

/-- The row 297. -/
theorem side66 : sidesAgree (params 66) (pathRow 297) (row 66).side = true := by decide +kernel

/-- The row 298. -/
theorem side67 : sidesAgree (params 67) (pathRow 298) (row 67).side = true := by decide +kernel

/-- The row 299. -/
theorem side68 : sidesAgree (params 68) (pathRow 299) (row 68).side = true := by decide +kernel

/-- The row 302. -/
theorem side69 : sidesAgree (params 69) (pathRow 302) (row 69).side = true := by decide +kernel

/-- The row 304. -/
theorem side70 : sidesAgree (params 70) (pathRow 304) (row 70).side = true := by decide +kernel

/-- The row 307. -/
theorem side71 : sidesAgree (params 71) (pathRow 307) (row 71).side = true := by decide +kernel

/-- The row 308. -/
theorem side72 : sidesAgree (params 72) (pathRow 308) (row 72).side = true := by decide +kernel

/-- The row 309. -/
theorem side73 : sidesAgree (params 73) (pathRow 309) (row 73).side = true := by decide +kernel

/-- The row 310. -/
theorem side74 : sidesAgree (params 74) (pathRow 310) (row 74).side = true := by decide +kernel

/-- The row 311. -/
theorem side75 : sidesAgree (params 75) (pathRow 311) (row 75).side = true := by decide +kernel

/-- The row 312. -/
theorem side76 : sidesAgree (params 76) (pathRow 312) (row 76).side = true := by decide +kernel

/-- The row 313. -/
theorem side77 : sidesAgree (params 77) (pathRow 313) (row 77).side = true := by decide +kernel

/-- The row 314. -/
theorem side78 : sidesAgree (params 78) (pathRow 314) (row 78).side = true := by decide +kernel

/-- The row 315. -/
theorem side79 : sidesAgree (params 79) (pathRow 315) (row 79).side = true := by decide +kernel

/-- The row 316. -/
theorem side80 : sidesAgree (params 80) (pathRow 316) (row 80).side = true := by decide +kernel

/-- The row 317. -/
theorem side81 : sidesAgree (params 81) (pathRow 317) (row 81).side = true := by decide +kernel

/-- The row 373. -/
theorem side82 : sidesAgree (params 82) (pathRow 373) (row 82).side = true := by decide +kernel

/-- The row 389. -/
theorem side83 : sidesAgree (params 83) (pathRow 389) (row 83).side = true := by decide +kernel

/-- The row 415. -/
theorem side84 : sidesAgree (params 84) (pathRow 415) (row 84).side = true := by decide +kernel

/-- The row 420. -/
theorem side85 : sidesAgree (params 85) (pathRow 420) (row 85).side = true := by decide +kernel

/-- The row 422. -/
theorem side86 : sidesAgree (params 86) (pathRow 422) (row 86).side = true := by decide +kernel

/-- The row 423. -/
theorem side87 : sidesAgree (params 87) (pathRow 423) (row 87).side = true := by decide +kernel

/-- The row 430. -/
theorem side88 : sidesAgree (params 88) (pathRow 430) (row 88).side = true := by decide +kernel

/-- The row 433. -/
theorem side89 : sidesAgree (params 89) (pathRow 433) (row 89).side = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Upper04
