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
# Eliminated rows of the path of set 3: from row 13 to row 428

The rows 13, 15 to 17, 20, 22 to 24, 32, 110 to 121, 123 to 134, 137, 142, 145, 176, 244, 251 to
265, 267 to 278, 295, 319, 325, 328, 332 to 340, 342, 349, 350, 352 to 358, 366, 367 and 424 to
428 along the path, in this order: 0 to 433 are functions, 434 to 437 relations between the usual
integrals, and from 438 on the slopes of the functions. These rows contain only integrals that
remain, so there are no relations, and the records have the rows themselves. The names are
explained in `UpperText.lean`, the tests in `UpperTests.lean`.
-/

public section

set_option linter.style.longLine false

namespace QED.FourLoop.GroupV.SetThree.Path.Upper09

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path QED.FourLoop.GroupV.SetThree

path_upper_relations "
l L0 0 28823179382781815  l L1 1 28823179384813414  l L2 2 28823179401590630  l L3 3 28823179635422823  l L4 4 28823179636405863  l L5 5 28823179636471398  l L6 6 28823179636471654  l L7 7 28823179888129638  l L8 8 28823179888129894  l L9 9 28823179902875239  l L10 10 28823183931438694  l L11 11 28823184197842535  l L12 12 28823244310673270  l L13 13 28823244312635255  l L14 14 28823244312639334  l L15 15 28823244312700774  l L16 16 28823244329412454  l L17 17 28823244582184551  l L18 18 28823244582250086  l L19 19 28823244614624870  l L20 20 28823244631402086  l L21 21 28823248338118519  l L22 22 28823248354895719  l L23 23 28823248606553959  l L24 24 28823252399253350
l L25 25 28823252650911334  l L26 26 28824206115829623  l L27 27 28824206133655398  l L28 28 28824206134703974  l L29 29 28824206150432614  l L30 30 28824206384265079  l L31 31 28824210159138679  l L32 32 28824210427573863  l L33 33 28824210427573879  l L34 34 28824210427574135  l L35 35 28824210696009319  l L36 36 28824214722541159  l L37 37 28824274835306359  l L38 38 28824274852083303  l L39 39 28824274853131878  l L40 40 28824274869909094  l L41 41 28824275103741543  l L42 42 28824275104790119  l L43 43 28824275121567334  l L44 44 28824343571560039  l L45 45 28824343572608614  l L46 46 28824343823218279  l L47 47 28825241471383399  l L48 48 28825245262051191  l L49 49 28825245264082790
l L50 50 28825245280860006  l L51 51 28825245514692199  l L52 52 28825245515740774  l L53 53 28825245766350439  l L54 54 28825245766350695  l L55 55 28825305627457399  l L56 56 28825305645283174  l L57 57 28825305895892583  l L58 58 28825309939197543  l L59 59 28825309940246118  l L60 60 28825309955974759  l L61 61 28825310207632999  l L62 62 28825314234164839  l L63 63 28825370320402023  l L64 64 28825370589881958  l L65 65 28825374347978359  l L66 66 28825374349026934  l L67 67 28825374363706999  l L68 68 28825374363711079  l L69 69 28825374364755558  l L70 70 28825374365804134  l L71 71 28825374381532774  l L72 72 28825374615365223  l L73 73 28825374615369319  l L74 74 28825374616413798
l L75 75 28825374868072038  l L76 76 28825374884848998  l L77 77 28825374884849254  l L78 78 28825378390238839  l L79 79 28825378408064614  l L80 80 28825378658674279  l L81 81 28826409450825319  l L82 82 28826474128041574  l L83 83 28826477901866615  l L84 84 28826477919692390  l L85 85 96378273290221414  l L86 86 100601360533579639  l L87 87 100880640512587639  l L88 88 100880640513570679  l L89 89 100880640513636214  l L90 90 100880640513636215  l L91 91 100880640782006135  l L92 92 100880640798783351  l L93 93 100880640798848870  l L94 94 100880704937097079  l L95 95 100880704938080119  l L96 96 100880704938145639  l L97 97 100880704938145654  l L98 98 100880704952956790  l L99 99 100880704953874279
O
"

path_upper_rows 0 "
F 0 0,1  F 1 2;1  F 2 1;1  F 3 2;3  F 4 1;2  F 5 1;3  F 6 0;1  F 7 -2;1  F 8 -1;1  F 9 -1;2  F 10 -1;3  F 11 -3;1  F 12 1,1  F 13 3,1  F 14 -1,1  F 15 -5,1  F 16 -9,1  F 17 8,1  F 18 -7,22,1  F 19 -3,3;-10,6;9,3  F 20 -1,-1;1,3  F 21 0,-2;1,3  F 22 0,2;5,1  F 23 -2;3,1  F 24 0,4;1,2,1
F 25 -1,1;0,2  F 26 -12,-96,90,300,196,60,6;10,-29,27,-363,-275,-36,2;50,174,-68,-76,180,-30,-6;39,153,-109,225,-24,30,-2;9,36,-34,80,-71,12  F 27 1,1,-1,-1;-2,5,4,1  F 28 0,-4;1,2,1  F 29 3;2
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824206115829623:0,0,1 26
B 0 2 1
c 0 0 28824206115829623 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824206384265079:0,0,1 30
B 0 2 1
c 0 0 28824206384265079 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824274835306359:0,0,1 37
B 0 2 1
c 0 0 28824274835306359 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825305627457399:0,0,1 55
B 0 2 1
c 0 0 28825305627457399 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824210427573863:0,0,1 32
B 0 2 1
c 0 0 28824210427573863 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824210696009319:0,0,1 35
B 0 2 1
c 0 0 28824210696009319 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824214722541159:0,0,1 36
B 0 2 1
c 0 0 28824214722541159 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704937097079:0,0,1 94
B 0 2 1
c 0 0 100880704937097079 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704953874279:0,0,1 99
B 0 2 1
c 0 0 100880704953874279 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823248338118519:0,0,1 21
B 0 2 1
c 0 0 28823248338118519 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823248354895719:0,0,1 22
B 0 2 1
c 0 0 28823248354895719 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179635422823:0,0,1 3
B 0 2 1
c 0 0 28823179635422823 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179636471654:0,0,1 6
B 0 2 1
c 0 0 28823179636471654 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825241471383399:0,0,1 47
B 0 2 1
c 0 0 28825241471383399 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825245766350695:0,0,1 54
B 0 2 1
c 0 0 28825245766350695 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825245514692199:0,0,1 51
B 0 2 1
c 0 0 28825245514692199 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825374363706999:0,0,1 67
B 0 2 1
c 0 0 28825374363706999 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824274852083303:0,0,1 38
B 0 2 1
c 0 0 28824274852083303 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824343571560039:0,0,1 44
B 0 2 1
c 0 0 28824343571560039 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825374363711079:0,0,1 68
B 0 2 1
c 0 0 28825374363711079 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824206133655398:0,0,1 27
B 0 2 1
c 0 0 28824206133655398 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824206134703974:0,0,1 28
B 0 2 1
c 0 0 28824206134703974 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824206150432614:0,0,1 29
B 0 2 1
c 0 0 28824206150432614 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825305645283174:0,0,1 56
B 0 2 1
c 0 0 28825305645283174 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825309939197543:0,0,1 58
B 0 2 1
c 0 0 28825309939197543 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825309955974759:0,0,1 60
B 0 2 1
c 0 0 28825309955974759 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825310207632999:0,0,1 61
B 0 2 1
c 0 0 28825310207632999 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825314234164839:0,0,1 62
B 0 2 1
c 0 0 28825314234164839 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825378658674279:0,0,1 80
B 0 2 1
c 0 0 28825378658674279 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28826409450825319:0,0,1 81
B 0 2 1
c 0 0 28826409450825319 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880640512587639:0,0,1 87
B 0 2 1
c 0 0 100880640512587639 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880640513636215:0,0,1 90
B 0 2 1
c 0 0 100880640513636215 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704938080119:0,0,1 95
B 0 2 1
c 0 0 100880704938080119 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704938145639:0,0,1 96
B 0 2 1
c 0 0 100880704938145639 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704938145654:0,0,1 97
B 0 2 1
c 0 0 100880704938145654 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880704952956790:0,0,1 98
B 0 2 1
c 0 0 100880704952956790 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 96378273290221414:0,0,1 85
B 0 2 1
c 0 0 96378273290221414 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823244312635255:0,0,1 13
B 0 2 1
c 0 0 28823244312635255 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179384813414:0,0,1 1
B 0 2 1
c 0 0 28823179384813414 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179401590630:0,0,1 2
B 0 2 1
c 0 0 28823179401590630 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823248606553959:0,0,1 23
B 0 2 1
c 0 0 28823248606553959 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179888129894:0,0,1 8
B 0 2 1
c 0 0 28823179888129894 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179902875239:0,0,1 9
B 0 2 1
c 0 0 28823179902875239 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823184197842535:0,0,1 11
B 0 2 1
c 0 0 28823184197842535 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179636405863:0,0,1 4
B 0 2 1
c 0 0 28823179636405863 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179636471398:0,0,1 5
B 0 2 1
c 0 0 28823179636471398 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823183931438694:0,0,1 10
B 0 2 1
c 0 0 28823183931438694 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825245264082790:0,0,1 49
B 0 2 1
c 0 0 28825245264082790 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825245280860006:0,0,1 50
B 0 2 1
c 0 0 28825245280860006 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825245766350439:0,0,1 53
B 0 2 1
c 0 0 28825245766350439 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825245515740774:0,0,1 52
B 0 2 1
c 0 0 28825245515740774 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825374347978359:0,0,1 65
B 0 2 1
c 0 0 28825374347978359 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824275103741543:0,0,1 41
B 0 2 1
c 0 0 28824275103741543 1 - 1 1
P 8 2 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824275103741543:0,0,-1|28825305895892583:0,0,1|28825370320402023:0,0,-1|28825374615369319:0,0,1;1,0,-1 41;57;63;73
B 0 2 2
c 0 0 28824275103741543 1 - -1 1  c 0 0 28825305895892583 1 - 1 1  c 0 0 28825370320402023 1 - -1 1  c 0 0 28825374615369319 1 - 1,-1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824275104790119:0,0,1 42
B 0 2 1
c 0 0 28824275104790119 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824343823218279:0,0,1 46
B 0 2 1
c 0 0 28824343823218279 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824274853131878:0,0,1 39
B 0 2 1
c 0 0 28824274853131878 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824274869909094:0,0,1 40
B 0 2 1
c 0 0 28824274869909094 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824275121567334:0,0,1 43
B 0 2 1
c 0 0 28824275121567334 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824343572608614:0,0,1 45
B 0 2 1
c 0 0 28824343572608614 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825309940246118:0,0,1 59
B 0 2 1
c 0 0 28825309940246118 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880640513570679:0,0,1 88
B 0 2 1
c 0 0 100880640513570679 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880640782006135:0,0,1 91
B 0 2 1
c 0 0 100880640782006135 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880640513636214:0,0,1 89
B 0 2 1
c 0 0 100880640513636214 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880640798848870:0,0,1 93
B 0 2 1
c 0 0 100880640798848870 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100601360533579639:0,0,1 86
B 0 2 1
c 0 0 100601360533579639 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823244310673270:0,0,1 12
B 0 2 1
c 0 0 28823244310673270 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823244312639334:0,0,1 14
B 0 2 1
c 0 0 28823244312639334 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823244329412454:0,0,1 16
B 0 2 1
c 0 0 28823244329412454 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823252399253350:0,0,1 24
B 0 2 1
c 0 0 28823252399253350 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179888129638:0,0,1 7
B 0 2 1
c 0 0 28823179888129638 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823252650911334:0,0,1 25
B 0 2 1
c 0 0 28823252650911334 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825374615365223:0,0,1 72
B 0 2 1
c 0 0 28825374615365223 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825374349026934:0,0,1 66
B 0 2 1
c 0 0 28825374349026934 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825374364755558:0,0,1 69
B 0 2 1
c 0 0 28825374364755558 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825374365804134:0,0,1 70
B 0 2 1
c 0 0 28825374365804134 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825374381532774:0,0,1 71
B 0 2 1
c 0 0 28825374381532774 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825378408064614:0,0,1 79
B 0 2 1
c 0 0 28825378408064614 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28826477919692390:0,0,1 84
B 0 2 1
c 0 0 28826477919692390 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823244582184551:0,0,1 17
B 0 2 1
c 0 0 28823244582184551 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823244312700774:0,0,1 15
B 0 2 1
c 0 0 28823244312700774 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823244614624870:0,0,1 19
B 0 2 1
c 0 0 28823244614624870 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823244631402086:0,0,1 20
B 0 2 1
c 0 0 28823244631402086 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825374616413798:0,0,1 74
B 0 2 1
c 0 0 28825374616413798 1 - 1 1
P 8 2 1 1 1 1 2
E 0 0 3 1 - 0,0,1 28825370589881958:0,0,-1|28825374616413798:0,0,1|28825374868072038:0,0,-1|28825374884848998:0,0,2|28825374884849254:0,0,1;1,0,-1 64;74;75;76;77
B 0 3 2
c 0 0 28825370589881958 1 - -1 1  c 0 0 28825374616413798 1 - 1 1  c 0 0 28825374868072038 1 - -1 1  c 0 0 28825374884848998 1 - 2 1  c 0 0 28825374884849254 1 - 1,-1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28826474128041574:0,0,1 82
B 0 2 1
c 0 0 28826474128041574 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823244582250086:0,0,1 18
B 0 2 1
c 0 0 28823244582250086 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824210427574135:0,0,1 34
B 0 2 1
c 0 0 28824210427574135 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824210159138679:0,0,1 31
B 0 2 1
c 0 0 28824210159138679 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28824210427573879:0,0,1 33
B 0 2 1
c 0 0 28824210427573879 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28823179382781815:0,0,1 0
B 0 2 1
c 0 0 28823179382781815 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825245262051191:0,0,1 48
B 0 2 1
c 0 0 28825245262051191 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28825378390238839:0,0,1 78
B 0 2 1
c 0 0 28825378390238839 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 28826477901866615:0,0,1 83
B 0 2 1
c 0 0 28826477901866615 1 - 1 1
P 6 1 1 1 1 1 2
E 0 0 2 1 - 0,0,1 100880640798783351:0,0,1 92
B 0 2 1
c 0 0 100880640798783351 1 - 1 1
J 0 100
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

/-- The row 13. -/
theorem side0 : sidesAgree (params 0) (pathRow 13) (row 0).side = true := by decide +kernel

/-- The row 15. -/
theorem side1 : sidesAgree (params 1) (pathRow 15) (row 1).side = true := by decide +kernel

/-- The row 16. -/
theorem side2 : sidesAgree (params 2) (pathRow 16) (row 2).side = true := by decide +kernel

/-- The row 17. -/
theorem side3 : sidesAgree (params 3) (pathRow 17) (row 3).side = true := by decide +kernel

/-- The row 20. -/
theorem side4 : sidesAgree (params 4) (pathRow 20) (row 4).side = true := by decide +kernel

/-- The row 22. -/
theorem side5 : sidesAgree (params 5) (pathRow 22) (row 5).side = true := by decide +kernel

/-- The row 23. -/
theorem side6 : sidesAgree (params 6) (pathRow 23) (row 6).side = true := by decide +kernel

/-- The row 24. -/
theorem side7 : sidesAgree (params 7) (pathRow 24) (row 7).side = true := by decide +kernel

/-- The row 32. -/
theorem side8 : sidesAgree (params 8) (pathRow 32) (row 8).side = true := by decide +kernel

/-- The row 110. -/
theorem side9 : sidesAgree (params 9) (pathRow 110) (row 9).side = true := by decide +kernel

/-- The row 111. -/
theorem side10 : sidesAgree (params 10) (pathRow 111) (row 10).side = true := by decide +kernel

/-- The row 112. -/
theorem side11 : sidesAgree (params 11) (pathRow 112) (row 11).side = true := by decide +kernel

/-- The row 113. -/
theorem side12 : sidesAgree (params 12) (pathRow 113) (row 12).side = true := by decide +kernel

/-- The row 114. -/
theorem side13 : sidesAgree (params 13) (pathRow 114) (row 13).side = true := by decide +kernel

/-- The row 115. -/
theorem side14 : sidesAgree (params 14) (pathRow 115) (row 14).side = true := by decide +kernel

/-- The row 116. -/
theorem side15 : sidesAgree (params 15) (pathRow 116) (row 15).side = true := by decide +kernel

/-- The row 117. -/
theorem side16 : sidesAgree (params 16) (pathRow 117) (row 16).side = true := by decide +kernel

/-- The row 118. -/
theorem side17 : sidesAgree (params 17) (pathRow 118) (row 17).side = true := by decide +kernel

/-- The row 119. -/
theorem side18 : sidesAgree (params 18) (pathRow 119) (row 18).side = true := by decide +kernel

/-- The row 120. -/
theorem side19 : sidesAgree (params 19) (pathRow 120) (row 19).side = true := by decide +kernel

/-- The row 121. -/
theorem side20 : sidesAgree (params 20) (pathRow 121) (row 20).side = true := by decide +kernel

/-- The row 123. -/
theorem side21 : sidesAgree (params 21) (pathRow 123) (row 21).side = true := by decide +kernel

/-- The row 124. -/
theorem side22 : sidesAgree (params 22) (pathRow 124) (row 22).side = true := by decide +kernel

/-- The row 125. -/
theorem side23 : sidesAgree (params 23) (pathRow 125) (row 23).side = true := by decide +kernel

/-- The row 126. -/
theorem side24 : sidesAgree (params 24) (pathRow 126) (row 24).side = true := by decide +kernel

/-- The row 127. -/
theorem side25 : sidesAgree (params 25) (pathRow 127) (row 25).side = true := by decide +kernel

/-- The row 128. -/
theorem side26 : sidesAgree (params 26) (pathRow 128) (row 26).side = true := by decide +kernel

/-- The row 129. -/
theorem side27 : sidesAgree (params 27) (pathRow 129) (row 27).side = true := by decide +kernel

/-- The row 130. -/
theorem side28 : sidesAgree (params 28) (pathRow 130) (row 28).side = true := by decide +kernel

/-- The row 131. -/
theorem side29 : sidesAgree (params 29) (pathRow 131) (row 29).side = true := by decide +kernel

/-- The row 132. -/
theorem side30 : sidesAgree (params 30) (pathRow 132) (row 30).side = true := by decide +kernel

/-- The row 133. -/
theorem side31 : sidesAgree (params 31) (pathRow 133) (row 31).side = true := by decide +kernel

/-- The row 134. -/
theorem side32 : sidesAgree (params 32) (pathRow 134) (row 32).side = true := by decide +kernel

/-- The row 137. -/
theorem side33 : sidesAgree (params 33) (pathRow 137) (row 33).side = true := by decide +kernel

/-- The row 142. -/
theorem side34 : sidesAgree (params 34) (pathRow 142) (row 34).side = true := by decide +kernel

/-- The row 145. -/
theorem side35 : sidesAgree (params 35) (pathRow 145) (row 35).side = true := by decide +kernel

/-- The row 176. -/
theorem side36 : sidesAgree (params 36) (pathRow 176) (row 36).side = true := by decide +kernel

/-- The row 244. -/
theorem side37 : sidesAgree (params 37) (pathRow 244) (row 37).side = true := by decide +kernel

/-- The row 251. -/
theorem side38 : sidesAgree (params 38) (pathRow 251) (row 38).side = true := by decide +kernel

/-- The row 252. -/
theorem side39 : sidesAgree (params 39) (pathRow 252) (row 39).side = true := by decide +kernel

/-- The row 253. -/
theorem side40 : sidesAgree (params 40) (pathRow 253) (row 40).side = true := by decide +kernel

/-- The row 254. -/
theorem side41 : sidesAgree (params 41) (pathRow 254) (row 41).side = true := by decide +kernel

/-- The row 255. -/
theorem side42 : sidesAgree (params 42) (pathRow 255) (row 42).side = true := by decide +kernel

/-- The row 256. -/
theorem side43 : sidesAgree (params 43) (pathRow 256) (row 43).side = true := by decide +kernel

/-- The row 257. -/
theorem side44 : sidesAgree (params 44) (pathRow 257) (row 44).side = true := by decide +kernel

/-- The row 258. -/
theorem side45 : sidesAgree (params 45) (pathRow 258) (row 45).side = true := by decide +kernel

/-- The row 259. -/
theorem side46 : sidesAgree (params 46) (pathRow 259) (row 46).side = true := by decide +kernel

/-- The row 260. -/
theorem side47 : sidesAgree (params 47) (pathRow 260) (row 47).side = true := by decide +kernel

/-- The row 261. -/
theorem side48 : sidesAgree (params 48) (pathRow 261) (row 48).side = true := by decide +kernel

/-- The row 262. -/
theorem side49 : sidesAgree (params 49) (pathRow 262) (row 49).side = true := by decide +kernel

/-- The row 263. -/
theorem side50 : sidesAgree (params 50) (pathRow 263) (row 50).side = true := by decide +kernel

/-- The row 264. -/
theorem side51 : sidesAgree (params 51) (pathRow 264) (row 51).side = true := by decide +kernel

/-- The row 265. -/
theorem side52 : sidesAgree (params 52) (pathRow 265) (row 52).side = true := by decide +kernel

/-- The row 267. -/
theorem side53 : sidesAgree (params 53) (pathRow 267) (row 53).side = true := by decide +kernel

/-- The row 268. -/
theorem side54 : sidesAgree (params 54) (pathRow 268) (row 54).side = true := by decide +kernel

/-- The row 269. -/
theorem side55 : sidesAgree (params 55) (pathRow 269) (row 55).side = true := by decide +kernel

/-- The row 270. -/
theorem side56 : sidesAgree (params 56) (pathRow 270) (row 56).side = true := by decide +kernel

/-- The row 271. -/
theorem side57 : sidesAgree (params 57) (pathRow 271) (row 57).side = true := by decide +kernel

/-- The row 272. -/
theorem side58 : sidesAgree (params 58) (pathRow 272) (row 58).side = true := by decide +kernel

/-- The row 273. -/
theorem side59 : sidesAgree (params 59) (pathRow 273) (row 59).side = true := by decide +kernel

/-- The row 274. -/
theorem side60 : sidesAgree (params 60) (pathRow 274) (row 60).side = true := by decide +kernel

/-- The row 275. -/
theorem side61 : sidesAgree (params 61) (pathRow 275) (row 61).side = true := by decide +kernel

/-- The row 276. -/
theorem side62 : sidesAgree (params 62) (pathRow 276) (row 62).side = true := by decide +kernel

/-- The row 277. -/
theorem side63 : sidesAgree (params 63) (pathRow 277) (row 63).side = true := by decide +kernel

/-- The row 278. -/
theorem side64 : sidesAgree (params 64) (pathRow 278) (row 64).side = true := by decide +kernel

/-- The row 295. -/
theorem side65 : sidesAgree (params 65) (pathRow 295) (row 65).side = true := by decide +kernel

/-- The row 319. -/
theorem side66 : sidesAgree (params 66) (pathRow 319) (row 66).side = true := by decide +kernel

/-- The row 325. -/
theorem side67 : sidesAgree (params 67) (pathRow 325) (row 67).side = true := by decide +kernel

/-- The row 328. -/
theorem side68 : sidesAgree (params 68) (pathRow 328) (row 68).side = true := by decide +kernel

/-- The row 332. -/
theorem side69 : sidesAgree (params 69) (pathRow 332) (row 69).side = true := by decide +kernel

/-- The row 333. -/
theorem side70 : sidesAgree (params 70) (pathRow 333) (row 70).side = true := by decide +kernel

/-- The row 334. -/
theorem side71 : sidesAgree (params 71) (pathRow 334) (row 71).side = true := by decide +kernel

/-- The row 335. -/
theorem side72 : sidesAgree (params 72) (pathRow 335) (row 72).side = true := by decide +kernel

/-- The row 336. -/
theorem side73 : sidesAgree (params 73) (pathRow 336) (row 73).side = true := by decide +kernel

/-- The row 337. -/
theorem side74 : sidesAgree (params 74) (pathRow 337) (row 74).side = true := by decide +kernel

/-- The row 338. -/
theorem side75 : sidesAgree (params 75) (pathRow 338) (row 75).side = true := by decide +kernel

/-- The row 339. -/
theorem side76 : sidesAgree (params 76) (pathRow 339) (row 76).side = true := by decide +kernel

/-- The row 340. -/
theorem side77 : sidesAgree (params 77) (pathRow 340) (row 77).side = true := by decide +kernel

/-- The row 342. -/
theorem side78 : sidesAgree (params 78) (pathRow 342) (row 78).side = true := by decide +kernel

/-- The row 349. -/
theorem side79 : sidesAgree (params 79) (pathRow 349) (row 79).side = true := by decide +kernel

/-- The row 350. -/
theorem side80 : sidesAgree (params 80) (pathRow 350) (row 80).side = true := by decide +kernel

/-- The row 352. -/
theorem side81 : sidesAgree (params 81) (pathRow 352) (row 81).side = true := by decide +kernel

/-- The row 353. -/
theorem side82 : sidesAgree (params 82) (pathRow 353) (row 82).side = true := by decide +kernel

/-- The row 354. -/
theorem side83 : sidesAgree (params 83) (pathRow 354) (row 83).side = true := by decide +kernel

/-- The row 355. -/
theorem side84 : sidesAgree (params 84) (pathRow 355) (row 84).side = true := by decide +kernel

/-- The row 356. -/
theorem side85 : sidesAgree (params 85) (pathRow 356) (row 85).side = true := by decide +kernel

/-- The row 357. -/
theorem side86 : sidesAgree (params 86) (pathRow 357) (row 86).side = true := by decide +kernel

/-- The row 358. -/
theorem side87 : sidesAgree (params 87) (pathRow 358) (row 87).side = true := by decide +kernel

/-- The row 366. -/
theorem side88 : sidesAgree (params 88) (pathRow 366) (row 88).side = true := by decide +kernel

/-- The row 367. -/
theorem side89 : sidesAgree (params 89) (pathRow 367) (row 89).side = true := by decide +kernel

/-- The row 424. -/
theorem side90 : sidesAgree (params 90) (pathRow 424) (row 90).side = true := by decide +kernel

/-- The row 425. -/
theorem side91 : sidesAgree (params 91) (pathRow 425) (row 91).side = true := by decide +kernel

/-- The row 426. -/
theorem side92 : sidesAgree (params 92) (pathRow 426) (row 92).side = true := by decide +kernel

/-- The row 427. -/
theorem side93 : sidesAgree (params 93) (pathRow 427) (row 93).side = true := by decide +kernel

/-- The row 428. -/
theorem side94 : sidesAgree (params 94) (pathRow 428) (row 94).side = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Upper09
