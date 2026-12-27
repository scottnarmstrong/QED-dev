/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone38

/-!
# Classes of faces: tables of the pole orders

For the classes 71 to 71 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP71 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit
  17) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit 33) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 4096)
  (nat_lit 25) (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf))) (nat_lit 4128) (nat_lit 10)
  (.node (.node (.node (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8208) (nat_lit 26)
  .leaf) (nat_lit 65536) (nat_lit 33) (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf)) (nat_lit
  65552) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf) (nat_lit
  65568) (nat_lit 10) .leaf) (nat_lit 65569) (nat_lit 11) (.node .leaf (nat_lit 65792) (nat_lit
  18) .leaf)))) (nat_lit 65793) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  131072) (nat_lit 33) .leaf) (nat_lit 131073) (nat_lit 34) .leaf) (nat_lit 131088) (nat_lit 34)
  (.node .leaf (nat_lit 131089) (nat_lit 35) .leaf)) (nat_lit 131105) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf) (nat_lit 131329) (nat_lit 35) .leaf) (nat_lit
  196608) (nat_lit 33) (.node .leaf (nat_lit 196609) (nat_lit 34) .leaf))) (nat_lit 196624)
  (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 196625) (nat_lit 35) .leaf) (nat_lit
  1048576) (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10) (.node .leaf (nat_lit 1048608)
  (nat_lit 10) .leaf)) (nat_lit 2097152) (nat_lit 41) (.node (.node (.node .leaf (nat_lit 2097168)
  (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777232) (nat_lit 10)
  (.node .leaf (nat_lit 16777248) (nat_lit 10) .leaf))))) (nat_lit 16781312) (nat_lit 26) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 16781328) (nat_lit 11) .leaf) (nat_lit
  16781344) (nat_lit 11) .leaf) (nat_lit 16785408) (nat_lit 26) (.node .leaf (nat_lit 16785424)
  (nat_lit 27) .leaf)) (nat_lit 16785440) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  16789504) (nat_lit 26) .leaf) (nat_lit 16789520) (nat_lit 27) .leaf) (nat_lit 16842752) (nat_lit
  34) (.node .leaf (nat_lit 16842768) (nat_lit 11) .leaf))) (nat_lit 16842784) (nat_lit 11) (.node
  (.node (.node (.node .leaf (nat_lit 16842785) (nat_lit 11) .leaf) (nat_lit 16908288) (nat_lit
  34) .leaf) (nat_lit 16908304) (nat_lit 35) (.node .leaf (nat_lit 16908305) (nat_lit 35) .leaf))
  (nat_lit 16908320) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 16908321) (nat_lit 11)
  .leaf) (nat_lit 16908544) (nat_lit 34) .leaf) (nat_lit 16908545) (nat_lit 35) (.node .leaf
  (nat_lit 16973824) (nat_lit 34) .leaf)))) (nat_lit 16973825) (nat_lit 34) (.node (.node (.node
  (.node (.node .leaf (nat_lit 16973840) (nat_lit 35) .leaf) (nat_lit 16973841) (nat_lit 35)
  .leaf) (nat_lit 17825792) (nat_lit 42) (.node .leaf (nat_lit 17825808) (nat_lit 11) .leaf))
  (nat_lit 17825824) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 18874368) (nat_lit 42)
  .leaf) (nat_lit 18874384) (nat_lit 43) .leaf) (nat_lit 33554432) (nat_lit 49) (.node .leaf
  (nat_lit 33554448) (nat_lit 50) .leaf))) (nat_lit 33558528) (nat_lit 50) (.node (.node (.node
  (.node .leaf (nat_lit 33558544) (nat_lit 51) .leaf) (nat_lit 33558560) (nat_lit 11) .leaf)
  (nat_lit 33562624) (nat_lit 26) (.node .leaf (nat_lit 33562640) (nat_lit 27) .leaf)) (nat_lit
  33562656) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 33566720) (nat_lit 26) .leaf)
  (nat_lit 33566736) (nat_lit 27) .leaf) (nat_lit 33619968) (nat_lit 50) (.node .leaf (nat_lit
  33619984) (nat_lit 51) .leaf)))))) (nat_lit 33620000) (nat_lit 11) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 33624064) (nat_lit 50) .leaf) (nat_lit 33624080) (nat_lit
  51) .leaf) (nat_lit 33624096) (nat_lit 11) (.node .leaf (nat_lit 33685504) (nat_lit 34) .leaf))
  (nat_lit 33685520) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 33685536) (nat_lit 11)
  .leaf) (nat_lit 33685537) (nat_lit 11) .leaf) (nat_lit 33751040) (nat_lit 34) (.node .leaf
  (nat_lit 33751056) (nat_lit 35) .leaf))) (nat_lit 33751057) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 34603008) (nat_lit 50) .leaf) (nat_lit 34603024) (nat_lit 51) .leaf)
  (nat_lit 34603040) (nat_lit 11) (.node .leaf (nat_lit 35651584) (nat_lit 42) .leaf)) (nat_lit
  35651600) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 50335744) (nat_lit 50) .leaf)
  (nat_lit 50339840) (nat_lit 26) .leaf) (nat_lit 50343936) (nat_lit 26) (.node .leaf (nat_lit
  50397184) (nat_lit 50) .leaf)))) (nat_lit 50401280) (nat_lit 50) (.node (.node (.node (.node
  (.node .leaf (nat_lit 50405376) (nat_lit 26) .leaf) (nat_lit 50462720) (nat_lit 34) .leaf)
  (nat_lit 50466816) (nat_lit 34) (.node .leaf (nat_lit 50528256) (nat_lit 34) .leaf)) (nat_lit
  51380224) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 51384320) (nat_lit 50) .leaf)
  (nat_lit 51445760) (nat_lit 50) .leaf) (nat_lit 52428800) (nat_lit 42) (.node .leaf (nat_lit
  268435456) (nat_lit 57) .leaf))) (nat_lit 268435712) (nat_lit 18) (.node (.node (.node (.node
  .leaf (nat_lit 536870912) (nat_lit 57) .leaf) (nat_lit 536871168) (nat_lit 58) .leaf) (nat_lit
  805306368) (nat_lit 57) (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf)) (nat_lit
  8589934592) (nat_lit 65) (.node (.node (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf)
  (nat_lit 68719480832) (nat_lit 26) .leaf) (nat_lit 68719484928) (nat_lit 26) (.node .leaf
  (nat_lit 68719484944) (nat_lit 26) .leaf))))) (nat_lit 68719484960) (nat_lit 10) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 68719489024) (nat_lit 26) .leaf) (nat_lit
  68719489040) (nat_lit 26) .leaf) (nat_lit 68736262144) (nat_lit 26) (.node .leaf (nat_lit
  68736262160) (nat_lit 27) .leaf)) (nat_lit 68736262176) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 68736266240) (nat_lit 26) .leaf) (nat_lit 68736266256) (nat_lit 27) .leaf) (nat_lit
  68753043456) (nat_lit 26) (.node .leaf (nat_lit 68753043472) (nat_lit 27) .leaf))) (nat_lit
  68987912192) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 69256347648) (nat_lit 58)
  .leaf) (nat_lit 69256347904) (nat_lit 58) .leaf) (nat_lit 69524783104) (nat_lit 58) (.node .leaf
  (nat_lit 73014444032) (nat_lit 66) .leaf)) (nat_lit 77309411328) (nat_lit 66) (.node (.node
  (.node .leaf (nat_lit 137438953472) (nat_lit 73) .leaf) (nat_lit 137438957568) (nat_lit 74)
  .leaf) (nat_lit 137438961664) (nat_lit 26) (.node .leaf (nat_lit 137438965760) (nat_lit 26)
  .leaf)))) (nat_lit 137438965776) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit
  137455742976) (nat_lit 26) .leaf) (nat_lit 137455742992) (nat_lit 27) .leaf) (nat_lit
  137707388928) (nat_lit 74) (.node .leaf (nat_lit 137707393024) (nat_lit 74) .leaf)) (nat_lit
  137975824384) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 138244259840) (nat_lit 58) .leaf)
  (nat_lit 141733920768) (nat_lit 74) .leaf) (nat_lit 146028888064) (nat_lit 66) (.node .leaf
  (nat_lit 206158434304) (nat_lit 74) .leaf))) (nat_lit 206158438400) (nat_lit 26) (.node (.node
  (.node (.node .leaf (nat_lit 206158442496) (nat_lit 26) .leaf) (nat_lit 206426865664) (nat_lit
  74) .leaf) (nat_lit 206426869760) (nat_lit 74) (.node .leaf (nat_lit 206426873856) (nat_lit 26)
  .leaf)) (nat_lit 206695301120) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 206695305216)
  (nat_lit 58) .leaf) (nat_lit 206963736576) (nat_lit 58) .leaf) (nat_lit 210453397504) (nat_lit
  74) (.node .leaf (nat_lit 210453401600) (nat_lit 74) .leaf))))))) (nat_lit 210721832960)
  (nat_lit 74) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  210721837056) (nat_lit 74) .leaf) (nat_lit 214748364800) (nat_lit 66) .leaf) (nat_lit
  1099511627776) (nat_lit 81) (.node (.node .leaf (nat_lit 17592186044416) (nat_lit 89) .leaf)
  (nat_lit 17592187092992) (nat_lit 42) .leaf)) (nat_lit 17592188141568) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 17592188141584) (nat_lit 42) .leaf) (nat_lit 17592204918784)
  (nat_lit 42) .leaf) (nat_lit 17592204918800) (nat_lit 43) (.node .leaf (nat_lit 17592454479872)
  (nat_lit 58) .leaf))) (nat_lit 17592722915328) (nat_lit 58) (.node (.node (.node (.node .leaf
  (nat_lit 17592991350784) (nat_lit 58) .leaf) (nat_lit 17661710827520) (nat_lit 58) .leaf)
  (nat_lit 18691697672192) (nat_lit 82) (.node .leaf (nat_lit 35184372088832) (nat_lit 89) .leaf))
  (nat_lit 35184373137408) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 35184374185984)
  (nat_lit 42) .leaf) (nat_lit 35184640524288) (nat_lit 90) .leaf) (nat_lit 35184641572864)
  (nat_lit 90) (.node .leaf (nat_lit 35184908959744) (nat_lit 58) .leaf)))) (nat_lit
  35185177395200) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit 36283883716608)
  (nat_lit 90) .leaf) (nat_lit 281474976710656) (nat_lit 97) .leaf) (nat_lit 281474976776192)
  (nat_lit 34) (.node .leaf (nat_lit 281474976841728) (nat_lit 34) .leaf)) (nat_lit
  281474976907264) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 281474976907265) (nat_lit 34)
  .leaf) (nat_lit 281474976907280) (nat_lit 34) .leaf) (nat_lit 281474976907281) (nat_lit 35)
  (.node .leaf (nat_lit 281474993684480) (nat_lit 34) .leaf))) (nat_lit 281474993684496) (nat_lit
  35) (.node (.node (.node (.node .leaf (nat_lit 281479271677952) (nat_lit 66) .leaf) (nat_lit
  281483566645248) (nat_lit 66) .leaf) (nat_lit 281552286121984) (nat_lit 66) (.node .leaf
  (nat_lit 282574488338432) (nat_lit 82) .leaf)) (nat_lit 562949953421312) (nat_lit 97) (.node
  (.node (.node .leaf (nat_lit 562949953486848) (nat_lit 98) .leaf) (nat_lit 562949953552384)
  (nat_lit 34) .leaf) (nat_lit 562949953617920) (nat_lit 34) (.node .leaf (nat_lit
  562954248388608) (nat_lit 98) .leaf))))) (nat_lit 562954248454144) (nat_lit 98) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 562958543355904) (nat_lit 66) .leaf) (nat_lit
  564049465049088) (nat_lit 98) .leaf) (nat_lit 4503599627370496) (nat_lit 105) (.node .leaf
  (nat_lit 4503599627436032) (nat_lit 34) .leaf)) (nat_lit 4503599627501568) (nat_lit 34) (.node
  (.node (.node .leaf (nat_lit 4503599627501824) (nat_lit 34) .leaf) (nat_lit 4503599627567104)
  (nat_lit 34) .leaf) (nat_lit 4503599644147712) (nat_lit 50) (.node .leaf (nat_lit
  4503599644213248) (nat_lit 35) .leaf))) (nat_lit 4503599644278784) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 4503599644279040) (nat_lit 35) .leaf) (nat_lit 4503599644279041)
  (nat_lit 35) .leaf) (nat_lit 4503599644344320) (nat_lit 35) (.node .leaf (nat_lit
  4503599660924928) (nat_lit 50) .leaf)) (nat_lit 4503599660924944) (nat_lit 50) (.node (.node
  (.node .leaf (nat_lit 4503599660929024) (nat_lit 50) .leaf) (nat_lit 4503599660929040) (nat_lit
  51) .leaf) (nat_lit 4503599660929056) (nat_lit 11) (.node .leaf (nat_lit 4503599660990464)
  (nat_lit 51) .leaf)))) (nat_lit 4503599660990480) (nat_lit 51) (.node (.node (.node (.node
  (.node .leaf (nat_lit 4503599660990496) (nat_lit 11) .leaf) (nat_lit 4503599660994560) (nat_lit
  51) .leaf) (nat_lit 4503599660994576) (nat_lit 51) (.node .leaf (nat_lit 4503599660994592)
  (nat_lit 11) .leaf)) (nat_lit 4503599661056000) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  4503599661056016) (nat_lit 35) .leaf) (nat_lit 4503599661056032) (nat_lit 11) .leaf) (nat_lit
  4503599661056033) (nat_lit 11) (.node .leaf (nat_lit 4503599661121536) (nat_lit 35) .leaf)))
  (nat_lit 4503599661121552) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  4503599661121553) (nat_lit 35) .leaf) (nat_lit 4503599661973504) (nat_lit 50) .leaf) (nat_lit
  4503599661973520) (nat_lit 51) (.node .leaf (nat_lit 4503599661973536) (nat_lit 11) .leaf))
  (nat_lit 4503599677706240) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 4503599677710336)
  (nat_lit 26) .leaf) (nat_lit 4503599677767680) (nat_lit 51) .leaf) (nat_lit 4503599677771776)
  (nat_lit 51) (.node .leaf (nat_lit 4503599677775872) (nat_lit 27) .leaf)))))) (nat_lit
  4503599677833216) (nat_lit 35) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4503599677837312) (nat_lit 35) .leaf) (nat_lit 4503599677898752) (nat_lit 35) .leaf) (nat_lit
  4503599678750720) (nat_lit 50) (.node .leaf (nat_lit 4503599678754816) (nat_lit 50) .leaf))
  (nat_lit 4503599678816256) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 4503599678820352)
  (nat_lit 51) .leaf) (nat_lit 4503599679799296) (nat_lit 42) .leaf) (nat_lit 4503599895805952)
  (nat_lit 58) (.node .leaf (nat_lit 4503599895871744) (nat_lit 19) .leaf))) (nat_lit
  4503600164241408) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 4503600164241664)
  (nat_lit 58) .leaf) (nat_lit 4503600432676864) (nat_lit 58) .leaf) (nat_lit 4503668346847232)
  (nat_lit 74) (.node .leaf (nat_lit 4503668363628544) (nat_lit 27) .leaf)) (nat_lit
  4503668380409856) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 4503668380409872) (nat_lit
  27) .leaf) (nat_lit 4503668380409888) (nat_lit 11) .leaf) (nat_lit 4503668397191168) (nat_lit
  27) (.node .leaf (nat_lit 4503668615282688) (nat_lit 59) .leaf)))) (nat_lit 4503668883718144)
  (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit 4503668883718400) (nat_lit 59)
  .leaf) (nat_lit 4503669152153600) (nat_lit 59) .leaf) (nat_lit 4503737066323968) (nat_lit 74)
  (.node .leaf (nat_lit 4503737066328064) (nat_lit 74) .leaf)) (nat_lit 4503737083109376) (nat_lit
  27) (.node (.node (.node .leaf (nat_lit 4503737099890688) (nat_lit 27) .leaf) (nat_lit
  4503737099890704) (nat_lit 27) .leaf) (nat_lit 4503737334759424) (nat_lit 75) (.node .leaf
  (nat_lit 4503737334763520) (nat_lit 75) .leaf))) (nat_lit 4503737603194880) (nat_lit 59) (.node
  (.node (.node (.node .leaf (nat_lit 4503737871630336) (nat_lit 59) .leaf) (nat_lit
  4503741361291264) (nat_lit 74) .leaf) (nat_lit 4503805785804800) (nat_lit 74) (.node .leaf
  (nat_lit 4503805785808896) (nat_lit 26) .leaf)) (nat_lit 4503805802590208) (nat_lit 27) (.node
  (.node (.node .leaf (nat_lit 4503806054236160) (nat_lit 75) .leaf) (nat_lit 4503806054240256)
  (nat_lit 75) .leaf) (nat_lit 4503806054244352) (nat_lit 27) (.node .leaf (nat_lit
  4503806322671616) (nat_lit 59) .leaf))))) (nat_lit 4503806322675712) (nat_lit 59) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 4503806591107072) (nat_lit 59) .leaf) (nat_lit
  4503810080768000) (nat_lit 74) .leaf) (nat_lit 4503810080772096) (nat_lit 74) (.node .leaf
  (nat_lit 4503810349203456) (nat_lit 75) .leaf)) (nat_lit 4503810349207552) (nat_lit 75) (.node
  (.node (.node .leaf (nat_lit 4503814375735296) (nat_lit 66) .leaf) (nat_lit 4521191813414912)
  (nat_lit 90) .leaf) (nat_lit 4521191831240704) (nat_lit 43) (.node .leaf (nat_lit
  4521191849066496) (nat_lit 43) .leaf))) (nat_lit 4521191849066512) (nat_lit 43) (.node (.node
  (.node (.node .leaf (nat_lit 4521192081850368) (nat_lit 59) .leaf) (nat_lit 4521192350285824)
  (nat_lit 59) .leaf) (nat_lit 4521192618721280) (nat_lit 59) (.node .leaf (nat_lit
  4521261069762560) (nat_lit 59) .leaf)) (nat_lit 4521261338198016) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 4521330057674752) (nat_lit 59) .leaf) (nat_lit 4538783999459328) (nat_lit
  90) .leaf) (nat_lit 4538784000507904) (nat_lit 90) (.node .leaf (nat_lit 4538784018333696)
  (nat_lit 43) .leaf)))) (nat_lit 4538784267894784) (nat_lit 91) (.node (.node (.node (.node
  (.node .leaf (nat_lit 4538784268943360) (nat_lit 91) .leaf) (nat_lit 4538784536330240) (nat_lit
  59) .leaf) (nat_lit 4538784804765696) (nat_lit 59) (.node .leaf (nat_lit 4538853524242432)
  (nat_lit 59) .leaf)) (nat_lit 4539883511087104) (nat_lit 90) (.node (.node (.node .leaf (nat_lit
  4785074604081152) (nat_lit 98) .leaf) (nat_lit 4785074604146688) (nat_lit 35) .leaf) (nat_lit
  4785074604212224) (nat_lit 35) (.node .leaf (nat_lit 4785074604277760) (nat_lit 35) .leaf)))
  (nat_lit 4785074620989440) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  4785074621054976) (nat_lit 35) .leaf) (nat_lit 4785074637832192) (nat_lit 35) .leaf) (nat_lit
  4785074637832208) (nat_lit 35) (.node .leaf (nat_lit 4785147618525184) (nat_lit 67) .leaf))
  (nat_lit 4785220632969216) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 4803766301753344)
  (nat_lit 83) .leaf) (nat_lit 5066549580791808) (nat_lit 98) .leaf) (nat_lit 5066549580857344)
  (nat_lit 99) (.node .leaf (nat_lit 5066549580922880) (nat_lit 35) .leaf)))))))) (nat_lit
  5066549580988416) (nat_lit 35) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 5066549597765632) (nat_lit 35) .leaf) (nat_lit 5066553875759104) (nat_lit 98)
  .leaf) (nat_lit 5066553875824640) (nat_lit 99) (.node (.node .leaf (nat_lit 5066626890203136)
  (nat_lit 67) .leaf) (nat_lit 5067649092419584) (nat_lit 98) .leaf)) (nat_lit 9007199254740992)
  (nat_lit 105) (.node (.node (.node .leaf (nat_lit 9007199254806528) (nat_lit 106) .leaf)
  (nat_lit 9007199254872064) (nat_lit 34) .leaf) (nat_lit 9007199271518208) (nat_lit 106) (.node
  .leaf (nat_lit 9007199271583744) (nat_lit 107) .leaf))) (nat_lit 9007199271649280) (nat_lit 35)
  (.node (.node (.node (.node .leaf (nat_lit 9007199271714816) (nat_lit 35) .leaf) (nat_lit
  9007199288295424) (nat_lit 50) .leaf) (nat_lit 9007199288360960) (nat_lit 51) (.node .leaf
  (nat_lit 9007199288426496) (nat_lit 35) .leaf)) (nat_lit 9007199288492032) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 9007199305076736) (nat_lit 50) .leaf) (nat_lit 9007199305138176)
  (nat_lit 51) .leaf) (nat_lit 9007199305142272) (nat_lit 51) (.node .leaf (nat_lit
  9007199305203712) (nat_lit 35) .leaf)))) (nat_lit 9007199305207808) (nat_lit 35) (.node (.node
  (.node (.node (.node .leaf (nat_lit 9007199305269248) (nat_lit 35) .leaf) (nat_lit
  9007199306121216) (nat_lit 50) .leaf) (nat_lit 9007199306125312) (nat_lit 50) (.node .leaf
  (nat_lit 9007199306186752) (nat_lit 51) .leaf)) (nat_lit 9007199306190848) (nat_lit 51) (.node
  (.node (.node .leaf (nat_lit 9007199523176448) (nat_lit 106) .leaf) (nat_lit 9007199523241984)
  (nat_lit 106) .leaf) (nat_lit 9007199539953664) (nat_lit 106) (.node .leaf (nat_lit
  9007199540019200) (nat_lit 107) .leaf))) (nat_lit 9007199791611904) (nat_lit 58) (.node (.node
  (.node (.node .leaf (nat_lit 9007267974217728) (nat_lit 106) .leaf) (nat_lit 9007267974283264)
  (nat_lit 106) .leaf) (nat_lit 9007267990994944) (nat_lit 106) (.node .leaf (nat_lit
  9007267991060480) (nat_lit 107) .leaf)) (nat_lit 9007268007776256) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 9007268007841792) (nat_lit 51) .leaf) (nat_lit 9007268024557568) (nat_lit
  27) .leaf) (nat_lit 9007268024623104) (nat_lit 27) (.node .leaf (nat_lit 9007268242653184)
  (nat_lit 107) .leaf))))) (nat_lit 9007268242718720) (nat_lit 107) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 9007268259430400) (nat_lit 107) .leaf) (nat_lit 9007268259495936)
  (nat_lit 107) .leaf) (nat_lit 9007268511088640) (nat_lit 59) (.node .leaf (nat_lit
  9007268779524096) (nat_lit 59) .leaf)) (nat_lit 9007336693694464) (nat_lit 74) (.node (.node
  (.node .leaf (nat_lit 9007336710475776) (nat_lit 75) .leaf) (nat_lit 9007336727257088) (nat_lit
  27) .leaf) (nat_lit 9007336744038400) (nat_lit 27) (.node .leaf (nat_lit 9007336962129920)
  (nat_lit 75) .leaf))) (nat_lit 9007336978911232) (nat_lit 75) (.node (.node (.node (.node .leaf
  (nat_lit 9007337230565376) (nat_lit 59) .leaf) (nat_lit 9007337499000832) (nat_lit 59) .leaf)
  (nat_lit 9007405413175296) (nat_lit 74) (.node .leaf (nat_lit 9007405429956608) (nat_lit 27)
  .leaf)) (nat_lit 9007405446737920) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  9007405681606656) (nat_lit 75) .leaf) (nat_lit 9007405681610752) (nat_lit 75) .leaf) (nat_lit
  9007405698392064) (nat_lit 27) (.node .leaf (nat_lit 9007405950042112) (nat_lit 59) .leaf))))
  (nat_lit 9007405950046208) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  9007406218477568) (nat_lit 59) .leaf) (nat_lit 9007409708138496) (nat_lit 74) .leaf) (nat_lit
  9007409708142592) (nat_lit 74) (.node .leaf (nat_lit 9007409976573952) (nat_lit 75) .leaf))
  (nat_lit 9007409976578048) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 9024791440785408)
  (nat_lit 106) .leaf) (nat_lit 9024791457562624) (nat_lit 106) .leaf) (nat_lit 9024791475388416)
  (nat_lit 51) (.node .leaf (nat_lit 9024791493214208) (nat_lit 43) .leaf))) (nat_lit
  9024791709220864) (nat_lit 107) (.node (.node (.node (.node .leaf (nat_lit 9024791725998080)
  (nat_lit 107) .leaf) (nat_lit 9024791977656320) (nat_lit 59) .leaf) (nat_lit 9024792246091776)
  (nat_lit 59) (.node .leaf (nat_lit 9024860428697600) (nat_lit 107) .leaf)) (nat_lit
  9024860445474816) (nat_lit 107) (.node (.node (.node .leaf (nat_lit 9024860697133056) (nat_lit
  59) .leaf) (nat_lit 9024860965568512) (nat_lit 59) .leaf) (nat_lit 9024929416609792) (nat_lit
  59) (.node .leaf (nat_lit 9024929685045248) (nat_lit 59) .leaf)))))) (nat_lit 9024998404521984)
  (nat_lit 59) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 9042383626829824)
  (nat_lit 90) .leaf) (nat_lit 9042383644655616) (nat_lit 91) .leaf) (nat_lit 9042383662481408)
  (nat_lit 43) (.node .leaf (nat_lit 9042383895265280) (nat_lit 91) .leaf)) (nat_lit
  9042383913091072) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 9042384163700736) (nat_lit
  59) .leaf) (nat_lit 9042384432136192) (nat_lit 59) .leaf) (nat_lit 9042452883177472) (nat_lit
  59) (.node .leaf (nat_lit 9042453151612928) (nat_lit 59) .leaf))) (nat_lit 9042521871089664)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 9288674231451648) (nat_lit 106) .leaf)
  (nat_lit 9288674231517184) (nat_lit 107) .leaf) (nat_lit 9288674231582720) (nat_lit 35) (.node
  .leaf (nat_lit 9288674231648256) (nat_lit 35) .leaf)) (nat_lit 9288674248294400) (nat_lit 107)
  (.node (.node (.node .leaf (nat_lit 9288674248359936) (nat_lit 35) .leaf) (nat_lit
  9288674248425472) (nat_lit 35) .leaf) (nat_lit 9288674265137152) (nat_lit 35) (.node .leaf
  (nat_lit 9288674265202688) (nat_lit 35) .leaf)))) (nat_lit 9288674281979904) (nat_lit 35) (.node
  (.node (.node (.node (.node .leaf (nat_lit 9288742950928384) (nat_lit 106) .leaf) (nat_lit
  9288742950993920) (nat_lit 107) .leaf) (nat_lit 9288742967771136) (nat_lit 107) (.node .leaf
  (nat_lit 9288815965372416) (nat_lit 75) .leaf)) (nat_lit 9288888979816448) (nat_lit 67) (.node
  (.node (.node .leaf (nat_lit 9306266417496064) (nat_lit 106) .leaf) (nat_lit 9324958115168256)
  (nat_lit 91) .leaf) (nat_lit 9570149208162304) (nat_lit 98) (.node .leaf (nat_lit
  9570149208227840) (nat_lit 99) .leaf))) (nat_lit 9570149208293376) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 9570149208358912) (nat_lit 35) .leaf) (nat_lit 9570149225070592)
  (nat_lit 35) .leaf) (nat_lit 9570149225136128) (nat_lit 35) (.node .leaf (nat_lit
  9570149241913344) (nat_lit 35) .leaf)) (nat_lit 9570222222606336) (nat_lit 99) (.node (.node
  (.node .leaf (nat_lit 9570222222671872) (nat_lit 99) .leaf) (nat_lit 9570295237050368) (nat_lit
  67) .leaf) (nat_lit 9588840905834496) (nat_lit 99) (.node .leaf (nat_lit 13510798882177024)
  (nat_lit 106) .leaf))))) (nat_lit 13510798898888704) (nat_lit 106) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 13510798898954240) (nat_lit 107) .leaf) (nat_lit 13510798899019776)
  (nat_lit 35) .leaf) (nat_lit 13510798915665920) (nat_lit 50) (.node .leaf (nat_lit
  13510798915731456) (nat_lit 51) .leaf)) (nat_lit 13510798915796992) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 13510798915862528) (nat_lit 35) .leaf) (nat_lit 13510798932508672)
  (nat_lit 51) .leaf) (nat_lit 13510798932574208) (nat_lit 35) (.node .leaf (nat_lit
  13510798932639744) (nat_lit 35) .leaf))) (nat_lit 13510799150546944) (nat_lit 106) (.node (.node
  (.node (.node .leaf (nat_lit 13510799150612480) (nat_lit 106) .leaf) (nat_lit 13510799167324160)
  (nat_lit 106) .leaf) (nat_lit 13510799167389696) (nat_lit 107) (.node .leaf (nat_lit
  13510799167455232) (nat_lit 35) .leaf)) (nat_lit 13510799184166912) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 13510799184232448) (nat_lit 35) .leaf) (nat_lit 13510867601588224)
  (nat_lit 106) .leaf) (nat_lit 13510867601653760) (nat_lit 106) (.node .leaf (nat_lit
  13510867618365440) (nat_lit 106) .leaf)))) (nat_lit 13510867618430976) (nat_lit 107) (.node
  (.node (.node (.node (.node .leaf (nat_lit 13510867635142656) (nat_lit 50) .leaf) (nat_lit
  13510867635208192) (nat_lit 51) .leaf) (nat_lit 13510867635273728) (nat_lit 35) (.node .leaf
  (nat_lit 13510867651923968) (nat_lit 51) .leaf)) (nat_lit 13510867651989504) (nat_lit 51) (.node
  (.node (.node .leaf (nat_lit 13510867652055040) (nat_lit 35) .leaf) (nat_lit 13510867870023680)
  (nat_lit 107) .leaf) (nat_lit 13510867870089216) (nat_lit 107) (.node .leaf (nat_lit
  13510867886800896) (nat_lit 107) .leaf))) (nat_lit 13510867886866432) (nat_lit 107) (.node
  (.node (.node (.node .leaf (nat_lit 13510867886931968) (nat_lit 35) .leaf) (nat_lit
  13510867903643648) (nat_lit 51) .leaf) (nat_lit 13510867903709184) (nat_lit 35) (.node .leaf
  (nat_lit 13510868138459136) (nat_lit 59) .leaf)) (nat_lit 13510868138524672) (nat_lit 59) (.node
  (.node (.node .leaf (nat_lit 13510868155301888) (nat_lit 59) .leaf) (nat_lit 13510936321064960)
  (nat_lit 74) .leaf) (nat_lit 13510936337842176) (nat_lit 74) (.node .leaf (nat_lit
  13510936337907712) (nat_lit 75) .leaf))))))) (nat_lit 13510936354623488) (nat_lit 51) (.node
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 13510936354689024) (nat_lit 51)
  .leaf) (nat_lit 13510936371404800) (nat_lit 27) .leaf) (nat_lit 13510936371470336) (nat_lit 27)
  (.node .leaf (nat_lit 13510936589500416) (nat_lit 75) .leaf)) (nat_lit 13510936589565952)
  (nat_lit 75) (.node (.node (.node .leaf (nat_lit 13510936606277632) (nat_lit 75) .leaf) (nat_lit
  13510936606343168) (nat_lit 75) .leaf) (nat_lit 13510936623058944) (nat_lit 51) (.node .leaf
  (nat_lit 13510936623124480) (nat_lit 51) .leaf))) (nat_lit 13510936857935872) (nat_lit 59)
  (.node (.node (.node (.node .leaf (nat_lit 13510936858001408) (nat_lit 59) .leaf) (nat_lit
  13510936874713088) (nat_lit 59) .leaf) (nat_lit 13510936874778624) (nat_lit 59) (.node .leaf
  (nat_lit 13510937126371328) (nat_lit 59) .leaf)) (nat_lit 13511005057323008) (nat_lit 75) (.node
  (.node (.node .leaf (nat_lit 13511005074104320) (nat_lit 27) .leaf) (nat_lit 13511005090885632)
  (nat_lit 27) .leaf) (nat_lit 13511005308977152) (nat_lit 75) (.node .leaf (nat_lit
  13511005325758464) (nat_lit 75) .leaf)))) (nat_lit 13511005342539776) (nat_lit 27) (.node (.node
  (.node (.node (.node .leaf (nat_lit 13511005577412608) (nat_lit 59) .leaf) (nat_lit
  13511005594193920) (nat_lit 59) .leaf) (nat_lit 13511005845848064) (nat_lit 59) (.node .leaf
  (nat_lit 13528391068155904) (nat_lit 106) .leaf)) (nat_lit 13528391084933120) (nat_lit 106)
  (.node (.node (.node .leaf (nat_lit 13528391084998656) (nat_lit 107) .leaf) (nat_lit
  13528391101710336) (nat_lit 50) .leaf) (nat_lit 13528391101775872) (nat_lit 51) (.node .leaf
  (nat_lit 13528391119536128) (nat_lit 51) .leaf))) (nat_lit 13528391119601664) (nat_lit 51)
  (.node (.node (.node (.node .leaf (nat_lit 13528391336591360) (nat_lit 107) .leaf) (nat_lit
  13528391336656896) (nat_lit 107) .leaf) (nat_lit 13528391353368576) (nat_lit 107) (.node .leaf
  (nat_lit 13528391353434112) (nat_lit 107) .leaf)) (nat_lit 13528391370211328) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 13528391605026816) (nat_lit 59) .leaf) (nat_lit
  13528391605092352) (nat_lit 59) .leaf) (nat_lit 13528391621869568) (nat_lit 59) (.node .leaf
  (nat_lit 13528459787632640) (nat_lit 106) .leaf))))) (nat_lit 13528459804409856) (nat_lit 106)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 13528459821187072) (nat_lit 50) .leaf)
  (nat_lit 13528459839016960) (nat_lit 51) .leaf) (nat_lit 13528459839082496) (nat_lit 51) (.node
  .leaf (nat_lit 13528460056068096) (nat_lit 107) .leaf)) (nat_lit 13528460072845312) (nat_lit
  107) (.node (.node (.node .leaf (nat_lit 13528460089622528) (nat_lit 51) .leaf) (nat_lit
  13528460089688064) (nat_lit 51) .leaf) (nat_lit 13528460324503552) (nat_lit 59) (.node .leaf
  (nat_lit 13528460341280768) (nat_lit 59) .leaf))) (nat_lit 13528460341346304) (nat_lit 59)
  (.node (.node (.node (.node .leaf (nat_lit 13528460592939008) (nat_lit 59) .leaf) (nat_lit
  13528528775544832) (nat_lit 75) .leaf) (nat_lit 13528528792322048) (nat_lit 75) (.node .leaf
  (nat_lit 13528528809103360) (nat_lit 51) .leaf)) (nat_lit 13528529043980288) (nat_lit 59) (.node
  (.node (.node .leaf (nat_lit 13528529060757504) (nat_lit 59) .leaf) (nat_lit 13528529312415744)
  (nat_lit 59) .leaf) (nat_lit 13528597763457024) (nat_lit 59) (.node .leaf (nat_lit
  13528597780238336) (nat_lit 59) .leaf)))) (nat_lit 13528598031892480) (nat_lit 59) (.node (.node
  (.node (.node (.node .leaf (nat_lit 13545983270977536) (nat_lit 90) .leaf) (nat_lit
  13545983288803328) (nat_lit 51) .leaf) (nat_lit 13545983306629120) (nat_lit 43) (.node .leaf
  (nat_lit 13545983522635776) (nat_lit 91) .leaf)) (nat_lit 13545983539412992) (nat_lit 91) (.node
  (.node (.node .leaf (nat_lit 13545983557238784) (nat_lit 51) .leaf) (nat_lit 13545983791071232)
  (nat_lit 59) .leaf) (nat_lit 13545983807848448) (nat_lit 59) (.node .leaf (nat_lit
  13545984059506688) (nat_lit 59) .leaf))) (nat_lit 13546052242112512) (nat_lit 91) (.node (.node
  (.node (.node .leaf (nat_lit 13546052258889728) (nat_lit 91) .leaf) (nat_lit 13546052276715520)
  (nat_lit 51) .leaf) (nat_lit 13546052510547968) (nat_lit 59) (.node .leaf (nat_lit
  13546052527325184) (nat_lit 59) .leaf)) (nat_lit 13546052778983424) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 13546121230024704) (nat_lit 59) .leaf) (nat_lit 13546121246801920)
  (nat_lit 59) .leaf) (nat_lit 13546121498460160) (nat_lit 59) (.node .leaf (nat_lit
  13546190217936896) (nat_lit 59) .leaf)))))) (nat_lit 13792273858822144) (nat_lit 106) (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 13792273858887680) (nat_lit 107) .leaf)
  (nat_lit 13792273858953216) (nat_lit 35) .leaf) (nat_lit 13792273875599360) (nat_lit 106) (.node
  .leaf (nat_lit 13792273875664896) (nat_lit 107) .leaf)) (nat_lit 13792273875730432) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 13792273875795968) (nat_lit 35) .leaf) (nat_lit
  13792273892442112) (nat_lit 51) .leaf) (nat_lit 13792273892507648) (nat_lit 35) (.node .leaf
  (nat_lit 13792273892573184) (nat_lit 35) .leaf))) (nat_lit 13792273909284864) (nat_lit 35)
  (.node (.node (.node (.node .leaf (nat_lit 13792273909350400) (nat_lit 35) .leaf) (nat_lit
  13792274127323136) (nat_lit 107) .leaf) (nat_lit 13792274127388672) (nat_lit 35) (.node .leaf
  (nat_lit 13792342578298880) (nat_lit 106) .leaf)) (nat_lit 13792342578364416) (nat_lit 107)
  (.node (.node (.node .leaf (nat_lit 13792342595076096) (nat_lit 106) .leaf) (nat_lit
  13792342595141632) (nat_lit 107) .leaf) (nat_lit 13792342595207168) (nat_lit 35) (.node .leaf
  (nat_lit 13792342611918848) (nat_lit 51) .leaf)))) (nat_lit 13792342611984384) (nat_lit 35)
  (.node (.node (.node (.node (.node .leaf (nat_lit 13792342628765696) (nat_lit 35) .leaf)
  (nat_lit 13792342846734336) (nat_lit 107) .leaf) (nat_lit 13792342846799872) (nat_lit 107)
  (.node .leaf (nat_lit 13792342846865408) (nat_lit 35) .leaf)) (nat_lit 13792342863642624)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 13792411297775616) (nat_lit 74) .leaf) (nat_lit
  13792411314552832) (nat_lit 74) .leaf) (nat_lit 13792411314618368) (nat_lit 75) (.node .leaf
  (nat_lit 13792411331399680) (nat_lit 51) .leaf))) (nat_lit 13792411566211072) (nat_lit 75)
  (.node (.node (.node (.node .leaf (nat_lit 13792411566276608) (nat_lit 75) .leaf) (nat_lit
  13792411583053824) (nat_lit 75) .leaf) (nat_lit 13792484312219648) (nat_lit 75) (.node .leaf
  (nat_lit 13792484329000960) (nat_lit 75) .leaf)) (nat_lit 13792484580655104) (nat_lit 75) (.node
  (.node (.node .leaf (nat_lit 13792484597436416) (nat_lit 75) .leaf) (nat_lit 13809866044866560)
  (nat_lit 106) .leaf) (nat_lit 13809866044932096) (nat_lit 107) (.node .leaf (nat_lit
  13809866061643776) (nat_lit 106) .leaf))))) (nat_lit 13809866061709312) (nat_lit 107) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 13809866078486528) (nat_lit 51) .leaf)
  (nat_lit 13809866313302016) (nat_lit 107) .leaf) (nat_lit 13809866313367552) (nat_lit 107)
  (.node .leaf (nat_lit 13809934764343296) (nat_lit 106) .leaf)) (nat_lit 13809934781120512)
  (nat_lit 106) (.node (.node (.node .leaf (nat_lit 13809934797963264) (nat_lit 51) .leaf)
  (nat_lit 13809935032778752) (nat_lit 107) .leaf) (nat_lit 13809935049621504) (nat_lit 107)
  (.node .leaf (nat_lit 13810003752255488) (nat_lit 75) .leaf))) (nat_lit 13810003769032704)
  (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit 13827458247688192) (nat_lit 90) .leaf)
  (nat_lit 13827458499346432) (nat_lit 91) .leaf) (nat_lit 13827527218823168) (nat_lit 91) (.node
  .leaf (nat_lit 13827527235600384) (nat_lit 91) .leaf)) (nat_lit 14073748835598336) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 14073748835663872) (nat_lit 35) .leaf) (nat_lit
  14073748835729408) (nat_lit 35) .leaf) (nat_lit 14073748852375552) (nat_lit 99) (.node .leaf
  (nat_lit 14073748852441088) (nat_lit 35) .leaf)))) (nat_lit 14073748852506624) (nat_lit 35)
  (.node (.node (.node (.node (.node .leaf (nat_lit 14073748869218304) (nat_lit 35) .leaf)
  (nat_lit 14073748869283840) (nat_lit 35) .leaf) (nat_lit 14073748886061056) (nat_lit 35) (.node
  .leaf (nat_lit 14073817555009536) (nat_lit 98) .leaf)) (nat_lit 14073817555075072) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 14073817555140608) (nat_lit 35) .leaf) (nat_lit
  14073817571852288) (nat_lit 99) .leaf) (nat_lit 14073817571917824) (nat_lit 35) (.node .leaf
  (nat_lit 14073817588695040) (nat_lit 35) .leaf))) (nat_lit 14073890569453568) (nat_lit 75)
  (.node (.node (.node (.node .leaf (nat_lit 14073890569519104) (nat_lit 75) .leaf) (nat_lit
  14073890586296320) (nat_lit 75) .leaf) (nat_lit 14073963583897600) (nat_lit 67) (.node .leaf
  (nat_lit 14091341021577216) (nat_lit 98) .leaf)) (nat_lit 14091341021642752) (nat_lit 99) (.node
  (.node (.node .leaf (nat_lit 14091341038419968) (nat_lit 99) .leaf) (nat_lit 14091409741053952)
  (nat_lit 98) .leaf) (nat_lit 14091409757896704) (nat_lit 99) (.node .leaf (nat_lit
  14110032719249408) (nat_lit 91) .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ71 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit
  83076749736557242056487941267521536) (nat_lit 56) .leaf) (nat_lit
  83076749736557242056487941267521552) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487941267525632) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056487941267525648) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941267587072) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267587088) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267587089) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267652608) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056487941267652609) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056487941267652624) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267652625) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267652865) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267718144) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056487941267718145) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941268570112) (nat_lit 57) (.node (.node .leaf (nat_lit
  83076749736557242056487941268570128) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941284298752) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056487941284298768) (nat_lit 58) .leaf)))) (nat_lit
  83076749736557242056487941284302848) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242056487941284302864) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941284302880) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941284306944) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941284306960) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941284364288) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941284364304) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941284364320) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941284364321) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242056487941284368384) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941284368400) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941284368416) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941284368417) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941284429824) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941284429840) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941284429841) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941284429857) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941284430081) (nat_lit 59) .leaf))))) (nat_lit
  83076749736557242056487941284495360) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242056487941284495361) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941284495376) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941284495377) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941285347328) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941285347344) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941285347360) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941286395904) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941286395920) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242056487941301084160) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941301084176) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941301088272) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941301145600) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941301145616) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941301149696) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941301149712) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941301149728) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941301207040) (nat_lit 58) .leaf)))) (nat_lit
  83076749736557242056487941301207056) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242056487941301211136) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941301211152) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941301211168) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941301211169) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941301272576) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941301272592) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941301272593) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941302128640) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056487941302128656) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941302190080) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941302190096) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941302194192) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941302194208) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941303173120) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941303173136) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941535956992) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056487941536022784) (nat_lit 58) .leaf)))))) (nat_lit
  83076749736557242056487941536022785) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 83076749736557242056487941804392448) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487941804392704) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487942072827904) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056487945562488832) (nat_lit 57) .leaf)) (nat_lit
  83076749736557242056488009986998272) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  83076749736557242056488009987002368) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488009987006464) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488009987006480) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488010003783680) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056488010003783696) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056488010003783712) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056488010003787776) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488010003787792) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056488010020564992) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056488010020565008) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056488010255433728) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488010255437824) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488010523869184) (nat_lit 58) .leaf)))) (nat_lit
  83076749736557242056488010523869440) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242056488010792304640) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488014281965568) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488018576932864) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488078706483200) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056488078706487296) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056488078706487312) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488078723264512) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488078723264528) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242056488078974914560) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056488078974918656) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488079243345920) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488079243350016) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488079511781376) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056488083001446400) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056488083269877760) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488083269881856) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488087296409600) (nat_lit 58) .leaf))))) (nat_lit
  83076749736557242056488147694399488) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242056488147962830848) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488148231262208) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488151989362688) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488152257794048) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056488156284325888) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056489040779149312) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056505533453565952) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056505533454614528) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056505533455663104) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056505533455663120) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056505533472440320) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056505533472440336) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056505533722001408) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056505533723049984) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056505533990436864) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056505534258872320) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056505602978349056) (nat_lit 58) .leaf)))) (nat_lit
  83076749736557242056506632965193728) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242056523125909094400) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056523125910142976) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056523126176481280) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056523126177529856) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056523126444916736) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056524225419673600) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769416244232192) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242056769416244297728) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056769416244363264) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056769416244428800) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769416244428801) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769416244428817) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056769416261206016) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056769416261206032) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056769420539199488) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769420539265024) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056769424834166784) (nat_lit 58) .leaf))))))) (nat_lit
  83076749736557242056769493553643520) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 83076749736557242056770515755859968) (nat_lit 58) .leaf) (nat_lit
  83076749736557242057050891221073920) (nat_lit 58) .leaf) (nat_lit
  83076749736557242057050891221139456) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242057050895515975680) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242057050895516041216) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242057050899810942976) (nat_lit 58) .leaf) (nat_lit
  83076749736557242057051990732636160) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991540894892032) (nat_lit 57) (.node .leaf (nat_lit
  83076749736557242060991540894957568) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242060991540895023104) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242060991540911669248) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991540911734784) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540911800320) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540911865856) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991540928516096) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991540928516112) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540928577536) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540928577552) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242060991540928581632) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242060991540928581648) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540928581664) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540928581665) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540928643072) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991540928643088) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991540928643089) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540929499136) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242060991540929499152) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242060991540929560576) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242060991540929560592) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540929564672) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540929564688) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540929564704) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991540945362944) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991540945424384) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991540946345984) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991540946407424) (nat_lit 59) .leaf))))) (nat_lit
  83076749736557242060991540947390464) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242060991541163327488) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991541163393024) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991541163458816) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991541180104704) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242060991541180170240) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991541180236032) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991541180236033) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991541431762944) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242060991541431828736) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242060991609614368768) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991609614434304) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991609631150080) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991609631215616) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991609647931392) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991609647931408) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991609647996928) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991609647996944) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242060991609647996960) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242060991609664778240) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991609882804224) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991609882869760) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991609899585536) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991609899651072) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991610151239680) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991610151305472) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991610419675136) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242060991678350630912) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242060991678367412224) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991678367412240) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991678602285056) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991678619066368) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991678870716416) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991678870720512) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991679139151872) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991682628816896) (nat_lit 58) .leaf)))))) (nat_lit
  83076749736557242060991682897248256) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 83076749736557242060991682897252352) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991747338547200) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991747590201344) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991747858632704) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991751616733184) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242060991751885164544) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991751885168640) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991755911696384) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061009133080936448) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242061009133098762240) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242061009133116588032) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061009133116588048) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061009133349371904) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061009133367197696) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061009133617807360) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061009133886242816) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061009202337284096) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061009202605719552) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242061009271325196288) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242061026725536464896) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061026725554290688) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061026725803851776) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061026725804900352) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061026726072287232) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061026794791763968) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061027825047044096) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061273015871602688) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242061273015871668224) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242061273015871733760) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061273015871799296) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061273015888510976) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061273015888576512) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061273015905353728) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061273015905353744) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061273088886046720) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061273088886112256) (nat_lit 59) .leaf))))) (nat_lit
  83076749736557242061273161900490752) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242061291707569274880) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061554490848444416) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061554490848509952) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061554490865287168) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061554495143346176) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061554495143411712) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061554568157790208) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061555590360006656) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065495140555948032) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242065495140556013568) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495140572794880) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495140573777920) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495140807606272) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495140824383488) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065495209275363328) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495209275428864) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495209292210176) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242065495209293193216) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242065495209293258752) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495209527017472) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495209527083008) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495209543798784) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495209543864320) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065495209778675712) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495209795452928) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495277994844160) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065495278011625472) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242065495278246432768) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495278246498304) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495278263214080) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495278263279616) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495278498086912) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065495278498152448) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495278514868224) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495278514933760) (nat_lit 59) .leaf)))))))) (nat_lit
  83076749736557242065495278766522368) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 83076749736557242065495346982694912) (nat_lit 59) .leaf)
  (nat_lit 83076749736557242065495347234349056) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065495347486003200) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065495351260880896) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065495351512535040) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242065495351529316352) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512732742975488) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512732760805376) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065512732993585152) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065512733011410944) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242065512733245243392) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512733262020608) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512801712996352) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065512801730826240) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065512801730891776) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065512801964654592) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512801981431808) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065512801981497344) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242065512802233090048) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242065512870684131328) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512870700912640) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065512870952566784) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065512939672047616) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065530325180612608) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065530325198438400) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065530325431222272) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065530325449048064) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065530325699657728) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242065530394150699008) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065530394168524800) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065530394419134464) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065530463138611200) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065776615515881472) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065776615515947008) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776615532658688) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065776615532724224) (nat_lit 59) .leaf))))) (nat_lit
  83076749736557242065776615549505536) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242065776615767539712) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776684235292672) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776684235358208) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065776684252139520) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065776684486950912) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065776684487016448) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776684503793664) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065776757249740800) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242065776757501329408) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242065776757501394944) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776757518176256) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065776830515777536) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065794207701860352) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242065794207953518592) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242065794276672929792) (nat_lit 59) .leaf) (nat_lit
  83076749736557242065794276689772544) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242065812899651125248) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242066058090475814912) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242066058090475880448) (nat_lit 59) .leaf) (nat_lit
  83076749736557242066058090492592128) (nat_lit 59) .leaf) (nat_lit
  83076749736557242066058090492657664) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242066058090509434880) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242066058163490193408) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242066058163490258944) (nat_lit 59) .leaf) (nat_lit
  83076749736557242066058163507036160) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242066058236504637440) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242066076782173421568) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242069998809188077568) (nat_lit 59) .leaf) (nat_lit
  83076749736557242069998877907492864) (nat_lit 59) .leaf) (nat_lit
  83076749736557242069998878159147008) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242069998946626908160) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242069998946878562304) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242069998947130216448) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070016401375105024) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070016401625710592) (nat_lit 59) .leaf)))))) (nat_lit
  83076749736557242070016470094520320) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 83076749736557242070016470345125888) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070016470596780032) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070016539064541184) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070016539316195328) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242070033993562132480) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242070033993812738048) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070033994063347712) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070034062532153344) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070034062782758912) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242070034131502239744) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242070280283896352768) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070280284148006912) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070280352615768064) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070280352867422208) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242070280353119076352) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242070280425881804800) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070280426133458944) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070297876083380224) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242070297876333985792) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242070297876585644032) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070297945053401088) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070297945071296512) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070297945305055232) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242070297945321902080) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242070298018319437824) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070298018336284672) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070315468521013248) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242070315468771622912) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242070315537491034112) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070315537508929536) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070561758856282112) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070561758873063424) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242070561759107940352) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242070561831870664704) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070561832122318848) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070561905136701440) (nat_lit 59) .leaf))))) (nat_lit
  83076749736557242070579351042260992) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 83076749736557242070579351293919232) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070579424308297728) (nat_lit 59) .leaf) (nat_lit
  83076749736557242070579424325144576) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242070598042991525888) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484112975882535108608) (nat_lit 57) (.node (.node .leaf (nat_lit
  166153499473114484112975882535174144) (nat_lit 57) .leaf) (nat_lit
  166153499473114484112975882551889920) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112975882551889936) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484112975882551951360) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484112975882551951376) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882551951377) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882551955456) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112975882551955472) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484112975882551955473) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484112975882552016897) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975882552934400) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112975882552934416) (nat_lit 59) .leaf)))) (nat_lit
  166153499473114484112975882568736784) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 166153499473114484112975882568798224) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882568798225) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882569719824) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484112975882569781264) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484112975882570764304) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484112975882803478528) (nat_lit 57) .leaf) (nat_lit
  166153499473114484112975882803544064) (nat_lit 57) (.node .leaf (nat_lit
  166153499473114484112975882820325376) (nat_lit 58) .leaf))) (nat_lit
  166153499473114484112975882820325392) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484112975882821308416) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975882821308432) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882821369856) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112975882821369872) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484112975882821373968) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484112975883071913984) (nat_lit 57) .leaf) (nat_lit
  166153499473114484112975951271370752) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112975951271370768) (nat_lit 59) .leaf))))))) (nat_lit
  166153499473114484112975951288152080) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 166153499473114484112975951522959360) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975951523024896) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975951539740672) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112975951539740688) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484112975951539806208) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  166153499473114484112975951539806224) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975951791390720) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975951791394816) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112975952059826176) (nat_lit 58) .leaf))) (nat_lit
  166153499473114484112975955549556736) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484112975955817922560) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975955817988096) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975955817992192) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112976020259221504) (nat_lit 58) .leaf)) (nat_lit
  166153499473114484112976020259221520) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484112976020510875648) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112976020779307008) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112976024537407488) (nat_lit 58) .leaf)))) (nat_lit
  166153499473114484112976024805838848) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 166153499473114484112976028832370688) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112993474990571520) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112993475008397312) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112993475008397328) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484112993475257958400) (nat_lit 58) (.node (.node .leaf (nat_lit
  166153499473114484112993475259006976) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112993475526393856) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112993544245870592) (nat_lit 58) .leaf))) (nat_lit
  166153499473114484112994574501150720) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484113257357511884800) (nat_lit 58) .leaf) (nat_lit
  166153499473114484113257357511950337) (nat_lit 58) .leaf) (nat_lit
  166153499473114484113257357528727552) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484113257357528727569) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484113257361806786560) (nat_lit 58) (.node (.node .leaf (nat_lit
  166153499473114484113257361806852096) (nat_lit 58) .leaf) (nat_lit
  166153499473114484113257434821230592) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484113258457023447040) (nat_lit 58) .leaf))))) (nat_lit
  166153499473114484117479482196168704) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 166153499473114484117479482196168721) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479482197151744) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479482197151760) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479482447757312) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117479482465587200) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117479482465587216) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479550915584000) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479550915584016) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484117479551167172608) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484117479551167238144) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479551184019456) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479551184019472) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479551185002496) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117479551185002512) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117479551185068048) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479551185068065) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479551418826752) (nat_lit 59) .leaf)))) (nat_lit
  166153499473114484117479551435608064) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 166153499473114484117479551435673857) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479619903434752) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479619903434768) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479620155023360) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117479620155088896) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117479620406677504) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479624181620736) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479624433209344) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484117479624433274880) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484117479624450056192) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479693169471488) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117479693421125632) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117479697447657472) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117497074634784768) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117497074652614656) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117497074652614672) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117497074885394432) (nat_lit 59) .leaf)))))) (nat_lit
  166153499473114484117497074903220224) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 166153499473114484117497143604805632) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117497143622635520) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117497143622701056) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117497143873241088) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117497212592721920) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117514667090247680) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117514667340857344) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117514736060334080) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484117515766584049664) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484117760957156032512) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117760957156098048) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117760957172879360) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117760957172879376) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484117760957407690752) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117761030170480640) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117761030422069248) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484117761030422134784) (nat_lit 59) .leaf)))) (nat_lit
  166153499473114484117761030438916096) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 166153499473114484117761103436517376) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117779649105297408) (nat_lit 59) .leaf) (nat_lit
  166153499473114484118042436410998784) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484118042436427776000) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484118042509425377280) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484118043535922561024) (nat_lit 59) .leaf) (nat_lit
  166153499473114484121983150829281280) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484121983219548696576) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484121983219799302144) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484121983292813684736) (nat_lit 59) .leaf) (nat_lit
  166153499473114484121983293065338880) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122000743016308736) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122000743266914304) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484122000811986329600) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484122000812236935168) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122000885251317760) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122018335453941760) (nat_lit 59) .leaf))))) (nat_lit
  166153499473114484122018335704547328) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 166153499473114484122018404423962624) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122264625537556480) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122264625788162048) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122264698802544640) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484122264699054198784) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484122264772068581376) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122282217975189504) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122282218225795072) (nat_lit 59) .leaf))) (nat_lit
  166153499473114484122282291240177664) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  166153499473114484122282291258073088) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122300909924450304) (nat_lit 59) .leaf) (nat_lit
  166153499473114484122546104791404544) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484122546105043058688) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484122546178057441280) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484122564796740665344) (nat_lit 59) .leaf) (nat_lit
  166153499473114484126785886607319040) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484126785959621701632) (nat_lit 59) .leaf)))) (nat_lit
  166153499473114484126785959872307200) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 166153499473114484126803478794346496) (nat_lit 59) .leaf) (nat_lit
  166153499473114484126803479044952064) (nat_lit 59) .leaf) (nat_lit
  166153499473114484126803552059334656) (nat_lit 59) (.node .leaf (nat_lit
  166153499473114484127067365610561536) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484127067365861167104) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484127067438875549696) (nat_lit 59) .leaf) (nat_lit
  166153499473114484127086057559822336) (nat_lit 59) (.node .leaf (nat_lit
  249230249209671726173967565735473168) (nat_lit 59) .leaf))) (nat_lit
  249230249209671726173985084908118032) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  249230249209671726173985158173106176) (nat_lit 59) .leaf) (nat_lit
  249230249209671726174248971724333073) (nat_lit 59) .leaf) (nat_lit
  249230249209671726174249044989321216) (nat_lit 59) (.node .leaf (nat_lit
  249230249209671726174267663673593856) (nat_lit 59) .leaf)) (nat_lit
  249230249209671726178770305808478208) (nat_lit 59) (.node (.node .leaf (nat_lit
  249230249209671726178788924492750848) (nat_lit 59) .leaf) (nat_lit
  249230249209671726179052811308965888) (nat_lit 59) (.node .leaf (nat_lit
  249230249209671726183574072128122880) (nat_lit 59) .leaf)))))))))
theorem hP71 : tP71.all (stepPk (nat_lit 165058671904717369986549896) (nat_lit 32767) As71 tP71) =
  true :=
  by decide +kernel
theorem hQ71 : tQ71.all (stepQk (nat_lit 165058671904717369986549896) (nat_lit 2290649224)
  (nat_lit 88) Et71 tP71 tQ71) = true :=
  by decide +kernel
theorem class71 : PoleClass 3 7 A71 E71 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V71 (nat_lit 88) tP71 tQ71 p l
  :=
  poleClass_of_checks F71 (As := As71) (nz := (nat_lit 32767)) (Es := Es71)
    (Et := Et71) (C := C71) (mk := (nat_lit
      1673466875233690739942673957014415002713547087811658213636441105400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP71 hQ71 (by decide +kernel)
theorem codes71 : codesOk 3 7 (nat_lit 88) A71 E71 tE71 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 71. -/
def tL71 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 0) .leaf) (nat_lit
  17895698) (nat_lit 2) (.node .leaf (nat_lit 17895713) (nat_lit 0) .leaf)) (nat_lit 17895953)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17899793) (nat_lit 1) .leaf) (nat_lit 17900049)
  (nat_lit 1) .leaf)) (nat_lit 17961233) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 17961249)
  (nat_lit 2) .leaf) (nat_lit 18944273) (nat_lit 0) (.node .leaf (nat_lit 18944529) (nat_lit 0)
  .leaf)) (nat_lit 18948369) (nat_lit 1) (.node (.node .leaf (nat_lit 34672913) (nat_lit 0) .leaf)
  (nat_lit 34673169) (nat_lit 0) .leaf))) (nat_lit 34677009) (nat_lit 2) (.node (.node (.node
  (.node .leaf (nat_lit 35721489) (nat_lit 0) .leaf) (nat_lit 286331153) (nat_lit 3) (.node .leaf
  (nat_lit 286331154) (nat_lit 3) .leaf)) (nat_lit 286331169) (nat_lit 2) (.node (.node .leaf
  (nat_lit 286331409) (nat_lit 2) .leaf) (nat_lit 286335249) (nat_lit 3) .leaf)) (nat_lit
  286335505) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 286396689) (nat_lit 3) .leaf)
  (nat_lit 287379729) (nat_lit 1) .leaf) (nat_lit 287379985) (nat_lit 1) (.node (.node .leaf
  (nat_lit 287383825) (nat_lit 1) .leaf) (nat_lit 303108369) (nat_lit 1) .leaf)))) (nat_lit
  303108625) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 303112465) (nat_lit 3)
  .leaf) (nat_lit 304156945) (nat_lit 0) (.node .leaf (nat_lit 554766609) (nat_lit 3) .leaf))
  (nat_lit 554766610) (nat_lit 3) (.node (.node .leaf (nat_lit 554766625) (nat_lit 3) .leaf)
  (nat_lit 554766865) (nat_lit 3) .leaf)) (nat_lit 554770705) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 554770961) (nat_lit 3) .leaf) (nat_lit 554832145) (nat_lit 3) (.node .leaf
  (nat_lit 555815185) (nat_lit 3) .leaf)) (nat_lit 555815441) (nat_lit 2) (.node (.node .leaf
  (nat_lit 555819281) (nat_lit 3) .leaf) (nat_lit 571543825) (nat_lit 3) .leaf))) (nat_lit
  571544081) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 571547921) (nat_lit 3) .leaf)
  (nat_lit 572592401) (nat_lit 1) (.node .leaf (nat_lit 823202065) (nat_lit 3) .leaf)) (nat_lit
  823202081) (nat_lit 3) (.node (.node .leaf (nat_lit 823206417) (nat_lit 3) .leaf) (nat_lit
  824250641) (nat_lit 3) .leaf)) (nat_lit 824250897) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 824254737) (nat_lit 3) .leaf) (nat_lit 839979281) (nat_lit 3) .leaf) (nat_lit
  839979537) (nat_lit 3) (.node (.node .leaf (nat_lit 839983377) (nat_lit 3) .leaf) (nat_lit
  841027857) (nat_lit 3) .leaf)))))
theorem labs71 : tL71.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V71 (nat_lit 88) tP71 tQ71 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 71 with their checks. -/
noncomputable def cert71 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 88), A71, E71, tE71, tL71, _, class71, codes71, labs71⟩

end QED.FourLoop.SetThree.Num.PoleAll
