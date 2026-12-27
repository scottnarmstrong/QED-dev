/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone13

/-!
# Classes of faces: tables of the pole orders

For the classes 37 to 38 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP37 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3)
  (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf) (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10) (.node .leaf (nat_lit 48)
  (nat_lit 9) .leaf))) (nat_lit 256) (nat_lit 17) (.node (.node (.node (.node .leaf (nat_lit 257)
  (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 259) (nat_lit 2) (.node .leaf
  (nat_lit 272) (nat_lit 10) .leaf)) (nat_lit 273) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  274) (nat_lit 3) .leaf) (nat_lit 288) (nat_lit 10) .leaf) (nat_lit 289) (nat_lit 11) (.node
  .leaf (nat_lit 290) (nat_lit 3) .leaf)))) (nat_lit 304) (nat_lit 10) (.node (.node (.node (.node
  (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514)
  (nat_lit 2) (.node .leaf (nat_lit 515) (nat_lit 2) .leaf)) (nat_lit 528) (nat_lit 18) (.node
  (.node (.node .leaf (nat_lit 529) (nat_lit 19) .leaf) (nat_lit 544) (nat_lit 10) .leaf) (nat_lit
  545) (nat_lit 11) (.node .leaf (nat_lit 560) (nat_lit 10) .leaf))) (nat_lit 769) (nat_lit 18)
  (.node (.node (.node (.node .leaf (nat_lit 770) (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25)
  .leaf) (nat_lit 4097) (nat_lit 2) (.node .leaf (nat_lit 4098) (nat_lit 2) .leaf)) (nat_lit 4099)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf) (nat_lit 8194)
  (nat_lit 2) .leaf) (nat_lit 8195) (nat_lit 2) (.node .leaf (nat_lit 65536) (nat_lit 33)
  .leaf))))) (nat_lit 65537) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65538) (nat_lit 2) .leaf) (nat_lit 65539) (nat_lit 2) .leaf) (nat_lit 131073) (nat_lit 34)
  (.node .leaf (nat_lit 131074) (nat_lit 2) .leaf)) (nat_lit 131075) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048577) (nat_lit 2) .leaf) (nat_lit
  1048578) (nat_lit 2) (.node .leaf (nat_lit 1048579) (nat_lit 2) .leaf))) (nat_lit 1048580)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 1048832) (nat_lit 18) .leaf) (nat_lit
  1048833) (nat_lit 3) .leaf) (nat_lit 1048834) (nat_lit 3) (.node .leaf (nat_lit 1048835)
  (nat_lit 3) .leaf)) (nat_lit 1048836) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1049088)
  (nat_lit 18) .leaf) (nat_lit 1049089) (nat_lit 19) .leaf) (nat_lit 1049090) (nat_lit 3) (.node
  .leaf (nat_lit 1049091) (nat_lit 3) .leaf)))) (nat_lit 1049092) (nat_lit 3) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1049104) (nat_lit 18) .leaf) (nat_lit 1049105) (nat_lit 19) .leaf)
  (nat_lit 1049106) (nat_lit 3) (.node .leaf (nat_lit 1049121) (nat_lit 11) .leaf)) (nat_lit
  1049122) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1049345) (nat_lit 19) .leaf) (nat_lit
  1049346) (nat_lit 3) .leaf) (nat_lit 1049347) (nat_lit 3) (.node .leaf (nat_lit 1052672)
  (nat_lit 26) .leaf))) (nat_lit 1052673) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  1052674) (nat_lit 3) .leaf) (nat_lit 1052675) (nat_lit 3) .leaf) (nat_lit 1052676) (nat_lit 3)
  (.node .leaf (nat_lit 1056768) (nat_lit 26) .leaf)) (nat_lit 1056769) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 1056770) (nat_lit 3) .leaf) (nat_lit 1056771) (nat_lit 3) .leaf) (nat_lit
  1056772) (nat_lit 3) (.node .leaf (nat_lit 1114112) (nat_lit 34) .leaf)))))) (nat_lit 1114113)
  (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114114) (nat_lit 3)
  .leaf) (nat_lit 1114115) (nat_lit 3) .leaf) (nat_lit 1114116) (nat_lit 3) (.node .leaf (nat_lit
  1179648) (nat_lit 34) .leaf)) (nat_lit 1179649) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  1179650) (nat_lit 3) .leaf) (nat_lit 1179651) (nat_lit 3) .leaf) (nat_lit 1179652) (nat_lit 3)
  (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf))) (nat_lit 2097153) (nat_lit 42) (.node
  (.node (.node (.node .leaf (nat_lit 2097154) (nat_lit 2) .leaf) (nat_lit 2097155) (nat_lit 2)
  .leaf) (nat_lit 2097408) (nat_lit 42) (.node .leaf (nat_lit 2097409) (nat_lit 43) .leaf))
  (nat_lit 2097410) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2097411) (nat_lit 3) .leaf)
  (nat_lit 2097412) (nat_lit 3) .leaf) (nat_lit 2097664) (nat_lit 18) (.node .leaf (nat_lit
  2097665) (nat_lit 19) .leaf)))) (nat_lit 2097666) (nat_lit 3) (.node (.node (.node (.node (.node
  .leaf (nat_lit 2097667) (nat_lit 3) .leaf) (nat_lit 2097668) (nat_lit 3) .leaf) (nat_lit
  2097921) (nat_lit 19) (.node .leaf (nat_lit 2097922) (nat_lit 3) .leaf)) (nat_lit 2097923)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2097924) (nat_lit 3) .leaf) (nat_lit 2097937)
  (nat_lit 19) .leaf) (nat_lit 2101248) (nat_lit 42) (.node .leaf (nat_lit 2101249) (nat_lit 43)
  .leaf))) (nat_lit 2101250) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 2101251)
  (nat_lit 3) .leaf) (nat_lit 2101252) (nat_lit 3) .leaf) (nat_lit 2101504) (nat_lit 42) (.node
  .leaf (nat_lit 2101505) (nat_lit 43) .leaf)) (nat_lit 2101506) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 2101507) (nat_lit 3) .leaf) (nat_lit 2101508) (nat_lit 3) .leaf) (nat_lit
  2105344) (nat_lit 26) (.node .leaf (nat_lit 2105345) (nat_lit 27) .leaf))))) (nat_lit 2105346)
  (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2105347) (nat_lit 3) .leaf)
  (nat_lit 2105348) (nat_lit 3) .leaf) (nat_lit 2162688) (nat_lit 42) (.node .leaf (nat_lit
  2162689) (nat_lit 43) .leaf)) (nat_lit 2162690) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  2162691) (nat_lit 3) .leaf) (nat_lit 2162692) (nat_lit 3) .leaf) (nat_lit 2162944) (nat_lit 42)
  (.node .leaf (nat_lit 2162945) (nat_lit 43) .leaf))) (nat_lit 2162946) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 2162947) (nat_lit 3) .leaf) (nat_lit 2162948) (nat_lit 3) .leaf)
  (nat_lit 2228224) (nat_lit 34) (.node .leaf (nat_lit 2228225) (nat_lit 35) .leaf)) (nat_lit
  2228226) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2228227) (nat_lit 3) .leaf) (nat_lit
  2228228) (nat_lit 3) .leaf) (nat_lit 3145729) (nat_lit 42) (.node .leaf (nat_lit 3145984)
  (nat_lit 42) .leaf)))) (nat_lit 3145985) (nat_lit 43) (.node (.node (.node (.node (.node .leaf
  (nat_lit 3145986) (nat_lit 3) .leaf) (nat_lit 3146240) (nat_lit 18) .leaf) (nat_lit 3146241)
  (nat_lit 19) (.node .leaf (nat_lit 3146242) (nat_lit 3) .leaf)) (nat_lit 3146243) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 3146497) (nat_lit 19) .leaf) (nat_lit 3146498) (nat_lit 3)
  .leaf) (nat_lit 3146499) (nat_lit 3) (.node .leaf (nat_lit 3146500) (nat_lit 3) .leaf)))
  (nat_lit 3149824) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 3149825) (nat_lit 43)
  .leaf) (nat_lit 3149826) (nat_lit 3) .leaf) (nat_lit 3150080) (nat_lit 42) (.node .leaf (nat_lit
  3150081) (nat_lit 43) .leaf)) (nat_lit 3150082) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  3150083) (nat_lit 3) .leaf) (nat_lit 3150337) (nat_lit 19) .leaf) (nat_lit 3150338) (nat_lit 3)
  (.node .leaf (nat_lit 3150339) (nat_lit 3) .leaf))))))) (nat_lit 3150340) (nat_lit 3) (.node
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 3153921) (nat_lit 27) .leaf)
  (nat_lit 3153922) (nat_lit 3) .leaf) (nat_lit 3153923) (nat_lit 3) (.node .leaf (nat_lit
  3154177) (nat_lit 27) .leaf)) (nat_lit 3154178) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  3154179) (nat_lit 3) .leaf) (nat_lit 3154180) (nat_lit 3) .leaf) (nat_lit 3211264) (nat_lit 42)
  (.node .leaf (nat_lit 3211265) (nat_lit 43) .leaf))) (nat_lit 3211266) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 3211520) (nat_lit 42) .leaf) (nat_lit 3211521) (nat_lit 43) .leaf)
  (nat_lit 3211522) (nat_lit 3) (.node .leaf (nat_lit 3211523) (nat_lit 3) .leaf)) (nat_lit
  3211777) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 3211778) (nat_lit 3) .leaf) (nat_lit
  3211779) (nat_lit 3) .leaf) (nat_lit 3211780) (nat_lit 3) (.node .leaf (nat_lit 3215361)
  (nat_lit 43) .leaf)))) (nat_lit 3215362) (nat_lit 3) (.node (.node (.node (.node (.node .leaf
  (nat_lit 3215363) (nat_lit 3) .leaf) (nat_lit 3215618) (nat_lit 3) .leaf) (nat_lit 3215619)
  (nat_lit 3) (.node .leaf (nat_lit 3215620) (nat_lit 3) .leaf)) (nat_lit 3215876) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 3276801) (nat_lit 35) .leaf) (nat_lit 3276802) (nat_lit 3)
  .leaf) (nat_lit 3276803) (nat_lit 3) (.node .leaf (nat_lit 3277057) (nat_lit 35) .leaf)))
  (nat_lit 3277058) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 3277059) (nat_lit 3)
  .leaf) (nat_lit 3277060) (nat_lit 3) .leaf) (nat_lit 16777216) (nat_lit 49) (.node .leaf
  (nat_lit 16777232) (nat_lit 10) .leaf)) (nat_lit 16777248) (nat_lit 10) (.node (.node (.node
  .leaf (nat_lit 16777264) (nat_lit 10) .leaf) (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit
  268435472) (nat_lit 10) (.node .leaf (nat_lit 268435488) (nat_lit 10) .leaf))))) (nat_lit
  268435504) (nat_lit 10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4294967296)
  (nat_lit 65) .leaf) (nat_lit 4294967312) (nat_lit 10) .leaf) (nat_lit 4294967328) (nat_lit 10)
  (.node .leaf (nat_lit 4294967344) (nat_lit 10) .leaf)) (nat_lit 4294967360) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 4294967552) (nat_lit 18) .leaf) (nat_lit 4294967568) (nat_lit 11)
  .leaf) (nat_lit 4294967584) (nat_lit 11) (.node .leaf (nat_lit 4294967600) (nat_lit 11) .leaf)))
  (nat_lit 4294967616) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 4294967808)
  (nat_lit 18) .leaf) (nat_lit 4294967809) (nat_lit 18) .leaf) (nat_lit 4294967810) (nat_lit 2)
  (.node .leaf (nat_lit 4294967824) (nat_lit 19) .leaf)) (nat_lit 4294967825) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 4294967840) (nat_lit 11) .leaf) (nat_lit 4294967841) (nat_lit 11)
  .leaf) (nat_lit 4294967842) (nat_lit 3) (.node .leaf (nat_lit 4294967856) (nat_lit 11) .leaf))))
  (nat_lit 4294967872) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 4294968065)
  (nat_lit 18) .leaf) (nat_lit 4294968066) (nat_lit 2) .leaf) (nat_lit 4294968067) (nat_lit 2)
  (.node .leaf (nat_lit 4296016384) (nat_lit 18) .leaf)) (nat_lit 4296016385) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 4296016386) (nat_lit 3) .leaf) (nat_lit 4296016400) (nat_lit 19)
  .leaf) (nat_lit 4296016401) (nat_lit 19) (.node .leaf (nat_lit 4296016402) (nat_lit 3) .leaf)))
  (nat_lit 4296016416) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 4296016417)
  (nat_lit 11) .leaf) (nat_lit 4296016418) (nat_lit 3) .leaf) (nat_lit 4296016640) (nat_lit 18)
  (.node .leaf (nat_lit 4296016641) (nat_lit 19) .leaf)) (nat_lit 4296016642) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 4296016643) (nat_lit 3) .leaf) (nat_lit 4296016644) (nat_lit 3)
  .leaf) (nat_lit 4296016656) (nat_lit 19) (.node .leaf (nat_lit 4296016657) (nat_lit 19)
  .leaf)))))) (nat_lit 4297065216) (nat_lit 18) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 4297065217) (nat_lit 19) .leaf) (nat_lit 4297065218) (nat_lit 3) .leaf) (nat_lit
  4297065219) (nat_lit 3) (.node .leaf (nat_lit 4297065220) (nat_lit 3) .leaf)) (nat_lit
  4297065232) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 4297065233) (nat_lit 19) .leaf)
  (nat_lit 4311744512) (nat_lit 50) .leaf) (nat_lit 4311744528) (nat_lit 11) (.node .leaf (nat_lit
  4311744544) (nat_lit 11) .leaf))) (nat_lit 4311744560) (nat_lit 11) (.node (.node (.node (.node
  .leaf (nat_lit 4311744576) (nat_lit 11) .leaf) (nat_lit 4328521728) (nat_lit 50) .leaf) (nat_lit
  4328521744) (nat_lit 51) (.node .leaf (nat_lit 4563402752) (nat_lit 58) .leaf)) (nat_lit
  4563402768) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 4563402784) (nat_lit 11) .leaf)
  (nat_lit 4563402800) (nat_lit 11) .leaf) (nat_lit 4563402816) (nat_lit 11) (.node .leaf (nat_lit
  4831838208) (nat_lit 58) .leaf)))) (nat_lit 4831838224) (nat_lit 59) (.node (.node (.node (.node
  (.node .leaf (nat_lit 8589934592) (nat_lit 65) .leaf) (nat_lit 8589934608) (nat_lit 66) .leaf)
  (nat_lit 8589934624) (nat_lit 10) (.node .leaf (nat_lit 8589934848) (nat_lit 66) .leaf))
  (nat_lit 8589934864) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 8589934880) (nat_lit 11)
  .leaf) (nat_lit 8589934896) (nat_lit 11) .leaf) (nat_lit 8589935104) (nat_lit 18) (.node .leaf
  (nat_lit 8589935120) (nat_lit 19) .leaf))) (nat_lit 8589935136) (nat_lit 11) (.node (.node
  (.node (.node .leaf (nat_lit 8589935152) (nat_lit 11) .leaf) (nat_lit 8589935168) (nat_lit 11)
  .leaf) (nat_lit 8589935361) (nat_lit 18) (.node .leaf (nat_lit 8589935376) (nat_lit 19) .leaf))
  (nat_lit 8589935377) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 8590983936) (nat_lit 18)
  .leaf) (nat_lit 8590983937) (nat_lit 19) .leaf) (nat_lit 8590983938) (nat_lit 3) (.node .leaf
  (nat_lit 8590983952) (nat_lit 19) .leaf))))) (nat_lit 8590983953) (nat_lit 19) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 8606711808) (nat_lit 66) .leaf) (nat_lit 8606711824)
  (nat_lit 67) .leaf) (nat_lit 8606711840) (nat_lit 11) (.node .leaf (nat_lit 8606711856) (nat_lit
  11) .leaf)) (nat_lit 8606712064) (nat_lit 66) (.node (.node (.node .leaf (nat_lit 8606712080)
  (nat_lit 67) .leaf) (nat_lit 8606712096) (nat_lit 11) .leaf) (nat_lit 8606712112) (nat_lit 11)
  (.node .leaf (nat_lit 8606712128) (nat_lit 11) .leaf))) (nat_lit 8623489024) (nat_lit 50) (.node
  (.node (.node (.node .leaf (nat_lit 8623489040) (nat_lit 51) .leaf) (nat_lit 8858370048)
  (nat_lit 66) .leaf) (nat_lit 8858370064) (nat_lit 67) (.node .leaf (nat_lit 8858370080) (nat_lit
  11) .leaf)) (nat_lit 8858370096) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 8858370304)
  (nat_lit 66) .leaf) (nat_lit 8858370320) (nat_lit 67) .leaf) (nat_lit 8858370336) (nat_lit 11)
  (.node .leaf (nat_lit 8858370352) (nat_lit 11) .leaf)))) (nat_lit 8858370368) (nat_lit 11)
  (.node (.node (.node (.node (.node .leaf (nat_lit 9126805504) (nat_lit 58) .leaf) (nat_lit
  9126805520) (nat_lit 59) .leaf) (nat_lit 12884902144) (nat_lit 66) (.node .leaf (nat_lit
  12884902400) (nat_lit 18) .leaf)) (nat_lit 12901679360) (nat_lit 66) (.node (.node (.node .leaf
  (nat_lit 13153337600) (nat_lit 66) .leaf) (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit
  1099511627776) (nat_lit 81) (.node .leaf (nat_lit 1099511631872) (nat_lit 26) .leaf))) (nat_lit
  1099511635968) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 1099511635969) (nat_lit
  26) .leaf) (nat_lit 1099512684544) (nat_lit 26) .leaf) (nat_lit 1099512684545) (nat_lit 27)
  (.node .leaf (nat_lit 1099512684546) (nat_lit 3) .leaf)) (nat_lit 1099528404992) (nat_lit 50)
  (.node (.node (.node .leaf (nat_lit 1099545182208) (nat_lit 50) .leaf) (nat_lit 1099545182224)
  (nat_lit 50) .leaf) (nat_lit 1103840149504) (nat_lit 50) (.node .leaf (nat_lit 1103840149520)
  (nat_lit 51) .leaf)))))))) (nat_lit 1168231104512) (nat_lit 74) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 2199023259648) (nat_lit 82) .leaf) (nat_lit
  2199023263744) (nat_lit 26) .leaf) (nat_lit 2199040032768) (nat_lit 82) (.node .leaf (nat_lit
  2199040036864) (nat_lit 82) .leaf)) (nat_lit 2199056809984) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 2267742732288) (nat_lit 82) .leaf) (nat_lit 17592186044416) (nat_lit 89) .leaf)
  (nat_lit 17592186109952) (nat_lit 34) (.node .leaf (nat_lit 17592186175488) (nat_lit 34)
  .leaf))) (nat_lit 17592186175489) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit
  17592187224064) (nat_lit 34) .leaf) (nat_lit 17592187224065) (nat_lit 35) .leaf) (nat_lit
  17592187224066) (nat_lit 3) (.node .leaf (nat_lit 17592454479872) (nat_lit 58) .leaf)) (nat_lit
  17592722915328) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 17592722915344) (nat_lit 58)
  .leaf) (nat_lit 17597017882624) (nat_lit 58) .leaf) (nat_lit 17597017882640) (nat_lit 59) (.node
  .leaf (nat_lit 17660905521152) (nat_lit 74) .leaf)))) (nat_lit 35184372154368) (nat_lit 90)
  (.node (.node (.node (.node (.node .leaf (nat_lit 35184372219904) (nat_lit 34) .leaf) (nat_lit
  35184640524288) (nat_lit 90) .leaf) (nat_lit 35184640589824) (nat_lit 90) (.node .leaf (nat_lit
  35184908959744) (nat_lit 58) .leaf)) (nat_lit 35253091565568) (nat_lit 90) (.node (.node (.node
  .leaf (nat_lit 281474976710656) (nat_lit 97) .leaf) (nat_lit 281474977759232) (nat_lit 42)
  .leaf) (nat_lit 281474978807808) (nat_lit 42) (.node .leaf (nat_lit 281474978807809) (nat_lit
  42) .leaf))) (nat_lit 281474978807810) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit
  281474978808064) (nat_lit 42) .leaf) (nat_lit 281474978808065) (nat_lit 43) .leaf) (nat_lit
  281474978808066) (nat_lit 3) (.node .leaf (nat_lit 281474978811904) (nat_lit 42) .leaf))
  (nat_lit 281474978811905) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 281474978811906)
  (nat_lit 3) .leaf) (nat_lit 281474978812160) (nat_lit 42) .leaf) (nat_lit 281474978812161)
  (nat_lit 43) (.node .leaf (nat_lit 281474978812162) (nat_lit 3) .leaf))))) (nat_lit
  281474978873344) (nat_lit 42) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  281474978873345) (nat_lit 43) .leaf) (nat_lit 281474978873346) (nat_lit 3) .leaf) (nat_lit
  281474978873600) (nat_lit 42) (.node .leaf (nat_lit 281474978873601) (nat_lit 43) .leaf))
  (nat_lit 281474978873602) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 281474979856385)
  (nat_lit 42) .leaf) (nat_lit 281474979856640) (nat_lit 42) .leaf) (nat_lit 281474979856641)
  (nat_lit 43) (.node .leaf (nat_lit 281474979856642) (nat_lit 3) .leaf))) (nat_lit
  281474979856896) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 281474979856897)
  (nat_lit 19) .leaf) (nat_lit 281474979856898) (nat_lit 3) .leaf) (nat_lit 281474979856899)
  (nat_lit 3) (.node .leaf (nat_lit 281474979860480) (nat_lit 42) .leaf)) (nat_lit
  281474979860481) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 281474979860482) (nat_lit 3)
  .leaf) (nat_lit 281474979860736) (nat_lit 42) .leaf) (nat_lit 281474979860737) (nat_lit 43)
  (.node .leaf (nat_lit 281474979860738) (nat_lit 3) .leaf)))) (nat_lit 281474979860739) (nat_lit
  3) (.node (.node (.node (.node (.node .leaf (nat_lit 281474979860992) (nat_lit 18) .leaf)
  (nat_lit 281474979860993) (nat_lit 19) .leaf) (nat_lit 281474979860994) (nat_lit 3) (.node .leaf
  (nat_lit 281474979860995) (nat_lit 3) .leaf)) (nat_lit 281474979860996) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 281474979864577) (nat_lit 27) .leaf) (nat_lit 281474979864578)
  (nat_lit 3) .leaf) (nat_lit 281474979864579) (nat_lit 3) (.node .leaf (nat_lit 281474979864832)
  (nat_lit 26) .leaf))) (nat_lit 281474979864833) (nat_lit 27) (.node (.node (.node (.node .leaf
  (nat_lit 281474979864834) (nat_lit 3) .leaf) (nat_lit 281474979864835) (nat_lit 3) .leaf)
  (nat_lit 281474979864836) (nat_lit 3) (.node .leaf (nat_lit 281474979921920) (nat_lit 42)
  .leaf)) (nat_lit 281474979921921) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  281474979921922) (nat_lit 3) .leaf) (nat_lit 281474979922176) (nat_lit 42) .leaf) (nat_lit
  281474979922177) (nat_lit 43) (.node .leaf (nat_lit 281474979922178) (nat_lit 3) .leaf))))))
  (nat_lit 281474979922179) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 281474979922432) (nat_lit 18) .leaf) (nat_lit 281474979922433) (nat_lit 19) .leaf)
  (nat_lit 281474979922434) (nat_lit 3) (.node .leaf (nat_lit 281474979922435) (nat_lit 3) .leaf))
  (nat_lit 281474979922436) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 281474979926017)
  (nat_lit 43) .leaf) (nat_lit 281474979926018) (nat_lit 3) .leaf) (nat_lit 281474979926019)
  (nat_lit 3) (.node .leaf (nat_lit 281474979926272) (nat_lit 42) .leaf))) (nat_lit
  281474979926273) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 281474979926274)
  (nat_lit 3) .leaf) (nat_lit 281474979926275) (nat_lit 3) .leaf) (nat_lit 281474979926276)
  (nat_lit 3) (.node .leaf (nat_lit 281474979926530) (nat_lit 3) .leaf)) (nat_lit 281474979926531)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 281474979926532) (nat_lit 3) .leaf) (nat_lit
  281474979987457) (nat_lit 35) .leaf) (nat_lit 281474979987458) (nat_lit 3) (.node .leaf (nat_lit
  281474979987459) (nat_lit 3) .leaf)))) (nat_lit 281474979987712) (nat_lit 34) (.node (.node
  (.node (.node (.node .leaf (nat_lit 281474979987713) (nat_lit 35) .leaf) (nat_lit
  281474979987714) (nat_lit 3) .leaf) (nat_lit 281474979987715) (nat_lit 3) (.node .leaf (nat_lit
  281474979987716) (nat_lit 3) .leaf)) (nat_lit 281479271677952) (nat_lit 66) (.node (.node (.node
  .leaf (nat_lit 281479272726784) (nat_lit 19) .leaf) (nat_lit 281479273775616) (nat_lit 19)
  .leaf) (nat_lit 281479273775617) (nat_lit 19) (.node .leaf (nat_lit 281479273775618) (nat_lit 3)
  .leaf))) (nat_lit 281479274824448) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit
  281479274824449) (nat_lit 19) .leaf) (nat_lit 281479274824450) (nat_lit 3) .leaf) (nat_lit
  281479274824451) (nat_lit 3) (.node .leaf (nat_lit 281479274824452) (nat_lit 3) .leaf)) (nat_lit
  281483566645248) (nat_lit 66) (.node (.node (.node .leaf (nat_lit 281483566645504) (nat_lit 66)
  .leaf) (nat_lit 281483566645520) (nat_lit 67) .leaf) (nat_lit 281483567694336) (nat_lit 19)
  (.node .leaf (nat_lit 281483567694352) (nat_lit 19) .leaf))))) (nat_lit 281483567694368)
  (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 281483568743168) (nat_lit
  19) .leaf) (nat_lit 281483568743169) (nat_lit 19) .leaf) (nat_lit 281483568743170) (nat_lit 3)
  (.node .leaf (nat_lit 281483568743184) (nat_lit 19) .leaf)) (nat_lit 281483568743185) (nat_lit
  19) (.node (.node (.node .leaf (nat_lit 281483583422464) (nat_lit 66) .leaf) (nat_lit
  281483583422480) (nat_lit 67) .leaf) (nat_lit 281483583422720) (nat_lit 66) (.node .leaf
  (nat_lit 281483583422736) (nat_lit 67) .leaf))) (nat_lit 281483583422752) (nat_lit 11) (.node
  (.node (.node (.node .leaf (nat_lit 281483835080704) (nat_lit 66) .leaf) (nat_lit
  281483835080720) (nat_lit 67) .leaf) (nat_lit 281483835080960) (nat_lit 66) (.node .leaf
  (nat_lit 281483835080976) (nat_lit 67) .leaf)) (nat_lit 281483835080992) (nat_lit 11) (.node
  (.node (.node .leaf (nat_lit 281487861612800) (nat_lit 66) .leaf) (nat_lit 281487861613056)
  (nat_lit 18) .leaf) (nat_lit 281487862661888) (nat_lit 19) (.node .leaf (nat_lit
  281487878390016) (nat_lit 66) .leaf)))) (nat_lit 281487878390272) (nat_lit 18) (.node (.node
  (.node (.node (.node .leaf (nat_lit 281487895167232) (nat_lit 50) .leaf) (nat_lit
  281488130048256) (nat_lit 66) .leaf) (nat_lit 281488130048512) (nat_lit 18) (.node .leaf
  (nat_lit 281488146825472) (nat_lit 66) .leaf)) (nat_lit 281488398483712) (nat_lit 58) (.node
  (.node (.node .leaf (nat_lit 282574488338432) (nat_lit 82) .leaf) (nat_lit 282574489391104)
  (nat_lit 27) .leaf) (nat_lit 282574490443776) (nat_lit 27) (.node .leaf (nat_lit
  282574490443777) (nat_lit 27) .leaf))) (nat_lit 282574490443778) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 282578800082944) (nat_lit 51) .leaf) (nat_lit 282583111827456)
  (nat_lit 51) .leaf) (nat_lit 282583111827472) (nat_lit 51) (.node .leaf (nat_lit
  283673999970304) (nat_lit 82) .leaf)) (nat_lit 283674001022976) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 283674016743424) (nat_lit 82) .leaf) (nat_lit 283674016747520) (nat_lit
  82) .leaf) (nat_lit 283678328487936) (nat_lit 51) (.node .leaf (nat_lit 283742719442944)
  (nat_lit 82) .leaf))))))) (nat_lit 299067162755072) (nat_lit 90) (.node (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 299067163869184) (nat_lit 35) .leaf) (nat_lit
  299067164983296) (nat_lit 35) .leaf) (nat_lit 299067164983297) (nat_lit 35) (.node .leaf
  (nat_lit 299067164983298) (nat_lit 3) .leaf)) (nat_lit 299071726157824) (nat_lit 59) (.node
  (.node (.node .leaf (nat_lit 299076289560576) (nat_lit 59) .leaf) (nat_lit 299076289560592)
  (nat_lit 59) .leaf) (nat_lit 300235393859584) (nat_lit 75) (.node .leaf (nat_lit
  316659348865024) (nat_lit 90) .leaf))) (nat_lit 316659349979136) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 316659617234944) (nat_lit 90) .leaf) (nat_lit 316659617300480)
  (nat_lit 90) .leaf) (nat_lit 316664180637696) (nat_lit 59) (.node .leaf (nat_lit
  316728068276224) (nat_lit 90) .leaf)) (nat_lit 562949953421312) (nat_lit 97) (.node (.node
  (.node .leaf (nat_lit 562949954469888) (nat_lit 98) .leaf) (nat_lit 562949955518464) (nat_lit
  42) .leaf) (nat_lit 562949956567296) (nat_lit 42) (.node .leaf (nat_lit 562949956567297)
  (nat_lit 43) .leaf)))) (nat_lit 562949956571136) (nat_lit 42) (.node (.node (.node (.node (.node
  .leaf (nat_lit 562949956571137) (nat_lit 43) .leaf) (nat_lit 562949956571392) (nat_lit 42)
  .leaf) (nat_lit 562949956571393) (nat_lit 43) (.node .leaf (nat_lit 562949956632576) (nat_lit
  42) .leaf)) (nat_lit 562949956632577) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  562949956632832) (nat_lit 42) .leaf) (nat_lit 562949956632833) (nat_lit 43) .leaf) (nat_lit
  562949956636673) (nat_lit 43) (.node .leaf (nat_lit 562949956636928) (nat_lit 42) .leaf)))
  (nat_lit 562949956636929) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  562949956636930) (nat_lit 3) .leaf) (nat_lit 562954248388608) (nat_lit 98) .leaf) (nat_lit
  562954249437184) (nat_lit 98) (.node .leaf (nat_lit 562954250486016) (nat_lit 43) .leaf))
  (nat_lit 562954251534848) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 562954251534849)
  (nat_lit 19) .leaf) (nat_lit 562954251538944) (nat_lit 19) .leaf) (nat_lit 562954251538945)
  (nat_lit 19) (.node .leaf (nat_lit 562954251538946) (nat_lit 3) .leaf))))) (nat_lit
  562954251600384) (nat_lit 19) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  562954251600385) (nat_lit 19) .leaf) (nat_lit 562954251600386) (nat_lit 3) .leaf) (nat_lit
  562954251604480) (nat_lit 19) (.node .leaf (nat_lit 562954251604481) (nat_lit 19) .leaf))
  (nat_lit 562954251604482) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 562958543355904)
  (nat_lit 66) .leaf) (nat_lit 562958544404736) (nat_lit 67) .leaf) (nat_lit 562958545453568)
  (nat_lit 19) (.node .leaf (nat_lit 562958546502400) (nat_lit 19) .leaf))) (nat_lit
  562958546502401) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 562958546502402)
  (nat_lit 3) .leaf) (nat_lit 562962838323456) (nat_lit 66) .leaf) (nat_lit 562962839372288)
  (nat_lit 19) (.node .leaf (nat_lit 562962840421120) (nat_lit 19) .leaf)) (nat_lit
  562962855100672) (nat_lit 66) (.node (.node (.node .leaf (nat_lit 562962856149504) (nat_lit 19)
  .leaf) (nat_lit 562963106758912) (nat_lit 66) .leaf) (nat_lit 562963107807744) (nat_lit 19)
  (.node .leaf (nat_lit 562963123536128) (nat_lit 66) .leaf)))) (nat_lit 562963124584960) (nat_lit
  19) (.node (.node (.node (.node (.node .leaf (nat_lit 564049465049088) (nat_lit 98) .leaf)
  (nat_lit 564049466097664) (nat_lit 98) .leaf) (nat_lit 564049467150336) (nat_lit 43) (.node
  .leaf (nat_lit 564049468203009) (nat_lit 27) .leaf)) (nat_lit 564049468203264) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 564049468203265) (nat_lit 27) .leaf) (nat_lit
  564049468203266) (nat_lit 3) .leaf) (nat_lit 564053760016384) (nat_lit 98) (.node .leaf (nat_lit
  564053761064960) (nat_lit 98) .leaf))) (nat_lit 564053762117888) (nat_lit 43) (.node (.node
  (.node (.node .leaf (nat_lit 564058071760896) (nat_lit 67) .leaf) (nat_lit 564058072809728)
  (nat_lit 67) .leaf) (nat_lit 564062383505664) (nat_lit 51) (.node .leaf (nat_lit
  565148976676864) (nat_lit 82) .leaf)) (nat_lit 565148977729536) (nat_lit 83) (.node (.node
  (.node .leaf (nat_lit 565148978782208) (nat_lit 27) .leaf) (nat_lit 565153288421376) (nat_lit
  83) .leaf) (nat_lit 565153289474048) (nat_lit 83) (.node .leaf (nat_lit 565157600165888)
  (nat_lit 51) .leaf)))))) (nat_lit 580542139465728) (nat_lit 98) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 580542140514304) (nat_lit 98) .leaf) (nat_lit
  580542141628416) (nat_lit 43) .leaf) (nat_lit 580542142742529) (nat_lit 35) (.node .leaf
  (nat_lit 580542142742784) (nat_lit 35) .leaf)) (nat_lit 580542142742785) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 580542142742786) (nat_lit 3) .leaf) (nat_lit 580546434433024)
  (nat_lit 98) .leaf) (nat_lit 580546435481600) (nat_lit 98) (.node .leaf (nat_lit
  580546436595968) (nat_lit 43) .leaf))) (nat_lit 580550997835776) (nat_lit 67) (.node (.node
  (.node (.node .leaf (nat_lit 580550998884608) (nat_lit 67) .leaf) (nat_lit 580555561238784)
  (nat_lit 59) .leaf) (nat_lit 581641651093504) (nat_lit 98) (.node .leaf (nat_lit
  581641652142080) (nat_lit 98) .leaf)) (nat_lit 581645946060800) (nat_lit 98) (.node (.node
  (.node .leaf (nat_lit 581645947109376) (nat_lit 98) .leaf) (nat_lit 582809882198016) (nat_lit
  83) .leaf) (nat_lit 598134325510144) (nat_lit 90) (.node .leaf (nat_lit 598134326624256)
  (nat_lit 91) .leaf)))) (nat_lit 598134327738368) (nat_lit 35) (.node (.node (.node (.node (.node
  .leaf (nat_lit 598138888912896) (nat_lit 91) .leaf) (nat_lit 598138890027008) (nat_lit 91)
  .leaf) (nat_lit 598143452315648) (nat_lit 59) (.node .leaf (nat_lit 599302556614656) (nat_lit
  91) .leaf)) (nat_lit 844429226147840) (nat_lit 98) (.node (.node (.node .leaf (nat_lit
  844429227196416) (nat_lit 42) .leaf) (nat_lit 844429228245248) (nat_lit 43) .leaf) (nat_lit
  844433521115136) (nat_lit 66) (.node .leaf (nat_lit 844433522163968) (nat_lit 43) .leaf)))
  (nat_lit 844433523212800) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit
  844437816082688) (nat_lit 67) .leaf) (nat_lit 844437817131520) (nat_lit 19) .leaf) (nat_lit
  844437818180352) (nat_lit 19) (.node .leaf (nat_lit 845528737775616) (nat_lit 98) .leaf))
  (nat_lit 845528738824192) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 845528739877120)
  (nat_lit 43) .leaf) (nat_lit 845533032742912) (nat_lit 66) .leaf) (nat_lit 845533033791744)
  (nat_lit 43) (.node .leaf (nat_lit 845533034844672) (nat_lit 19) .leaf))))) (nat_lit
  845537344487680) (nat_lit 67) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  845537345536512) (nat_lit 19) .leaf) (nat_lit 846628249403392) (nat_lit 82) .leaf) (nat_lit
  846628250456064) (nat_lit 43) (.node .leaf (nat_lit 846628251508992) (nat_lit 27) .leaf))
  (nat_lit 846632561147904) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 846632562200832)
  (nat_lit 43) .leaf) (nat_lit 846636872892672) (nat_lit 51) .leaf) (nat_lit 862021412192256)
  (nat_lit 98) (.node .leaf (nat_lit 862021413240832) (nat_lit 42) .leaf))) (nat_lit
  862021414355200) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 862025707159552)
  (nat_lit 66) .leaf) (nat_lit 862025708208384) (nat_lit 43) .leaf) (nat_lit 862025709322752)
  (nat_lit 19) (.node .leaf (nat_lit 862030270562560) (nat_lit 67) .leaf)) (nat_lit
  862030271611392) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 863120923820032) (nat_lit 98)
  .leaf) (nat_lit 863120924868608) (nat_lit 42) .leaf) (nat_lit 863120925987072) (nat_lit 43)
  (.node .leaf (nat_lit 863125218787328) (nat_lit 66) .leaf)))) (nat_lit 863125219836160) (nat_lit
  43) (.node (.node (.node (.node (.node .leaf (nat_lit 863125220954624) (nat_lit 19) .leaf)
  (nat_lit 863129798967552) (nat_lit 67) .leaf) (nat_lit 863129800016384) (nat_lit 19) (.node
  .leaf (nat_lit 864220435447808) (nat_lit 82) .leaf)) (nat_lit 864220436500480) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 864224747192320) (nat_lit 67) .leaf) (nat_lit
  864224748245248) (nat_lit 43) .leaf) (nat_lit 879613598236672) (nat_lit 90) (.node .leaf
  (nat_lit 879613599350784) (nat_lit 43) .leaf))) (nat_lit 879613600465152) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 879618161639424) (nat_lit 67) .leaf) (nat_lit
  879618162753792) (nat_lit 43) .leaf) (nat_lit 879622725042432) (nat_lit 59) (.node .leaf
  (nat_lit 880713109864448) (nat_lit 90) .leaf)) (nat_lit 880713110978560) (nat_lit 43) (.node
  (.node .leaf (nat_lit 880717673267200) (nat_lit 67) .leaf) (nat_lit 880717674381568) (nat_lit
  43) (.node .leaf (nat_lit 881881340968960) (nat_lit 83) .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ37 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  20282409603651670423947251286016) (nat_lit 48) .leaf) (nat_lit 20282409603651670423947252334848)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423947252334849) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423947252334850) (nat_lit 51) .leaf) (nat_lit
  20282409603651670423947252338688) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423947252338689) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947252338690) (nat_lit 51) .leaf) (nat_lit 20282409603651670423947252338944)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423947252338945) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423947252338946) (nat_lit 51) .leaf) (nat_lit
  20282409603651670423947252400128) (nat_lit 50) .leaf))) (nat_lit
  20282409603651670423947252400129) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947252400130) (nat_lit 51) .leaf) (nat_lit 20282409603651670423947252400384)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423947252400385) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423947252400386) (nat_lit 51) .leaf) (nat_lit
  20282409603651670423947253387777) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670423947253387779) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947253387780) (nat_lit 51) .leaf) (nat_lit 20282409603651670423947253391617)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670423947253391619) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670423947253391620) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651670423947253449217) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947253449219) (nat_lit 51) .leaf) (nat_lit 20282409603651670423947253449220)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670423947253453057) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423947253453059) (nat_lit 51) .leaf) (nat_lit
  20282409603651670423947253453060) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670423947253453316) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947253514497) (nat_lit 51) .leaf) (nat_lit 20282409603651670423947253514499)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670423947253514500) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670423947254502148) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670423947254505988) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947254567428) (nat_lit 51) .leaf) (nat_lit 20282409603651670423951546253568)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423951546253584) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423951547302400) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423951547302401) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670423951547302402) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670423951547302416) (nat_lit 51) .leaf) (nat_lit 20282409603651670423951547302417)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670423951547302434) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670423951548351233) (nat_lit 51) .leaf))))) (nat_lit
  20282409603651670423951548351235) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651670423951548351236) (nat_lit 51) .leaf) (nat_lit
  20282409603651670423951548351249) (nat_lit 51) .leaf) (nat_lit 20282409603651670423951563030528)
  (nat_lit 50) (.node (.node .leaf (nat_lit 20282409603651670423951563030544) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670423951563030784) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423951563030800) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670423951814688768) (nat_lit 50) .leaf) (nat_lit 20282409603651670423951814688784)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670423951814689024) (nat_lit 50) (.node .leaf
  (nat_lit 20282409603651670423951814689040) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670423955842269968) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423955842269969) (nat_lit 51) .leaf) (nat_lit 20282409603651670423955857998352)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670423955874775312) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423956109656592) (nat_lit 51) .leaf) (nat_lit
  20282409603651670423956126433552) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670423956126433856) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670423956378091792) (nat_lit 51) .leaf) (nat_lit 20282409603651670425046762917888)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670425046763970560) (nat_lit 50) (.node .leaf
  (nat_lit 20282409603651670425046763970561) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651670425046779691008) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670425046779695104) (nat_lit 50) .leaf) (nat_lit 20282409603651670425051091435520)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670425051091435536) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670425115482390528) (nat_lit 50) .leaf) (nat_lit
  20282409603651670441539437395968) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670441539438510080) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  20282409603651670441539438510081) (nat_lit 51) .leaf) (nat_lit 20282409603651670441539705765888)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670441539705831424) (nat_lit 50) (.node .leaf
  (nat_lit 20282409603651670441544269168640) (nat_lit 50) .leaf))) (nat_lit
  20282409603651670441544269168656) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670441608156807168) (nat_lit 50) .leaf) (nat_lit 20282409603651670705422230163712)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670705422230163713) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670705422230163714) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705422231216642) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705422231216643) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705422231216644) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422231278082)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705422231278083) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670705422231278084) (nat_lit 51) .leaf)))))) (nat_lit
  20282409603651670705426524012800) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 20282409603651670705426525065728) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705426525065729) (nat_lit 51) .leaf) (nat_lit 20282409603651670705426525065730)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670705426525127168) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670705426525127169) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705426525127170) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705426525131265) (nat_lit 51) .leaf) (nat_lit 20282409603651670705426525131266)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705426526180098) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670705426526180099) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670705426526180100) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670705430820029184) (nat_lit 51) .leaf) (nat_lit 20282409603651670705430820029185)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705430820029186) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670705430820029200) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705430820029201) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705430835757568) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705430835757584) (nat_lit 51) .leaf) (nat_lit 20282409603651670705431087415808)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705431087415824) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670705431103144192) (nat_lit 50) .leaf)))) (nat_lit
  20282409603651670705431103144208) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670705431104193040) (nat_lit 51) .leaf) (nat_lit 20282409603651670705431104193056)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670706521740677120) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670706521741730048) (nat_lit 51) .leaf) (nat_lit
  20282409603651670706521741730049) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670706521741730050) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670706526051368960) (nat_lit 51) .leaf) (nat_lit 20282409603651670706526052421888)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670706530363113728) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670706530363113744) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670707621269086208) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670707625579778048) (nat_lit 51) .leaf) (nat_lit 20282409603651670707689987510272)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670723014415155200) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670723014416269568) (nat_lit 51) .leaf) (nat_lit
  20282409603651670723014416269569) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670723014416269570) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670723018977443840) (nat_lit 51) .leaf) (nat_lit 20282409603651670723018978558208)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670723023540846848) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670723023540846864) (nat_lit 51) .leaf))))) (nat_lit
  20282409603651670724182645145600) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651670740606869700608) (nat_lit 51) .leaf) (nat_lit
  20282409603651670740611431989248) (nat_lit 51) .leaf) (nat_lit 20282409603651670740675588063232)
  (nat_lit 50) (.node (.node .leaf (nat_lit 20282409603651670986905797858048) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670986905797858049) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670986905797858050) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670986910376919808) (nat_lit 51) .leaf) (nat_lit 20282409603651670988001014522368)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670988001014522369) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670988001014522370) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670988005325148672) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670988009904275968) (nat_lit 51) .leaf) (nat_lit 20282409603651670989100541812992)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670989104852504832) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651671004493689000448) (nat_lit 51) .leaf) (nat_lit
  20282409603651671004493689000449) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671004493689000450) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651671004498251284992) (nat_lit 51) .leaf) (nat_lit 20282409603651671004502830350848)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671005593199513856) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651671005597778575616) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651671005597779694080) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651671006761446281216) (nat_lit 51) .leaf) (nat_lit 20282409603651671022086142427392)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671022090704716032) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651671023254372417536) (nat_lit 51) .leaf) (nat_lit
  20282409603651671287077052420864) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671288172000649728) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651671288176579711488) (nat_lit 51) .leaf) (nat_lit 20282409603651671304664926786048)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671304669505847808) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651671305833173553408) (nat_lit 51) .leaf))) (nat_lit
  40564819207303341129373777535748) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  40564819207303341129378356597521) (nat_lit 51) .leaf) (nat_lit 40564819207303341130473304826369)
  (nat_lit 51) .leaf) (nat_lit 40564819207303341130477883888144) (nat_lit 51) (.node (.node .leaf
  (nat_lit 40564819207303341146966230962689) (nat_lit 51) .leaf) (nat_lit
  40564819207303341146970810024464) (nat_lit 51) .leaf)) (nat_lit
  40564819207303341148134477730048) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  40564819207303341429545032098562) (nat_lit 51) .leaf) (nat_lit 40564819207303341430713278865920)
  (nat_lit 51) .leaf) (nat_lit 40564819207303341447206205002240) (nat_lit 51) (.node .leaf
  (nat_lit 40564819207303341729785006138112) (nat_lit 51) .leaf)))))))
theorem hP37 : tP37.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 16383) As37 tP37) =
  true :=
  by decide +kernel
theorem hQ37 : tQ37.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 143165576) (nat_lit
  80) Et37 tP37 tQ37) = true :=
  by decide +kernel
theorem class37 : PoleClass 3 6 A37 E37 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V37 (nat_lit 80) tP37 tQ37 p l :=
  poleClass_of_checks F37 (As := As37) (nz := (nat_lit 16383)) (Es := Es37)
    (Et := Et37) (C := C37) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP37 hQ37 (by decide +kernel)
theorem codes37 : codesOk 3 6 (nat_lit 42) A37 E37 tE37 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 37. -/
def tL37 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) (.node .leaf (nat_lit 1118483) (nat_lit 3) .leaf)) (nat_lit 1118497)
  (nat_lit 3) (.node (.node .leaf (nat_lit 1118498) (nat_lit 3) .leaf) (nat_lit 1118737) (nat_lit
  3) .leaf)) (nat_lit 1118738) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1118753) (nat_lit
  3) .leaf) (nat_lit 1122577) (nat_lit 3) (.node .leaf (nat_lit 1122578) (nat_lit 3) .leaf))
  (nat_lit 1122593) (nat_lit 3) (.node (.node .leaf (nat_lit 1122833) (nat_lit 3) .leaf) (nat_lit
  1126673) (nat_lit 3) .leaf))) (nat_lit 1184017) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 1184018) (nat_lit 1) .leaf) (nat_lit 1184033) (nat_lit 1) (.node .leaf (nat_lit
  1184273) (nat_lit 1) .leaf)) (nat_lit 1188113) (nat_lit 1) (.node (.node .leaf (nat_lit 1249553)
  (nat_lit 0) .leaf) (nat_lit 2167057) (nat_lit 0) .leaf)) (nat_lit 2167058) (nat_lit 1) (.node
  (.node (.node .leaf (nat_lit 2167073) (nat_lit 1) .leaf) (nat_lit 2167313) (nat_lit 1) .leaf)
  (nat_lit 2171153) (nat_lit 1) (.node (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf) (nat_lit
  17895697) (nat_lit 3) .leaf)))) (nat_lit 17895698) (nat_lit 3) (.node (.node (.node (.node
  (.node .leaf (nat_lit 17895699) (nat_lit 3) .leaf) (nat_lit 17895713) (nat_lit 3) (.node .leaf
  (nat_lit 17895714) (nat_lit 3) .leaf)) (nat_lit 17895729) (nat_lit 3) (.node (.node .leaf
  (nat_lit 17895953) (nat_lit 3) .leaf) (nat_lit 17899793) (nat_lit 3) .leaf)) (nat_lit 17900049)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17961233) (nat_lit 3) .leaf) (nat_lit 17961489)
  (nat_lit 3) .leaf) (nat_lit 17965329) (nat_lit 3) (.node (.node .leaf (nat_lit 18944273)
  (nat_lit 3) .leaf) (nat_lit 18944529) (nat_lit 3) .leaf))) (nat_lit 18948369) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 19009809) (nat_lit 0) .leaf) (nat_lit 34672913) (nat_lit 3)
  (.node .leaf (nat_lit 34672914) (nat_lit 3) .leaf)) (nat_lit 34672915) (nat_lit 3) (.node (.node
  .leaf (nat_lit 34677265) (nat_lit 3) .leaf) (nat_lit 34738449) (nat_lit 3) .leaf)) (nat_lit
  34738705) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34742545) (nat_lit 3) .leaf) (nat_lit
  35721489) (nat_lit 3) .leaf) (nat_lit 35721745) (nat_lit 3) (.node (.node .leaf (nat_lit
  35725585) (nat_lit 3) .leaf) (nat_lit 35787025) (nat_lit 3) .leaf)))))
theorem labs37 : tL37.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V37 (nat_lit 80) tP37 tQ37 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 37 with their checks. -/
noncomputable def cert37 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 42), A37, E37, tE37, tL37, _, class37, codes37, labs37⟩

/-- The orders for the states without numerators. -/
def tP38 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17)
  (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node
  (.node .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 48) (nat_lit 9) .leaf) (nat_lit 49)
  (nat_lit 10) (.node .leaf (nat_lit 256) (nat_lit 17) .leaf))) (nat_lit 272) (nat_lit 10) (.node
  (.node (.node (.node .leaf (nat_lit 288) (nat_lit 10) .leaf) (nat_lit 304) (nat_lit 10) .leaf)
  (nat_lit 512) (nat_lit 17) (.node .leaf (nat_lit 528) (nat_lit 18) .leaf)) (nat_lit 544)
  (nat_lit 10) (.node (.node (.node .leaf (nat_lit 768) (nat_lit 17) .leaf) (nat_lit 784) (nat_lit
  18) .leaf) (nat_lit 4096) (nat_lit 25) (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf))))
  (nat_lit 4352) (nat_lit 18) (.node (.node (.node (.node (.node .leaf (nat_lit 4608) (nat_lit 18)
  .leaf) (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8193) (nat_lit 26) (.node .leaf (nat_lit
  8448) (nat_lit 26) .leaf)) (nat_lit 65536) (nat_lit 33) (.node (.node (.node .leaf (nat_lit
  65537) (nat_lit 2) .leaf) (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 66048) (nat_lit 18)
  (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf))) (nat_lit 131073) (nat_lit 34) (.node (.node
  (.node (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf) (nat_lit 1048576) (nat_lit 41) .leaf)
  (nat_lit 1048577) (nat_lit 2) (.node .leaf (nat_lit 1048578) (nat_lit 2) .leaf)) (nat_lit
  1048592) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 1048593) (nat_lit 3) .leaf) (nat_lit
  1048594) (nat_lit 3) .leaf) (nat_lit 1048608) (nat_lit 10) (.node .leaf (nat_lit 1048609)
  (nat_lit 11) .leaf))))) (nat_lit 1048610) (nat_lit 3) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1048624) (nat_lit 10) .leaf) (nat_lit 1048625) (nat_lit 11) .leaf) (nat_lit
  1048626) (nat_lit 3) (.node (.node .leaf (nat_lit 1048832) (nat_lit 18) .leaf) (nat_lit 1048848)
  (nat_lit 11) .leaf)) (nat_lit 1048864) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 1048880)
  (nat_lit 11) .leaf) (nat_lit 1049088) (nat_lit 18) .leaf) (nat_lit 1049104) (nat_lit 19) (.node
  .leaf (nat_lit 1049120) (nat_lit 11) .leaf))) (nat_lit 1049344) (nat_lit 18) (.node (.node
  (.node (.node .leaf (nat_lit 1049360) (nat_lit 19) .leaf) (nat_lit 1052672) (nat_lit 26) .leaf)
  (nat_lit 1052673) (nat_lit 3) (.node .leaf (nat_lit 1052674) (nat_lit 3) .leaf)) (nat_lit
  1052928) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 1053184) (nat_lit 19) .leaf) (nat_lit
  1056768) (nat_lit 26) .leaf) (nat_lit 1056769) (nat_lit 27) (.node .leaf (nat_lit 1056770)
  (nat_lit 3) .leaf)))) (nat_lit 1057024) (nat_lit 27) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1114112) (nat_lit 34) .leaf) (nat_lit 1114113) (nat_lit 3) .leaf) (nat_lit 1114114)
  (nat_lit 3) (.node .leaf (nat_lit 1114368) (nat_lit 19) .leaf)) (nat_lit 1114624) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 1179648) (nat_lit 34) .leaf) (nat_lit 1179649) (nat_lit 35)
  .leaf) (nat_lit 1179650) (nat_lit 3) (.node .leaf (nat_lit 1179904) (nat_lit 35) .leaf)))
  (nat_lit 2097152) (nat_lit 41) (.node (.node (.node (.node .leaf (nat_lit 2097153) (nat_lit 42)
  .leaf) (nat_lit 2097168) (nat_lit 42) .leaf) (nat_lit 2097169) (nat_lit 43) (.node .leaf
  (nat_lit 2097170) (nat_lit 3) .leaf)) (nat_lit 2097184) (nat_lit 10) (.node (.node (.node .leaf
  (nat_lit 2097185) (nat_lit 11) .leaf) (nat_lit 2097186) (nat_lit 3) .leaf) (nat_lit 2097200)
  (nat_lit 10) (.node .leaf (nat_lit 2097201) (nat_lit 11) .leaf)))))) (nat_lit 2097202) (nat_lit
  3) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2097408) (nat_lit 42) .leaf)
  (nat_lit 2097424) (nat_lit 43) .leaf) (nat_lit 2097440) (nat_lit 11) (.node (.node .leaf
  (nat_lit 2097456) (nat_lit 11) .leaf) (nat_lit 2097680) (nat_lit 19) .leaf)) (nat_lit 2097696)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 2101248) (nat_lit 42) .leaf) (nat_lit 2101249)
  (nat_lit 43) .leaf) (nat_lit 2101250) (nat_lit 3) (.node .leaf (nat_lit 2101264) (nat_lit 42)
  .leaf))) (nat_lit 2101265) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 2101266)
  (nat_lit 3) .leaf) (nat_lit 2101504) (nat_lit 43) .leaf) (nat_lit 2101520) (nat_lit 43) (.node
  .leaf (nat_lit 2101760) (nat_lit 19) .leaf)) (nat_lit 2101776) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 2105344) (nat_lit 26) .leaf) (nat_lit 2105345) (nat_lit 27) .leaf) (nat_lit
  2105346) (nat_lit 3) (.node .leaf (nat_lit 2105600) (nat_lit 27) .leaf)))) (nat_lit 2162688)
  (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit 2162689) (nat_lit 43) .leaf)
  (nat_lit 2162690) (nat_lit 3) .leaf) (nat_lit 2162704) (nat_lit 42) (.node .leaf (nat_lit
  2162705) (nat_lit 43) .leaf)) (nat_lit 2162706) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  2162944) (nat_lit 43) .leaf) (nat_lit 2162960) (nat_lit 43) .leaf) (nat_lit 2163200) (nat_lit
  19) (.node .leaf (nat_lit 2163216) (nat_lit 19) .leaf))) (nat_lit 2228224) (nat_lit 34) (.node
  (.node (.node (.node .leaf (nat_lit 2228225) (nat_lit 35) .leaf) (nat_lit 2228226) (nat_lit 3)
  .leaf) (nat_lit 2228480) (nat_lit 35) (.node .leaf (nat_lit 3145744) (nat_lit 42) .leaf))
  (nat_lit 3145745) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 3145760) (nat_lit 10) .leaf)
  (nat_lit 3145761) (nat_lit 11) .leaf) (nat_lit 3145776) (nat_lit 10) (.node .leaf (nat_lit
  3145777) (nat_lit 11) .leaf))))) (nat_lit 3145778) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 3146000) (nat_lit 43) .leaf) (nat_lit 3146016) (nat_lit 11) .leaf)
  (nat_lit 3146032) (nat_lit 11) (.node (.node .leaf (nat_lit 3149824) (nat_lit 42) .leaf)
  (nat_lit 3149825) (nat_lit 43) .leaf)) (nat_lit 3149840) (nat_lit 42) (.node (.node (.node .leaf
  (nat_lit 3149841) (nat_lit 43) .leaf) (nat_lit 3149856) (nat_lit 10) .leaf) (nat_lit 3149857)
  (nat_lit 11) (.node .leaf (nat_lit 3149858) (nat_lit 3) .leaf))) (nat_lit 3150096) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 3150112) (nat_lit 11) .leaf) (nat_lit 3153921)
  (nat_lit 27) .leaf) (nat_lit 3153936) (nat_lit 26) (.node .leaf (nat_lit 3153937) (nat_lit 27)
  .leaf)) (nat_lit 3153938) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 3154192) (nat_lit 27)
  .leaf) (nat_lit 3211264) (nat_lit 42) .leaf) (nat_lit 3211265) (nat_lit 43) (.node .leaf
  (nat_lit 3211280) (nat_lit 42) .leaf)))) (nat_lit 3211281) (nat_lit 43) (.node (.node (.node
  (.node (.node .leaf (nat_lit 3211296) (nat_lit 10) .leaf) (nat_lit 3211297) (nat_lit 11) .leaf)
  (nat_lit 3211298) (nat_lit 3) (.node .leaf (nat_lit 3211536) (nat_lit 43) .leaf)) (nat_lit
  3211552) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 3215361) (nat_lit 43) .leaf) (nat_lit
  3215376) (nat_lit 42) .leaf) (nat_lit 3215377) (nat_lit 43) (.node .leaf (nat_lit 3215378)
  (nat_lit 3) .leaf))) (nat_lit 3215392) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit
  3215393) (nat_lit 11) .leaf) (nat_lit 3215394) (nat_lit 3) .leaf) (nat_lit 3215632) (nat_lit 43)
  (.node .leaf (nat_lit 3215648) (nat_lit 11) .leaf)) (nat_lit 3276801) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 3276816) (nat_lit 34) .leaf) (nat_lit 3276817) (nat_lit 35) .leaf)
  (nat_lit 3276818) (nat_lit 3) (.node .leaf (nat_lit 3277072) (nat_lit 35) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ38 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914323419648)
  (nat_lit 49) .leaf) (nat_lit 75557863725914323419664) (nat_lit 50) (.node .leaf (nat_lit
  75557863725914323419680) (nat_lit 50) .leaf)) (nat_lit 75557863725914323419904) (nat_lit 49)
  (.node (.node .leaf (nat_lit 75557863725914323419920) (nat_lit 50) .leaf) (nat_lit
  75557863725914323419936) (nat_lit 50) .leaf)) (nat_lit 75557863725914323423744) (nat_lit 50)
  (.node (.node (.node .leaf (nat_lit 75557863725914323424000) (nat_lit 50) .leaf) (nat_lit
  75557863725914323485184) (nat_lit 50) (.node .leaf (nat_lit 75557863725914323485440) (nat_lit
  50) .leaf)) (nat_lit 75557863725914324467984) (nat_lit 50) (.node (.node .leaf (nat_lit
  75557863725914324467985) (nat_lit 51) .leaf) (nat_lit 75557863725914324468000) (nat_lit 50)
  .leaf))) (nat_lit 75557863725914324468001) (nat_lit 51) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914324468016) (nat_lit 50) .leaf) (nat_lit 75557863725914324468017) (nat_lit
  51) (.node .leaf (nat_lit 75557863725914324468240) (nat_lit 51) .leaf)) (nat_lit
  75557863725914324468256) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914324468272)
  (nat_lit 51) .leaf) (nat_lit 75557863725914324468496) (nat_lit 51) .leaf)) (nat_lit
  75557863725914324468512) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914324472064) (nat_lit 50) .leaf) (nat_lit 75557863725914324472065) (nat_lit 51)
  .leaf) (nat_lit 75557863725914324472080) (nat_lit 50) (.node (.node .leaf (nat_lit
  75557863725914324472081) (nat_lit 51) .leaf) (nat_lit 75557863725914324472320) (nat_lit 51)
  .leaf)))) (nat_lit 75557863725914324472336) (nat_lit 51) (.node (.node (.node (.node (.node
  .leaf (nat_lit 75557863725914324472576) (nat_lit 51) .leaf) (nat_lit 75557863725914324472592)
  (nat_lit 51) (.node .leaf (nat_lit 75557863725914324476160) (nat_lit 50) .leaf)) (nat_lit
  75557863725914324476161) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914324476416)
  (nat_lit 51) .leaf) (nat_lit 75557863725914324533504) (nat_lit 50) .leaf)) (nat_lit
  75557863725914324533505) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914324533520) (nat_lit 50) .leaf) (nat_lit 75557863725914324533521) (nat_lit 51)
  .leaf) (nat_lit 75557863725914324533760) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914324533776) (nat_lit 51) .leaf) (nat_lit 75557863725914324534016) (nat_lit 51)
  .leaf))) (nat_lit 75557863725914324534032) (nat_lit 51) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914324599040) (nat_lit 50) .leaf) (nat_lit 75557863725914324599041) (nat_lit
  51) (.node .leaf (nat_lit 75557863725914324599296) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325516337) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914325516592)
  (nat_lit 51) .leaf) (nat_lit 75557863725914325516593) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325516594) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914325516848) (nat_lit 51) .leaf) (nat_lit 75557863725914325520417) (nat_lit 51)
  .leaf) (nat_lit 75557863725914325520672) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914325520673) (nat_lit 51) .leaf) (nat_lit 75557863725914325520674) (nat_lit 51)
  .leaf))))) (nat_lit 75557863725914325520928) (nat_lit 51) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 75557863725914325521184) (nat_lit 51) .leaf) (nat_lit
  75557863725914325524497) (nat_lit 51) (.node .leaf (nat_lit 75557863725914325524752) (nat_lit
  51) .leaf)) (nat_lit 75557863725914325524753) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914325524754) (nat_lit 51) .leaf) (nat_lit 75557863725914325525008) (nat_lit 51)
  .leaf)) (nat_lit 75557863725914325581857) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914325582112) (nat_lit 51) .leaf) (nat_lit 75557863725914325582113) (nat_lit 51)
  (.node .leaf (nat_lit 75557863725914325582114) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325582368) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914325582624)
  (nat_lit 51) .leaf) (nat_lit 75557863725914325585937) (nat_lit 51) .leaf))) (nat_lit
  75557863725914325586192) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  75557863725914325586193) (nat_lit 51) .leaf) (nat_lit 75557863725914325586194) (nat_lit 51)
  (.node .leaf (nat_lit 75557863725914325586209) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325586210) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914325586448)
  (nat_lit 51) .leaf) (nat_lit 75557863725914325586464) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325586704) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914325647377) (nat_lit 51) .leaf) (nat_lit 75557863725914325647632) (nat_lit 51)
  .leaf) (nat_lit 75557863725914325647633) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914325647634) (nat_lit 51) .leaf) (nat_lit 75557863725914325647888) (nat_lit 51)
  .leaf)))) (nat_lit 75557863725914326634546) (nat_lit 51) (.node (.node (.node (.node (.node
  .leaf (nat_lit 75557863725914326634800) (nat_lit 51) .leaf) (nat_lit 75557863725914326634801)
  (nat_lit 51) (.node .leaf (nat_lit 75557863725914326634802) (nat_lit 51) .leaf)) (nat_lit
  75557863725914326635056) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914326638626)
  (nat_lit 51) .leaf) (nat_lit 75557863725914326638880) (nat_lit 51) .leaf)) (nat_lit
  75557863725914326638881) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914326638882) (nat_lit 51) .leaf) (nat_lit 75557863725914326639136) (nat_lit 51)
  .leaf) (nat_lit 75557863725914326700066) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914326700320) (nat_lit 51) .leaf) (nat_lit 75557863725914326700321) (nat_lit 51)
  .leaf))) (nat_lit 75557863725914326700322) (nat_lit 51) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914326700576) (nat_lit 51) .leaf) (nat_lit 151115727451828647891744)
  (nat_lit 51) (.node .leaf (nat_lit 151115727451828647953184) (nat_lit 51) .leaf)) (nat_lit
  151115727451828647957264) (nat_lit 51) (.node (.node .leaf (nat_lit 151115727451828649005617)
  (nat_lit 51) .leaf) (nat_lit 151115727451828649005872) (nat_lit 51) .leaf)) (nat_lit
  151115727451828649009697) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  151115727451828649009952) (nat_lit 51) .leaf) (nat_lit 151115727451828649071137) (nat_lit 51)
  .leaf) (nat_lit 151115727451828649071392) (nat_lit 51) (.node (.node .leaf (nat_lit
  151115727451828650123826) (nat_lit 51) .leaf) (nat_lit 151115727451828650124080) (nat_lit 51)
  .leaf))))))
theorem hP38 : tP38.all (stepPk (nat_lit 2401919801264264) (nat_lit 127) As38 tP38) = true :=
  by decide +kernel
theorem hQ38 : tQ38.all (stepQk (nat_lit 2401919801264264) (nat_lit 143165576) (nat_lit 52) Et38
  tP38 tQ38) = true :=
  by decide +kernel
theorem class38 : PoleClass 3 6 A38 E38 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V38 (nat_lit 52) tP38 tQ38 p l :=
  poleClass_of_checks F38 (As := As38) (nz := (nat_lit 127)) (Es := Es38)
    (Et := Et38) (C := C38) (mk := (nat_lit 1351815776311528754169261392573515162616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP38 hQ38 (by decide +kernel)
theorem codes38 : codesOk 3 6 (nat_lit 43) A38 E38 tE38 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 38. -/
def tL38 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) .leaf) (nat_lit 1118497) (nat_lit 2) (.node (.node .leaf (nat_lit 1118498)
  (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 3) .leaf)) (nat_lit 1118738) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 2) .leaf)
  (nat_lit 1184017) (nat_lit 1) (.node .leaf (nat_lit 1184018) (nat_lit 1) .leaf))) (nat_lit
  1184033) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 1188113) (nat_lit 1) .leaf)
  (nat_lit 2167057) (nat_lit 1) .leaf) (nat_lit 2167073) (nat_lit 1) (.node .leaf (nat_lit
  2171153) (nat_lit 1) .leaf)) (nat_lit 2232593) (nat_lit 1) (.node (.node (.node .leaf (nat_lit
  17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) .leaf) (nat_lit 17895713) (nat_lit
  3) (.node .leaf (nat_lit 17895953) (nat_lit 3) .leaf)))) (nat_lit 17899793) (nat_lit 3) (.node
  (.node (.node (.node (.node .leaf (nat_lit 17899809) (nat_lit 3) .leaf) (nat_lit 17961233)
  (nat_lit 3) .leaf) (nat_lit 17961249) (nat_lit 2) (.node .leaf (nat_lit 17965329) (nat_lit 3)
  .leaf)) (nat_lit 18944273) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 18944289) (nat_lit 2)
  .leaf) (nat_lit 18948369) (nat_lit 3) .leaf) (nat_lit 19009809) (nat_lit 1) (.node .leaf
  (nat_lit 34672913) (nat_lit 3) .leaf))) (nat_lit 34672914) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 34673169) (nat_lit 3) .leaf) (nat_lit 34677025) (nat_lit 3) .leaf)
  (nat_lit 34738449) (nat_lit 3) (.node .leaf (nat_lit 34738465) (nat_lit 3) .leaf)) (nat_lit
  34742545) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit
  35721505) (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) (.node .leaf (nat_lit 35787025)
  (nat_lit 3) .leaf)))))
theorem labs38 : tL38.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V38 (nat_lit 52) tP38 tQ38 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 38 with their checks. -/
noncomputable def cert38 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 43), A38, E38, tE38, tL38, _, class38, codes38, labs38⟩

end QED.FourLoop.SetThree.Num.PoleAll
