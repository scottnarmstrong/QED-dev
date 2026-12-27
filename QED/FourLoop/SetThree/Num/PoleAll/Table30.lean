/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone35

/-!
# Classes of faces: tables of the pole orders

For the classes 68 to 68 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP68 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16)
  (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) .leaf))
  (nat_lit 33) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit
  256) (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf)) (nat_lit 258) (nat_lit 2)
  (.node (.node .leaf (nat_lit 272) (nat_lit 10) .leaf) (nat_lit 273) (nat_lit 3) .leaf)))
  (nat_lit 288) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf)
  (nat_lit 513) (nat_lit 18) (.node .leaf (nat_lit 528) (nat_lit 18) .leaf)) (nat_lit 529)
  (nat_lit 19) (.node (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097) (nat_lit 2)
  .leaf)) (nat_lit 4098) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf)
  (nat_lit 8193) (nat_lit 26) .leaf) (nat_lit 8194) (nat_lit 2) (.node (.node .leaf (nat_lit
  12288) (nat_lit 25) .leaf) (nat_lit 12289) (nat_lit 26) .leaf)))) (nat_lit 65536) (nat_lit 33)
  (.node (.node (.node (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 65538)
  (nat_lit 2) (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf)) (nat_lit 131073) (nat_lit 34)
  (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048577) (nat_lit 2) .leaf))
  (nat_lit 1048578) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1048832) (nat_lit 18) .leaf)
  (nat_lit 1048833) (nat_lit 3) .leaf) (nat_lit 1048834) (nat_lit 3) (.node (.node .leaf (nat_lit
  1049088) (nat_lit 18) .leaf) (nat_lit 1049089) (nat_lit 19) .leaf))) (nat_lit 1049090) (nat_lit
  3) (.node (.node (.node (.node .leaf (nat_lit 1049104) (nat_lit 18) .leaf) (nat_lit 1049105)
  (nat_lit 19) (.node .leaf (nat_lit 1049120) (nat_lit 10) .leaf)) (nat_lit 1049344) (nat_lit 18)
  (.node (.node .leaf (nat_lit 1049345) (nat_lit 19) .leaf) (nat_lit 1049360) (nat_lit 18) .leaf))
  (nat_lit 1049361) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 1052672) (nat_lit 26) .leaf)
  (nat_lit 1052673) (nat_lit 3) .leaf) (nat_lit 1052674) (nat_lit 3) (.node (.node .leaf (nat_lit
  1056768) (nat_lit 26) .leaf) (nat_lit 1056769) (nat_lit 27) .leaf))))) (nat_lit 1056770)
  (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1060864) (nat_lit 26)
  .leaf) (nat_lit 1060865) (nat_lit 27) (.node .leaf (nat_lit 1114112) (nat_lit 34) .leaf))
  (nat_lit 1114113) (nat_lit 3) (.node (.node .leaf (nat_lit 1114114) (nat_lit 3) .leaf) (nat_lit
  1179648) (nat_lit 34) .leaf)) (nat_lit 1179649) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  2097152) (nat_lit 41) .leaf) (nat_lit 2097153) (nat_lit 42) (.node .leaf (nat_lit 2097408)
  (nat_lit 42) .leaf)) (nat_lit 2097409) (nat_lit 43) (.node (.node .leaf (nat_lit 2097410)
  (nat_lit 3) .leaf) (nat_lit 2097664) (nat_lit 18) .leaf))) (nat_lit 2097665) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 2097666) (nat_lit 3) .leaf) (nat_lit 2097920) (nat_lit 18)
  (.node .leaf (nat_lit 2097921) (nat_lit 19) .leaf)) (nat_lit 2097936) (nat_lit 18) (.node (.node
  .leaf (nat_lit 2097937) (nat_lit 19) .leaf) (nat_lit 2101248) (nat_lit 42) .leaf)) (nat_lit
  2101249) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 2101250) (nat_lit 3) .leaf) (nat_lit
  2101504) (nat_lit 42) .leaf) (nat_lit 2101505) (nat_lit 43) (.node (.node .leaf (nat_lit
  2101506) (nat_lit 3) .leaf) (nat_lit 2105344) (nat_lit 26) .leaf)))) (nat_lit 2105345) (nat_lit
  27) (.node (.node (.node (.node (.node .leaf (nat_lit 2105346) (nat_lit 3) .leaf) (nat_lit
  2109440) (nat_lit 26) (.node .leaf (nat_lit 2109441) (nat_lit 27) .leaf)) (nat_lit 2162688)
  (nat_lit 42) (.node (.node .leaf (nat_lit 2162689) (nat_lit 43) .leaf) (nat_lit 2162690)
  (nat_lit 3) .leaf)) (nat_lit 2228224) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 2228225)
  (nat_lit 35) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777232) (nat_lit 10)
  (.node (.node .leaf (nat_lit 16777248) (nat_lit 10) .leaf) (nat_lit 16781312) (nat_lit 26)
  .leaf))) (nat_lit 16785408) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 33554432)
  (nat_lit 49) .leaf) (nat_lit 33554448) (nat_lit 50) (.node .leaf (nat_lit 33554464) (nat_lit 10)
  .leaf)) (nat_lit 33558528) (nat_lit 50) (.node (.node .leaf (nat_lit 50331648) (nat_lit 49)
  .leaf) (nat_lit 50331664) (nat_lit 50) .leaf)) (nat_lit 268435456) (nat_lit 57) (.node (.node
  (.node .leaf (nat_lit 268435472) (nat_lit 10) .leaf) (nat_lit 268435488) (nat_lit 10) .leaf)
  (nat_lit 536870912) (nat_lit 57) (.node (.node .leaf (nat_lit 536870928) (nat_lit 58) .leaf)
  (nat_lit 4294967296) (nat_lit 65) .leaf)))))) (nat_lit 4294967312) (nat_lit 10) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 4294967328) (nat_lit 10) .leaf) (nat_lit
  4294967552) (nat_lit 18) (.node .leaf (nat_lit 4294967568) (nat_lit 11) .leaf)) (nat_lit
  4294967584) (nat_lit 11) (.node (.node .leaf (nat_lit 4294967808) (nat_lit 18) .leaf) (nat_lit
  4294967809) (nat_lit 18) .leaf)) (nat_lit 4294967810) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 4294967824) (nat_lit 19) .leaf) (nat_lit 4294967825) (nat_lit 19) (.node .leaf (nat_lit
  4294967840) (nat_lit 11) .leaf)) (nat_lit 4294968064) (nat_lit 18) (.node (.node .leaf (nat_lit
  4294968065) (nat_lit 18) .leaf) (nat_lit 4294968080) (nat_lit 19) .leaf))) (nat_lit 4294968081)
  (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 4296016384) (nat_lit 18) .leaf) (nat_lit
  4296016385) (nat_lit 19) (.node .leaf (nat_lit 4296016386) (nat_lit 3) .leaf)) (nat_lit
  4296016400) (nat_lit 19) (.node (.node .leaf (nat_lit 4296016401) (nat_lit 19) .leaf) (nat_lit
  4296016416) (nat_lit 11) .leaf)) (nat_lit 4296016640) (nat_lit 18) (.node (.node (.node .leaf
  (nat_lit 4296016641) (nat_lit 19) .leaf) (nat_lit 4296016656) (nat_lit 19) .leaf) (nat_lit
  4296016657) (nat_lit 19) (.node (.node .leaf (nat_lit 4297065216) (nat_lit 18) .leaf) (nat_lit
  4297065217) (nat_lit 19) .leaf)))) (nat_lit 4297065232) (nat_lit 19) (.node (.node (.node (.node
  (.node .leaf (nat_lit 4297065233) (nat_lit 19) .leaf) (nat_lit 4311744512) (nat_lit 50) (.node
  .leaf (nat_lit 4311744528) (nat_lit 11) .leaf)) (nat_lit 4311744544) (nat_lit 11) (.node (.node
  .leaf (nat_lit 4328521728) (nat_lit 50) .leaf) (nat_lit 4328521744) (nat_lit 51) .leaf))
  (nat_lit 4328521760) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 4345298944) (nat_lit 50)
  .leaf) (nat_lit 4345298960) (nat_lit 51) .leaf) (nat_lit 4563402752) (nat_lit 58) (.node (.node
  .leaf (nat_lit 4563402768) (nat_lit 11) .leaf) (nat_lit 4563402784) (nat_lit 11) .leaf)))
  (nat_lit 4831838208) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 4831838224)
  (nat_lit 59) .leaf) (nat_lit 8589934592) (nat_lit 65) (.node .leaf (nat_lit 8589934608) (nat_lit
  66) .leaf)) (nat_lit 8589934848) (nat_lit 66) (.node (.node .leaf (nat_lit 8589934864) (nat_lit
  67) .leaf) (nat_lit 8589934880) (nat_lit 11) .leaf)) (nat_lit 8589935104) (nat_lit 18) (.node
  (.node (.node .leaf (nat_lit 8589935120) (nat_lit 19) .leaf) (nat_lit 8589935136) (nat_lit 11)
  .leaf) (nat_lit 8589935360) (nat_lit 18) (.node (.node .leaf (nat_lit 8589935361) (nat_lit 18)
  .leaf) (nat_lit 8589935376) (nat_lit 19) .leaf))))) (nat_lit 8589935377) (nat_lit 19) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 8590983936) (nat_lit 18) .leaf) (nat_lit
  8590983937) (nat_lit 19) (.node .leaf (nat_lit 8590983952) (nat_lit 19) .leaf)) (nat_lit
  8590983953) (nat_lit 19) (.node (.node .leaf (nat_lit 8606711808) (nat_lit 66) .leaf) (nat_lit
  8606711824) (nat_lit 67) .leaf)) (nat_lit 8606711840) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 8606712064) (nat_lit 66) .leaf) (nat_lit 8606712080) (nat_lit 67) .leaf) (nat_lit
  8606712096) (nat_lit 11) (.node (.node .leaf (nat_lit 8623489024) (nat_lit 50) .leaf) (nat_lit
  8623489040) (nat_lit 51) .leaf))) (nat_lit 8623489056) (nat_lit 11) (.node (.node (.node (.node
  .leaf (nat_lit 8640266240) (nat_lit 50) .leaf) (nat_lit 8640266256) (nat_lit 51) (.node .leaf
  (nat_lit 8858370048) (nat_lit 66) .leaf)) (nat_lit 8858370064) (nat_lit 67) (.node (.node .leaf
  (nat_lit 8858370080) (nat_lit 11) .leaf) (nat_lit 9126805504) (nat_lit 58) .leaf)) (nat_lit
  9126805520) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf)
  (nat_lit 1099511627776) (nat_lit 81) .leaf) (nat_lit 1099511693312) (nat_lit 34) (.node (.node
  .leaf (nat_lit 1099511758848) (nat_lit 34) .leaf) (nat_lit 1099511758849) (nat_lit 34) .leaf))))
  (nat_lit 1099512807424) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit
  1099512807425) (nat_lit 35) .leaf) (nat_lit 1099528404992) (nat_lit 50) (.node .leaf (nat_lit
  1099545182208) (nat_lit 50) .leaf)) (nat_lit 1099561959424) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1099561959440) (nat_lit 50) .leaf) (nat_lit 1103856926720) (nat_lit 50) .leaf))
  (nat_lit 1103856926736) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1168231104512) (nat_lit
  74) .leaf) (nat_lit 2199023255552) (nat_lit 81) .leaf) (nat_lit 2199023321088) (nat_lit 82)
  (.node (.node .leaf (nat_lit 2199023386624) (nat_lit 34) .leaf) (nat_lit 2199040032768) (nat_lit
  82) .leaf))) (nat_lit 2199040098304) (nat_lit 82) (.node (.node (.node (.node .leaf (nat_lit
  2199056809984) (nat_lit 50) .leaf) (nat_lit 2199073587200) (nat_lit 50) (.node .leaf (nat_lit
  2267742732288) (nat_lit 82) .leaf)) (nat_lit 17592186044416) (nat_lit 89) (.node (.node .leaf
  (nat_lit 17592186048512) (nat_lit 26) .leaf) (nat_lit 17592186052608) (nat_lit 26) .leaf))
  (nat_lit 17592186056704) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 17592186056705)
  (nat_lit 26) .leaf) (nat_lit 17592187105280) (nat_lit 26) .leaf) (nat_lit 17592187105281)
  (nat_lit 27) (.node (.node .leaf (nat_lit 17592454479872) (nat_lit 58) .leaf) (nat_lit
  17592722915328) (nat_lit 58) .leaf))))))) (nat_lit 17592722915344) (nat_lit 58) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17597017882624) (nat_lit 58) .leaf)
  (nat_lit 17597017882640) (nat_lit 59) (.node .leaf (nat_lit 17660905521152) (nat_lit 74) .leaf))
  (nat_lit 35184372088832) (nat_lit 89) (.node (.node .leaf (nat_lit 35184372092928) (nat_lit 90)
  .leaf) (nat_lit 35184372097024) (nat_lit 26) .leaf)) (nat_lit 35184372101120) (nat_lit 26)
  (.node (.node (.node .leaf (nat_lit 35184640524288) (nat_lit 90) .leaf) (nat_lit 35184640528384)
  (nat_lit 90) (.node .leaf (nat_lit 35184908959744) (nat_lit 58) .leaf)) (nat_lit 35253091565568)
  (nat_lit 90) (.node (.node .leaf (nat_lit 281474976710656) (nat_lit 97) .leaf) (nat_lit
  281474976714752) (nat_lit 26) .leaf))) (nat_lit 281474976718848) (nat_lit 26) (.node (.node
  (.node (.node .leaf (nat_lit 281474976722944) (nat_lit 26) .leaf) (nat_lit 281474977759232)
  (nat_lit 42) (.node .leaf (nat_lit 281474977763328) (nat_lit 27) .leaf)) (nat_lit
  281474977767424) (nat_lit 27) (.node (.node .leaf (nat_lit 281474977771520) (nat_lit 27) .leaf)
  (nat_lit 281474978807808) (nat_lit 42) .leaf)) (nat_lit 281474978807809) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 281474978808064) (nat_lit 42) .leaf) (nat_lit 281474978808065)
  (nat_lit 43) .leaf) (nat_lit 281474978808066) (nat_lit 3) (.node (.node .leaf (nat_lit
  281474978811904) (nat_lit 43) .leaf) (nat_lit 281474978811905) (nat_lit 43) .leaf)))) (nat_lit
  281474978811906) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 281474978812160)
  (nat_lit 43) .leaf) (nat_lit 281474978812161) (nat_lit 43) (.node .leaf (nat_lit
  281474978812162) (nat_lit 3) .leaf)) (nat_lit 281474978816000) (nat_lit 27) (.node (.node .leaf
  (nat_lit 281474978816001) (nat_lit 27) .leaf) (nat_lit 281474978816002) (nat_lit 3) .leaf))
  (nat_lit 281474978820096) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 281474978820097)
  (nat_lit 27) .leaf) (nat_lit 281474978873344) (nat_lit 42) .leaf) (nat_lit 281474978873345)
  (nat_lit 43) (.node (.node .leaf (nat_lit 281474978873346) (nat_lit 3) .leaf) (nat_lit
  281474993487872) (nat_lit 50) .leaf))) (nat_lit 281474993491968) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 281474993496064) (nat_lit 27) .leaf) (nat_lit 281475010265088)
  (nat_lit 50) (.node .leaf (nat_lit 281475010269184) (nat_lit 51) .leaf)) (nat_lit
  281475027042304) (nat_lit 50) (.node (.node .leaf (nat_lit 281479271677952) (nat_lit 66) .leaf)
  (nat_lit 281479272726784) (nat_lit 19) .leaf)) (nat_lit 281479273775616) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 281479273775617) (nat_lit 19) .leaf) (nat_lit 281479273775618)
  (nat_lit 3) .leaf) (nat_lit 281479288455168) (nat_lit 51) (.node (.node .leaf (nat_lit
  281479305232384) (nat_lit 51) .leaf) (nat_lit 281479322009600) (nat_lit 51) .leaf))))) (nat_lit
  281483566645248) (nat_lit 66) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  281483566645264) (nat_lit 66) .leaf) (nat_lit 281483566645504) (nat_lit 66) (.node .leaf
  (nat_lit 281483566645520) (nat_lit 67) .leaf)) (nat_lit 281483566645536) (nat_lit 11) (.node
  (.node .leaf (nat_lit 281483567694336) (nat_lit 19) .leaf) (nat_lit 281483567694352) (nat_lit
  19) .leaf)) (nat_lit 281483567694368) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  281483568743168) (nat_lit 19) .leaf) (nat_lit 281483568743169) (nat_lit 19) .leaf) (nat_lit
  281483568743184) (nat_lit 19) (.node (.node .leaf (nat_lit 281483568743185) (nat_lit 19) .leaf)
  (nat_lit 281483583422464) (nat_lit 67) .leaf))) (nat_lit 281483583422480) (nat_lit 67) (.node
  (.node (.node (.node .leaf (nat_lit 281483583422496) (nat_lit 11) .leaf) (nat_lit
  281483583422720) (nat_lit 67) (.node .leaf (nat_lit 281483583422736) (nat_lit 67) .leaf))
  (nat_lit 281483583422752) (nat_lit 11) (.node (.node .leaf (nat_lit 281483600199680) (nat_lit
  51) .leaf) (nat_lit 281483600199696) (nat_lit 51) .leaf)) (nat_lit 281483600199712) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 281483616976896) (nat_lit 51) .leaf) (nat_lit
  281483616976912) (nat_lit 51) .leaf) (nat_lit 281483835080704) (nat_lit 66) (.node (.node .leaf
  (nat_lit 281483835080720) (nat_lit 67) .leaf) (nat_lit 281483835080736) (nat_lit 11) .leaf))))
  (nat_lit 282574488338432) (nat_lit 82) (.node (.node (.node (.node (.node .leaf (nat_lit
  282574489452544) (nat_lit 35) .leaf) (nat_lit 282574490566656) (nat_lit 35) (.node .leaf
  (nat_lit 282574490566657) (nat_lit 35) .leaf)) (nat_lit 282574505115648) (nat_lit 51) (.node
  (.node .leaf (nat_lit 282574521892864) (nat_lit 51) .leaf) (nat_lit 282574538670080) (nat_lit
  51) .leaf)) (nat_lit 282578816860160) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  282578833637376) (nat_lit 51) .leaf) (nat_lit 282583128604672) (nat_lit 51) .leaf) (nat_lit
  282583128604688) (nat_lit 51) (.node (.node .leaf (nat_lit 283673999966208) (nat_lit 82) .leaf)
  (nat_lit 283674000031744) (nat_lit 82) .leaf))) (nat_lit 283674001145856) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 283674016743424) (nat_lit 83) .leaf) (nat_lit
  283674016808960) (nat_lit 83) (.node .leaf (nat_lit 283674033520640) (nat_lit 51) .leaf))
  (nat_lit 283674050297856) (nat_lit 51) (.node (.node .leaf (nat_lit 283678345265152) (nat_lit
  51) .leaf) (nat_lit 283742719442944) (nat_lit 82) .leaf)) (nat_lit 299067162755072) (nat_lit 90)
  (.node (.node (.node .leaf (nat_lit 299067162759168) (nat_lit 27) .leaf) (nat_lit
  299067162763264) (nat_lit 27) .leaf) (nat_lit 299067162767360) (nat_lit 27) (.node (.node .leaf
  (nat_lit 299067163811840) (nat_lit 27) .leaf) (nat_lit 299067163815936) (nat_lit 27) .leaf))))))
  (nat_lit 299067164864512) (nat_lit 27) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 299067164864513) (nat_lit 27) .leaf) (nat_lit 299071726157824) (nat_lit 59) (.node
  .leaf (nat_lit 299076289560576) (nat_lit 59) .leaf)) (nat_lit 299076289560592) (nat_lit 59)
  (.node (.node .leaf (nat_lit 300235393859584) (nat_lit 75) .leaf) (nat_lit 316659348799488)
  (nat_lit 90) .leaf)) (nat_lit 316659348803584) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  316659348807680) (nat_lit 27) .leaf) (nat_lit 316659348811776) (nat_lit 27) (.node .leaf
  (nat_lit 316659349860352) (nat_lit 27) .leaf)) (nat_lit 316659617234944) (nat_lit 90) (.node
  (.node .leaf (nat_lit 316659617239040) (nat_lit 91) .leaf) (nat_lit 316664180637696) (nat_lit
  59) .leaf))) (nat_lit 316728068276224) (nat_lit 90) (.node (.node (.node (.node .leaf (nat_lit
  562949953421312) (nat_lit 97) .leaf) (nat_lit 562949953425408) (nat_lit 98) (.node .leaf
  (nat_lit 562949953429504) (nat_lit 26) .leaf)) (nat_lit 562949953433600) (nat_lit 26) (.node
  (.node .leaf (nat_lit 562949954469888) (nat_lit 98) .leaf) (nat_lit 562949954473984) (nat_lit
  99) .leaf)) (nat_lit 562949954478080) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  562949954482176) (nat_lit 27) .leaf) (nat_lit 562949955518464) (nat_lit 42) .leaf) (nat_lit
  562949955522560) (nat_lit 43) (.node (.node .leaf (nat_lit 562949955526656) (nat_lit 27) .leaf)
  (nat_lit 562949955530752) (nat_lit 27) .leaf)))) (nat_lit 562949970198528) (nat_lit 98) (.node
  (.node (.node (.node (.node .leaf (nat_lit 562949970202624) (nat_lit 99) .leaf) (nat_lit
  562949970206720) (nat_lit 27) (.node .leaf (nat_lit 562949971247104) (nat_lit 98) .leaf))
  (nat_lit 562949971251200) (nat_lit 99) (.node (.node .leaf (nat_lit 562949971255296) (nat_lit
  27) .leaf) (nat_lit 562949986975744) (nat_lit 50) .leaf)) (nat_lit 562949986979840) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 562950003752960) (nat_lit 50) .leaf) (nat_lit
  562954248388608) (nat_lit 98) .leaf) (nat_lit 562954248392704) (nat_lit 98) (.node (.node .leaf
  (nat_lit 562954249437184) (nat_lit 98) .leaf) (nat_lit 562954249441280) (nat_lit 99) .leaf)))
  (nat_lit 562954250486016) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  562954250490112) (nat_lit 43) .leaf) (nat_lit 562954265165824) (nat_lit 99) (.node .leaf
  (nat_lit 562954265169920) (nat_lit 99) .leaf)) (nat_lit 562954266214400) (nat_lit 99) (.node
  (.node .leaf (nat_lit 562954266218496) (nat_lit 99) .leaf) (nat_lit 562954281943040) (nat_lit
  51) .leaf)) (nat_lit 562954281947136) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  562954298720256) (nat_lit 51) .leaf) (nat_lit 562958543355904) (nat_lit 66) .leaf) (nat_lit
  562958544404736) (nat_lit 67) (.node (.node .leaf (nat_lit 562958545453568) (nat_lit 19) .leaf)
  (nat_lit 562958560133120) (nat_lit 67) .leaf))))) (nat_lit 562958561181952) (nat_lit 67) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 562958576910336) (nat_lit 51) .leaf) (nat_lit
  562958593687552) (nat_lit 51) (.node .leaf (nat_lit 564049465049088) (nat_lit 98) .leaf))
  (nat_lit 564049466097664) (nat_lit 98) (.node (.node .leaf (nat_lit 564049467211776) (nat_lit
  43) .leaf) (nat_lit 564049481826304) (nat_lit 99) .leaf)) (nat_lit 564049482874880) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 564049498603520) (nat_lit 51) .leaf) (nat_lit
  564049515380736) (nat_lit 51) .leaf) (nat_lit 564053776793600) (nat_lit 99) (.node (.node .leaf
  (nat_lit 564053777842176) (nat_lit 99) .leaf) (nat_lit 564053793570816) (nat_lit 51) .leaf)))
  (nat_lit 564053810348032) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  564058088538112) (nat_lit 51) .leaf) (nat_lit 564058105315328) (nat_lit 51) (.node .leaf
  (nat_lit 565148976676864) (nat_lit 82) .leaf)) (nat_lit 565148977790976) (nat_lit 83) (.node
  (.node .leaf (nat_lit 565148978905088) (nat_lit 35) .leaf) (nat_lit 565148993454080) (nat_lit
  83) .leaf)) (nat_lit 565148994568192) (nat_lit 83) (.node (.node (.node .leaf (nat_lit
  565149010231296) (nat_lit 51) .leaf) (nat_lit 565149027008512) (nat_lit 51) .leaf) (nat_lit
  565153305198592) (nat_lit 51) (.node (.node .leaf (nat_lit 565153321975808) (nat_lit 51) .leaf)
  (nat_lit 565157616943104) (nat_lit 51) .leaf)))) (nat_lit 580542139465728) (nat_lit 98) (.node
  (.node (.node (.node (.node .leaf (nat_lit 580542139469824) (nat_lit 99) .leaf) (nat_lit
  580542139473920) (nat_lit 27) (.node .leaf (nat_lit 580542139478016) (nat_lit 27) .leaf))
  (nat_lit 580542140518400) (nat_lit 99) (.node (.node .leaf (nat_lit 580542140522496) (nat_lit
  27) .leaf) (nat_lit 580542140526592) (nat_lit 27) .leaf)) (nat_lit 580542141571072) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 580542141575168) (nat_lit 27) .leaf) (nat_lit
  580546434433024) (nat_lit 98) .leaf) (nat_lit 580546434437120) (nat_lit 99) (.node (.node .leaf
  (nat_lit 580546435485696) (nat_lit 99) .leaf) (nat_lit 580550997835776) (nat_lit 67) .leaf)))
  (nat_lit 581641651093504) (nat_lit 98) (.node (.node (.node (.node .leaf (nat_lit
  582809882198016) (nat_lit 83) .leaf) (nat_lit 598134325510144) (nat_lit 90) (.node .leaf
  (nat_lit 598134325514240) (nat_lit 91) .leaf)) (nat_lit 598134325518336) (nat_lit 27) (.node
  (.node .leaf (nat_lit 598134325522432) (nat_lit 27) .leaf) (nat_lit 598134326566912) (nat_lit
  27) .leaf)) (nat_lit 598134326571008) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  598134327619584) (nat_lit 27) .leaf) (nat_lit 598138888912896) (nat_lit 91) .leaf) (nat_lit
  598138888916992) (nat_lit 91) (.node (.node .leaf (nat_lit 598143452315648) (nat_lit 59) .leaf)
  (nat_lit 599302556614656) (nat_lit 91) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ68 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit
  5192296858534827628530496329220096) (nat_lit 56) .leaf) (nat_lit
  5192296858534827628530496329220097) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329220112) (nat_lit 57) (.node .leaf (nat_lit
  5192296858534827628530496329220352) (nat_lit 57) .leaf)) (nat_lit
  5192296858534827628530496329220353) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329220368) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329220369) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496329224192) (nat_lit 57) (.node .leaf (nat_lit
  5192296858534827628530496329224193) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628530496329228288) (nat_lit 57) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329228289) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329232384) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329232385) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496329285632) (nat_lit 57) .leaf)) (nat_lit
  5192296858534827628530496329285633) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496330268672) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496330268673) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496330268928) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496330268929) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827628530496330268930) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530496330269184) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496330269185) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496330269200) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496330269201) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628530496330272768) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496330272769) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496330272770) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496330273024) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496330273025) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628530496330273026) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496330276864) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496330276865) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496330276866) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530496330280960) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496330280961) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628530496330334208) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496330334209) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530496330334210) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827628530496330399744) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530496330399745) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496331317760) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331317761) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530496331318017) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628530496331318033) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496331321600) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331321601) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496331321856) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496331321857) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628530496331321858) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496331325440) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331325441) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496331325696) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496331325697) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628530496331325698) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628530496331329536) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331329537) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530496331383040) (nat_lit 58) .leaf)))) (nat_lit
  5192296858534827628530496331383041) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530496331386880) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331386881) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496331387137) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530496331387138) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628530496331448320) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496331448321) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530496345997312) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496345997328) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496346001408) (nat_lit 57) .leaf))) (nat_lit
  5192296858534827628530496346005504) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496346009600) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496362774528) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496362774544) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496362778624) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496362782720) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496379551744) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496379551760) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496379555840) (nat_lit 58) .leaf)))))) (nat_lit
  5192296858534827628530496597655552) (nat_lit 57) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 5192296858534827628530496597655568) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500624187392) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530500624187408) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530500624187648) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530500624187664) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530500624187680) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530500624187904) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500624187905) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530500624187920) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628530500624187921) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530500625236480) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500625236481) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530500625236482) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530500625236496) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628530500625236497) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530500625236512) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530500625236736) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500625236737) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530500625236752) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827628530500625236753) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530500626285312) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500626285313) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530500626285328) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530500626285329) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628530500640964608) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530500640964624) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530500640964640) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530500640964864) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530500640964880) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628530500640964896) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530500657741824) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500657741840) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530500657741856) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530500674519040) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530500674519056) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628530500892622848) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500892622864) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530500892622880) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827628530501161058304) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530501161058320) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530504919155200) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530504919155216) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530504919155472) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628530504919155473) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530504920204032) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530504920204033) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530504920204048) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530504920204049) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628530504935932160) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530504935932176) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530504935932416) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530504935932432) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530504935932448) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628530504952709120) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530504952709136) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530504952709376) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530504952709392) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827628530504952709408) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530504969486336) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530504969486352) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530505187590400) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530505187590416) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628530505204367360) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530505204367376) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530505204367632) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628530505204367648) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628530505456025600) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628530505456025616) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530565048696832) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628531595840847872) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628531595840913408) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628531595840978944) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628531595840978945) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628531595842027520) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628531595842027521) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628531595857625088) (nat_lit 58) .leaf))))))) (nat_lit
  5192296858534827628531595857690624) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 5192296858534827628531595874402304) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628531595891179520) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628531595891179536) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628531600186146816) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628531600186146832) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628531664560324608) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628532695369318400) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628532695369383936) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628532695386030080) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628532695386095616) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628532695402807296) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628532764088729600) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088515264512) (nat_lit 57) (.node .leaf (nat_lit
  5192296858534827628548088515268608) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628548088515272704) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628548088515276800) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088515276801) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088516325376) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628548088516325377) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827628548088783699968) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628548088783704064) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548089052135424) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548089052135440) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628548093347102720) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628548093347102736) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628548157234741248) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628565680701317120) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628565680701321216) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628565680969748480) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628565680969752576) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628565681238183936) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628565749420789760) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971305930752) (nat_lit 57) (.node .leaf (nat_lit
  5192296858534827628811971305934848) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628811971305938944) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628811971305943040) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971306979328) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628811971306983424) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827628811971306987520) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628811971306991616) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308032256) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308032257) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811971308036096) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971308036097) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971308036352) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308036353) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308036354) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811971308040192) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628811971308040193) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971308093696) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971308093697) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308097536) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811971308097537) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971308097792) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971308097793) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308097794) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811971322707968) (nat_lit 58) .leaf)))) (nat_lit
  5192296858534827628811971322712064) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628811971322716160) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971322720256) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971323756544) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628811971323760640) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971323764736) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971323768832) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971339485184) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971339489280) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811971339493376) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628811971356262400) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971356266496) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975600898048) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811975600902144) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628811975601946880) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811975601950976) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811975602995712) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975602995713) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811975602999808) (nat_lit 59) .leaf)))))) (nat_lit
  5192296858534827628811975602999809) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 5192296858534827628811975602999810) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975617675264) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975617679360) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811975618724096) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811975618728192) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811975634452480) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975634456576) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975651229696) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811975651233792) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628811979896914432) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811979896914448) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811979897963264) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811979897963265) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811979897963280) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811979897963281) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811979912642816) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811979912642832) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811979913691648) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827628811979913691664) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628811979913691680) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811979929419776) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811979929419792) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811979929420032) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811979929420048) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811979929420064) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811979946196992) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811979946197008) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811980164301056) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628811980164301072) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811980181078016) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811980181078032) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811980181078272) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811980181078288) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811980181078304) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628813070817558528) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628813070818672640) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628813070819786752) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827628813070819786753) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628813070834335744) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070835449856) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070851112960) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628813070867890176) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628813075146080256) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628813075162857472) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813079457824768) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813079457824784) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628814170346029056) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628814170347143168) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628814170362740736) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628814170362806272) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628814170379517952) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628814174674485248) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628814239065440256) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628829563491975168) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628829563491979264) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628829563491983360) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827628829563491987456) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628829563493031936) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563493036032) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563494084608) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628829563494084609) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628829568055377920) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628829568055382016) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829572618780672) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829572618780688) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628830731723079680) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628847155678027776) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628847155678031872) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628847155679080448) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628847155946459136) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628847155946463232) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628847160509861888) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628847224397500416) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446284746752) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093446284750848) (nat_lit 59) .leaf)))))))) (nat_lit
  5192296858534827629093446300475392) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 5192296858534827629093446300479488) (nat_lit 59) .leaf)
  (nat_lit 5192296858534827629093446301523968) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446301528064) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093446316204032) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093446317252608) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093450579710208) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093450579714304) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093450595438592) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093450595442688) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629093450596487424) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629093450596491520) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093450611167232) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093450611171328) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093450612215808) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093450612219904) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093450627944448) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093454874677760) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093454890402048) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093454890406144) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827629093454891450880) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629093454891454976) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093454906130432) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093454906134528) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093454907179264) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093454907183360) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093454922907648) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093454922911744) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545796435968) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629094545812099072) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629094545813213184) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629094545827827712) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545828876288) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545844604928) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629094550107062272) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629094550108176640) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629094550108180736) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094550122790912) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629094550123839488) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827629094550123843584) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629094550139568128) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094554417758208) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094554418807040) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629094554434535424) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629095645323788288) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629095645324902400) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095645339451392) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095645340565504) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629095645356228608) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629095649634418688) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629095649635532800) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095649651195904) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095653946163200) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629111038469742592) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629111038469746688) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629111038470791168) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038470795264) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629111038485471232) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827629111038485475328) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629111042764705792) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111042764709888) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111042765758720) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629111042780434432) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629111042780438528) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629111042781487104) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111047328108800) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111047343833088) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629111047343837184) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629111047344886016) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629112137981366272) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629112137997094912) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629112142292058112) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629112142293110784) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629113306228195328) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629128630654738432) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629128630654742528) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629128630655787008) (nat_lit 59) .leaf)))))) (nat_lit
  5192296858534827629128630655791104) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 5192296858534827629128630656839680) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629128635218137088) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629128635218141184) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629128635219189760) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629128639781539840) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629129798885838848) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060992658444288) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992658448384) (nat_lit 57) (.node .leaf (nat_lit
  10384593717069655257060992658452480) (nat_lit 57) .leaf))) (nat_lit
  10384593717069655257060992659493120) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992659493121) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060992659496960) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992659496961) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060992659497216) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060992659497217) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257060992659501056) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992659501057) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060992659558400) (nat_lit 58) .leaf)))) (nat_lit
  10384593717069655257060992659558401) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257060992660546049) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060992660549889) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060992660607489) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060992660611329) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257060992660672769) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992675217408) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992675221504) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992675225600) (nat_lit 57) (.node .leaf (nat_lit
  10384593717069655257060992675229696) (nat_lit 58) .leaf))) (nat_lit
  10384593717069655257060992676270336) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992676270337) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060992676274176) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992676274177) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060992676274432) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060992676274433) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257060992676278272) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992676278273) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060992676331776) (nat_lit 58) .leaf))))) (nat_lit
  10384593717069655257060992676331777) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 10384593717069655257060992676335616) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992676335617) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060992676335873) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060992691994624) (nat_lit 57) .leaf)) (nat_lit
  10384593717069655257060992691998720) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992692002816) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992708771840) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992708775936) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257060996954460672) (nat_lit 58) .leaf))) (nat_lit
  10384593717069655257060996954460673) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257060996954460688) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060996954460689) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060996955509505) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060996955509521) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257060996970184960) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257060996970184976) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060996970189056) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257060996970189072) (nat_lit 59) .leaf)))) (nat_lit
  10384593717069655257060996971233792) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257060996971233793) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060996971233808) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060996971233809) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060996971237888) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060996971237889) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060996971237904) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060996971237905) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060996986961920) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257060996986961936) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257060996986962176) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257060996986962192) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060996986966016) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060996986966032) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060996986966272) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060996986966288) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257060997003739136) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060997003739152) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257060997003743232) (nat_lit 58) .leaf))))))) (nat_lit
  10384593717069655257060997003743248) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 10384593717069655257060997221847296) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060997221847312) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060997238620160) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257060997238620176) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257060997238624256) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060997238624272) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060997238624528) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257061001266201360) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257061001266201361) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257061001281929744) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257061001298706704) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257061001533587984) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257061001550364944) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257061001802023184) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257062092186910720) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  10384593717069655257062092188024832) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257062092188024833) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257062092203622400) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257062092203687936) (nat_lit 58) .leaf)))) (nat_lit
  10384593717069655257062092220399616) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257062096515366912) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257062096515366928) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257062160906321920) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257078584844492800) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257078584844496896) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  10384593717069655257078584845545472) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257078584845545473) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257078585112924160) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257078585112928256) (nat_lit 58) .leaf))) (nat_lit
  10384593717069655257078589676326912) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257078589676326928) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257078653563965440) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257342467637260544) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342467637260545) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342467637321984) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342467637321985) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467652984832) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342467652988928) (nat_lit 59) .leaf))))) (nat_lit
  10384593717069655257342467654037760) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 10384593717069655257342467654037761) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467654099200) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467654099201) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342467668713472) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342467668717568) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257342467669762048) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467669766144) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467685490688) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342471932224000) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257342471932224001) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257342471947948288) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342471947952384) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342471949001216) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342471949001217) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342471949062656) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342471949062657) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342471949066753) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342471949066754) (nat_lit 59) .leaf)))) (nat_lit
  10384593717069655257342471963676672) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257342471963680768) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342471964725504) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342471964729600) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342471980453888) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342471980457984) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257342476243964672) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342476243964673) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342476243964688) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342476243964689) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257342476259688960) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257342476259688976) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342476259693056) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342476259693072) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342476275417344) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342476275417360) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342476275421440) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342476275421456) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342476511351296) (nat_lit 59) .leaf)))))) (nat_lit
  10384593717069655257342476511351312) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 10384593717069655257342476527075584) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342476527075600) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342476527079680) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342476527079696) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342476528128528) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257342476528128544) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567164674048) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567165788416) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257343567165788417) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257343567180337152) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257343567181451264) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567197114368) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343571475300352) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257343571476414720) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257343571476418816) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257343571492077568) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343575787045120) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257343575787045136) (nat_lit 59) .leaf)))) (nat_lit
  10384593717069655257344666693140480) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257344666708803584) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257344671003770880) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257344735411503104) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257360059822252032) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257360059822256128) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257360059823304960) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360059823304961) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360059837980672) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257360059837984768) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257360064385655040) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257360064401379328) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360064401383424) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360064402432256) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257360068964782336) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257360068964782352) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257361228069081088) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257377652275687424) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257377652276736000) (nat_lit 59) .leaf))))) (nat_lit
  10384593717069655257377656839086080) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 10384593717069655257377720995160064) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257623946942492928) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257623951237456384) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257623951253184768) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257625046454182144) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257625046469844992) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257625050749145600) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257625050764808448) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257626145965871360) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257626145981534208) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257626150276497664) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257641539111760128) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257641539127488512) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257641543675159040) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257641543690887424) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257642638623449344) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257642638639112192) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257642643202511104) (nat_lit 59) .leaf)))) (nat_lit
  10384593717069655257642643203629568) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257643806870278144) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257659131549462784) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257659131565191168) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257659136128590080) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257660299796291584) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  15576890575604482885872968295068161) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885872972858467089) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885872972874129936) (nat_lit 59) (.node .leaf (nat_lit
  15576890575604482885874067806757377) (nat_lit 59) .leaf))) (nat_lit
  15576890575604482885874067822420224) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  15576890575604482885874072385819152) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885890560732770817) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885890560748433664) (nat_lit 59) (.node .leaf (nat_lit
  15576890575604482885890565311832592) (nat_lit 59) .leaf)) (nat_lit
  15576890575604482885891728979599616) (nat_lit 59) (.node (.node .leaf (nat_lit
  15576890575604482886173139549630976) (nat_lit 59) .leaf) (nat_lit
  15576890575604482886174307780796928) (nat_lit 59) (.node .leaf (nat_lit
  15576890575604482886190800706810368) (nat_lit 59) .leaf)))))))))
theorem hP68 : tP68.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 16383) As68 tP68) =
  true :=
  by decide +kernel
theorem hQ68 : tQ68.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 2290649224) (nat_lit
  84) Et68 tP68 tQ68) = true :=
  by decide +kernel
theorem class68 : PoleClass 3 7 A68 E68 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V68 (nat_lit 84) tP68 tQ68 p l
  :=
  poleClass_of_checks F68 (As := As68) (nz := (nat_lit 16383)) (Es := Es68)
    (Et := Et68) (C := C68) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP68 hQ68 (by decide +kernel)
theorem codes68 : codesOk 3 7 (nat_lit 84) A68 E68 tE68 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 68. -/
def tL68 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17895697) (nat_lit 0) .leaf)
  (nat_lit 17895698) (nat_lit 1) .leaf) (nat_lit 17895713) (nat_lit 1) (.node .leaf (nat_lit
  17895714) (nat_lit 2) .leaf)) (nat_lit 17895953) (nat_lit 1) (.node (.node (.node .leaf (nat_lit
  17899793) (nat_lit 1) .leaf) (nat_lit 17900049) (nat_lit 2) .leaf) (nat_lit 17961233) (nat_lit
  0) (.node .leaf (nat_lit 17961234) (nat_lit 1) .leaf))) (nat_lit 17961489) (nat_lit 1) (.node
  (.node (.node (.node .leaf (nat_lit 17965329) (nat_lit 1) .leaf) (nat_lit 18026769) (nat_lit 0)
  .leaf) (nat_lit 18944273) (nat_lit 0) (.node .leaf (nat_lit 18944274) (nat_lit 1) .leaf))
  (nat_lit 18944529) (nat_lit 1) (.node (.node .leaf (nat_lit 18948369) (nat_lit 1) .leaf)
  (nat_lit 34672913) (nat_lit 0) (.node .leaf (nat_lit 34672914) (nat_lit 1) .leaf)))) (nat_lit
  34672929) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit 34673169) (nat_lit 1)
  .leaf) (nat_lit 34677009) (nat_lit 1) .leaf) (nat_lit 34738449) (nat_lit 0) (.node .leaf
  (nat_lit 35721489) (nat_lit 0) .leaf)) (nat_lit 286331153) (nat_lit 3) (.node (.node .leaf
  (nat_lit 286331154) (nat_lit 3) .leaf) (nat_lit 286331169) (nat_lit 3) (.node .leaf (nat_lit
  286331409) (nat_lit 3) .leaf))) (nat_lit 286335249) (nat_lit 3) (.node (.node (.node (.node
  .leaf (nat_lit 286335505) (nat_lit 3) .leaf) (nat_lit 286396689) (nat_lit 1) .leaf) (nat_lit
  286396945) (nat_lit 2) (.node .leaf (nat_lit 286400785) (nat_lit 2) .leaf)) (nat_lit 287379729)
  (nat_lit 1) (.node (.node .leaf (nat_lit 287379985) (nat_lit 1) .leaf) (nat_lit 287383825)
  (nat_lit 2) (.node .leaf (nat_lit 287445265) (nat_lit 1) .leaf))))) (nat_lit 303108369) (nat_lit
  1) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 303108625) (nat_lit 2) .leaf)
  (nat_lit 303112465) (nat_lit 1) .leaf) (nat_lit 303173905) (nat_lit 1) (.node .leaf (nat_lit
  304156945) (nat_lit 0) .leaf)) (nat_lit 554766609) (nat_lit 3) (.node (.node .leaf (nat_lit
  554766610) (nat_lit 3) .leaf) (nat_lit 554766625) (nat_lit 3) (.node .leaf (nat_lit 554766865)
  (nat_lit 3) .leaf))) (nat_lit 554770705) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  554770961) (nat_lit 3) .leaf) (nat_lit 554832145) (nat_lit 3) .leaf) (nat_lit 554832401)
  (nat_lit 3) (.node .leaf (nat_lit 554836241) (nat_lit 3) .leaf)) (nat_lit 555815185) (nat_lit 3)
  (.node (.node .leaf (nat_lit 555815441) (nat_lit 3) .leaf) (nat_lit 555819281) (nat_lit 3)
  (.node .leaf (nat_lit 555880721) (nat_lit 1) .leaf)))) (nat_lit 571543825) (nat_lit 3) (.node
  (.node (.node (.node (.node .leaf (nat_lit 571544081) (nat_lit 3) .leaf) (nat_lit 571547921)
  (nat_lit 3) .leaf) (nat_lit 571609361) (nat_lit 1) (.node .leaf (nat_lit 572592401) (nat_lit 1)
  .leaf)) (nat_lit 823206417) (nat_lit 3) (.node (.node .leaf (nat_lit 823267601) (nat_lit 3)
  .leaf) (nat_lit 823267857) (nat_lit 3) (.node .leaf (nat_lit 823271697) (nat_lit 3) .leaf)))
  (nat_lit 824250641) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 824250897) (nat_lit
  3) .leaf) (nat_lit 824254737) (nat_lit 3) .leaf) (nat_lit 824316177) (nat_lit 3) (.node .leaf
  (nat_lit 839979281) (nat_lit 3) .leaf)) (nat_lit 839979537) (nat_lit 3) (.node (.node .leaf
  (nat_lit 839983377) (nat_lit 3) .leaf) (nat_lit 840044817) (nat_lit 3) (.node .leaf (nat_lit
  841027857) (nat_lit 3) .leaf))))))
theorem labs68 : tL68.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V68 (nat_lit 84) tP68 tQ68 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 68 with their checks. -/
noncomputable def cert68 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 84), A68, E68, tE68, tL68, _, class68, codes68, labs68⟩

end QED.FourLoop.SetThree.Num.PoleAll
