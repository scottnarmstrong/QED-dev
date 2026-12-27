/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone53

/-!
# Classes of faces: tables of the pole orders

For the classes 86 to 86 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP86 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit 16)
  (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node
  (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258)
  (nat_lit 2) (.node (.node .leaf (nat_lit 272) (nat_lit 10) .leaf) (nat_lit 273) (nat_lit 3)
  .leaf))) (nat_lit 288) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17)
  .leaf) (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514) (nat_lit 2) (.node (.node .leaf (nat_lit
  528) (nat_lit 18) .leaf) (nat_lit 529) (nat_lit 19) .leaf)) (nat_lit 544) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 768) (nat_lit 17) .leaf) (nat_lit 769) (nat_lit 18) .leaf) (nat_lit
  784) (nat_lit 18) (.node (.node .leaf (nat_lit 785) (nat_lit 19) .leaf) (nat_lit 65536) (nat_lit
  33) .leaf)))) (nat_lit 65537) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit
  65538) (nat_lit 2) .leaf) (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131073) (nat_lit 34)
  (.node (.node .leaf (nat_lit 131074) (nat_lit 2) .leaf) (nat_lit 196608) (nat_lit 33) .leaf))
  (nat_lit 196609) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf)
  (nat_lit 1048577) (nat_lit 2) .leaf) (nat_lit 1048578) (nat_lit 2) (.node (.node .leaf (nat_lit
  1048832) (nat_lit 18) .leaf) (nat_lit 1048833) (nat_lit 3) .leaf))) (nat_lit 1048834) (nat_lit
  3) (.node (.node (.node (.node .leaf (nat_lit 1049088) (nat_lit 18) .leaf) (nat_lit 1049089)
  (nat_lit 19) .leaf) (nat_lit 1049090) (nat_lit 3) (.node (.node .leaf (nat_lit 1049104) (nat_lit
  18) .leaf) (nat_lit 1049105) (nat_lit 19) .leaf)) (nat_lit 1049120) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 1049344) (nat_lit 18) .leaf) (nat_lit 1049345) (nat_lit 19) .leaf)
  (nat_lit 1049360) (nat_lit 18) (.node .leaf (nat_lit 1049361) (nat_lit 19) .leaf))))) (nat_lit
  1114112) (nat_lit 34) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit
  3) .leaf) (nat_lit 1114114) (nat_lit 3) .leaf) (nat_lit 1179648) (nat_lit 34) (.node (.node
  .leaf (nat_lit 1179649) (nat_lit 35) .leaf) (nat_lit 1179650) (nat_lit 3) .leaf)) (nat_lit
  1245184) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 1245185) (nat_lit 35) .leaf) (nat_lit
  2097152) (nat_lit 41) .leaf) (nat_lit 2097153) (nat_lit 42) (.node (.node .leaf (nat_lit
  2097408) (nat_lit 42) .leaf) (nat_lit 2097409) (nat_lit 43) .leaf))) (nat_lit 2097410) (nat_lit
  3) (.node (.node (.node (.node .leaf (nat_lit 2097664) (nat_lit 18) .leaf) (nat_lit 2097665)
  (nat_lit 19) .leaf) (nat_lit 2097666) (nat_lit 3) (.node (.node .leaf (nat_lit 2097920) (nat_lit
  18) .leaf) (nat_lit 2097921) (nat_lit 19) .leaf)) (nat_lit 2097936) (nat_lit 18) (.node (.node
  (.node .leaf (nat_lit 2097937) (nat_lit 19) .leaf) (nat_lit 2162688) (nat_lit 42) .leaf)
  (nat_lit 2162689) (nat_lit 43) (.node .leaf (nat_lit 2162690) (nat_lit 3) .leaf)))) (nat_lit
  2228224) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit 2228225) (nat_lit 35)
  .leaf) (nat_lit 2228226) (nat_lit 3) .leaf) (nat_lit 2293760) (nat_lit 34) (.node (.node .leaf
  (nat_lit 2293761) (nat_lit 35) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf)) (nat_lit 16777232)
  (nat_lit 10) (.node (.node (.node .leaf (nat_lit 16777248) (nat_lit 10) .leaf) (nat_lit
  33554432) (nat_lit 49) .leaf) (nat_lit 33554448) (nat_lit 50) (.node (.node .leaf (nat_lit
  33554464) (nat_lit 10) .leaf) (nat_lit 50331648) (nat_lit 49) .leaf))) (nat_lit 50331664)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf) (nat_lit
  4294967312) (nat_lit 10) .leaf) (nat_lit 4294967328) (nat_lit 10) (.node (.node .leaf (nat_lit
  4294967552) (nat_lit 18) .leaf) (nat_lit 4294967568) (nat_lit 11) .leaf)) (nat_lit 4294967584)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 4294967808) (nat_lit 18) .leaf) (nat_lit
  4294967809) (nat_lit 18) .leaf) (nat_lit 4294967810) (nat_lit 2) (.node .leaf (nat_lit
  4294967824) (nat_lit 19) .leaf)))))) (nat_lit 4294967825) (nat_lit 19) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 4294967840) (nat_lit 11) .leaf) (nat_lit 4294968064)
  (nat_lit 18) .leaf) (nat_lit 4294968065) (nat_lit 18) (.node (.node .leaf (nat_lit 4294968080)
  (nat_lit 19) .leaf) (nat_lit 4294968081) (nat_lit 19) .leaf)) (nat_lit 4296016384) (nat_lit 18)
  (.node (.node (.node .leaf (nat_lit 4296016385) (nat_lit 19) .leaf) (nat_lit 4296016386)
  (nat_lit 3) .leaf) (nat_lit 4296016400) (nat_lit 19) (.node (.node .leaf (nat_lit 4296016401)
  (nat_lit 19) .leaf) (nat_lit 4296016416) (nat_lit 11) .leaf))) (nat_lit 4296016640) (nat_lit 18)
  (.node (.node (.node (.node .leaf (nat_lit 4296016641) (nat_lit 19) .leaf) (nat_lit 4296016656)
  (nat_lit 19) .leaf) (nat_lit 4296016657) (nat_lit 19) (.node (.node .leaf (nat_lit 4297065216)
  (nat_lit 18) .leaf) (nat_lit 4297065217) (nat_lit 19) .leaf)) (nat_lit 4297065232) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 4297065233) (nat_lit 19) .leaf) (nat_lit 4311744512)
  (nat_lit 50) .leaf) (nat_lit 4311744528) (nat_lit 11) (.node (.node .leaf (nat_lit 4311744544)
  (nat_lit 11) .leaf) (nat_lit 4328521728) (nat_lit 50) .leaf)))) (nat_lit 4328521744) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 4328521760) (nat_lit 11) .leaf) (nat_lit
  4345298944) (nat_lit 50) .leaf) (nat_lit 4345298960) (nat_lit 51) (.node (.node .leaf (nat_lit
  8589934592) (nat_lit 65) .leaf) (nat_lit 8589934608) (nat_lit 66) .leaf)) (nat_lit 8589934848)
  (nat_lit 66) (.node (.node (.node .leaf (nat_lit 8589934864) (nat_lit 67) .leaf) (nat_lit
  8589934880) (nat_lit 11) .leaf) (nat_lit 8589935104) (nat_lit 18) (.node (.node .leaf (nat_lit
  8589935120) (nat_lit 19) .leaf) (nat_lit 8589935136) (nat_lit 11) .leaf))) (nat_lit 8589935360)
  (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 8589935361) (nat_lit 18) .leaf) (nat_lit
  8589935376) (nat_lit 19) .leaf) (nat_lit 8589935377) (nat_lit 19) (.node (.node .leaf (nat_lit
  8590983936) (nat_lit 18) .leaf) (nat_lit 8590983937) (nat_lit 19) .leaf)) (nat_lit 8590983952)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 8590983953) (nat_lit 19) .leaf) (nat_lit
  8606711808) (nat_lit 66) .leaf) (nat_lit 8606711824) (nat_lit 67) (.node .leaf (nat_lit
  8606711840) (nat_lit 11) .leaf))))) (nat_lit 8623489024) (nat_lit 50) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 8623489040) (nat_lit 51) .leaf) (nat_lit 8623489056)
  (nat_lit 11) .leaf) (nat_lit 8640266240) (nat_lit 50) (.node (.node .leaf (nat_lit 8640266256)
  (nat_lit 51) .leaf) (nat_lit 68719476736) (nat_lit 73) .leaf)) (nat_lit 1099511627776) (nat_lit
  81) (.node (.node (.node .leaf (nat_lit 1099528404992) (nat_lit 50) .leaf) (nat_lit
  1099545182208) (nat_lit 50) .leaf) (nat_lit 1099561959424) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1168231104512) (nat_lit 74) .leaf) (nat_lit 17592186044416) (nat_lit 89) .leaf)))
  (nat_lit 17592186109952) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 17592186175488)
  (nat_lit 34) .leaf) (nat_lit 17592186241024) (nat_lit 34) .leaf) (nat_lit 17592186241025)
  (nat_lit 34) (.node (.node .leaf (nat_lit 17592187289600) (nat_lit 34) .leaf) (nat_lit
  17592187289601) (nat_lit 35) .leaf)) (nat_lit 17660905521152) (nat_lit 74) (.node (.node (.node
  .leaf (nat_lit 35184372088832) (nat_lit 89) .leaf) (nat_lit 35184372154368) (nat_lit 90) .leaf)
  (nat_lit 35184372219904) (nat_lit 34) (.node .leaf (nat_lit 35184372285440) (nat_lit 34)
  .leaf)))) (nat_lit 35253091565568) (nat_lit 90) (.node (.node (.node (.node (.node .leaf
  (nat_lit 72057594037927936) (nat_lit 113) .leaf) (nat_lit 72057594037993472) (nat_lit 34) .leaf)
  (nat_lit 72057594038059008) (nat_lit 34) (.node (.node .leaf (nat_lit 72057594038124544)
  (nat_lit 34) .leaf) (nat_lit 72057594038124545) (nat_lit 34) .leaf)) (nat_lit 72057594039173120)
  (nat_lit 34) (.node (.node (.node .leaf (nat_lit 72057594039173121) (nat_lit 35) .leaf) (nat_lit
  72057594054705152) (nat_lit 50) .leaf) (nat_lit 72057594071482368) (nat_lit 50) (.node (.node
  .leaf (nat_lit 72057594088259584) (nat_lit 50) .leaf) (nat_lit 72057594088259600) (nat_lit 50)
  .leaf))) (nat_lit 72057598383226880) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  72057598383226896) (nat_lit 51) .leaf) (nat_lit 144115188075921408) (nat_lit 114) .leaf)
  (nat_lit 144115188075986944) (nat_lit 34) (.node (.node .leaf (nat_lit 144115188076052480)
  (nat_lit 34) .leaf) (nat_lit 144115188092633088) (nat_lit 114) .leaf)) (nat_lit
  144115188092698624) (nat_lit 114) (.node (.node (.node .leaf (nat_lit 144115188109410304)
  (nat_lit 50) .leaf) (nat_lit 144115188126187520) (nat_lit 50) .leaf) (nat_lit
  1152921504606846976) (nat_lit 121) (.node .leaf (nat_lit 1152921504606912512) (nat_lit 34)
  .leaf))))))) (nat_lit 1152921504606978048) (nat_lit 34) (.node (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 1152921504607043584) (nat_lit 34) .leaf) (nat_lit
  1152921504607895552) (nat_lit 42) .leaf) (nat_lit 1152921504607961088) (nat_lit 35) (.node
  (.node .leaf (nat_lit 1152921504608026624) (nat_lit 35) .leaf) (nat_lit 1152921504608092160)
  (nat_lit 35) .leaf)) (nat_lit 1152921504608944128) (nat_lit 42) (.node (.node (.node .leaf
  (nat_lit 1152921504608944129) (nat_lit 42) .leaf) (nat_lit 1152921504608944384) (nat_lit 42)
  .leaf) (nat_lit 1152921504608944385) (nat_lit 43) (.node (.node .leaf (nat_lit
  1152921504608944386) (nat_lit 3) .leaf) (nat_lit 1152921504609009664) (nat_lit 43) .leaf)))
  (nat_lit 1152921504609009665) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  1152921504609009666) (nat_lit 3) .leaf) (nat_lit 1152921504609075200) (nat_lit 35) .leaf)
  (nat_lit 1152921504609075201) (nat_lit 35) (.node (.node .leaf (nat_lit 1152921504609075202)
  (nat_lit 3) .leaf) (nat_lit 1152921504609140736) (nat_lit 35) .leaf)) (nat_lit
  1152921504609140737) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 1152921504623624192)
  (nat_lit 50) .leaf) (nat_lit 1152921504640401408) (nat_lit 50) .leaf) (nat_lit
  1152921504657178624) (nat_lit 50) (.node (.node .leaf (nat_lit 1152921508901814272) (nat_lit 66)
  .leaf) (nat_lit 1152921508902863104) (nat_lit 19) .leaf)))) (nat_lit 1152921508903911936)
  (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 1152921508903911937) (nat_lit 19)
  .leaf) (nat_lit 1152921508903911938) (nat_lit 3) .leaf) (nat_lit 1152921508918591488) (nat_lit
  51) (.node (.node .leaf (nat_lit 1152921508935368704) (nat_lit 51) .leaf) (nat_lit
  1152921508952145920) (nat_lit 51) .leaf)) (nat_lit 1152921513196781568) (nat_lit 66) (.node
  (.node (.node .leaf (nat_lit 1152921513196781584) (nat_lit 66) .leaf) (nat_lit
  1152921513196781824) (nat_lit 66) .leaf) (nat_lit 1152921513196781840) (nat_lit 67) (.node
  (.node .leaf (nat_lit 1152921513196781856) (nat_lit 11) .leaf) (nat_lit 1152921513197830656)
  (nat_lit 19) .leaf))) (nat_lit 1152921513197830672) (nat_lit 19) (.node (.node (.node (.node
  .leaf (nat_lit 1152921513197830688) (nat_lit 11) .leaf) (nat_lit 1152921513198879488) (nat_lit
  19) .leaf) (nat_lit 1152921513198879489) (nat_lit 19) (.node (.node .leaf (nat_lit
  1152921513198879504) (nat_lit 19) .leaf) (nat_lit 1152921513198879505) (nat_lit 19) .leaf))
  (nat_lit 1152921513213558784) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1152921513213558800) (nat_lit 67) .leaf) (nat_lit 1152921513213558816) (nat_lit 11) .leaf)
  (nat_lit 1152921513230336000) (nat_lit 51) (.node .leaf (nat_lit 1152921513230336016) (nat_lit
  51) .leaf))))) (nat_lit 1152921513230336032) (nat_lit 11) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1152921513247113216) (nat_lit 51) .leaf) (nat_lit 1152921513247113232)
  (nat_lit 51) .leaf) (nat_lit 1152922604118474752) (nat_lit 82) (.node (.node .leaf (nat_lit
  1152922604135251968) (nat_lit 51) .leaf) (nat_lit 1152922604152029184) (nat_lit 51) .leaf))
  (nat_lit 1152922604168806400) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1152922608446996480) (nat_lit 51) .leaf) (nat_lit 1152922608463773696) (nat_lit 51) .leaf)
  (nat_lit 1152939096792891392) (nat_lit 90) (.node (.node .leaf (nat_lit 1152939096792956928)
  (nat_lit 35) .leaf) (nat_lit 1152939096793022464) (nat_lit 35) .leaf))) (nat_lit
  1152939096793088000) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  1152939096794071040) (nat_lit 35) .leaf) (nat_lit 1152939096794136576) (nat_lit 35) .leaf)
  (nat_lit 1152939096795185152) (nat_lit 35) (.node (.node .leaf (nat_lit 1152939096795185153)
  (nat_lit 35) .leaf) (nat_lit 1152940265023995904) (nat_lit 75) .leaf)) (nat_lit
  1152956688978935808) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 1152956688979001344)
  (nat_lit 91) .leaf) (nat_lit 1152956688979066880) (nat_lit 35) .leaf) (nat_lit
  1152956688979132416) (nat_lit 35) (.node .leaf (nat_lit 1152956688980180992) (nat_lit 35)
  .leaf)))) (nat_lit 1152956757698412544) (nat_lit 90) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1224979098644774912) (nat_lit 114) .leaf) (nat_lit 1224979098644840448) (nat_lit 35)
  .leaf) (nat_lit 1224979098644905984) (nat_lit 35) (.node (.node .leaf (nat_lit
  1224979098644971520) (nat_lit 35) .leaf) (nat_lit 1224979098645954560) (nat_lit 35) .leaf))
  (nat_lit 1224979098646020096) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  1224979098647068672) (nat_lit 35) .leaf) (nat_lit 1224979098647068673) (nat_lit 35) .leaf)
  (nat_lit 1224979098661552128) (nat_lit 51) (.node (.node .leaf (nat_lit 1224979098678329344)
  (nat_lit 51) .leaf) (nat_lit 1224979098695106560) (nat_lit 51) .leaf))) (nat_lit
  1224979102973296640) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1224979102990073856) (nat_lit 51) .leaf) (nat_lit 1224979107285041152) (nat_lit 51) .leaf)
  (nat_lit 1224979107285041168) (nat_lit 51) (.node (.node .leaf (nat_lit 1224980198206734336)
  (nat_lit 51) .leaf) (nat_lit 1224996690831015936) (nat_lit 35) .leaf)) (nat_lit
  1297036692682768384) (nat_lit 115) (.node (.node (.node .leaf (nat_lit 1297036692682833920)
  (nat_lit 35) .leaf) (nat_lit 1297036692682899456) (nat_lit 35) .leaf) (nat_lit
  1297036692683948032) (nat_lit 35) (.node .leaf (nat_lit 1297036692699480064) (nat_lit 115)
  .leaf)))))) (nat_lit 1297036692699545600) (nat_lit 115) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 1297036692716257280) (nat_lit 51) .leaf) (nat_lit
  1297036692733034496) (nat_lit 51) .leaf) (nat_lit 1297036697028001792) (nat_lit 51) (.node
  (.node .leaf (nat_lit 2305843009213693952) (nat_lit 121) .leaf) (nat_lit 2305843009213759488)
  (nat_lit 122) .leaf)) (nat_lit 2305843009213825024) (nat_lit 34) (.node (.node (.node .leaf
  (nat_lit 2305843009214742528) (nat_lit 122) .leaf) (nat_lit 2305843009214808064) (nat_lit 123)
  .leaf) (nat_lit 2305843009214873600) (nat_lit 35) (.node (.node .leaf (nat_lit
  2305843009214939136) (nat_lit 35) .leaf) (nat_lit 2305843009215791104) (nat_lit 42) .leaf)))
  (nat_lit 2305843009215856640) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  2305843009215922176) (nat_lit 35) .leaf) (nat_lit 2305843009215987712) (nat_lit 35) .leaf)
  (nat_lit 2305843009230471168) (nat_lit 122) (.node (.node .leaf (nat_lit 2305843009247248384)
  (nat_lit 50) .leaf) (nat_lit 2305843013508661248) (nat_lit 122) .leaf)) (nat_lit
  2305843013509709824) (nat_lit 122) (.node (.node (.node .leaf (nat_lit 2305843013510758656)
  (nat_lit 43) .leaf) (nat_lit 2305843013525438464) (nat_lit 123) .leaf) (nat_lit
  2305843013542215680) (nat_lit 51) (.node (.node .leaf (nat_lit 2305843013558992896) (nat_lit 51)
  .leaf) (nat_lit 2305843017803628544) (nat_lit 66) .leaf)))) (nat_lit 2305843017804677376)
  (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit 2305843017805726208) (nat_lit 19)
  .leaf) (nat_lit 2305843017820405760) (nat_lit 67) .leaf) (nat_lit 2305843017837182976) (nat_lit
  51) (.node (.node .leaf (nat_lit 2305843017853960192) (nat_lit 51) .leaf) (nat_lit
  2305844108725321728) (nat_lit 122) .leaf)) (nat_lit 2305844108742098944) (nat_lit 123) (.node
  (.node (.node .leaf (nat_lit 2305844108758876160) (nat_lit 51) .leaf) (nat_lit
  2305844108775653376) (nat_lit 51) .leaf) (nat_lit 2305844113037066240) (nat_lit 123) (.node
  (.node .leaf (nat_lit 2305844113053843456) (nat_lit 51) .leaf) (nat_lit 2305844113070620672)
  (nat_lit 51) .leaf))) (nat_lit 2305844117348810752) (nat_lit 51) (.node (.node (.node (.node
  .leaf (nat_lit 2305844117365587968) (nat_lit 51) .leaf) (nat_lit 2305860601399738368) (nat_lit
  122) .leaf) (nat_lit 2305860601399803904) (nat_lit 123) (.node (.node .leaf (nat_lit
  2305860601399869440) (nat_lit 35) .leaf) (nat_lit 2305860601399934976) (nat_lit 35) .leaf))
  (nat_lit 2305860601400852480) (nat_lit 123) (.node (.node (.node .leaf (nat_lit
  2305860601400918016) (nat_lit 35) .leaf) (nat_lit 2305860601400983552) (nat_lit 35) .leaf)
  (nat_lit 2305860601401966592) (nat_lit 35) (.node .leaf (nat_lit 2305860601402032128) (nat_lit
  35) .leaf))))) (nat_lit 2305861700911366144) (nat_lit 122) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 2305878193585782784) (nat_lit 90) .leaf) (nat_lit 2305878193585848320)
  (nat_lit 91) .leaf) (nat_lit 2305878193585913856) (nat_lit 35) (.node (.node .leaf (nat_lit
  2305878193585979392) (nat_lit 35) .leaf) (nat_lit 2305878193586962432) (nat_lit 35) .leaf))
  (nat_lit 2305878193587027968) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  2305878193588076544) (nat_lit 35) .leaf) (nat_lit 2305879361816887296) (nat_lit 91) .leaf)
  (nat_lit 2377900603251621888) (nat_lit 122) (.node (.node .leaf (nat_lit 2377900603251687424)
  (nat_lit 123) .leaf) (nat_lit 2377900603251752960) (nat_lit 35) .leaf))) (nat_lit
  2377900603251818496) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  2377900603252736000) (nat_lit 123) .leaf) (nat_lit 2377900603252801536) (nat_lit 35) .leaf)
  (nat_lit 2377900603252867072) (nat_lit 35) (.node (.node .leaf (nat_lit 2377900603253850112)
  (nat_lit 35) .leaf) (nat_lit 2377900603253915648) (nat_lit 35) .leaf)) (nat_lit
  2377900603268399104) (nat_lit 123) (.node (.node (.node .leaf (nat_lit 2377900603285176320)
  (nat_lit 51) .leaf) (nat_lit 2377900603301953536) (nat_lit 51) .leaf) (nat_lit
  2377900607563366400) (nat_lit 123) (.node .leaf (nat_lit 2377900607580143616) (nat_lit 51)
  .leaf)))) (nat_lit 2377900607596920832) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2377900611875110912) (nat_lit 51) .leaf) (nat_lit 2377900611891888128) (nat_lit 51)
  .leaf) (nat_lit 2377901702796804096) (nat_lit 51) (.node (.node .leaf (nat_lit
  2377901702813581312) (nat_lit 51) .leaf) (nat_lit 2377918195437797376) (nat_lit 35) .leaf))
  (nat_lit 2377918195437862912) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  2377935787623907328) (nat_lit 35) .leaf) (nat_lit 2449958197289615360) (nat_lit 115) .leaf)
  (nat_lit 2449958197289680896) (nat_lit 35) (.node (.node .leaf (nat_lit 2449958197289746432)
  (nat_lit 35) .leaf) (nat_lit 2449958197290729472) (nat_lit 35) .leaf))) (nat_lit
  2449958197290795008) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  2449958197291843584) (nat_lit 35) .leaf) (nat_lit 2449958197306327040) (nat_lit 115) .leaf)
  (nat_lit 2449958197306392576) (nat_lit 115) (.node (.node .leaf (nat_lit 2449958197323104256)
  (nat_lit 51) .leaf) (nat_lit 2449958197339881472) (nat_lit 51) .leaf)) (nat_lit
  2449958201618071552) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 2449958201634848768)
  (nat_lit 51) .leaf) (nat_lit 2449958205929816064) (nat_lit 51) .leaf) (nat_lit
  2449959296851509248) (nat_lit 51) (.node .leaf (nat_lit 2449975789475790848) (nat_lit 35)
  .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ86 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit
  5444517870735015415413993718908291383296) (nat_lit 64) .leaf) (nat_lit
  5444517870735015415413993718908291383297) (nat_lit 65) (.node .leaf (nat_lit
  5444517870735015415413993718908291383298) (nat_lit 65) .leaf)) (nat_lit
  5444517870735015415413993718908291383312) (nat_lit 65) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908291383313) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908291383328) (nat_lit 65) .leaf)) (nat_lit
  5444517870735015415413993718908291383552) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718908291383553) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908291383554) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415413993718908291383568) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718908291383569) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908291383584) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908291383808) (nat_lit 65) .leaf))) (nat_lit
  5444517870735015415413993718908291383809) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415413993718908291383824) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908291383825) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415413993718908291448832) (nat_lit 65) .leaf)) (nat_lit
  5444517870735015415413993718908291448833) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908291448834) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908291514368) (nat_lit 65) .leaf)) (nat_lit
  5444517870735015415413993718908291514369) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718908291514370) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908291579904) (nat_lit 65) (.node .leaf (nat_lit
  5444517870735015415413993718908291579905) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718908292431872) (nat_lit 65) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908292431873) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908292431874) (nat_lit 66) .leaf)))) (nat_lit
  5444517870735015415413993718908292432128) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415413993718908292432129) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718908292432130) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415413993718908292432384) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718908292432385) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908292432386) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718908292432400) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718908292432401) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718908292432416) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908292432640) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415413993718908292432641) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718908292432656) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908292432657) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718908292497408) (nat_lit 66) .leaf))) (nat_lit
  5444517870735015415413993718908292497409) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415413993718908292497410) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718908292562944) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415413993718908292562945) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718908292562946) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908292628480) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908292628481) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718908293480704) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718908293480705) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718908293480960) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908293480961) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908293480962) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718908293481216) (nat_lit 66) .leaf))))) (nat_lit
  5444517870735015415413993718908293481217) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 5444517870735015415413993718908293481232) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908293481233) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415413993718908293545984) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718908293545985) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908293546240) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908293546241) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718908293546242) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718908293611520) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908293611521) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415413993718908293611522) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718908293677056) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908293677057) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718908308160512) (nat_lit 65) .leaf))) (nat_lit
  5444517870735015415413993718908308160528) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415413993718908308160544) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718908324937728) (nat_lit 65) (.node .leaf (nat_lit
  5444517870735015415413993718908324937744) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718908324937760) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415413993718908341714944) (nat_lit 65) .leaf) (nat_lit
  5444517870735015415413993718908341714960) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718912586350592) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718912586350608) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718912586350848) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718912586350864) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718912586350880) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718912586351104) (nat_lit 66) .leaf)))) (nat_lit
  5444517870735015415413993718912586351105) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415413993718912586351106) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718912586351120) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415413993718912586351121) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718912586351136) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718912586351360) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718912586351361) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718912586351376) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718912586351377) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718912587399680) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415413993718912587399681) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718912587399682) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718912587399696) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718912587399697) (nat_lit 67) .leaf))) (nat_lit
  5444517870735015415413993718912587399712) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415413993718912587399936) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718912587399937) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415413993718912587399952) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718912587399953) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718912588448512) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718912588448513) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718912588448528) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718912588448529) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718912603127808) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718912603127824) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718912603127840) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718912619905024) (nat_lit 66) .leaf)))))) (nat_lit
  5444517870735015415413993718912619905040) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 5444517870735015415413993718912619905056) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718912636682240) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415413993718912636682256) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718916881318144) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415413993718916881318160) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718916881318400) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718916881318416) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718916881318432) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718916881318656) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415413993718916881318657) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718916881318672) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718916881318673) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718916882367232) (nat_lit 66) .leaf))) (nat_lit
  5444517870735015415413993718916882367233) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415413993718916882367248) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718916882367249) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415413993718916898095104) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993718916898095120) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718916898095360) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718916898095376) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415413993718916898095392) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993718916914872320) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718916914872336) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993718916914872352) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415413993718916931649536) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993718916931649552) (nat_lit 67) .leaf)))) (nat_lit
  5444517870735015415413993718977010860032) (nat_lit 65) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415413993720007803011072) (nat_lit 65) .leaf) (nat_lit
  5444517870735015415413993720007819788288) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415413993720007836565504) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993720007853342720) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415413993720076522487808) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993736500477427712) (nat_lit 65) .leaf)) (nat_lit
  5444517870735015415413993736500477493248) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  5444517870735015415413993736500477558784) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993736500477624320) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415413993736500477624321) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415413993736500478672896) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415413993736500478672897) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415413993736569196904448) (nat_lit 66) .leaf))) (nat_lit
  5444517870735015415413993754092663537664) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415413993754092663603200) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415413993754092663668736) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415413993754161382948864) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415414065776502329376768) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415414065776502329442304) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415414065776502329507840) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415414065776502329507841) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  5444517870735015415414065776502330556416) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415414065776502330556417) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415414065776502346088448) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415414065776502346153984) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415414065776502362865664) (nat_lit 66) .leaf))))) (nat_lit
  5444517870735015415414065776502379642880) (nat_lit 66) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 5444517870735015415414065776502379642896) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415414065776506674610176) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415414065776506674610192) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415414137834096367435776) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415414137834096384147456) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415414137834096400859136) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415414137834096417570816) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  5444517870735015415415146640412898230272) (nat_lit 65) .leaf) (nat_lit
  5444517870735015415415146640412898295808) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415415146640412898361344) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415415146640412898426880) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415415146640412899278848) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415415146640412899344384) (nat_lit 67) .leaf))) (nat_lit
  5444517870735015415415146640412899409920) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415415146640412899475456) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640412900327680) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415415146640412900327681) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146640412900392960) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415146640412900392961) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640412900393216) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146640412900393217) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415415146640412900393218) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640412900458496) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640412900458497) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415146640412900458498) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640412900524032) (nat_lit 67) .leaf)))) (nat_lit
  5444517870735015415415146640412900524033) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415415146640412915007488) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415415146640412931784704) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415415146640412948561920) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415415146640417193197568) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415415146640417194246400) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640417195295232) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146640417195295233) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415415146640417195295234) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640417209974784) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415415146640417226752000) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146640417243529216) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415146640421488165120) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415415146640421488165136) (nat_lit 67) .leaf))) (nat_lit
  5444517870735015415415146640421489213952) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415415146640421489213968) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640421489213984) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415415146640421490262784) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146640421490262785) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415146640421490262800) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640421490262801) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146640421504942080) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415415146640421504942096) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640421504942336) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640421504942352) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415146640421504942368) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146640421521719296) (nat_lit 67) .leaf))))))) (nat_lit
  5444517870735015415415146640421521719312) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 5444517870735015415415146640421521719328) (nat_lit 67) .leaf)
  (nat_lit 5444517870735015415415146640421538496512) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415415146640421538496528) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146641512409858048) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415415146641512426635264) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146641512443412480) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146641512460189696) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415415146641516738379776) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146641516755156992) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415415146658005084274688) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415415146658005084340224) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415146658005084405760) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146658005084471296) (nat_lit 67) .leaf))) (nat_lit
  5444517870735015415415146658005085454336) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415415146658005085519872) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146658005086568448) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415415146658005086568449) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146659173315379200) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415146675597270384640) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146675597270450176) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415146675597270515712) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415415146675597271564288) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415146675665989795840) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415415218698006936223744) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415218698006936289280) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415218698006936354816) (nat_lit 67) .leaf)))) (nat_lit
  5444517870735015415415218698006937337856) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415415218698006937403392) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415218698006938451968) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415415218698006938451969) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415218698006952935424) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415218698006953000960) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415218698006969712640) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415218698006986489856) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415415218698011264679936) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415218698011281457152) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415415218698015576424448) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415218698015576424464) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415218699106498117632) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415218715599122399232) (nat_lit 67) .leaf))) (nat_lit
  5444517870735015415415290755600974282752) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415415290755600975331328) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415415290755600990994432) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415415290755601007706112) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415415290755601024417792) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415415290755605319385088) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299561917505077248) (nat_lit 65) .leaf)) (nat_lit
  5444517870735015415416299561917505142784) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  5444517870735015415416299561917506125824) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415416299561917506191360) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299561917506256896) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416299561917507239936) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299561917507305472) (nat_lit 67) .leaf))))) (nat_lit
  5444517870735015415416299561917507371008) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 5444517870735015415416299561917521854464) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415416299561921800044544) (nat_lit 66) (.node .leaf (nat_lit
  5444517870735015415416299561921800110080) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415416299561921801093120) (nat_lit 66) (.node (.node .leaf (nat_lit
  5444517870735015415416299561921801158656) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299561921802141952) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416299561921802207488) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415416299561921816821760) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299561921817870336) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415416299561921833598976) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416299561926096060672) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416299561926097109504) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299561926111789056) (nat_lit 67) .leaf))) (nat_lit
  5444517870735015415416299561926112837888) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415416299561926128566272) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299561926145343488) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415416299563017016705024) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415416299563017033482240) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416299563017050259456) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299563021328449536) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416299563021345226752) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415416299563021362003968) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299563025640194048) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299563025656971264) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416299579509691121664) (nat_lit 66) .leaf) (nat_lit
  5444517870735015415416299579509691187200) (nat_lit 67) .leaf)))) (nat_lit
  5444517870735015415416299579509691252736) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415416299579509692235776) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299579509692301312) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415416299579509692366848) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416299579509693349888) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416299579509693415424) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299580609202749440) (nat_lit 66) .leaf)) (nat_lit
  5444517870735015415416299597101877231616) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415416299597101877297152) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299597101877362688) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415416299597101878345728) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416299597101878411264) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416299597101879459840) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416299598270108270592) (nat_lit 67) .leaf))) (nat_lit
  5444517870735015415416371619511543070720) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415416371619511543136256) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416371619511544119296) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415416371619511544184832) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416371619511544250368) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416371619511545233408) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416371619511545298944) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416371619511559782400) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415416371619511559847936) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416371619511560896512) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416371619511576559616) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416371619515854749696) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416371619515854815232) (nat_lit 67) .leaf)))))) (nat_lit
  5444517870735015415416371619515855863808) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 5444517870735015415416371619515871526912) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416371619515888304128) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415416371619520166494208) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416371619520183271424) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416371620611088187392) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416371620611104964608) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416371637103729180672) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  5444517870735015415416371637103729246208) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416371654695915290624) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415416443677105581129728) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416443677105582178304) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416443677105583226880) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416443677105597841408) (nat_lit 67) .leaf))) (nat_lit
  5444517870735015415416443677105598889984) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 5444517870735015415416443677105614553088) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416443677105631264768) (nat_lit 67) (.node .leaf (nat_lit
  5444517870735015415416443677109909520384) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416443677109926232064) (nat_lit 67) (.node (.node .leaf (nat_lit
  5444517870735015415416443677114221199360) (nat_lit 67) .leaf) (nat_lit
  5444517870735015415416443678205142892544) (nat_lit 67) .leaf)) (nat_lit
  5444517870735015415416443694697767174144) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987437816582766592) (nat_lit 64) .leaf) (nat_lit
  10889035741470030830827987437816582766593) (nat_lit 65) .leaf) (nat_lit
  10889035741470030830827987437816582766608) (nat_lit 65) (.node (.node .leaf (nat_lit
  10889035741470030830827987437816582766848) (nat_lit 65) .leaf) (nat_lit
  10889035741470030830827987437816582766849) (nat_lit 66) .leaf)))) (nat_lit
  10889035741470030830827987437816582766864) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830827987437816582766865) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437816582832128) (nat_lit 65) (.node .leaf (nat_lit
  10889035741470030830827987437816582832129) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987437816582897664) (nat_lit 65) (.node (.node .leaf (nat_lit
  10889035741470030830827987437816582897665) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437816582963200) (nat_lit 65) .leaf)) (nat_lit
  10889035741470030830827987437816582963201) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987437816583815168) (nat_lit 65) .leaf) (nat_lit
  10889035741470030830827987437816583815169) (nat_lit 66) (.node .leaf (nat_lit
  10889035741470030830827987437816583815424) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987437816583815425) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987437816583815426) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437816583815680) (nat_lit 66) .leaf))) (nat_lit
  10889035741470030830827987437816583815681) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830827987437816583815696) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437816583815697) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830827987437816583880704) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987437816583880705) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987437816583880706) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437816583880960) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987437816583880961) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987437816583880962) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437816583946240) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437816583946241) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987437816583946242) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437816584011776) (nat_lit 66) .leaf))))) (nat_lit
  10889035741470030830827987437816584011777) (nat_lit 67) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 10889035741470030830827987437816584864256) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437816584864257) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830827987437816584864513) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987437816584864529) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987437816584929536) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437816584929537) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987437816584929792) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987437816584929793) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437816584929794) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830827987437816584994816) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987437816584994817) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987437816584995072) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437816584995073) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830827987437816584995074) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830827987437816585060352) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437816585060353) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830827987437816599543808) (nat_lit 65) .leaf)) (nat_lit
  10889035741470030830827987437816599543824) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830827987437816599609344) (nat_lit 65) .leaf) (nat_lit
  10889035741470030830827987437816616321024) (nat_lit 65) .leaf)) (nat_lit
  10889035741470030830827987437816616321040) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987437816633098240) (nat_lit 65) .leaf) (nat_lit
  10889035741470030830827987437816633098256) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437820877733888) (nat_lit 65) (.node (.node .leaf (nat_lit
  10889035741470030830827987437820877734144) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437820877734160) (nat_lit 67) .leaf)))) (nat_lit
  10889035741470030830827987437820877734400) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830827987437820877734401) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437820877734416) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830827987437820877734417) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987437820878782976) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830827987437820878782977) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437820878782978) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987437820878782992) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987437820878782993) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437820878783008) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830827987437820878783232) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987437820878783233) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987437820878783248) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437820878783249) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830827987437820879831808) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830827987437820879831809) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437820879831824) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830827987437820879831825) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987437820894511104) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830827987437820894511120) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437820894511360) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987437820894511376) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987437820894511392) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437820911288320) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437820911288336) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987437820911288352) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437820928065536) (nat_lit 66) .leaf)))))))) (nat_lit
  10889035741470030830827987437820928065552) (nat_lit 67) (.node (.node (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 10889035741470030830827987437825172701696) (nat_lit
  66) .leaf) (nat_lit 10889035741470030830827987437825172701712) (nat_lit 67) (.node .leaf
  (nat_lit 10889035741470030830827987437825172701968) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987437825172701969) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987437825173750528) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437825173750529) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987437825173750544) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987437825173750545) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437825189478656) (nat_lit 66) (.node .leaf (nat_lit
  10889035741470030830827987437825189478672) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987437825189478912) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830827987437825189478928) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437825189478944) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830827987437825206255616) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830827987437825206255632) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830827987437825206255872) (nat_lit 66) (.node .leaf (nat_lit
  10889035741470030830827987437825206255888) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987437825206255904) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987437825223032832) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987437825223032848) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830827987438916094394368) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987438916111171584) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987438916127948800) (nat_lit 66) (.node .leaf (nat_lit
  10889035741470030830827987438916144726016) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987438984813871104) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830827987455408768811008) (nat_lit 65) .leaf) (nat_lit
  10889035741470030830827987455408768876544) (nat_lit 66) .leaf)))) (nat_lit
  10889035741470030830827987455408768942080) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830827987455408769007616) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987455408769007617) (nat_lit 66) (.node .leaf (nat_lit
  10889035741470030830827987455408770056192) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987455408770056193) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830827987455477488287744) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830827987473000954986496) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830827987473000955052032) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  10889035741470030830827987473069674397696) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830828059495410620825600) (nat_lit 66) (.node .leaf (nat_lit
  10889035741470030830828059495410620891136) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830828059495410620891137) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830828059495410621939712) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830828059495410621939713) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830828059495410637537280) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830828059495410637602816) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830828059495410654248960) (nat_lit 66) (.node .leaf (nat_lit
  10889035741470030830828059495410654314496) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830828059495410671026176) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830828059495410671026192) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830828059495414965993472) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830828059495414965993488) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830828131553004675596288) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830828131553004692307968) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830828131553004709019648) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830829140359321189613568) (nat_lit 65) .leaf) (nat_lit
  10889035741470030830829140359321189679104) (nat_lit 66) .leaf))))) (nat_lit
  10889035741470030830829140359321189744640) (nat_lit 66) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 10889035741470030830829140359321190662144) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830829140359321190727680) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829140359321190793216) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140359321190858752) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829140359321191776512) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359321191776513) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140359321191841792) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830829140359321191841793) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359321191842048) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829140359321191842049) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140359321191842050) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829140359321191907328) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359321191907329) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830829140359321206390784) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830829140359321206456320) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830829140359321207504896) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829140359321223168000) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830829140359325484580864) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830829140359325484646400) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830829140359325485629696) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140359325485695232) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830829140359325486678528) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359325486678529) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359325486744064) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829140359325486744065) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359325486744066) (nat_lit 67) .leaf)))) (nat_lit
  10889035741470030830829140359325501358080) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830829140359325501423616) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359325502406912) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829140359325502472448) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140359325518135296) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829140359325534912512) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359329780597248) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140359329780597264) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830829140359329781646080) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359329781646081) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829140359329781646096) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140359329781646097) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829140359329796325632) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359329796325648) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830829140359329797374464) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830829140359329797374480) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359329797374496) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829140359329813102592) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140359329813102608) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829140359329813102848) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359329813102864) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140359329813102880) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830829140359329829879808) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140359329829879824) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140360420701241344) (nat_lit 66) (.node (.node .leaf (nat_lit
  10889035741470030830829140360420718018560) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140360420734795776) (nat_lit 67) .leaf)))))) (nat_lit
  10889035741470030830829140360420751572992) (nat_lit 67) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 10889035741470030830829140360425029763072) (nat_lit 67) .leaf)
  (nat_lit 10889035741470030830829140360425046540288) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829140376913375657984) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830829140376913375723520) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829140376913375789056) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140376913375854592) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140376913376837632) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830829140376913376903168) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140376913377951744) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829140376913377951745) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829140378081606762496) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829140394505561833472) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829140394505561899008) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830829140394505562947584) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830829140394574281244672) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829212416915227672576) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829212416915227738112) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829212416915228721152) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829212416915228786688) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829212416915229835264) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829212416915229835265) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830829212416915244384256) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829212416915244449792) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829212416915245498368) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829212416915261095936) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829212416915261161472) (nat_lit 67) .leaf)))) (nat_lit
  10889035741470030830829212416915277873152) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830829212416919556063232) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829212416919556128768) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829212416919572840448) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829212416923867807744) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829212416923867807760) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829212418014789500928) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829212434507413782528) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830829284474509282443264) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830829284474509283491840) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830829284474509299154944) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830829284474509315866624) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830829284474513610833920) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293280825797574656) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830830293280825798688768) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830830293280830092476416) (nat_lit 66) .leaf) (nat_lit
  10889035741470030830830293280830092541952) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830830293280830093590784) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830293280830093656320) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830293280830108205056) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293280830109253632) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830293280830109319168) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830830293280834388492800) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293280834388558336) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293280834404221184) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830293280834404286720) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293280834405335552) (nat_lit 67) .leaf))))) (nat_lit
  10889035741470030830830293280834419949568) (nat_lit 67) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 10889035741470030830830293280834420998400) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293281925324865536) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830830293281929619832832) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830293281929636610048) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830293281933931577344) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293281933932626176) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830293281933948354560) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830830293298417982570496) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293298417983619072) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830830293298417983684608) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830293298417984733184) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830293298417984798720) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293298422278586368) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830830293298422278651904) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830830293298422279700736) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293298422294315008) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830830293299517494132736) (nat_lit 66) .leaf)) (nat_lit
  10889035741470030830830293299517510975488) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830293299521805877248) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293299521806991360) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830293316010168680448) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830830293316010169729024) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293316010169794560) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830293316010170843136) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830293317178399719424) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830365338419835568128) (nat_lit 67) .leaf)))) (nat_lit
  10889035741470030830830365338419836616704) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830830365338419836682240) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830365338419851231232) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830830365338419852279808) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830365338419852345344) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830365338424146198528) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830365338424147247104) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830365338424147312640) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830830365338424148361472) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830365338424162910208) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830830365338424162975744) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830365338424164024320) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830365338428457877504) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830365338428457943040) (nat_lit 67) .leaf))) (nat_lit
  10889035741470030830830365338428458991872) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 10889035741470030830830365338428474654720) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830365339519379570688) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830830365339519379636224) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830365339523675652096) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830365339523691315200) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830365356012020563968) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830365356012021678080) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830830365356012037341184) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830365356016332308480) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830365356016333357056) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830365373604206673920) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830437396013890338816) (nat_lit 67) .leaf))))))) (nat_lit
  10889035741470030830830437396013891387392) (nat_lit 67) (.node (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 10889035741470030830830437396013906001920) (nat_lit 67)
  .leaf) (nat_lit 10889035741470030830830437396013907050496) (nat_lit 67) (.node .leaf (nat_lit
  10889035741470030830830437396018200969216) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830437396018202017792) (nat_lit 67) (.node (.node .leaf (nat_lit
  10889035741470030830830437396018217680896) (nat_lit 67) .leaf) (nat_lit
  10889035741470030830830437396022512648192) (nat_lit 67) .leaf)) (nat_lit
  10889035741470030830830437397113434341376) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  10889035741470030830830437413606075334656) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156724874149888) (nat_lit 64) (.node .leaf (nat_lit
  16333553612205046246241981156724874215424) (nat_lit 65) .leaf)) (nat_lit
  16333553612205046246241981156724874280960) (nat_lit 65) (.node (.node .leaf (nat_lit
  16333553612205046246241981156724874346496) (nat_lit 65) .leaf) (nat_lit
  16333553612205046246241981156724875198720) (nat_lit 66) .leaf))) (nat_lit
  16333553612205046246241981156724875198721) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246241981156724875264000) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156724875264001) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246241981156724875264256) (nat_lit 66) .leaf)) (nat_lit
  16333553612205046246241981156724875264257) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246241981156724875329536) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156724875329537) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246241981156724875329792) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  16333553612205046246241981156724875329793) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156724875395072) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156724875395073) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246241981156724876313089) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156724876378369) (nat_lit 67) .leaf)))) (nat_lit
  16333553612205046246241981156724876378625) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246241981156724876443905) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156724890927104) (nat_lit 65) (.node .leaf (nat_lit
  16333553612205046246241981156724890992640) (nat_lit 65) .leaf)) (nat_lit
  16333553612205046246241981156724891058176) (nat_lit 65) (.node (.node .leaf (nat_lit
  16333553612205046246241981156724892041472) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156724892041473) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246241981156724892106752) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  16333553612205046246241981156724892106753) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156724892107008) (nat_lit 66) (.node .leaf (nat_lit
  16333553612205046246241981156724892107009) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246241981156724907704320) (nat_lit 65) (.node (.node .leaf (nat_lit
  16333553612205046246241981156724907769856) (nat_lit 65) .leaf) (nat_lit
  16333553612205046246241981156724924481536) (nat_lit 65) .leaf))) (nat_lit
  16333553612205046246241981156729169117440) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246241981156729169182976) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156729170166272) (nat_lit 66) (.node .leaf (nat_lit
  16333553612205046246241981156729170166273) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246241981156729170166288) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246241981156729170231808) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156729170231809) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246241981156729170231824) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246241981156729171280641) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156729171280657) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156729185894400) (nat_lit 66) (.node (.node .leaf (nat_lit
  16333553612205046246241981156729185894656) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156729185894672) (nat_lit 67) .leaf))))) (nat_lit
  16333553612205046246241981156729185959936) (nat_lit 66) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 16333553612205046246241981156729185960192) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156729185960208) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246241981156729186943488) (nat_lit 66) .leaf)) (nat_lit
  16333553612205046246241981156729186943489) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246241981156729186943504) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156729186943505) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246241981156729187009024) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  16333553612205046246241981156729187009025) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156729187009040) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246241981156729187009041) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246241981156729202671616) (nat_lit 66) (.node (.node .leaf (nat_lit
  16333553612205046246241981156729202671632) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156729202671872) (nat_lit 66) .leaf))) (nat_lit
  16333553612205046246241981156729202671888) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246241981156729202737152) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156729202737168) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246241981156729202737408) (nat_lit 66) .leaf)) (nat_lit
  16333553612205046246241981156729202737424) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246241981156729219448832) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981156729219448848) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246241981156733480862224) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246241981156733481911056) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156733481911057) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156733497639184) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246241981156733497639440) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246241981156733514416400) (nat_lit 67) .leaf)))) (nat_lit
  16333553612205046246241981174317060259840) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246241981174317060325376) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246241981174317060390912) (nat_lit 66) (.node .leaf (nat_lit
  16333553612205046246241981174317061439488) (nat_lit 66) .leaf)) (nat_lit
  16333553612205046246241981174317061439489) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246242053214318928986112) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246242053214318929051648) (nat_lit 66) .leaf)) (nat_lit
  16333553612205046246242053214318930100224) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  16333553612205046246242053214318930100225) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246242053214318945697792) (nat_lit 66) (.node .leaf (nat_lit
  16333553612205046246242053214318945763328) (nat_lit 66) .leaf)) (nat_lit
  16333553612205046246242053214318962475008) (nat_lit 66) (.node (.node .leaf (nat_lit
  16333553612205046246242053214323257442304) (nat_lit 66) .leaf) (nat_lit
  16333553612205046246242053214323257442320) (nat_lit 67) .leaf))) (nat_lit
  16333553612205046246243134078229482110976) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246243134078229482176512) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078229483225344) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243134078229483225345) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134078229483290880) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243134078229483290881) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078229497839616) (nat_lit 66) .leaf)) (nat_lit
  16333553612205046246243134078229498888192) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246243134078229498953728) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078233777078528) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078233778127360) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243134078233778127361) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078233778192896) (nat_lit 67) .leaf)))))) (nat_lit
  16333553612205046246243134078233778192897) (nat_lit 67) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 16333553612205046246243134078233792741376) (nat_lit 67) .leaf)
  (nat_lit 16333553612205046246243134078233792806912) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243134078233793790208) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134078233793855744) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243134078233793921280) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078233794970112) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134078233794970113) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246243134078233794970114) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078233809518592) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243134078233809584128) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134078233810632960) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243134078238088757760) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078238088757776) (nat_lit 67) .leaf))) (nat_lit
  16333553612205046246243134078238088823296) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246243134078238088823312) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078238089872128) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243134078238089872129) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134078238089872144) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243134078238089872145) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078238104486144) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134078238104486160) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246243134078238104551680) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078238104551696) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078238105534976) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243134078238105534992) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078238105600512) (nat_lit 67) .leaf)))) (nat_lit
  16333553612205046246243134078238105600528) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246243134078238105600544) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134078238121263360) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243134078238121263376) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134079329009401856) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243134079329026179072) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134079329026244608) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134079333321146368) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246243134079333322260736) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134079333337923584) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243134095821667106816) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134095821667172352) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243134095821668220928) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134095821668286464) (nat_lit 67) .leaf))) (nat_lit
  16333553612205046246243134095821669335296) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246243134095821669335297) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134095821683949568) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243134095825963188480) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134095825978851328) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243134095825978916864) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134095825979965696) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243134096989914988544) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246243134113413853282304) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134113413854330880) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243134113482572693504) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243206135823535833088) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243206135823536881664) (nat_lit 67) .leaf))))) (nat_lit
  16333553612205046246243206135823536947200) (nat_lit 67) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 16333553612205046246243206135823537996032) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243206135823537996033) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243206135823552544768) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243206135823552610304) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243206135823553658880) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243206135827847512064) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243206135827847577600) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246243206135827848626432) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243206135827864289280) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243206135832159256832) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246243206135832159256848) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246243206136923080949760) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243206153415721943040) (nat_lit 67) .leaf))) (nat_lit
  16333553612205046246243278193417590603776) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246243278193417591652352) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246243278193417607315456) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246243278193421902282752) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246244286999742696718848) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246244287000842224009472) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246244287017330571084032) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246244287017334882828800) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246244287018430098374656) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246244287018434410119424) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246244287034922757193984) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246244287036091003961344) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246244359057332439744768) (nat_lit 67) .leaf)))) (nat_lit
  16333553612205046246244359057336750375168) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 16333553612205046246244359057336751489536) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246244359058431967035392) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246244359058436278780160) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246244359074924624740352) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246244359074924625854720) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246244359074928936485120) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246244359076024153145344) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  16333553612205046246244359076028449161728) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246244359092516810850304) (nat_lit 67) (.node .leaf (nat_lit
  16333553612205046246244431114926494515456) (nat_lit 67) .leaf)) (nat_lit
  16333553612205046246244431114930805145856) (nat_lit 67) (.node (.node .leaf (nat_lit
  16333553612205046246244431116026021806080) (nat_lit 67) .leaf) (nat_lit
  16333553612205046246244431132518679511040) (nat_lit 67) .leaf))) (nat_lit
  21778071482940061661657127797142086353409) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 21778071482940061661657127797146396983824) (nat_lit 67) .leaf) (nat_lit
  21778071482940061661657127797146398098193) (nat_lit 67) (.node .leaf (nat_lit
  21778071482940061661657127814734271348992) (nat_lit 67) .leaf)) (nat_lit
  21778071482940061661657127814734272463361) (nat_lit 67) (.node (.node .leaf (nat_lit
  21778071482940061661657127814738583093776) (nat_lit 67) .leaf) (nat_lit
  21778071482940061661657199854736140009728) (nat_lit 67) .leaf)) (nat_lit
  21778071482940061661657199854736141124097) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  21778071482940061661657199854740451754512) (nat_lit 67) .leaf) (nat_lit
  21778071482940061661657199872328326119680) (nat_lit 67) .leaf) (nat_lit
  21778071482940061661658352794936740545024) (nat_lit 67) (.node (.node .leaf (nat_lit
  21778071482940061661658352812597646131712) (nat_lit 67) .leaf) (nat_lit
  21778071482940061661658424852530795315712) (nat_lit 67) .leaf)))))))))
theorem hP86 : tP86.all (stepPk (nat_lit 676080320121722347464908376200) (nat_lit 131071) As86
  tP86) = true :=
  by decide +kernel
theorem hQ86 : tQ86.all (stepQk (nat_lit 676080320121722347464908376200) (nat_lit 36650387592)
  (nat_lit 100) Et86 tP86 tQ86) = true :=
  by decide +kernel
theorem class86 : PoleClass 3 8 A86 E86 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V86
  (nat_lit 100) tP86 tQ86 p l :=
  poleClass_of_checks F86 (As := As86) (nz := (nat_lit 131071)) (Es := Es86)
    (Et := Et86) (C := C86) (mk := (nat_lit
      1796871375017003521357956390041955559306608999576778058774573945381838644216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP86 hQ86 (by decide +kernel)
theorem codes86 : codesOk 3 8 (nat_lit 161) A86 E86 tE86 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 86. -/
def tL86 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  286331153) (nat_lit 0) .leaf)
  (nat_lit 286331154) (nat_lit 1) .leaf) (nat_lit 286331169) (nat_lit 1) (.node (.node .leaf
  (nat_lit 286331409) (nat_lit 1) .leaf) (nat_lit 286335249) (nat_lit 1) .leaf)) (nat_lit
  286335505) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 286396689) (nat_lit 0) .leaf)
  (nat_lit 286396690) (nat_lit 1) .leaf) (nat_lit 286462225) (nat_lit 0) (.node .leaf (nat_lit
  287379729) (nat_lit 0) .leaf))) (nat_lit 303108369) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 303108625) (nat_lit 1) .leaf) (nat_lit 554766609) (nat_lit 0) .leaf) (nat_lit
  554770705) (nat_lit 1) (.node (.node .leaf (nat_lit 554832145) (nat_lit 0) .leaf) (nat_lit
  571543825) (nat_lit 0) .leaf)) (nat_lit 4581298449) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 4581298450) (nat_lit 1) .leaf) (nat_lit 4581298465) (nat_lit 1) .leaf) (nat_lit
  4581298705) (nat_lit 1) (.node .leaf (nat_lit 4581302545) (nat_lit 1) .leaf)))) (nat_lit
  4581302801) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 4581363985) (nat_lit
  0) .leaf) (nat_lit 4582347025) (nat_lit 0) .leaf) (nat_lit 4582347281) (nat_lit 1) (.node (.node
  .leaf (nat_lit 4582351121) (nat_lit 1) .leaf) (nat_lit 4598075665) (nat_lit 0) .leaf)) (nat_lit
  4598075921) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 4598079761) (nat_lit 1) .leaf)
  (nat_lit 4599124241) (nat_lit 0) .leaf) (nat_lit 4849733905) (nat_lit 0) (.node .leaf (nat_lit
  4849734161) (nat_lit 1) .leaf))) (nat_lit 4849738001) (nat_lit 1) (.node (.node (.node (.node
  .leaf (nat_lit 4850782481) (nat_lit 0) .leaf) (nat_lit 4866511121) (nat_lit 0) .leaf) (nat_lit
  8876265745) (nat_lit 3) (.node (.node .leaf (nat_lit 8876265746) (nat_lit 3) .leaf) (nat_lit
  8876265761) (nat_lit 3) .leaf)) (nat_lit 8876266001) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 8876269841) (nat_lit 3) .leaf) (nat_lit 8876270097) (nat_lit 3) .leaf) (nat_lit
  8876331281) (nat_lit 1) (.node .leaf (nat_lit 8877314321) (nat_lit 1) .leaf))))) (nat_lit
  8877314577) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 8877318417)
  (nat_lit 1) .leaf) (nat_lit 8893042961) (nat_lit 0) .leaf) (nat_lit 8893043217) (nat_lit 1)
  (.node (.node .leaf (nat_lit 8893047057) (nat_lit 1) .leaf) (nat_lit 8894091537) (nat_lit 0)
  .leaf)) (nat_lit 9144701201) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 9144701457)
  (nat_lit 2) .leaf) (nat_lit 9144705297) (nat_lit 2) .leaf) (nat_lit 9145749777) (nat_lit 1)
  (.node .leaf (nat_lit 9161478417) (nat_lit 0) .leaf))) (nat_lit 13171233041) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 13171233042) (nat_lit 3) .leaf) (nat_lit 13171233057)
  (nat_lit 3) .leaf) (nat_lit 13171233297) (nat_lit 3) (.node (.node .leaf (nat_lit 13171237137)
  (nat_lit 3) .leaf) (nat_lit 13171237393) (nat_lit 3) .leaf)) (nat_lit 13171298577) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 13172281617) (nat_lit 3) .leaf) (nat_lit 13172281873)
  (nat_lit 3) .leaf) (nat_lit 13172285713) (nat_lit 3) (.node .leaf (nat_lit 13188010257) (nat_lit
  3) .leaf)))) (nat_lit 13188010513) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  13188014353) (nat_lit 3) .leaf) (nat_lit 13189058833) (nat_lit 1) .leaf) (nat_lit 13439668497)
  (nat_lit 3) (.node (.node .leaf (nat_lit 13439668753) (nat_lit 3) .leaf) (nat_lit 13439672593)
  (nat_lit 3) .leaf)) (nat_lit 13440717073) (nat_lit 1) (.node (.node (.node .leaf (nat_lit
  13456445713) (nat_lit 1) .leaf) (nat_lit 17466204689) (nat_lit 3) .leaf) (nat_lit 17467248913)
  (nat_lit 3) (.node .leaf (nat_lit 17467249169) (nat_lit 3) .leaf))) (nat_lit 17467253009)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17482977553) (nat_lit 3) .leaf) (nat_lit
  17482977809) (nat_lit 3) .leaf) (nat_lit 17482981649) (nat_lit 3) (.node .leaf (nat_lit
  17484026129) (nat_lit 3) .leaf)) (nat_lit 17734635793) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 17734636049) (nat_lit 3) .leaf) (nat_lit 17734639889) (nat_lit 3) .leaf) (nat_lit
  17735684369) (nat_lit 3) (.node .leaf (nat_lit 17751413009) (nat_lit 3) .leaf))))))
theorem labs86 : tL86.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V86 (nat_lit 100)
  tP86 tQ86 (v % 8) (decL 8 y)) = true :=
  by decide +kernel
/-- The tables of the class 86 with their checks. -/
noncomputable def cert86 : ClassCert 3 :=
  ⟨(nat_lit 8), (nat_lit 161), A86, E86, tE86, tL86, _, class86, codes86, labs86⟩

end QED.FourLoop.SetThree.Num.PoleAll
