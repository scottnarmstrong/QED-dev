/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone8

/-!
# Classes of faces: tables of the pole orders

For the classes 27 to 27 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP27 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit
  16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 18) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 34)
  (nat_lit 2) (.node .leaf (nat_lit 48) (nat_lit 9) .leaf))) (nat_lit 49) (nat_lit 10) (.node
  (.node (.node (.node .leaf (nat_lit 50) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17) .leaf)
  (nat_lit 272) (nat_lit 10) (.node .leaf (nat_lit 288) (nat_lit 10) .leaf)) (nat_lit 304)
  (nat_lit 10) (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 528) (nat_lit
  18) .leaf) (nat_lit 544) (nat_lit 10) (.node .leaf (nat_lit 768) (nat_lit 17) .leaf)))) (nat_lit
  784) (nat_lit 18) (.node (.node (.node (.node (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf)
  (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) (.node .leaf (nat_lit 65538)
  (nat_lit 2) .leaf)) (nat_lit 65792) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 66048)
  (nat_lit 18) .leaf) (nat_lit 66304) (nat_lit 18) .leaf) (nat_lit 69632) (nat_lit 26) (.node
  .leaf (nat_lit 131072) (nat_lit 33) .leaf))) (nat_lit 131328) (nat_lit 34) (.node (.node (.node
  (.node .leaf (nat_lit 131584) (nat_lit 18) .leaf) (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit
  135424) (nat_lit 34) (.node .leaf (nat_lit 196864) (nat_lit 34) .leaf)) (nat_lit 1048576)
  (nat_lit 41) (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit
  16777217) (nat_lit 2) .leaf) (nat_lit 16777218) (nat_lit 2) (.node .leaf (nat_lit 16777472)
  (nat_lit 18) .leaf))))) (nat_lit 16777728) (nat_lit 18) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 16777984) (nat_lit 18) .leaf) (nat_lit 16843520) (nat_lit 18) .leaf)
  (nat_lit 17825792) (nat_lit 42) (.node .leaf (nat_lit 33554432) (nat_lit 49) .leaf)) (nat_lit
  33554688) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 33554944) (nat_lit 18) .leaf)
  (nat_lit 33555200) (nat_lit 18) .leaf) (nat_lit 34603008) (nat_lit 50) (.node .leaf (nat_lit
  34603264) (nat_lit 50) .leaf))) (nat_lit 35651584) (nat_lit 42) (.node (.node (.node (.node
  .leaf (nat_lit 50331904) (nat_lit 50) .leaf) (nat_lit 50332160) (nat_lit 18) .leaf) (nat_lit
  50332416) (nat_lit 18) (.node .leaf (nat_lit 51380480) (nat_lit 50) .leaf)) (nat_lit 51380736)
  (nat_lit 18) (.node (.node (.node .leaf (nat_lit 52429056) (nat_lit 42) .leaf) (nat_lit
  268435456) (nat_lit 57) .leaf) (nat_lit 268435472) (nat_lit 10) (.node .leaf (nat_lit 268435488)
  (nat_lit 10) .leaf)))) (nat_lit 268435489) (nat_lit 10) (.node (.node (.node (.node (.node .leaf
  (nat_lit 268435504) (nat_lit 10) .leaf) (nat_lit 268435505) (nat_lit 10) .leaf) (nat_lit
  268435506) (nat_lit 2) (.node .leaf (nat_lit 268439552) (nat_lit 26) .leaf)) (nat_lit 268509184)
  (nat_lit 26) (.node (.node (.node .leaf (nat_lit 269484032) (nat_lit 42) .leaf) (nat_lit
  287309824) (nat_lit 42) .leaf) (nat_lit 536870912) (nat_lit 57) (.node .leaf (nat_lit 536870928)
  (nat_lit 58) .leaf))) (nat_lit 536870944) (nat_lit 10) (.node (.node (.node (.node .leaf
  (nat_lit 536870960) (nat_lit 10) .leaf) (nat_lit 536875008) (nat_lit 58) .leaf) (nat_lit
  536875024) (nat_lit 58) (.node .leaf (nat_lit 536879104) (nat_lit 26) .leaf)) (nat_lit
  537919488) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 537919504) (nat_lit 58) .leaf)
  (nat_lit 538968064) (nat_lit 42) .leaf) (nat_lit 805306384) (nat_lit 58) (.node .leaf (nat_lit
  805306400) (nat_lit 10) .leaf)))))) (nat_lit 805306416) (nat_lit 10) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 805310480) (nat_lit 58) .leaf) (nat_lit 805310496) (nat_lit
  10) .leaf) (nat_lit 805314576) (nat_lit 26) (.node (.node .leaf (nat_lit 806354960) (nat_lit 58)
  .leaf) (nat_lit 806354976) (nat_lit 10) .leaf)) (nat_lit 806359056) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 807403536) (nat_lit 42) .leaf) (nat_lit 4294967296) (nat_lit 65) .leaf)
  (nat_lit 4294967297) (nat_lit 2) (.node .leaf (nat_lit 4294967298) (nat_lit 2) .leaf))) (nat_lit
  4294967312) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 4294967313) (nat_lit 3)
  .leaf) (nat_lit 4294967314) (nat_lit 3) .leaf) (nat_lit 4294967328) (nat_lit 10) (.node .leaf
  (nat_lit 4294967329) (nat_lit 11) .leaf)) (nat_lit 4294967330) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 4294967344) (nat_lit 10) .leaf) (nat_lit 4294967345) (nat_lit 11) .leaf) (nat_lit
  4294967346) (nat_lit 3) (.node .leaf (nat_lit 4294967552) (nat_lit 18) .leaf)))) (nat_lit
  4294967568) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 4294967584) (nat_lit
  11) .leaf) (nat_lit 4294967600) (nat_lit 11) .leaf) (nat_lit 4294967808) (nat_lit 18) (.node
  .leaf (nat_lit 4294967824) (nat_lit 19) .leaf)) (nat_lit 4294967840) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 4294968064) (nat_lit 18) .leaf) (nat_lit 4294968080) (nat_lit 19) .leaf)
  (nat_lit 4295032832) (nat_lit 34) (.node .leaf (nat_lit 4295032833) (nat_lit 3) .leaf)))
  (nat_lit 4295032834) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 4295033088) (nat_lit
  19) .leaf) (nat_lit 4295033344) (nat_lit 19) .leaf) (nat_lit 4295033600) (nat_lit 19) (.node
  .leaf (nat_lit 4295098368) (nat_lit 34) .leaf)) (nat_lit 4295098369) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 4295098624) (nat_lit 35) .leaf) (nat_lit 4295098880) (nat_lit 19) .leaf)
  (nat_lit 4295099136) (nat_lit 19) (.node .leaf (nat_lit 4295102464) (nat_lit 34) .leaf)))))
  (nat_lit 4295102720) (nat_lit 35) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4295164160) (nat_lit 35) .leaf) (nat_lit 4295164416) (nat_lit 19) .leaf) (nat_lit 4295168256)
  (nat_lit 35) (.node .leaf (nat_lit 4311744512) (nat_lit 50) .leaf)) (nat_lit 4311744513)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4311744514) (nat_lit 3) .leaf) (nat_lit
  4311744768) (nat_lit 19) .leaf) (nat_lit 4311745024) (nat_lit 19) (.node .leaf (nat_lit
  4311745280) (nat_lit 19) .leaf))) (nat_lit 4311810560) (nat_lit 19) (.node (.node (.node (.node
  .leaf (nat_lit 4311810816) (nat_lit 19) .leaf) (nat_lit 4328521728) (nat_lit 50) .leaf) (nat_lit
  4328521729) (nat_lit 51) (.node .leaf (nat_lit 4328521984) (nat_lit 51) .leaf)) (nat_lit
  4328522240) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 4328522496) (nat_lit 19) .leaf)
  (nat_lit 4328588032) (nat_lit 19) .leaf) (nat_lit 4329570304) (nat_lit 50) (.node .leaf (nat_lit
  4329570560) (nat_lit 51) .leaf)))) (nat_lit 4345299200) (nat_lit 51) (.node (.node (.node (.node
  (.node .leaf (nat_lit 4345299456) (nat_lit 19) .leaf) (nat_lit 4345299712) (nat_lit 19) .leaf)
  (nat_lit 4346347776) (nat_lit 51) (.node .leaf (nat_lit 4346348032) (nat_lit 19) .leaf))
  (nat_lit 4347396352) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4563402752) (nat_lit 58)
  .leaf) (nat_lit 4563402768) (nat_lit 11) .leaf) (nat_lit 4563402784) (nat_lit 11) (.node .leaf
  (nat_lit 4563402785) (nat_lit 11) .leaf))) (nat_lit 4563402800) (nat_lit 11) (.node (.node
  (.node (.node .leaf (nat_lit 4563402801) (nat_lit 11) .leaf) (nat_lit 4563402802) (nat_lit 3)
  .leaf) (nat_lit 4563472384) (nat_lit 27) (.node .leaf (nat_lit 4563542016) (nat_lit 27) .leaf))
  (nat_lit 4581228544) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4599054336) (nat_lit 43)
  .leaf) (nat_lit 4831838208) (nat_lit 58) .leaf) (nat_lit 4831838224) (nat_lit 59) (.node .leaf
  (nat_lit 4831838240) (nat_lit 11) .leaf))))))) (nat_lit 4831838256) (nat_lit 11) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4831838257) (nat_lit 11) .leaf)
  (nat_lit 4831842304) (nat_lit 58) .leaf) (nat_lit 4831842320) (nat_lit 59) (.node (.node .leaf
  (nat_lit 4831911936) (nat_lit 27) .leaf) (nat_lit 4832886784) (nat_lit 58) .leaf)) (nat_lit
  4832886800) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 4850712576) (nat_lit 43) .leaf)
  (nat_lit 5100273680) (nat_lit 59) .leaf) (nat_lit 5100273696) (nat_lit 11) (.node .leaf (nat_lit
  5100273712) (nat_lit 11) .leaf))) (nat_lit 5100277776) (nat_lit 59) (.node (.node (.node (.node
  .leaf (nat_lit 5100277792) (nat_lit 11) .leaf) (nat_lit 5100281872) (nat_lit 27) .leaf) (nat_lit
  5101322256) (nat_lit 59) (.node .leaf (nat_lit 5101322272) (nat_lit 11) .leaf)) (nat_lit
  5101326352) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 5101326368) (nat_lit 11) .leaf)
  (nat_lit 5102370832) (nat_lit 43) .leaf) (nat_lit 8589934592) (nat_lit 65) (.node .leaf (nat_lit
  8589934593) (nat_lit 66) .leaf)))) (nat_lit 8589934608) (nat_lit 66) (.node (.node (.node (.node
  (.node .leaf (nat_lit 8589934609) (nat_lit 67) .leaf) (nat_lit 8589934610) (nat_lit 3) .leaf)
  (nat_lit 8589934624) (nat_lit 10) (.node .leaf (nat_lit 8589934625) (nat_lit 11) .leaf))
  (nat_lit 8589934626) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 8589934640) (nat_lit 10)
  .leaf) (nat_lit 8589934641) (nat_lit 11) .leaf) (nat_lit 8589934642) (nat_lit 3) (.node .leaf
  (nat_lit 8589934848) (nat_lit 66) .leaf))) (nat_lit 8589934864) (nat_lit 67) (.node (.node
  (.node (.node .leaf (nat_lit 8589934880) (nat_lit 11) .leaf) (nat_lit 8589934896) (nat_lit 11)
  .leaf) (nat_lit 8589935104) (nat_lit 18) (.node .leaf (nat_lit 8589935120) (nat_lit 19) .leaf))
  (nat_lit 8589935136) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 8589935376) (nat_lit 19)
  .leaf) (nat_lit 8590000128) (nat_lit 66) .leaf) (nat_lit 8590000129) (nat_lit 67) (.node .leaf
  (nat_lit 8590000144) (nat_lit 66) .leaf))))) (nat_lit 8590000145) (nat_lit 67) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 8590000146) (nat_lit 3) .leaf) (nat_lit 8590000384)
  (nat_lit 67) .leaf) (nat_lit 8590000400) (nat_lit 67) (.node .leaf (nat_lit 8590000640) (nat_lit
  19) .leaf)) (nat_lit 8590000656) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 8590000896)
  (nat_lit 19) .leaf) (nat_lit 8590000912) (nat_lit 19) .leaf) (nat_lit 8590065664) (nat_lit 34)
  (.node .leaf (nat_lit 8590065665) (nat_lit 35) .leaf))) (nat_lit 8590065920) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 8590066176) (nat_lit 19) .leaf) (nat_lit 8590066432)
  (nat_lit 19) .leaf) (nat_lit 8590131456) (nat_lit 35) (.node .leaf (nat_lit 8590131712) (nat_lit
  19) .leaf)) (nat_lit 8590131968) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 8590135552)
  (nat_lit 35) .leaf) (nat_lit 8590135808) (nat_lit 19) .leaf) (nat_lit 8606711808) (nat_lit 66)
  (.node .leaf (nat_lit 8606711809) (nat_lit 67) .leaf)))) (nat_lit 8606711824) (nat_lit 66)
  (.node (.node (.node (.node (.node .leaf (nat_lit 8606711825) (nat_lit 67) .leaf) (nat_lit
  8606711826) (nat_lit 3) .leaf) (nat_lit 8606712064) (nat_lit 67) (.node .leaf (nat_lit
  8606712080) (nat_lit 67) .leaf)) (nat_lit 8606712320) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 8606712336) (nat_lit 19) .leaf) (nat_lit 8606712576) (nat_lit 19) .leaf) (nat_lit
  8606712592) (nat_lit 19) (.node .leaf (nat_lit 8606777600) (nat_lit 67) .leaf))) (nat_lit
  8606777856) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 8606778112) (nat_lit 19)
  .leaf) (nat_lit 8606843392) (nat_lit 19) .leaf) (nat_lit 8606843648) (nat_lit 19) (.node .leaf
  (nat_lit 8606909184) (nat_lit 19) .leaf)) (nat_lit 8623489024) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 8623489025) (nat_lit 51) .leaf) (nat_lit 8623489280) (nat_lit 51) .leaf) (nat_lit
  8623489536) (nat_lit 19) (.node .leaf (nat_lit 8623489792) (nat_lit 19) .leaf)))))) (nat_lit
  8623555072) (nat_lit 19) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  8623555328) (nat_lit 19) .leaf) (nat_lit 8623620864) (nat_lit 19) .leaf) (nat_lit 8640266496)
  (nat_lit 51) (.node (.node .leaf (nat_lit 8640266752) (nat_lit 19) .leaf) (nat_lit 8640267008)
  (nat_lit 19) .leaf)) (nat_lit 8640332544) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  8641315072) (nat_lit 51) .leaf) (nat_lit 8641315328) (nat_lit 19) .leaf) (nat_lit 8858370048)
  (nat_lit 66) (.node .leaf (nat_lit 8858370064) (nat_lit 67) .leaf))) (nat_lit 8858370080)
  (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 8858370081) (nat_lit 11) .leaf) (nat_lit
  8858370096) (nat_lit 11) .leaf) (nat_lit 8858370097) (nat_lit 11) (.node .leaf (nat_lit
  8858370098) (nat_lit 3) .leaf)) (nat_lit 8858370304) (nat_lit 66) (.node (.node (.node .leaf
  (nat_lit 8858370320) (nat_lit 67) .leaf) (nat_lit 8858370336) (nat_lit 11) .leaf) (nat_lit
  8858370352) (nat_lit 11) (.node .leaf (nat_lit 8858435584) (nat_lit 66) .leaf)))) (nat_lit
  8858435600) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit 8858435840) (nat_lit
  67) .leaf) (nat_lit 8858435856) (nat_lit 67) .leaf) (nat_lit 8858505216) (nat_lit 35) (.node
  .leaf (nat_lit 8858505472) (nat_lit 35) .leaf)) (nat_lit 8858575104) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 8875147264) (nat_lit 66) .leaf) (nat_lit 8875147280) (nat_lit 67) .leaf)
  (nat_lit 8875147520) (nat_lit 67) (.node .leaf (nat_lit 8875147536) (nat_lit 67) .leaf)))
  (nat_lit 8875213056) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 8875213072)
  (nat_lit 67) .leaf) (nat_lit 8892973056) (nat_lit 51) .leaf) (nat_lit 8892973312) (nat_lit 51)
  (.node .leaf (nat_lit 8910799104) (nat_lit 43) .leaf)) (nat_lit 9126805504) (nat_lit 58) (.node
  (.node (.node .leaf (nat_lit 9126805520) (nat_lit 59) .leaf) (nat_lit 9126805536) (nat_lit 11)
  .leaf) (nat_lit 9126805552) (nat_lit 11) (.node .leaf (nat_lit 9126805553) (nat_lit 11)
  .leaf))))) (nat_lit 9126875136) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 9126875152) (nat_lit 59) .leaf) (nat_lit 9126944768) (nat_lit 27) .leaf) (nat_lit
  9144631296) (nat_lit 59) (.node .leaf (nat_lit 9144631312) (nat_lit 59) .leaf)) (nat_lit
  9162457088) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 9395240976) (nat_lit 59) .leaf)
  (nat_lit 9395240992) (nat_lit 11) .leaf) (nat_lit 9395241008) (nat_lit 11) (.node .leaf (nat_lit
  9395245072) (nat_lit 59) .leaf))) (nat_lit 9395245088) (nat_lit 11) (.node (.node (.node (.node
  .leaf (nat_lit 9395314704) (nat_lit 27) .leaf) (nat_lit 9396289552) (nat_lit 59) .leaf) (nat_lit
  9396289568) (nat_lit 11) (.node .leaf (nat_lit 9396293648) (nat_lit 59) .leaf)) (nat_lit
  9396293664) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 9414115344) (nat_lit 43) .leaf)
  (nat_lit 12884901888) (nat_lit 65) .leaf) (nat_lit 12884901904) (nat_lit 66) (.node .leaf
  (nat_lit 12884901905) (nat_lit 67) .leaf)))) (nat_lit 12884901920) (nat_lit 10) (.node (.node
  (.node (.node (.node .leaf (nat_lit 12884901921) (nat_lit 11) .leaf) (nat_lit 12884901937)
  (nat_lit 11) .leaf) (nat_lit 12884902144) (nat_lit 66) (.node .leaf (nat_lit 12884902160)
  (nat_lit 67) .leaf)) (nat_lit 12884902176) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  12884902192) (nat_lit 11) .leaf) (nat_lit 12884967424) (nat_lit 66) .leaf) (nat_lit 12884967440)
  (nat_lit 66) (.node .leaf (nat_lit 12884967441) (nat_lit 67) .leaf))) (nat_lit 12884967456)
  (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 12884967457) (nat_lit 11) .leaf)
  (nat_lit 12884967680) (nat_lit 67) .leaf) (nat_lit 12884967696) (nat_lit 67) (.node .leaf
  (nat_lit 12884967712) (nat_lit 11) .leaf)) (nat_lit 12884967952) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 12884967968) (nat_lit 11) .leaf) (nat_lit 12885032960) (nat_lit 34) .leaf)
  (nat_lit 12885032976) (nat_lit 34) (.node .leaf (nat_lit 12885032977) (nat_lit 35) .leaf))))))))
  (nat_lit 12885033216) (nat_lit 35) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 12885033232) (nat_lit 35) .leaf) (nat_lit 12885033472) (nat_lit 19) .leaf)
  (nat_lit 12885033488) (nat_lit 19) (.node (.node .leaf (nat_lit 12885033744) (nat_lit 19) .leaf)
  (nat_lit 12885098752) (nat_lit 35) .leaf)) (nat_lit 12885099008) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 12885099264) (nat_lit 19) .leaf) (nat_lit 12901679104) (nat_lit 66) .leaf)
  (nat_lit 12901679120) (nat_lit 66) (.node .leaf (nat_lit 12901679121) (nat_lit 67) .leaf)))
  (nat_lit 12901679136) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 12901679137)
  (nat_lit 11) .leaf) (nat_lit 12901679360) (nat_lit 67) .leaf) (nat_lit 12901679376) (nat_lit 67)
  (.node .leaf (nat_lit 12901679392) (nat_lit 11) .leaf)) (nat_lit 12901679632) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 12901679648) (nat_lit 11) .leaf) (nat_lit 12901744640)
  (nat_lit 66) .leaf) (nat_lit 12901744657) (nat_lit 67) (.node .leaf (nat_lit 12901744896)
  (nat_lit 67) .leaf)))) (nat_lit 12901744912) (nat_lit 67) (.node (.node (.node (.node (.node
  .leaf (nat_lit 12901745152) (nat_lit 19) .leaf) (nat_lit 12901745168) (nat_lit 19) .leaf)
  (nat_lit 12901745424) (nat_lit 19) (.node .leaf (nat_lit 12901810432) (nat_lit 35) .leaf))
  (nat_lit 12901810688) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 12901810944) (nat_lit 19)
  .leaf) (nat_lit 12901876224) (nat_lit 19) .leaf) (nat_lit 12901876480) (nat_lit 19) (.node .leaf
  (nat_lit 12918456320) (nat_lit 50) .leaf))) (nat_lit 12918456336) (nat_lit 50) (.node (.node
  (.node (.node .leaf (nat_lit 12918456337) (nat_lit 51) .leaf) (nat_lit 12918456576) (nat_lit 51)
  .leaf) (nat_lit 12918456592) (nat_lit 51) (.node .leaf (nat_lit 12918456832) (nat_lit 19)
  .leaf)) (nat_lit 12918456848) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 12918457104)
  (nat_lit 19) .leaf) (nat_lit 12918522112) (nat_lit 51) .leaf) (nat_lit 12918522368) (nat_lit 19)
  (.node .leaf (nat_lit 12918522624) (nat_lit 19) .leaf))))) (nat_lit 12918587904) (nat_lit 19)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 12918588160) (nat_lit 19) .leaf)
  (nat_lit 12918653696) (nat_lit 19) .leaf) (nat_lit 12935233792) (nat_lit 51) (.node .leaf
  (nat_lit 12935234048) (nat_lit 19) .leaf)) (nat_lit 12935234304) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 12935299584) (nat_lit 19) .leaf) (nat_lit 12935299840) (nat_lit 19) .leaf)
  (nat_lit 12935365376) (nat_lit 19) (.node .leaf (nat_lit 13153337344) (nat_lit 66) .leaf)))
  (nat_lit 13153337360) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 13153337376)
  (nat_lit 11) .leaf) (nat_lit 13153337377) (nat_lit 11) .leaf) (nat_lit 13153337392) (nat_lit 11)
  (.node .leaf (nat_lit 13153337393) (nat_lit 11) .leaf)) (nat_lit 13153337600) (nat_lit 66)
  (.node (.node (.node .leaf (nat_lit 13153337616) (nat_lit 67) .leaf) (nat_lit 13153337632)
  (nat_lit 11) .leaf) (nat_lit 13153337648) (nat_lit 11) (.node .leaf (nat_lit 13153402880)
  (nat_lit 66) .leaf)))) (nat_lit 13153402896) (nat_lit 67) (.node (.node (.node (.node (.node
  .leaf (nat_lit 13153402912) (nat_lit 11) .leaf) (nat_lit 13153402913) (nat_lit 11) .leaf)
  (nat_lit 13153403136) (nat_lit 67) (.node .leaf (nat_lit 13153403152) (nat_lit 67) .leaf))
  (nat_lit 13153403168) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 13153403408) (nat_lit 19)
  .leaf) (nat_lit 13153403424) (nat_lit 11) .leaf) (nat_lit 13153468416) (nat_lit 34) (.node .leaf
  (nat_lit 13153468432) (nat_lit 35) .leaf))) (nat_lit 13153468672) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 13153468688) (nat_lit 35) .leaf) (nat_lit 13153468928) (nat_lit 19)
  .leaf) (nat_lit 13153468944) (nat_lit 19) (.node .leaf (nat_lit 13153538304) (nat_lit 35)
  .leaf)) (nat_lit 13153538560) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 13170114560)
  (nat_lit 66) .leaf) (nat_lit 13170114576) (nat_lit 67) .leaf) (nat_lit 13170114592) (nat_lit 11)
  (.node .leaf (nat_lit 13170114593) (nat_lit 11) .leaf)))))) (nat_lit 13170114816) (nat_lit 67)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 13170114832) (nat_lit 67) .leaf)
  (nat_lit 13170114848) (nat_lit 11) .leaf) (nat_lit 13170115088) (nat_lit 19) (.node (.node .leaf
  (nat_lit 13170115104) (nat_lit 11) .leaf) (nat_lit 13170180096) (nat_lit 66) .leaf)) (nat_lit
  13170180112) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 13170180129) (nat_lit 11) .leaf)
  (nat_lit 13170180352) (nat_lit 67) .leaf) (nat_lit 13170180368) (nat_lit 67) (.node .leaf
  (nat_lit 13170180384) (nat_lit 11) .leaf))) (nat_lit 13170180608) (nat_lit 19) (.node (.node
  (.node (.node .leaf (nat_lit 13170180624) (nat_lit 19) .leaf) (nat_lit 13170180640) (nat_lit 11)
  .leaf) (nat_lit 13170245888) (nat_lit 35) (.node .leaf (nat_lit 13170245904) (nat_lit 35)
  .leaf)) (nat_lit 13170246144) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 13170246160)
  (nat_lit 19) .leaf) (nat_lit 13170315776) (nat_lit 19) .leaf) (nat_lit 13186891776) (nat_lit 50)
  (.node .leaf (nat_lit 13186891792) (nat_lit 51) .leaf)))) (nat_lit 13186892032) (nat_lit 51)
  (.node (.node (.node (.node (.node .leaf (nat_lit 13186892048) (nat_lit 51) .leaf) (nat_lit
  13186892288) (nat_lit 19) .leaf) (nat_lit 13186892304) (nat_lit 19) (.node .leaf (nat_lit
  13186957568) (nat_lit 51) .leaf)) (nat_lit 13186957584) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 13186957824) (nat_lit 19) .leaf) (nat_lit 13186957840) (nat_lit 19) .leaf) (nat_lit
  13187023360) (nat_lit 19) (.node .leaf (nat_lit 13204717824) (nat_lit 51) .leaf))) (nat_lit
  13204718080) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 13204783616) (nat_lit 19)
  .leaf) (nat_lit 13421772800) (nat_lit 58) .leaf) (nat_lit 13421772816) (nat_lit 59) (.node .leaf
  (nat_lit 13421772832) (nat_lit 11) .leaf)) (nat_lit 13421772848) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 13421772849) (nat_lit 11) .leaf) (nat_lit 13421773056) (nat_lit 58) .leaf)
  (nat_lit 13421773072) (nat_lit 59) (.node .leaf (nat_lit 13421773088) (nat_lit 11) .leaf)))))
  (nat_lit 13421773104) (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  13421838336) (nat_lit 58) .leaf) (nat_lit 13421838352) (nat_lit 59) .leaf) (nat_lit 13421838368)
  (nat_lit 11) (.node .leaf (nat_lit 13421838592) (nat_lit 59) .leaf)) (nat_lit 13421838608)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 13421838624) (nat_lit 11) .leaf) (nat_lit
  13421907968) (nat_lit 35) .leaf) (nat_lit 13421907984) (nat_lit 35) (.node .leaf (nat_lit
  13421908224) (nat_lit 35) .leaf))) (nat_lit 13421908240) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 13421977856) (nat_lit 27) .leaf) (nat_lit 13438550016) (nat_lit 58) .leaf)
  (nat_lit 13438550032) (nat_lit 59) (.node .leaf (nat_lit 13438550048) (nat_lit 11) .leaf))
  (nat_lit 13438550272) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 13438550288) (nat_lit 59)
  .leaf) (nat_lit 13438550304) (nat_lit 11) .leaf) (nat_lit 13438615552) (nat_lit 58) (.node .leaf
  (nat_lit 13438615568) (nat_lit 59) .leaf)))) (nat_lit 13438615584) (nat_lit 11) (.node (.node
  (.node (.node (.node .leaf (nat_lit 13438615808) (nat_lit 59) .leaf) (nat_lit 13438615824)
  (nat_lit 59) .leaf) (nat_lit 13438615840) (nat_lit 11) (.node .leaf (nat_lit 13438685440)
  (nat_lit 35) .leaf)) (nat_lit 13438685456) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  13456375808) (nat_lit 51) .leaf) (nat_lit 13456375824) (nat_lit 51) .leaf) (nat_lit 13456376064)
  (nat_lit 51) (.node .leaf (nat_lit 13456376080) (nat_lit 51) .leaf))) (nat_lit 13456441600)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 13456441616) (nat_lit 51) .leaf)
  (nat_lit 13474201856) (nat_lit 43) .leaf) (nat_lit 13690208272) (nat_lit 59) (.node .leaf
  (nat_lit 13690208288) (nat_lit 11) .leaf)) (nat_lit 13690208304) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 13690277888) (nat_lit 59) .leaf) (nat_lit 13690277904) (nat_lit 59) .leaf)
  (nat_lit 13690277920) (nat_lit 11) (.node .leaf (nat_lit 13690347536) (nat_lit 27) .leaf)))))))
  (nat_lit 13708034048) (nat_lit 59) (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 13708034064) (nat_lit 59) .leaf) (nat_lit 13708034080) (nat_lit 11) .leaf) (nat_lit
  13708103680) (nat_lit 59) (.node (.node .leaf (nat_lit 13708103696) (nat_lit 59) .leaf) (nat_lit
  13708103712) (nat_lit 11) .leaf)) (nat_lit 13725859856) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 17179934720) (nat_lit 66) .leaf) (nat_lit 17179934736) (nat_lit 66) .leaf) (nat_lit
  17179934976) (nat_lit 67) (.node .leaf (nat_lit 17179934992) (nat_lit 67) .leaf))) (nat_lit
  17180000512) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 17180000528) (nat_lit 35)
  .leaf) (nat_lit 17196646400) (nat_lit 66) .leaf) (nat_lit 17196646416) (nat_lit 66) (.node .leaf
  (nat_lit 17196646656) (nat_lit 67) .leaf)) (nat_lit 17196646672) (nat_lit 67) (.node (.node
  (.node .leaf (nat_lit 17196711936) (nat_lit 66) .leaf) (nat_lit 17196711952) (nat_lit 66) .leaf)
  (nat_lit 17196712192) (nat_lit 67) (.node .leaf (nat_lit 17196712208) (nat_lit 67) .leaf))))
  (nat_lit 17196712224) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  17196777728) (nat_lit 35) .leaf) (nat_lit 17196777744) (nat_lit 35) .leaf) (nat_lit 17196778000)
  (nat_lit 19) (.node .leaf (nat_lit 17213423872) (nat_lit 51) .leaf)) (nat_lit 17213423888)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 17213489408) (nat_lit 51) .leaf) (nat_lit
  17213489424) (nat_lit 51) .leaf) (nat_lit 17213489680) (nat_lit 19) (.node .leaf (nat_lit
  17448304656) (nat_lit 67) .leaf))) (nat_lit 17448304912) (nat_lit 67) (.node (.node (.node
  (.node .leaf (nat_lit 17448370176) (nat_lit 66) .leaf) (nat_lit 17448370192) (nat_lit 67) .leaf)
  (nat_lit 17448370432) (nat_lit 67) (.node .leaf (nat_lit 17448370448) (nat_lit 67) .leaf))
  (nat_lit 17448435712) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 17448435728) (nat_lit 35)
  .leaf) (nat_lit 17448435968) (nat_lit 35) .leaf) (nat_lit 17448435984) (nat_lit 35) (.node .leaf
  (nat_lit 17448501504) (nat_lit 35) .leaf))))) (nat_lit 17448501520) (nat_lit 35) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 17448501776) (nat_lit 19) .leaf) (nat_lit
  17465081856) (nat_lit 66) .leaf) (nat_lit 17465081872) (nat_lit 67) (.node .leaf (nat_lit
  17465082112) (nat_lit 67) .leaf)) (nat_lit 17465082128) (nat_lit 67) (.node (.node (.node .leaf
  (nat_lit 17465147392) (nat_lit 66) .leaf) (nat_lit 17465147408) (nat_lit 67) .leaf) (nat_lit
  17465147424) (nat_lit 11) (.node .leaf (nat_lit 17465147648) (nat_lit 67) .leaf))) (nat_lit
  17465147664) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 17465147680) (nat_lit 11)
  .leaf) (nat_lit 17465147696) (nat_lit 11) .leaf) (nat_lit 17465212928) (nat_lit 34) (.node .leaf
  (nat_lit 17465212944) (nat_lit 35) .leaf)) (nat_lit 17465213184) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 17465213200) (nat_lit 35) .leaf) (nat_lit 17465213216) (nat_lit 11) .leaf)
  (nat_lit 17465213456) (nat_lit 19) (.node .leaf (nat_lit 17465213472) (nat_lit 11) .leaf))))
  (nat_lit 17465278720) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  17465278736) (nat_lit 35) .leaf) (nat_lit 17465278976) (nat_lit 19) .leaf) (nat_lit 17465278992)
  (nat_lit 19) (.node .leaf (nat_lit 17465279248) (nat_lit 19) .leaf)) (nat_lit 17481859072)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 17481859088) (nat_lit 51) .leaf) (nat_lit
  17481859328) (nat_lit 51) .leaf) (nat_lit 17481859344) (nat_lit 51) (.node .leaf (nat_lit
  17481924608) (nat_lit 50) .leaf))) (nat_lit 17481924624) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 17481924864) (nat_lit 51) .leaf) (nat_lit 17481924880) (nat_lit 51) .leaf)
  (nat_lit 17481924896) (nat_lit 11) (.node .leaf (nat_lit 17481925136) (nat_lit 19) .leaf))
  (nat_lit 17481925152) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 17481990400) (nat_lit 35)
  .leaf) (nat_lit 17481990416) (nat_lit 35) .leaf) (nat_lit 17481990656) (nat_lit 19) (.node .leaf
  (nat_lit 17481990672) (nat_lit 19) .leaf)))))) (nat_lit 17481990928) (nat_lit 19) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 17482056192) (nat_lit 19) .leaf) (nat_lit
  17482056448) (nat_lit 19) .leaf) (nat_lit 17498636544) (nat_lit 51) (.node (.node .leaf (nat_lit
  17498636560) (nat_lit 51) .leaf) (nat_lit 17498636816) (nat_lit 19) .leaf)) (nat_lit
  17498702080) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 17498702096) (nat_lit 51) .leaf)
  (nat_lit 17498702336) (nat_lit 19) .leaf) (nat_lit 17498702352) (nat_lit 19) (.node .leaf
  (nat_lit 17498702608) (nat_lit 19) .leaf))) (nat_lit 17498767872) (nat_lit 19) (.node (.node
  (.node (.node .leaf (nat_lit 17498768128) (nat_lit 19) .leaf) (nat_lit 17498833664) (nat_lit 19)
  .leaf) (nat_lit 17716805648) (nat_lit 59) (.node .leaf (nat_lit 17716805904) (nat_lit 59)
  .leaf)) (nat_lit 17716871184) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 17716871440)
  (nat_lit 35) .leaf) (nat_lit 17716941072) (nat_lit 35) .leaf) (nat_lit 17733517328) (nat_lit 59)
  (.node .leaf (nat_lit 17733517584) (nat_lit 59) .leaf)))) (nat_lit 17733582848) (nat_lit 58)
  (.node (.node (.node (.node (.node .leaf (nat_lit 17733582864) (nat_lit 59) .leaf) (nat_lit
  17733582880) (nat_lit 11) .leaf) (nat_lit 17733582896) (nat_lit 11) (.node .leaf (nat_lit
  17733583104) (nat_lit 59) .leaf)) (nat_lit 17733583120) (nat_lit 59) (.node (.node (.node .leaf
  (nat_lit 17733583136) (nat_lit 11) .leaf) (nat_lit 17733583152) (nat_lit 11) .leaf) (nat_lit
  17733648384) (nat_lit 34) (.node .leaf (nat_lit 17733648400) (nat_lit 35) .leaf))) (nat_lit
  17733648416) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 17733648640) (nat_lit 35)
  .leaf) (nat_lit 17733648656) (nat_lit 35) .leaf) (nat_lit 17733648672) (nat_lit 11) (.node .leaf
  (nat_lit 17733648912) (nat_lit 19) .leaf)) (nat_lit 17733648928) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 17733718272) (nat_lit 35) .leaf) (nat_lit 17733718288) (nat_lit 35) .leaf)
  (nat_lit 17733718544) (nat_lit 19) (.node .leaf (nat_lit 17750294544) (nat_lit 51) .leaf)))))
  (nat_lit 17750294800) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17750360064) (nat_lit 50) .leaf) (nat_lit 17750360080) (nat_lit 51) .leaf) (nat_lit 17750360096)
  (nat_lit 11) (.node .leaf (nat_lit 17750360320) (nat_lit 51) .leaf)) (nat_lit 17750360336)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 17750360352) (nat_lit 11) .leaf) (nat_lit
  17750360592) (nat_lit 19) .leaf) (nat_lit 17750360608) (nat_lit 11) (.node .leaf (nat_lit
  17750425856) (nat_lit 35) .leaf))) (nat_lit 17750425872) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 17750425888) (nat_lit 11) .leaf) (nat_lit 17750426128) (nat_lit 19) .leaf)
  (nat_lit 17750426144) (nat_lit 11) (.node .leaf (nat_lit 17750495744) (nat_lit 19) .leaf))
  (nat_lit 17750495760) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 17768120592) (nat_lit 51)
  .leaf) (nat_lit 17768186112) (nat_lit 51) .leaf) (nat_lit 17768186128) (nat_lit 51) (.node .leaf
  (nat_lit 17768186384) (nat_lit 19) .leaf)))) (nat_lit 17768251904) (nat_lit 19) (.node (.node
  (.node (.node (.node .leaf (nat_lit 17768251920) (nat_lit 19) .leaf) (nat_lit 18002018320)
  (nat_lit 59) .leaf) (nat_lit 18002018336) (nat_lit 11) (.node .leaf (nat_lit 18002018352)
  (nat_lit 11) .leaf)) (nat_lit 18002018576) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  18002018592) (nat_lit 11) .leaf) (nat_lit 18002018608) (nat_lit 11) .leaf) (nat_lit 18002087952)
  (nat_lit 35) (.node .leaf (nat_lit 18002087968) (nat_lit 11) .leaf))) (nat_lit 18002088208)
  (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 18002088224) (nat_lit 11) .leaf)
  (nat_lit 18002157840) (nat_lit 27) .leaf) (nat_lit 18019844112) (nat_lit 51) (.node .leaf
  (nat_lit 18019844128) (nat_lit 11) .leaf)) (nat_lit 18019844368) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 18019844384) (nat_lit 11) .leaf) (nat_lit 18019914000) (nat_lit 35) .leaf)
  (nat_lit 18019914016) (nat_lit 11) (.node .leaf (nat_lit 18037670160) (nat_lit 43)
  .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ27 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  1208925819614629174706192) (nat_lit 41) .leaf) (nat_lit 1208925819614629174706208) (nat_lit 41)
  (.node .leaf (nat_lit 1208925819614629174706432) (nat_lit 41) .leaf)) (nat_lit
  1208925819614629174706448) (nat_lit 41) (.node (.node .leaf (nat_lit 1208925819614629174706464)
  (nat_lit 42) .leaf) (nat_lit 1208925819614629174706688) (nat_lit 41) .leaf)) (nat_lit
  1208925819614629174706704) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  1208925819614629174706720) (nat_lit 42) .leaf) (nat_lit 1208925819614629191483648) (nat_lit 42)
  .leaf) (nat_lit 1208925819614629191483904) (nat_lit 42) (.node (.node .leaf (nat_lit
  1208925819614629192532224) (nat_lit 42) .leaf) (nat_lit 1208925819614629443141648) (nat_lit 42)
  .leaf))) (nat_lit 1208925819614629443141664) (nat_lit 42) (.node (.node (.node (.node .leaf
  (nat_lit 1208925819614629444190224) (nat_lit 42) .leaf) (nat_lit 1208925819614633469673489)
  (nat_lit 43) (.node .leaf (nat_lit 1208925819614633469673490) (nat_lit 43) .leaf)) (nat_lit
  1208925819614633469673505) (nat_lit 43) (.node (.node .leaf (nat_lit 1208925819614633469673506)
  (nat_lit 43) .leaf) (nat_lit 1208925819614633469673521) (nat_lit 43) .leaf)) (nat_lit
  1208925819614633469673522) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  1208925819614633469673744) (nat_lit 42) .leaf) (nat_lit 1208925819614633469673745) (nat_lit 43)
  .leaf) (nat_lit 1208925819614633469673760) (nat_lit 43) (.node (.node .leaf (nat_lit
  1208925819614633469673761) (nat_lit 43) .leaf) (nat_lit 1208925819614633469673776) (nat_lit 43)
  .leaf)))) (nat_lit 1208925819614633469673777) (nat_lit 43) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1208925819614633469674000) (nat_lit 43) .leaf) (nat_lit
  1208925819614633469674016) (nat_lit 43) (.node .leaf (nat_lit 1208925819614633469674032)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614633469674256) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614633469674272) (nat_lit 43) .leaf) (nat_lit 1208925819614633469739025)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614633469739026) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 1208925819614633469739264) (nat_lit 43) .leaf) (nat_lit 1208925819614633469739265)
  (nat_lit 43) .leaf) (nat_lit 1208925819614633469739280) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614633469739281) (nat_lit 43) .leaf) (nat_lit 1208925819614633469739520)
  (nat_lit 43) .leaf))) (nat_lit 1208925819614633469739536) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 1208925819614633469739776) (nat_lit 43) .leaf) (nat_lit
  1208925819614633469739792) (nat_lit 43) (.node .leaf (nat_lit 1208925819614633469809152)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614633486450705) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614633486450706) (nat_lit 43) .leaf) (nat_lit 1208925819614633486450944)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614633486450945) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 1208925819614633486450960) (nat_lit 43) .leaf) (nat_lit 1208925819614633486450961)
  (nat_lit 43) .leaf) (nat_lit 1208925819614633486451200) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614633486451216) (nat_lit 43) .leaf) (nat_lit 1208925819614633486451456)
  (nat_lit 43) .leaf))))) (nat_lit 1208925819614633486451472) (nat_lit 43) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 1208925819614633486516736) (nat_lit 43) .leaf) (nat_lit
  1208925819614633486516992) (nat_lit 43) (.node .leaf (nat_lit 1208925819614633503228416)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614633503228672) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614633503294208) (nat_lit 43) .leaf) (nat_lit 1208925819614633504276736)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614633504276992) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 1208925819614633521054208) (nat_lit 43) .leaf) (nat_lit 1208925819614633521054464)
  (nat_lit 43) .leaf) (nat_lit 1208925819614633522102784) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614633738108944) (nat_lit 43) .leaf) (nat_lit 1208925819614633738108960)
  (nat_lit 43) .leaf))) (nat_lit 1208925819614633738108961) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 1208925819614633738108976) (nat_lit 43) .leaf) (nat_lit
  1208925819614633738108977) (nat_lit 43) (.node .leaf (nat_lit 1208925819614633738108978)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614633738109200) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614633738109216) (nat_lit 43) .leaf) (nat_lit 1208925819614633738109232)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614633738178576) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 1208925819614633738178816) (nat_lit 43) .leaf) (nat_lit 1208925819614633738178832)
  (nat_lit 43) .leaf) (nat_lit 1208925819614633755934736) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614633755934976) (nat_lit 43) .leaf) (nat_lit 1208925819614633755934992)
  (nat_lit 43) .leaf)))) (nat_lit 1208925819614633773760768) (nat_lit 43) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1208925819614634006544432) (nat_lit 43) .leaf) (nat_lit
  1208925819614634006548512) (nat_lit 43) (.node .leaf (nat_lit 1208925819614634006618128)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614634007592992) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614634007597072) (nat_lit 43) .leaf) (nat_lit 1208925819614634007597088)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614634025418768) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 1208925819614634276032560) (nat_lit 43) .leaf) (nat_lit 1208925819614634276036640)
  (nat_lit 43) .leaf) (nat_lit 1208925819614634277081120) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614637764640818) (nat_lit 43) .leaf) (nat_lit 1208925819614637764641073)
  (nat_lit 43) .leaf))) (nat_lit 1208925819614637764641328) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 1208925819614637764706338) (nat_lit 43) .leaf) (nat_lit
  1208925819614637764706593) (nat_lit 43) (.node .leaf (nat_lit 1208925819614637764706848)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614637764707104) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614637764772113) (nat_lit 43) .leaf) (nat_lit 1208925819614637764772368)
  (nat_lit 43) .leaf)) (nat_lit 1208925819614637764772624) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 1208925819614637781418018) (nat_lit 43) .leaf) (nat_lit 1208925819614637781418273)
  (nat_lit 43) .leaf) (nat_lit 1208925819614637781418528) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614637781418784) (nat_lit 43) .leaf) (nat_lit 1208925819614637781483793)
  (nat_lit 43) .leaf)))))) (nat_lit 1208925819614637781484048) (nat_lit 43) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 1208925819614637781484304) (nat_lit 43) .leaf)
  (nat_lit 1208925819614637781549568) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614637781549824) (nat_lit 43) .leaf)) (nat_lit 1208925819614637798195473) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614637798195728) (nat_lit 43) .leaf) (nat_lit
  1208925819614637798195984) (nat_lit 43) .leaf)) (nat_lit 1208925819614637798261248) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614637798261504) (nat_lit 43) .leaf) (nat_lit
  1208925819614637816021504) (nat_lit 43) .leaf) (nat_lit 1208925819614637816021760) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614637816087296) (nat_lit 43) .leaf) (nat_lit
  1208925819614638033076273) (nat_lit 43) .leaf))) (nat_lit 1208925819614638033076274) (nat_lit
  43) (.node (.node (.node (.node .leaf (nat_lit 1208925819614638033076528) (nat_lit 43) .leaf)
  (nat_lit 1208925819614638033076784) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614638033141793) (nat_lit 43) .leaf)) (nat_lit 1208925819614638033142048) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614638033142304) (nat_lit 43) .leaf) (nat_lit
  1208925819614638033211664) (nat_lit 43) .leaf)) (nat_lit 1208925819614638033211920) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614638049853473) (nat_lit 43) .leaf) (nat_lit
  1208925819614638049853728) (nat_lit 43) .leaf) (nat_lit 1208925819614638049853984) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614638049919248) (nat_lit 43) .leaf) (nat_lit
  1208925819614638049919265) (nat_lit 43) .leaf)))) (nat_lit 1208925819614638049919504) (nat_lit
  43) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614638049919520) (nat_lit 43)
  .leaf) (nat_lit 1208925819614638049989120) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614638049989136) (nat_lit 43) .leaf)) (nat_lit 1208925819614638067679504) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614638067679760) (nat_lit 43) .leaf) (nat_lit
  1208925819614638067745280) (nat_lit 43) .leaf)) (nat_lit 1208925819614638067745296) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614638085505536) (nat_lit 43) .leaf) (nat_lit
  1208925819614638301511728) (nat_lit 43) .leaf) (nat_lit 1208925819614638301511729) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614638301511984) (nat_lit 43) .leaf) (nat_lit
  1208925819614638301581344) (nat_lit 43) .leaf))) (nat_lit 1208925819614638301581600) (nat_lit
  43) (.node (.node (.node (.node .leaf (nat_lit 1208925819614638301651216) (nat_lit 43) .leaf)
  (nat_lit 1208925819614638319337504) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614638319337760) (nat_lit 43) .leaf)) (nat_lit 1208925819614638319407376) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614638319407392) (nat_lit 43) .leaf) (nat_lit
  1208925819614638337163536) (nat_lit 43) .leaf)) (nat_lit 1208925819614638570999856) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614638571069472) (nat_lit 43) .leaf) (nat_lit
  1208925819614638588825632) (nat_lit 43) .leaf) (nat_lit 1208925819614642344886577) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614642344886832) (nat_lit 43) .leaf) (nat_lit
  1208925819614642344952097) (nat_lit 43) .leaf))))) (nat_lit 1208925819614642344952352) (nat_lit
  43) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614642344952608) (nat_lit
  43) .leaf) (nat_lit 1208925819614642345021968) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614642345022224) (nat_lit 43) .leaf)) (nat_lit 1208925819614642361663777) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614642361664032) (nat_lit 43) .leaf) (nat_lit
  1208925819614642361664288) (nat_lit 43) .leaf)) (nat_lit 1208925819614642361729552) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614642361729808) (nat_lit 43) .leaf) (nat_lit
  1208925819614642361799424) (nat_lit 43) .leaf) (nat_lit 1208925819614642379489808) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614642379490064) (nat_lit 43) .leaf) (nat_lit
  1208925819614642379555584) (nat_lit 43) .leaf))) (nat_lit 1208925819614642613321777) (nat_lit
  43) (.node (.node (.node (.node .leaf (nat_lit 1208925819614642613322032) (nat_lit 43) .leaf)
  (nat_lit 1208925819614642613322288) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614642613391648) (nat_lit 43) .leaf)) (nat_lit 1208925819614642613391904) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614642613461520) (nat_lit 43) .leaf) (nat_lit
  1208925819614642631147808) (nat_lit 43) .leaf)) (nat_lit 1208925819614642631148064) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614642631217680) (nat_lit 43) .leaf) (nat_lit
  1208925819614642631217696) (nat_lit 43) .leaf) (nat_lit 1208925819614642648973840) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614642882809904) (nat_lit 43) .leaf) (nat_lit
  1208925819614642882810160) (nat_lit 43) .leaf)))) (nat_lit 1208925819614642882879776) (nat_lit
  43) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614642900635936) (nat_lit 43)
  .leaf) (nat_lit 1208925819614646925132336) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614646925201952) (nat_lit 43) .leaf)) (nat_lit 1208925819614646925202208) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614646942958112) (nat_lit 43) .leaf) (nat_lit
  1208925819614646942958368) (nat_lit 43) .leaf)) (nat_lit 1208925819614646943027984) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614647194620208) (nat_lit 43) .leaf) (nat_lit
  1208925819614647194620464) (nat_lit 43) .leaf) (nat_lit 1208925819614647194690080) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614647212446240) (nat_lit 43) .leaf) (nat_lit
  2417851639229262930641440) (nat_lit 43) .leaf))) (nat_lit 2417851639229267224625458) (nat_lit
  43) (.node (.node (.node (.node .leaf (nat_lit 2417851639229267224625713) (nat_lit 43) .leaf)
  (nat_lit 2417851639229267224625968) (nat_lit 43) .leaf) (nat_lit 2417851639229267242451744)
  (nat_lit 43) (.node (.node .leaf (nat_lit 2417851639229267260277520) (nat_lit 43) .leaf)
  (nat_lit 2417851639229267494113840) (nat_lit 43) .leaf)) (nat_lit 2417851639229267511939616)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 2417851639229267763601712) (nat_lit 43) .leaf)
  (nat_lit 2417851639229271805923889) (nat_lit 43) .leaf) (nat_lit 2417851639229271805924144)
  (nat_lit 43) (.node (.node .leaf (nat_lit 2417851639229272075412016) (nat_lit 43) .leaf)
  (nat_lit 2417851639229276387222320) (nat_lit 43) .leaf)))))))
theorem hP27 : tP27.all (stepPk (nat_lit 614891469123651720) (nat_lit 1023) As27 tP27) = true :=
  by decide +kernel
theorem hQ27 : tQ27.all (stepQk (nat_lit 614891469123651720) (nat_lit 8947848) (nat_lit 60) Et27
  tP27 tQ27) = true :=
  by decide +kernel
theorem class27 : PoleClass 3 5 A27 E27 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V27 (nat_lit 60) tP27 tQ27 p l :=
  poleClass_of_checks F27 (As := As27) (nz := (nat_lit 1023)) (Es := Es27)
    (Et := Et27) (C := C27) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP27 hQ27 (by decide +kernel)
theorem codes27 : codesOk 3 5 (nat_lit 32) A27 E27 tE27 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 27. -/
def tL27 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 2) (.node (.node .leaf (nat_lit
  69908) (nat_lit 2) .leaf) (nat_lit 69921) (nat_lit 3) .leaf)) (nat_lit 69922) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 69937) (nat_lit 2) .leaf) (nat_lit 69938) (nat_lit 2) .leaf)
  (nat_lit 70161) (nat_lit 3) (.node (.node .leaf (nat_lit 70162) (nat_lit 1) .leaf) (nat_lit
  70163) (nat_lit 1) .leaf))) (nat_lit 70177) (nat_lit 1) (.node (.node (.node (.node .leaf
  (nat_lit 70178) (nat_lit 1) .leaf) (nat_lit 70193) (nat_lit 1) .leaf) (nat_lit 70417) (nat_lit
  2) (.node (.node .leaf (nat_lit 70418) (nat_lit 1) .leaf) (nat_lit 70433) (nat_lit 1) .leaf))
  (nat_lit 74001) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 74002) (nat_lit 1) .leaf)
  (nat_lit 74003) (nat_lit 1) .leaf) (nat_lit 74017) (nat_lit 1) (.node (.node .leaf (nat_lit
  74018) (nat_lit 1) .leaf) (nat_lit 74033) (nat_lit 1) .leaf)))) (nat_lit 74257) (nat_lit 1)
  (.node (.node (.node (.node (.node .leaf (nat_lit 74258) (nat_lit 1) .leaf) (nat_lit 74273)
  (nat_lit 1) .leaf) (nat_lit 78097) (nat_lit 2) (.node (.node .leaf (nat_lit 78098) (nat_lit 1)
  .leaf) (nat_lit 135441) (nat_lit 3) .leaf)) (nat_lit 135442) (nat_lit 1) (.node (.node (.node
  .leaf (nat_lit 135443) (nat_lit 1) .leaf) (nat_lit 135457) (nat_lit 2) .leaf) (nat_lit 135458)
  (nat_lit 2) (.node (.node .leaf (nat_lit 135473) (nat_lit 2) .leaf) (nat_lit 135697) (nat_lit 0)
  .leaf))) (nat_lit 135698) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 135713)
  (nat_lit 1) .leaf) (nat_lit 135953) (nat_lit 0) .leaf) (nat_lit 139537) (nat_lit 0) (.node
  (.node .leaf (nat_lit 139538) (nat_lit 0) .leaf) (nat_lit 139553) (nat_lit 1) .leaf)) (nat_lit
  143633) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 200977) (nat_lit 2) .leaf) (nat_lit
  200978) (nat_lit 1) .leaf) (nat_lit 200993) (nat_lit 2) (.node .leaf (nat_lit 201233) (nat_lit
  0) .leaf))))) (nat_lit 205073) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 205074) (nat_lit 0) .leaf) (nat_lit 209169) (nat_lit 0) .leaf) (nat_lit 1118481)
  (nat_lit 3) (.node (.node .leaf (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit
  3) .leaf)) (nat_lit 1118484) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1118497) (nat_lit
  3) .leaf) (nat_lit 1118498) (nat_lit 3) .leaf) (nat_lit 1118513) (nat_lit 3) (.node (.node .leaf
  (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3) .leaf))) (nat_lit 1118739)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 1118753) (nat_lit 3) .leaf) (nat_lit
  1118993) (nat_lit 3) .leaf) (nat_lit 1122577) (nat_lit 3) (.node (.node .leaf (nat_lit 1122578)
  (nat_lit 3) .leaf) (nat_lit 1122579) (nat_lit 2) .leaf)) (nat_lit 1122593) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 1122833) (nat_lit 3) .leaf) (nat_lit 1122834) (nat_lit 1) .leaf)
  (nat_lit 1126673) (nat_lit 3) (.node .leaf (nat_lit 1126674) (nat_lit 2) .leaf)))) (nat_lit
  1184017) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 1184018) (nat_lit 3)
  .leaf) (nat_lit 1184019) (nat_lit 2) .leaf) (nat_lit 1184033) (nat_lit 3) (.node (.node .leaf
  (nat_lit 1184273) (nat_lit 3) .leaf) (nat_lit 1184274) (nat_lit 1) .leaf)) (nat_lit 1188113)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1188114) (nat_lit 1) .leaf) (nat_lit 1249553)
  (nat_lit 3) .leaf) (nat_lit 1249554) (nat_lit 2) (.node (.node .leaf (nat_lit 2167057) (nat_lit
  3) .leaf) (nat_lit 2167058) (nat_lit 3) .leaf))) (nat_lit 2167059) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 2167073) (nat_lit 3) .leaf) (nat_lit 2167074) (nat_lit 3) .leaf)
  (nat_lit 2167089) (nat_lit 3) (.node (.node .leaf (nat_lit 2171154) (nat_lit 3) .leaf) (nat_lit
  2175249) (nat_lit 3) .leaf)) (nat_lit 2232593) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  2232594) (nat_lit 3) .leaf) (nat_lit 2236689) (nat_lit 3) .leaf) (nat_lit 2236690) (nat_lit 3)
  (.node .leaf (nat_lit 2298129) (nat_lit 3) .leaf))))))
theorem labs27 : tL27.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V27
  (nat_lit 60) tP27 tQ27 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 27 with their checks. -/
noncomputable def cert27 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 32), A27, E27, tE27, tL27, _, class27, codes27, labs27⟩

end QED.FourLoop.SetThree.Num.PoleAll
