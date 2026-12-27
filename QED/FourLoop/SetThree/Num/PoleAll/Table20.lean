/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone18
public import QED.FourLoop.SetThree.Num.PoleAll.Cone19

/-!
# Classes of faces: tables of the pole orders

For the classes 48 to 49 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP48 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9)
  (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) (.node .leaf
  (nat_lit 256) (nat_lit 17) .leaf))) (nat_lit 257) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 512) (nat_lit 17) (.node .leaf (nat_lit 513) (nat_lit
  18) .leaf)) (nat_lit 514) (nat_lit 2) (.node (.node .leaf (nat_lit 768) (nat_lit 17) .leaf)
  (nat_lit 769) (nat_lit 18) .leaf))) (nat_lit 770) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 8192) (nat_lit 25) (.node .leaf (nat_lit 65536)
  (nat_lit 33) .leaf)) (nat_lit 65552) (nat_lit 10) (.node (.node .leaf (nat_lit 65568) (nat_lit
  10) .leaf) (nat_lit 65792) (nat_lit 18) (.node .leaf (nat_lit 66048) (nat_lit 18) .leaf)))
  (nat_lit 66049) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 66304) (nat_lit 18) .leaf)
  (nat_lit 66305) (nat_lit 18) (.node .leaf (nat_lit 66306) (nat_lit 2) .leaf)) (nat_lit 69632)
  (nat_lit 26) (.node (.node .leaf (nat_lit 73728) (nat_lit 26) .leaf) (nat_lit 131072) (nat_lit
  33) .leaf)))) (nat_lit 131088) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit
  131328) (nat_lit 34) .leaf) (nat_lit 131584) (nat_lit 18) (.node .leaf (nat_lit 131840) (nat_lit
  18) .leaf)) (nat_lit 131841) (nat_lit 18) (.node (.node .leaf (nat_lit 135168) (nat_lit 34)
  .leaf) (nat_lit 135424) (nat_lit 34) (.node .leaf (nat_lit 139264) (nat_lit 26) .leaf)))
  (nat_lit 196864) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 197120) (nat_lit 18) .leaf)
  (nat_lit 197376) (nat_lit 18) (.node .leaf (nat_lit 200960) (nat_lit 34) .leaf)) (nat_lit
  201216) (nat_lit 18) (.node (.node .leaf (nat_lit 205056) (nat_lit 26) .leaf) (nat_lit 1048576)
  (nat_lit 41) .leaf))) (nat_lit 1048592) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit
  1048608) (nat_lit 10) .leaf) (nat_lit 1048832) (nat_lit 18) (.node .leaf (nat_lit 1049088)
  (nat_lit 18) .leaf)) (nat_lit 2097152) (nat_lit 41) (.node (.node .leaf (nat_lit 2097168)
  (nat_lit 42) .leaf) (nat_lit 2097184) (nat_lit 10) .leaf)) (nat_lit 2097408) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777217) (nat_lit 2) (.node
  .leaf (nat_lit 16781312) (nat_lit 26) .leaf)) (nat_lit 16785408) (nat_lit 26) (.node (.node
  .leaf (nat_lit 16850944) (nat_lit 26) .leaf) (nat_lit 17825792) (nat_lit 42) .leaf))))) (nat_lit
  18874368) (nat_lit 42) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 18874384)
  (nat_lit 42) .leaf) (nat_lit 33554432) (nat_lit 49) (.node .leaf (nat_lit 33558528) (nat_lit 50)
  .leaf)) (nat_lit 33562624) (nat_lit 26) (.node (.node .leaf (nat_lit 34603008) (nat_lit 50)
  .leaf) (nat_lit 34607104) (nat_lit 50) (.node .leaf (nat_lit 35651584) (nat_lit 42) .leaf)))
  (nat_lit 268435456) (nat_lit 57) (.node (.node (.node .leaf (nat_lit 268435457) (nat_lit 2)
  .leaf) (nat_lit 268435472) (nat_lit 10) (.node .leaf (nat_lit 268435488) (nat_lit 10) .leaf))
  (nat_lit 268435712) (nat_lit 18) (.node (.node .leaf (nat_lit 268435713) (nat_lit 3) .leaf)
  (nat_lit 268435714) (nat_lit 3) .leaf))) (nat_lit 268435968) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 268435969) (nat_lit 19) .leaf) (nat_lit 268435970) (nat_lit 3) (.node
  .leaf (nat_lit 268436224) (nat_lit 18) .leaf)) (nat_lit 268436225) (nat_lit 19) (.node (.node
  .leaf (nat_lit 268436226) (nat_lit 3) .leaf) (nat_lit 268500992) (nat_lit 34) .leaf)) (nat_lit
  268501008) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 268501024) (nat_lit 11) .leaf)
  (nat_lit 268501248) (nat_lit 19) (.node .leaf (nat_lit 268501504) (nat_lit 19) .leaf)) (nat_lit
  268501505) (nat_lit 19) (.node (.node .leaf (nat_lit 268501760) (nat_lit 19) .leaf) (nat_lit
  268501761) (nat_lit 19) .leaf)))) (nat_lit 268501762) (nat_lit 3) (.node (.node (.node (.node
  (.node .leaf (nat_lit 268566528) (nat_lit 34) .leaf) (nat_lit 268566544) (nat_lit 35) (.node
  .leaf (nat_lit 268566784) (nat_lit 35) .leaf)) (nat_lit 268567040) (nat_lit 19) (.node (.node
  .leaf (nat_lit 268567296) (nat_lit 19) .leaf) (nat_lit 268567297) (nat_lit 19) (.node .leaf
  (nat_lit 268570624) (nat_lit 34) .leaf))) (nat_lit 268570880) (nat_lit 35) (.node (.node (.node
  .leaf (nat_lit 268632320) (nat_lit 35) .leaf) (nat_lit 268632576) (nat_lit 19) (.node .leaf
  (nat_lit 268632832) (nat_lit 19) .leaf)) (nat_lit 268636416) (nat_lit 35) (.node (.node .leaf
  (nat_lit 268636672) (nat_lit 19) .leaf) (nat_lit 268640512) (nat_lit 27) .leaf))) (nat_lit
  269484032) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 269484048) (nat_lit 11)
  .leaf) (nat_lit 269484064) (nat_lit 11) (.node .leaf (nat_lit 269484288) (nat_lit 19) .leaf))
  (nat_lit 269484544) (nat_lit 19) (.node (.node .leaf (nat_lit 270532608) (nat_lit 42) .leaf)
  (nat_lit 270532624) (nat_lit 43) .leaf)) (nat_lit 270532640) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 270532864) (nat_lit 43) .leaf) (nat_lit 285212672) (nat_lit 50) (.node .leaf
  (nat_lit 285212673) (nat_lit 3) .leaf)) (nat_lit 285282304) (nat_lit 27) (.node (.node .leaf
  (nat_lit 285351936) (nat_lit 27) .leaf) (nat_lit 286261248) (nat_lit 43) .leaf)))))) (nat_lit
  287309824) (nat_lit 43) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  287309840) (nat_lit 43) .leaf) (nat_lit 301989888) (nat_lit 50) (.node .leaf (nat_lit 301993984)
  (nat_lit 50) .leaf)) (nat_lit 302063616) (nat_lit 27) (.node (.node .leaf (nat_lit 303038464)
  (nat_lit 51) .leaf) (nat_lit 303042560) (nat_lit 51) (.node .leaf (nat_lit 304087040) (nat_lit
  43) .leaf))) (nat_lit 536870912) (nat_lit 57) (.node (.node (.node .leaf (nat_lit 536870928)
  (nat_lit 58) .leaf) (nat_lit 536871168) (nat_lit 58) (.node .leaf (nat_lit 536871169) (nat_lit
  59) .leaf)) (nat_lit 536871424) (nat_lit 18) (.node (.node .leaf (nat_lit 536871425) (nat_lit
  19) .leaf) (nat_lit 536871680) (nat_lit 18) .leaf))) (nat_lit 536871681) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 536936448) (nat_lit 58) .leaf) (nat_lit 536936464) (nat_lit
  59) (.node .leaf (nat_lit 536936704) (nat_lit 59) .leaf)) (nat_lit 536936960) (nat_lit 19)
  (.node (.node .leaf (nat_lit 536936961) (nat_lit 19) .leaf) (nat_lit 536937216) (nat_lit 19)
  (.node .leaf (nat_lit 536937217) (nat_lit 19) .leaf))) (nat_lit 537001984) (nat_lit 34) (.node
  (.node (.node .leaf (nat_lit 537002000) (nat_lit 35) .leaf) (nat_lit 537002240) (nat_lit 35)
  (.node .leaf (nat_lit 537002496) (nat_lit 19) .leaf)) (nat_lit 537002752) (nat_lit 19) (.node
  (.node .leaf (nat_lit 537002753) (nat_lit 19) .leaf) (nat_lit 537067776) (nat_lit 35) .leaf))))
  (nat_lit 537068032) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 537068288)
  (nat_lit 19) .leaf) (nat_lit 537071872) (nat_lit 35) (.node .leaf (nat_lit 537072128) (nat_lit
  19) .leaf)) (nat_lit 537919488) (nat_lit 58) (.node (.node .leaf (nat_lit 537919504) (nat_lit
  59) .leaf) (nat_lit 537919744) (nat_lit 59) (.node .leaf (nat_lit 537920000) (nat_lit 19)
  .leaf))) (nat_lit 537985024) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 537985040)
  (nat_lit 59) .leaf) (nat_lit 537985280) (nat_lit 59) (.node .leaf (nat_lit 537985536) (nat_lit
  19) .leaf)) (nat_lit 538968064) (nat_lit 42) (.node (.node .leaf (nat_lit 538968080) (nat_lit
  43) .leaf) (nat_lit 538968320) (nat_lit 43) .leaf))) (nat_lit 553648128) (nat_lit 58) (.node
  (.node (.node (.node .leaf (nat_lit 553648384) (nat_lit 58) .leaf) (nat_lit 553648385) (nat_lit
  59) (.node .leaf (nat_lit 553713664) (nat_lit 58) .leaf)) (nat_lit 553713920) (nat_lit 59)
  (.node (.node .leaf (nat_lit 553783296) (nat_lit 35) .leaf) (nat_lit 553783552) (nat_lit 35)
  .leaf)) (nat_lit 553853184) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 554696704) (nat_lit
  59) .leaf) (nat_lit 554696960) (nat_lit 59) (.node .leaf (nat_lit 554762240) (nat_lit 59)
  .leaf)) (nat_lit 554762496) (nat_lit 59) (.node (.node .leaf (nat_lit 555745280) (nat_lit 43)
  .leaf) (nat_lit 555745296) (nat_lit 43) .leaf))))) (nat_lit 555745536) (nat_lit 43) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 570425344) (nat_lit 50) .leaf) (nat_lit
  570494976) (nat_lit 51) (.node .leaf (nat_lit 570564608) (nat_lit 27) .leaf)) (nat_lit
  571473920) (nat_lit 51) (.node (.node .leaf (nat_lit 571543552) (nat_lit 51) .leaf) (nat_lit
  572522496) (nat_lit 43) (.node .leaf (nat_lit 805306624) (nat_lit 58) .leaf))) (nat_lit
  805306880) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 805371904) (nat_lit 58) .leaf)
  (nat_lit 805372160) (nat_lit 59) (.node .leaf (nat_lit 805372416) (nat_lit 19) .leaf)) (nat_lit
  805372672) (nat_lit 19) (.node (.node .leaf (nat_lit 805437440) (nat_lit 34) .leaf) (nat_lit
  805437696) (nat_lit 35) .leaf))) (nat_lit 805437952) (nat_lit 19) (.node (.node (.node (.node
  .leaf (nat_lit 805438208) (nat_lit 19) .leaf) (nat_lit 805503232) (nat_lit 35) (.node .leaf
  (nat_lit 805503488) (nat_lit 19) .leaf)) (nat_lit 805503744) (nat_lit 19) (.node (.node .leaf
  (nat_lit 806355200) (nat_lit 59) .leaf) (nat_lit 806420480) (nat_lit 58) .leaf)) (nat_lit
  806420736) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 806420992) (nat_lit 19) .leaf)
  (nat_lit 806486272) (nat_lit 35) (.node .leaf (nat_lit 806486528) (nat_lit 19) .leaf)) (nat_lit
  807469312) (nat_lit 43) (.node (.node .leaf (nat_lit 822083584) (nat_lit 58) .leaf) (nat_lit
  822083840) (nat_lit 58) .leaf)))) (nat_lit 822149120) (nat_lit 58) (.node (.node (.node (.node
  (.node .leaf (nat_lit 822149376) (nat_lit 59) .leaf) (nat_lit 822149632) (nat_lit 19) (.node
  .leaf (nat_lit 822214656) (nat_lit 34) .leaf)) (nat_lit 822214912) (nat_lit 35) (.node (.node
  .leaf (nat_lit 822215168) (nat_lit 19) .leaf) (nat_lit 822284544) (nat_lit 35) (.node .leaf
  (nat_lit 822284800) (nat_lit 19) .leaf))) (nat_lit 823132160) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 823132416) (nat_lit 59) .leaf) (nat_lit 823197696) (nat_lit 59) (.node .leaf
  (nat_lit 823197952) (nat_lit 59) .leaf)) (nat_lit 823198208) (nat_lit 19) (.node (.node .leaf
  (nat_lit 823263232) (nat_lit 35) .leaf) (nat_lit 823263488) (nat_lit 35) .leaf))) (nat_lit
  823263744) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 824246272) (nat_lit 43)
  .leaf) (nat_lit 824246528) (nat_lit 43) (.node .leaf (nat_lit 838926336) (nat_lit 50) .leaf))
  (nat_lit 838926592) (nat_lit 51) (.node (.node .leaf (nat_lit 838995968) (nat_lit 35) .leaf)
  (nat_lit 838996224) (nat_lit 35) .leaf)) (nat_lit 839065856) (nat_lit 27) (.node (.node (.node
  .leaf (nat_lit 839974912) (nat_lit 51) .leaf) (nat_lit 839975168) (nat_lit 51) (.node .leaf
  (nat_lit 840044544) (nat_lit 35) .leaf)) (nat_lit 840044800) (nat_lit 35) (.node (.node .leaf
  (nat_lit 841023488) (nat_lit 43) .leaf) (nat_lit 841023744) (nat_lit 43) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ48 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  19342813113834066795298816) (nat_lit 48) .leaf) (nat_lit 19342813113834066795298817) (nat_lit
  49) (.node .leaf (nat_lit 19342813113834066795298832) (nat_lit 49) .leaf)) (nat_lit
  19342813113834066795298848) (nat_lit 49) (.node (.node .leaf (nat_lit
  19342813113834066795299072) (nat_lit 49) .leaf) (nat_lit 19342813113834066795299073) (nat_lit
  50) .leaf)) (nat_lit 19342813113834066795299074) (nat_lit 50) (.node (.node (.node .leaf
  (nat_lit 19342813113834066795299088) (nat_lit 49) .leaf) (nat_lit 19342813113834066795299089)
  (nat_lit 50) .leaf) (nat_lit 19342813113834066795299328) (nat_lit 49) (.node (.node .leaf
  (nat_lit 19342813113834066795299329) (nat_lit 50) .leaf) (nat_lit 19342813113834066795299330)
  (nat_lit 50) .leaf))) (nat_lit 19342813113834066795299584) (nat_lit 49) (.node (.node (.node
  (.node .leaf (nat_lit 19342813113834066795299585) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795299586) (nat_lit 50) .leaf) (nat_lit 19342813113834066795302912) (nat_lit
  49) (.node (.node .leaf (nat_lit 19342813113834066795364352) (nat_lit 49) .leaf) (nat_lit
  19342813113834066795364368) (nat_lit 50) .leaf)) (nat_lit 19342813113834066795364384) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 19342813113834066795364608) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795364624) (nat_lit 50) .leaf) (nat_lit 19342813113834066795364864) (nat_lit
  50) (.node (.node .leaf (nat_lit 19342813113834066795364865) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795365120) (nat_lit 50) .leaf)))) (nat_lit 19342813113834066795365121) (nat_lit
  50) (.node (.node (.node (.node (.node .leaf (nat_lit 19342813113834066795365122) (nat_lit 50)
  .leaf) (nat_lit 19342813113834066795368448) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066795368704) (nat_lit 50) .leaf)) (nat_lit 19342813113834066795372544) (nat_lit
  50) (.node (.node .leaf (nat_lit 19342813113834066795430144) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795430160) (nat_lit 50) .leaf)) (nat_lit 19342813113834066795430400) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 19342813113834066795430656) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795434240) (nat_lit 50) .leaf) (nat_lit 19342813113834066795434496) (nat_lit
  50) (.node (.node .leaf (nat_lit 19342813113834066795438336) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795500032) (nat_lit 50) .leaf))) (nat_lit 19342813113834066795500288) (nat_lit
  50) (.node (.node (.node (.node .leaf (nat_lit 19342813113834066795504128) (nat_lit 50) .leaf)
  (nat_lit 19342813113834066796347392) (nat_lit 49) .leaf) (nat_lit 19342813113834066796347408)
  (nat_lit 50) (.node (.node .leaf (nat_lit 19342813113834066796347424) (nat_lit 50) .leaf)
  (nat_lit 19342813113834066796347648) (nat_lit 49) .leaf)) (nat_lit 19342813113834066796347664)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 19342813113834066796347904) (nat_lit 50) .leaf)
  (nat_lit 19342813113834066796348160) (nat_lit 50) .leaf) (nat_lit 19342813113834066797395968)
  (nat_lit 49) (.node (.node .leaf (nat_lit 19342813113834066797395984) (nat_lit 50) .leaf)
  (nat_lit 19342813113834066797396000) (nat_lit 50) .leaf))))) (nat_lit
  19342813113834066797396224) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 19342813113834066797396480) (nat_lit 50) .leaf) (nat_lit 19342813113834066812076032)
  (nat_lit 49) (.node .leaf (nat_lit 19342813113834066812080128) (nat_lit 50) .leaf)) (nat_lit
  19342813113834066812084224) (nat_lit 50) (.node (.node .leaf (nat_lit
  19342813113834066812149760) (nat_lit 50) .leaf) (nat_lit 19342813113834066813124608) (nat_lit
  50) .leaf)) (nat_lit 19342813113834066813128704) (nat_lit 50) (.node (.node (.node .leaf
  (nat_lit 19342813113834066814173184) (nat_lit 50) .leaf) (nat_lit 19342813113834067063734528)
  (nat_lit 50) .leaf) (nat_lit 19342813113834067063734529) (nat_lit 51) (.node (.node .leaf
  (nat_lit 19342813113834067063734784) (nat_lit 50) .leaf) (nat_lit 19342813113834067063734785)
  (nat_lit 51) .leaf))) (nat_lit 19342813113834067063734786) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 19342813113834067063735040) (nat_lit 50) .leaf) (nat_lit
  19342813113834067063735041) (nat_lit 51) .leaf) (nat_lit 19342813113834067063735042) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067063800064) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063800080) (nat_lit 51) .leaf)) (nat_lit 19342813113834067063800320) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067063800321) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063800576) (nat_lit 51) .leaf) (nat_lit 19342813113834067063800577) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067063800578) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063865600) (nat_lit 51) .leaf)))) (nat_lit 19342813113834067063865616) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 19342813113834067063865856) (nat_lit 51)
  .leaf) (nat_lit 19342813113834067063866112) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063866113) (nat_lit 51) (.node (.node .leaf (nat_lit
  19342813113834067063869696) (nat_lit 51) .leaf) (nat_lit 19342813113834067063869952) (nat_lit
  51) .leaf)) (nat_lit 19342813113834067063935488) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 19342813113834067063935744) (nat_lit 51) .leaf) (nat_lit 19342813113834067063939584)
  (nat_lit 51) .leaf) (nat_lit 19342813113834067064782848) (nat_lit 50) (.node (.node .leaf
  (nat_lit 19342813113834067064782864) (nat_lit 51) .leaf) (nat_lit 19342813113834067064782880)
  (nat_lit 51) .leaf))) (nat_lit 19342813113834067064783104) (nat_lit 50) (.node (.node (.node
  (.node .leaf (nat_lit 19342813113834067064783120) (nat_lit 51) .leaf) (nat_lit
  19342813113834067064783360) (nat_lit 51) .leaf) (nat_lit 19342813113834067064783616) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067064848384) (nat_lit 50) .leaf) (nat_lit
  19342813113834067064848400) (nat_lit 51) .leaf)) (nat_lit 19342813113834067064848416) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067064848640) (nat_lit 51) .leaf) (nat_lit
  19342813113834067064848656) (nat_lit 51) .leaf) (nat_lit 19342813113834067064848896) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067064849152) (nat_lit 51) .leaf) (nat_lit
  19342813113834067065831424) (nat_lit 50) .leaf)))))) (nat_lit 19342813113834067065831440)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067065831456) (nat_lit 51) .leaf) (nat_lit 19342813113834067065831680) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067065831696) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067065831936) (nat_lit 51) (.node (.node .leaf (nat_lit
  19342813113834067080511744) (nat_lit 50) .leaf) (nat_lit 19342813113834067080511745) (nat_lit
  51) .leaf)) (nat_lit 19342813113834067080581376) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 19342813113834067080651008) (nat_lit 51) .leaf) (nat_lit 19342813113834067081560064)
  (nat_lit 51) .leaf) (nat_lit 19342813113834067081560320) (nat_lit 51) (.node (.node .leaf
  (nat_lit 19342813113834067081629696) (nat_lit 51) .leaf) (nat_lit 19342813113834067081629952)
  (nat_lit 51) .leaf))) (nat_lit 19342813113834067082608640) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 19342813113834067082608656) (nat_lit 51) .leaf) (nat_lit
  19342813113834067082608896) (nat_lit 51) .leaf) (nat_lit 19342813113834067098341376) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067098411008) (nat_lit 51) .leaf) (nat_lit
  19342813113834067099389952) (nat_lit 51) .leaf)) (nat_lit 19342813113834067332235777) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067332236033) (nat_lit 51) .leaf) (nat_lit
  19342813113834067332301312) (nat_lit 51) .leaf) (nat_lit 19342813113834067332301568) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067332301569) (nat_lit 51) .leaf) (nat_lit
  19342813113834067332370944) (nat_lit 51) .leaf)))) (nat_lit 19342813113834067332371200) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 19342813113834067333284112) (nat_lit 51)
  .leaf) (nat_lit 19342813113834067333284352) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067333284608) (nat_lit 51) .leaf)) (nat_lit 19342813113834067333349648) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067333349888) (nat_lit 51) .leaf) (nat_lit
  19342813113834067333350144) (nat_lit 51) .leaf)) (nat_lit 19342813113834067334332688) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067334332928) (nat_lit 51) .leaf) (nat_lit
  19342813113834067349012993) (nat_lit 51) .leaf) (nat_lit 19342813113834067349082624) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067349152256) (nat_lit 51) .leaf) (nat_lit
  19342813113834067350061312) (nat_lit 51) .leaf))) (nat_lit 19342813113834067350061568) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 19342813113834067350130944) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067350131200) (nat_lit 51) .leaf) (nat_lit 19342813113834067351109648)
  (nat_lit 51) (.node (.node .leaf (nat_lit 19342813113834067351109888) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067351110144) (nat_lit 51) .leaf)) (nat_lit 19342813113834067366842624)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 19342813113834067366912256) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067367890944) (nat_lit 51) .leaf) (nat_lit 19342813113834067367891200)
  (nat_lit 51) (.node (.node .leaf (nat_lit 19342813113834067617583872) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067618562560) (nat_lit 51) .leaf))))) (nat_lit
  19342813113834067618562816) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 19342813113834067618632192) (nat_lit 51) .leaf) (nat_lit 19342813113834067618632448)
  (nat_lit 51) (.node .leaf (nat_lit 19342813113834067619611136) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067635343872) (nat_lit 51) (.node (.node .leaf (nat_lit
  19342813113834067635413504) (nat_lit 51) .leaf) (nat_lit 19342813113834067636392192) (nat_lit
  51) .leaf)) (nat_lit 19342813113834067636392448) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 38685626227668133590663680) (nat_lit 50) .leaf) (nat_lit 38685626227668133590663936)
  (nat_lit 50) .leaf) (nat_lit 38685626227668133590667776) (nat_lit 50) (.node (.node .leaf
  (nat_lit 38685626227668133590733312) (nat_lit 50) .leaf) (nat_lit 38685626227668133590733568)
  (nat_lit 50) .leaf))) (nat_lit 38685626227668133590737408) (nat_lit 50) (.node (.node (.node
  (.node .leaf (nat_lit 38685626227668133591646464) (nat_lit 49) .leaf) (nat_lit
  38685626227668133591646720) (nat_lit 49) .leaf) (nat_lit 38685626227668133591646976) (nat_lit
  50) (.node (.node .leaf (nat_lit 38685626227668133591712256) (nat_lit 50) .leaf) (nat_lit
  38685626227668133591712512) (nat_lit 50) .leaf)) (nat_lit 38685626227668133591716096) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 38685626227668133591716352) (nat_lit 50) .leaf) (nat_lit
  38685626227668133592695040) (nat_lit 49) .leaf) (nat_lit 38685626227668133592695296) (nat_lit
  50) (.node (.node .leaf (nat_lit 38685626227668133608427776) (nat_lit 50) .leaf) (nat_lit
  38685626227668133608497408) (nat_lit 50) .leaf)))) (nat_lit 38685626227668133609476096) (nat_lit
  50) (.node (.node (.node (.node (.node .leaf (nat_lit 38685626227668133609476352) (nat_lit 50)
  .leaf) (nat_lit 38685626227668133859099394) (nat_lit 51) .leaf) (nat_lit
  38685626227668133859169024) (nat_lit 51) (.node (.node .leaf (nat_lit
  38685626227668133859238656) (nat_lit 51) .leaf) (nat_lit 38685626227668133860147712) (nat_lit
  51) .leaf)) (nat_lit 38685626227668133860147968) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 38685626227668133860217344) (nat_lit 51) .leaf) (nat_lit 38685626227668133860217360)
  (nat_lit 51) .leaf) (nat_lit 38685626227668133860217600) (nat_lit 51) (.node (.node .leaf
  (nat_lit 38685626227668133861196064) (nat_lit 51) .leaf) (nat_lit 38685626227668133861196288)
  (nat_lit 51) .leaf))) (nat_lit 38685626227668133861196544) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 38685626227668133876929024) (nat_lit 51) .leaf) (nat_lit
  38685626227668133876998656) (nat_lit 51) .leaf) (nat_lit 38685626227668133877977344) (nat_lit
  51) (.node (.node .leaf (nat_lit 38685626227668133877977600) (nat_lit 51) .leaf) (nat_lit
  38685626227668134145430273) (nat_lit 51) .leaf)) (nat_lit 38685626227668134145499904) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 38685626227668134146478608) (nat_lit 51) .leaf) (nat_lit
  38685626227668134146478848) (nat_lit 51) .leaf) (nat_lit 38685626227668134163259904) (nat_lit
  51) (.node (.node .leaf (nat_lit 38685626227668134431761152) (nat_lit 51) .leaf) (nat_lit
  58028439341502200673346304) (nat_lit 51) .leaf)))))))
theorem hP48 : tP48.all (stepPk (nat_lit 614891469123651720) (nat_lit 511) As48 tP48) = true :=
  by decide +kernel
theorem hQ48 : tQ48.all (stepQk (nat_lit 614891469123651720) (nat_lit 143165576) (nat_lit 60) Et48
  tP48 tQ48) = true :=
  by decide +kernel
theorem class48 : PoleClass 3 6 A48 E48 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V48 (nat_lit 60) tP48 tQ48 p l :=
  poleClass_of_checks F48 (As := As48) (nz := (nat_lit 511)) (Es := Es48)
    (Et := Et48) (C := C48) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP48 hQ48 (by decide +kernel)
theorem codes48 : codesOk 3 6 (nat_lit 51) A48 E48 tE48 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 48. -/
def tL48 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 2) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118497) (nat_lit 2) .leaf)) (nat_lit 1118498) (nat_lit 2) (.node (.node .leaf (nat_lit 1118513)
  (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 1) (.node .leaf (nat_lit 1118738) (nat_lit 1)
  .leaf))) (nat_lit 1118753) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 1118769)
  (nat_lit 1) .leaf) (nat_lit 1118993) (nat_lit 1) .leaf) (nat_lit 1119009) (nat_lit 1) (.node
  .leaf (nat_lit 1122577) (nat_lit 2) .leaf)) (nat_lit 1122578) (nat_lit 2) (.node (.node .leaf
  (nat_lit 1122593) (nat_lit 2) .leaf) (nat_lit 1122833) (nat_lit 2) (.node .leaf (nat_lit
  1126673) (nat_lit 2) .leaf)))) (nat_lit 1184017) (nat_lit 1) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1184018) (nat_lit 1) .leaf) (nat_lit 1184033) (nat_lit 1) .leaf) (nat_lit
  1184273) (nat_lit 1) (.node .leaf (nat_lit 1188113) (nat_lit 2) .leaf)) (nat_lit 1249553)
  (nat_lit 1) (.node (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf) (nat_lit 2167058) (nat_lit
  0) (.node .leaf (nat_lit 2167073) (nat_lit 0) .leaf))) (nat_lit 2167313) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 2167329) (nat_lit 0) .leaf) (nat_lit 2171153) (nat_lit 1)
  .leaf) (nat_lit 2232593) (nat_lit 1) (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf))
  (nat_lit 17895698) (nat_lit 3) (.node (.node .leaf (nat_lit 17895699) (nat_lit 2) .leaf)
  (nat_lit 17895713) (nat_lit 3) (.node .leaf (nat_lit 17895714) (nat_lit 2) .leaf))))) (nat_lit
  17895729) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895953)
  (nat_lit 3) .leaf) (nat_lit 17895969) (nat_lit 2) .leaf) (nat_lit 17896209) (nat_lit 2) (.node
  .leaf (nat_lit 17896225) (nat_lit 1) .leaf)) (nat_lit 17899793) (nat_lit 3) (.node (.node .leaf
  (nat_lit 17903889) (nat_lit 2) .leaf) (nat_lit 17961233) (nat_lit 3) (.node .leaf (nat_lit
  17961249) (nat_lit 2) .leaf))) (nat_lit 17961489) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 17965329) (nat_lit 2) .leaf) (nat_lit 18026769) (nat_lit 2) .leaf) (nat_lit 18944273)
  (nat_lit 3) (.node .leaf (nat_lit 18944289) (nat_lit 2) .leaf)) (nat_lit 18944529) (nat_lit 1)
  (.node (.node .leaf (nat_lit 18944545) (nat_lit 1) .leaf) (nat_lit 18948369) (nat_lit 2) (.node
  .leaf (nat_lit 34672913) (nat_lit 3) .leaf)))) (nat_lit 34672914) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 34672915) (nat_lit 3) .leaf) (nat_lit 34672930) (nat_lit 3)
  .leaf) (nat_lit 34673169) (nat_lit 3) (.node .leaf (nat_lit 34673185) (nat_lit 3) .leaf))
  (nat_lit 34673425) (nat_lit 3) (.node (.node .leaf (nat_lit 34673441) (nat_lit 2) .leaf)
  (nat_lit 34677009) (nat_lit 3) (.node .leaf (nat_lit 34681105) (nat_lit 3) .leaf))) (nat_lit
  34738449) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34738465) (nat_lit 3) .leaf) (nat_lit
  34803985) (nat_lit 3) (.node .leaf (nat_lit 35721489) (nat_lit 3) .leaf)) (nat_lit 35721505)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35721745) (nat_lit 3) .leaf) (nat_lit 35721761)
  (nat_lit 2) (.node .leaf (nat_lit 52498977) (nat_lit 3) .leaf))))))
theorem labs48 : tL48.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V48 (nat_lit 60) tP48 tQ48 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 48 with their checks. -/
noncomputable def cert48 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 51), A48, E48, tE48, tL48, _, class48, codes48, labs48⟩

/-- The orders for the states without numerators. -/
def tP49 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit 16)
  (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 18) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 256)
  (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 4096) (nat_lit 25) (.node
  (.node (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 65536) (nat_lit 33) .leaf)
  (nat_lit 65537) (nat_lit 2) (.node .leaf (nat_lit 65538) (nat_lit 2) .leaf)) (nat_lit 65552)
  (nat_lit 10) (.node (.node (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf) (nat_lit 65554)
  (nat_lit 3) .leaf) (nat_lit 65568) (nat_lit 10) (.node .leaf (nat_lit 65569) (nat_lit 11)
  .leaf)))) (nat_lit 65792) (nat_lit 18) (.node (.node (.node (.node (.node .leaf (nat_lit 65793)
  (nat_lit 3) .leaf) (nat_lit 65794) (nat_lit 3) .leaf) (nat_lit 66048) (nat_lit 18) (.node .leaf
  (nat_lit 66049) (nat_lit 19) .leaf)) (nat_lit 69632) (nat_lit 26) (.node (.node (.node .leaf
  (nat_lit 69633) (nat_lit 3) .leaf) (nat_lit 69634) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit
  26) (.node .leaf (nat_lit 73729) (nat_lit 27) .leaf))) (nat_lit 131072) (nat_lit 33) (.node
  (.node (.node (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit 131089) (nat_lit 35)
  .leaf) (nat_lit 131104) (nat_lit 10) (.node .leaf (nat_lit 131105) (nat_lit 11) .leaf)) (nat_lit
  131106) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 131121) (nat_lit 11) .leaf) (nat_lit
  131328) (nat_lit 34) .leaf) (nat_lit 131329) (nat_lit 35) (.node .leaf (nat_lit 131344) (nat_lit
  34) .leaf))))) (nat_lit 131345) (nat_lit 35) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 131346) (nat_lit 3) .leaf) (nat_lit 131584) (nat_lit 18) .leaf) (nat_lit 131585)
  (nat_lit 19) (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf)) (nat_lit 135169) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 34) .leaf) (nat_lit 135185) (nat_lit 35)
  .leaf) (nat_lit 135186) (nat_lit 3) (.node .leaf (nat_lit 139264) (nat_lit 26) .leaf))) (nat_lit
  139265) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 196624) (nat_lit 34) .leaf)
  (nat_lit 196640) (nat_lit 10) .leaf) (nat_lit 196880) (nat_lit 34) (.node .leaf (nat_lit 200720)
  (nat_lit 34) .leaf)) (nat_lit 1048576) (nat_lit 41) (.node (.node (.node .leaf (nat_lit
  16777216) (nat_lit 49) .leaf) (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit 268435472)
  (nat_lit 10) (.node .leaf (nat_lit 268435488) (nat_lit 10) .leaf)))) (nat_lit 268435489)
  (nat_lit 10) (.node (.node (.node (.node (.node .leaf (nat_lit 268501024) (nat_lit 10) .leaf)
  (nat_lit 268501025) (nat_lit 11) .leaf) (nat_lit 268501026) (nat_lit 3) (.node .leaf (nat_lit
  268501040) (nat_lit 10) .leaf)) (nat_lit 268501041) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 268566576) (nat_lit 10) .leaf) (nat_lit 268566577) (nat_lit 11) .leaf) (nat_lit
  269484032) (nat_lit 42) (.node .leaf (nat_lit 270532608) (nat_lit 42) .leaf))) (nat_lit
  285212672) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 301989888) (nat_lit 50)
  .leaf) (nat_lit 536870912) (nat_lit 57) .leaf) (nat_lit 536870928) (nat_lit 58) (.node .leaf
  (nat_lit 536870944) (nat_lit 10) .leaf)) (nat_lit 536870960) (nat_lit 10) (.node (.node (.node
  .leaf (nat_lit 536870961) (nat_lit 10) .leaf) (nat_lit 536936496) (nat_lit 10) .leaf) (nat_lit
  536936497) (nat_lit 11) (.node .leaf (nat_lit 537919488) (nat_lit 58) .leaf)))))) (nat_lit
  537919504) (nat_lit 58) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  538968064) (nat_lit 42) .leaf) (nat_lit 553648128) (nat_lit 58) .leaf) (nat_lit 553648144)
  (nat_lit 58) (.node (.node .leaf (nat_lit 570425344) (nat_lit 50) .leaf) (nat_lit 805306384)
  (nat_lit 58) .leaf)) (nat_lit 805306400) (nat_lit 10) (.node (.node (.node .leaf (nat_lit
  805306416) (nat_lit 10) .leaf) (nat_lit 806354960) (nat_lit 58) .leaf) (nat_lit 806354976)
  (nat_lit 10) (.node .leaf (nat_lit 807403536) (nat_lit 42) .leaf))) (nat_lit 822083600) (nat_lit
  58) (.node (.node (.node (.node .leaf (nat_lit 822083616) (nat_lit 10) .leaf) (nat_lit
  823132176) (nat_lit 58) .leaf) (nat_lit 838860816) (nat_lit 50) (.node .leaf (nat_lit
  4294967296) (nat_lit 65) .leaf)) (nat_lit 68719476736) (nat_lit 73) (.node (.node (.node .leaf
  (nat_lit 68719476992) (nat_lit 18) .leaf) (nat_lit 68719477248) (nat_lit 18) .leaf) (nat_lit
  68719477249) (nat_lit 18) (.node .leaf (nat_lit 68719542784) (nat_lit 18) .leaf)))) (nat_lit
  68719542785) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 68720525312)
  (nat_lit 42) .leaf) (nat_lit 68721573888) (nat_lit 42) .leaf) (nat_lit 68990009344) (nat_lit 42)
  (.node .leaf (nat_lit 73014444032) (nat_lit 66) .leaf)) (nat_lit 137438953728) (nat_lit 74)
  (.node (.node (.node .leaf (nat_lit 137438953984) (nat_lit 18) .leaf) (nat_lit 137440002048)
  (nat_lit 74) .leaf) (nat_lit 137440002304) (nat_lit 74) (.node .leaf (nat_lit 137441050624)
  (nat_lit 42) .leaf))) (nat_lit 141733920768) (nat_lit 74) (.node (.node (.node (.node .leaf
  (nat_lit 1099511627776) (nat_lit 81) .leaf) (nat_lit 1099511631872) (nat_lit 26) .leaf) (nat_lit
  1099511635968) (nat_lit 26) (.node .leaf (nat_lit 1099511635969) (nat_lit 26) .leaf)) (nat_lit
  1099511701504) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 1099511701505) (nat_lit 27)
  .leaf) (nat_lit 1099528404992) (nat_lit 50) .leaf) (nat_lit 1099545182208) (nat_lit 50) (.node
  .leaf (nat_lit 1099813617664) (nat_lit 50) .leaf))))) (nat_lit 1103806595072) (nat_lit 66)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2199023259648) (nat_lit 82) .leaf)
  (nat_lit 2199023263744) (nat_lit 26) .leaf) (nat_lit 2199040032768) (nat_lit 82) (.node .leaf
  (nat_lit 2199040036864) (nat_lit 82) .leaf)) (nat_lit 2199056809984) (nat_lit 50) (.node (.node
  (.node .leaf (nat_lit 2203318222848) (nat_lit 82) .leaf) (nat_lit 17592186044416) (nat_lit 89)
  .leaf) (nat_lit 17592186109952) (nat_lit 34) (.node .leaf (nat_lit 17592186175488) (nat_lit 34)
  .leaf))) (nat_lit 17592186175504) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit
  17592186175505) (nat_lit 35) .leaf) (nat_lit 17592186175744) (nat_lit 34) .leaf) (nat_lit
  17592186175745) (nat_lit 35) (.node .leaf (nat_lit 17592186175760) (nat_lit 34) .leaf)) (nat_lit
  17592186175761) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 17592186175762) (nat_lit 3)
  .leaf) (nat_lit 17592186179584) (nat_lit 34) .leaf) (nat_lit 17592186179585) (nat_lit 35) (.node
  .leaf (nat_lit 17592186179600) (nat_lit 34) .leaf)))) (nat_lit 17592186179601) (nat_lit 35)
  (.node (.node (.node (.node (.node .leaf (nat_lit 17592186179602) (nat_lit 3) .leaf) (nat_lit
  17592186241040) (nat_lit 34) .leaf) (nat_lit 17592186241056) (nat_lit 10) (.node .leaf (nat_lit
  17592186241296) (nat_lit 34) .leaf)) (nat_lit 17592186241312) (nat_lit 10) (.node (.node (.node
  .leaf (nat_lit 17592186241552) (nat_lit 18) .leaf) (nat_lit 17592186245136) (nat_lit 34) .leaf)
  (nat_lit 17592186245152) (nat_lit 10) (.node .leaf (nat_lit 17592186245392) (nat_lit 34)
  .leaf))) (nat_lit 17592186249232) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit
  17592454479872) (nat_lit 58) .leaf) (nat_lit 17592454545424) (nat_lit 11) .leaf) (nat_lit
  17592454610976) (nat_lit 11) (.node .leaf (nat_lit 17592454610977) (nat_lit 11) .leaf)) (nat_lit
  17592454610978) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592454676528) (nat_lit 11)
  .leaf) (nat_lit 17592722915328) (nat_lit 58) .leaf) (nat_lit 17592722915344) (nat_lit 58) (.node
  .leaf (nat_lit 17592722980896) (nat_lit 11) .leaf))))))) (nat_lit 17592723046448) (nat_lit 11)
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17592723046449) (nat_lit
  11) .leaf) (nat_lit 17592723963904) (nat_lit 58) .leaf) (nat_lit 17592723963920) (nat_lit 58)
  (.node (.node .leaf (nat_lit 17592739692544) (nat_lit 58) .leaf) (nat_lit 17592739692560)
  (nat_lit 58) .leaf)) (nat_lit 17592991350800) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  17592991350816) (nat_lit 10) .leaf) (nat_lit 17592991416368) (nat_lit 11) .leaf) (nat_lit
  17592992399376) (nat_lit 58) (.node .leaf (nat_lit 17592992399392) (nat_lit 10) .leaf)))
  (nat_lit 17592993447952) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 17593008128016)
  (nat_lit 58) .leaf) (nat_lit 17593008128032) (nat_lit 10) .leaf) (nat_lit 17593009176592)
  (nat_lit 58) (.node .leaf (nat_lit 17593009176608) (nat_lit 10) .leaf)) (nat_lit 17593024905232)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 17660905521152) (nat_lit 74) .leaf) (nat_lit
  17660905586944) (nat_lit 19) .leaf) (nat_lit 17660905652736) (nat_lit 19) (.node .leaf (nat_lit
  17660905652737) (nat_lit 19) .leaf)))) (nat_lit 17661175005184) (nat_lit 43) (.node (.node
  (.node (.node (.node .leaf (nat_lit 17661444489216) (nat_lit 43) .leaf) (nat_lit 17729624998144)
  (nat_lit 74) .leaf) (nat_lit 17729625063936) (nat_lit 19) (.node .leaf (nat_lit 17729626046464)
  (nat_lit 74) .leaf)) (nat_lit 17729626046720) (nat_lit 74) (.node (.node (.node .leaf (nat_lit
  17729895530496) (nat_lit 43) .leaf) (nat_lit 17733919965184) (nat_lit 74) .leaf) (nat_lit
  18691697672192) (nat_lit 82) (.node .leaf (nat_lit 18691697741824) (nat_lit 27) .leaf)))
  (nat_lit 18691697811456) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 18691697811457)
  (nat_lit 27) .leaf) (nat_lit 18691982884864) (nat_lit 51) .leaf) (nat_lit 18692268097536)
  (nat_lit 51) (.node .leaf (nat_lit 18764712116224) (nat_lit 67) .leaf)) (nat_lit 19791209304064)
  (nat_lit 82) (.node (.node (.node .leaf (nat_lit 19791209373696) (nat_lit 27) .leaf) (nat_lit
  19791226077184) (nat_lit 82) .leaf) (nat_lit 19791226081280) (nat_lit 82) (.node .leaf (nat_lit
  19791511289856) (nat_lit 51) .leaf))))) (nat_lit 19795504267264) (nat_lit 82) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 35184372088832) (nat_lit 89) .leaf) (nat_lit
  35184372154368) (nat_lit 90) .leaf) (nat_lit 35184372219904) (nat_lit 34) (.node .leaf (nat_lit
  35184372285456) (nat_lit 34) .leaf)) (nat_lit 35184372285712) (nat_lit 34) (.node (.node (.node
  .leaf (nat_lit 35184372289552) (nat_lit 34) .leaf) (nat_lit 35184372289808) (nat_lit 34) .leaf)
  (nat_lit 35184640524288) (nat_lit 90) (.node .leaf (nat_lit 35184640589824) (nat_lit 90)
  .leaf))) (nat_lit 35184640655376) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  35184640720928) (nat_lit 11) .leaf) (nat_lit 35184640721184) (nat_lit 11) .leaf) (nat_lit
  35184640725024) (nat_lit 11) (.node .leaf (nat_lit 35184640725280) (nat_lit 11) .leaf)) (nat_lit
  35184908959744) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 35184909025296) (nat_lit 59)
  .leaf) (nat_lit 35184909090848) (nat_lit 11) .leaf) (nat_lit 35184909156400) (nat_lit 11) (.node
  .leaf (nat_lit 35185177395216) (nat_lit 58) .leaf)))) (nat_lit 35185177460768) (nat_lit 11)
  (.node (.node (.node (.node (.node .leaf (nat_lit 35185177526320) (nat_lit 11) .leaf) (nat_lit
  35185178443792) (nat_lit 58) .leaf) (nat_lit 35185178509344) (nat_lit 11) (.node .leaf (nat_lit
  35185194172432) (nat_lit 58) .leaf)) (nat_lit 35185194237984) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 35185195221008) (nat_lit 58) .leaf) (nat_lit 35185195286560) (nat_lit 11) .leaf)
  (nat_lit 35253091565568) (nat_lit 90) (.node .leaf (nat_lit 35253091631104) (nat_lit 90)
  .leaf))) (nat_lit 35253091696896) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  35253091762704) (nat_lit 19) .leaf) (nat_lit 35253360001024) (nat_lit 90) .leaf) (nat_lit
  35253360066560) (nat_lit 90) (.node .leaf (nat_lit 35253360132368) (nat_lit 35) .leaf)) (nat_lit
  35253629485056) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 35253629550608) (nat_lit 59)
  .leaf) (nat_lit 35253898969104) (nat_lit 43) .leaf) (nat_lit 35321811042304) (nat_lit 74) (.node
  .leaf (nat_lit 35321811108096) (nat_lit 75) .leaf)))))) (nat_lit 35321811173888) (nat_lit 19)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 35322080526336) (nat_lit 75)
  .leaf) (nat_lit 35322080592128) (nat_lit 75) .leaf) (nat_lit 35322350010368) (nat_lit 43) (.node
  .leaf (nat_lit 36283883716608) (nat_lit 90) .leaf)) (nat_lit 36283883782144) (nat_lit 90) (.node
  (.node (.node .leaf (nat_lit 36283883851776) (nat_lit 35) .leaf) (nat_lit 36283883921424)
  (nat_lit 27) .leaf) (nat_lit 36284152152064) (nat_lit 90) (.node .leaf (nat_lit 36284152217600)
  (nat_lit 90) .leaf))) (nat_lit 36284152287248) (nat_lit 35) (.node (.node (.node (.node .leaf
  (nat_lit 36284437364736) (nat_lit 59) .leaf) (nat_lit 36284437430288) (nat_lit 59) .leaf)
  (nat_lit 36284722577424) (nat_lit 51) (.node .leaf (nat_lit 36352603193344) (nat_lit 90) .leaf))
  (nat_lit 36352603258880) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 36352871628800)
  (nat_lit 90) .leaf) (nat_lit 36352871694336) (nat_lit 90) .leaf) (nat_lit 36425617637376)
  (nat_lit 75) (.node .leaf (nat_lit 37383395344384) (nat_lit 82) .leaf)))) (nat_lit
  37383395414016) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit 37383395483648)
  (nat_lit 27) .leaf) (nat_lit 37383680557056) (nat_lit 83) .leaf) (nat_lit 37383680626688)
  (nat_lit 83) (.node .leaf (nat_lit 37383965769728) (nat_lit 51) .leaf)) (nat_lit 37456409788416)
  (nat_lit 83) (.node (.node (.node .leaf (nat_lit 52776826634240) (nat_lit 90) .leaf) (nat_lit
  52776826699776) (nat_lit 34) .leaf) (nat_lit 52776826765328) (nat_lit 35) (.node .leaf (nat_lit
  52777095069696) (nat_lit 58) .leaf))) (nat_lit 52777095135248) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 52777095200800) (nat_lit 11) .leaf) (nat_lit 52777363505168) (nat_lit 59)
  .leaf) (nat_lit 52777363570720) (nat_lit 11) (.node .leaf (nat_lit 52777363636272) (nat_lit 11)
  .leaf)) (nat_lit 52845546110976) (nat_lit 90) (.node (.node (.node .leaf (nat_lit
  52845546176512) (nat_lit 34) .leaf) (nat_lit 52845546242320) (nat_lit 35) .leaf) (nat_lit
  52845814546432) (nat_lit 58) (.node .leaf (nat_lit 52845814611984) (nat_lit 35) .leaf)))))
  (nat_lit 52845814677792) (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  52846084030480) (nat_lit 59) .leaf) (nat_lit 52846084096032) (nat_lit 11) .leaf) (nat_lit
  52914265587712) (nat_lit 74) (.node .leaf (nat_lit 52914265653504) (nat_lit 35) .leaf)) (nat_lit
  52914265719312) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 52914535071744) (nat_lit 59)
  .leaf) (nat_lit 52914535137552) (nat_lit 35) .leaf) (nat_lit 52914804555792) (nat_lit 43) (.node
  .leaf (nat_lit 53876338262016) (nat_lit 90) .leaf))) (nat_lit 53876338327552) (nat_lit 34)
  (.node (.node (.node (.node .leaf (nat_lit 53876338397200) (nat_lit 35) .leaf) (nat_lit
  53876606697472) (nat_lit 58) .leaf) (nat_lit 53876606763024) (nat_lit 35) (.node .leaf (nat_lit
  53876606832672) (nat_lit 11) .leaf)) (nat_lit 53876891910160) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 53876891975712) (nat_lit 11) .leaf) (nat_lit 53945057738752) (nat_lit 90) .leaf)
  (nat_lit 53945057804288) (nat_lit 34) (.node .leaf (nat_lit 53945057874192) (nat_lit 35)
  .leaf)))) (nat_lit 53945326174208) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 53945326239760) (nat_lit 35) .leaf) (nat_lit 53945326309664) (nat_lit 11) .leaf)
  (nat_lit 53945612435472) (nat_lit 59) (.node .leaf (nat_lit 53945612501024) (nat_lit 11) .leaf))
  (nat_lit 54013777215488) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 54013777281280)
  (nat_lit 35) .leaf) (nat_lit 54014046699520) (nat_lit 59) .leaf) (nat_lit 54014046765328)
  (nat_lit 35) (.node .leaf (nat_lit 54975849889792) (nat_lit 82) .leaf))) (nat_lit
  54975849959424) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 54975850029072) (nat_lit
  27) .leaf) (nat_lit 54976135102464) (nat_lit 59) .leaf) (nat_lit 54976135172112) (nat_lit 35)
  (.node .leaf (nat_lit 54976420315152) (nat_lit 51) .leaf)) (nat_lit 55044569366528) (nat_lit 82)
  (.node (.node (.node .leaf (nat_lit 55044569436160) (nat_lit 35) .leaf) (nat_lit 55044854579200)
  (nat_lit 59) .leaf) (nat_lit 55044854648848) (nat_lit 35) (.node .leaf (nat_lit 55117583810560)
  (nat_lit 75) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ49 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703205376)
  (nat_lit 48) .leaf) (nat_lit 1267650600228229401496703270928) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401496703270929) (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703271168)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401496703271169) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229401496703271184) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401496703271185) (nat_lit 51) .leaf))) (nat_lit 1267650600228229401496703275008)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703275009) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229401496703275024) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401496703275025) (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703336737)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229401496703336977) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229401496703340577) (nat_lit 51) .leaf))) (nat_lit
  1267650600228229401496703340817) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703344657) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496971640848)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229401496971706400) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229401496971706401) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229401496971771953) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496972689408)
  (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496972689424) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496988418048) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496988418064) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401497240141872) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401497240141873)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229401497241124896) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401497242173456) (nat_lit 50) .leaf)))) (nat_lit
  1267650600228229401497256853536) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401497257902096) (nat_lit 50) .leaf) (nat_lit 1267650600228229401497273630736)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229401565422682368) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229401565422748160) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401565422748161) (nat_lit 51) .leaf) (nat_lit 1267650600228229401565423730688)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229401565423730944) (nat_lit 50) .leaf)))
  (nat_lit 1267650600228229401565693214720) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  1267650600228229401569717649408) (nat_lit 50) .leaf) (nat_lit 1267650600228229402596214837248)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229402596214906880) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229402596214906881) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229402596231610368) (nat_lit 50) .leaf) (nat_lit 1267650600228229402596231614464)
  (nat_lit 50) .leaf))) (nat_lit 1267650600228229402596516823040) (nat_lit 50) (.node (.node
  (.node (.node .leaf (nat_lit 1267650600228229402600509800448) (nat_lit 50) .leaf) (nat_lit
  1267650600228229419088889385232) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229419088889385233) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419089157750800)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419089157816608) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419089157816609) (nat_lit 51) .leaf)) (nat_lit
  1267650600228229419089157820448) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229419089157820449) (nat_lit 51) .leaf) (nat_lit 1267650600228229419089157820705)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229419089157820706) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229419089426251824) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419089426251825) (nat_lit 51) .leaf) (nat_lit 1267650600228229419089427234848)
  (nat_lit 51) .leaf))))) (nat_lit 1267650600228229419089442963488) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 1267650600228229419089443946512) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229419089444012064) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419089712447536) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419089713430560)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229419089729159200) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229419157608792320) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419157608858128) (nat_lit 51) .leaf))) (nat_lit 1267650600228229419157608858129)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419157878210560) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229419157878276368) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419158147694608) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419226329317888)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419226598736128) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419230624219392) (nat_lit 50) .leaf))) (nat_lit
  1267650600228229420188400947200) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229420188401016848) (nat_lit 51) .leaf) (nat_lit 1267650600228229420188401016849)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229420188686090240) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229420188686159888) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229420188971302928) (nat_lit 51) .leaf) (nat_lit 1267650600228229420261415321600)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229421287929356288) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229421288214499328) (nat_lit 51) .leaf) (nat_lit
  1267650600228229421292224253952) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229436681612366128) (nat_lit 51) .leaf)) (nat_lit 1267650600228229436681898557488)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229436750063407648) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229436750332821792) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229436750619017248) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229436818783863312) (nat_lit 51) .leaf) (nat_lit 1267650600228229436819053281552)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229437780855562528) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229437781140705312) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229437781426896928) (nat_lit 51) .leaf) (nat_lit 1267650600228229437849574969616)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229437849861160976) (nat_lit 51) .leaf)))
  (nat_lit 1267650600228229437849861230880) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229437922590392576) (nat_lit 51) .leaf) (nat_lit 1267650600228229438880383901712)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229438880669044752) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229438953398276096) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229455442315776304) (nat_lit 51) .leaf) (nat_lit 1267650600228229455510750040608)
  (nat_lit 51) .leaf))) (nat_lit 1267650600228229455511036231968) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 1267650600228229456541557924128) (nat_lit 51) .leaf) (nat_lit
  1267650600228229456541844115488) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229456614573347088) (nat_lit 51) .leaf)) (nat_lit 2535301200456458820586147287345)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458820654581551649) (nat_lit 51) .leaf)
  (nat_lit 2535301200456458820654867743008) (nat_lit 51) .leaf)) (nat_lit
  2535301200456458821685389435169) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  2535301200456458821685675626528) (nat_lit 51) .leaf) (nat_lit 2535301200456458821758404858128)
  (nat_lit 51) (.node .leaf (nat_lit 2535301200456458839346850697520) (nat_lit 51) .leaf))
  (nat_lit 2535301200456458839419579929120) (nat_lit 51) (.node (.node .leaf (nat_lit
  2535301200456458840450387812640) (nat_lit 51) .leaf) (nat_lit 2535301200456458858111562883632)
  (nat_lit 51) .leaf))))))
theorem hP49 : tP49.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 8191) As49 tP49) = true
  :=
  by decide +kernel
theorem hQ49 : tQ49.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 143165576) (nat_lit 76)
  Et49 tP49 tQ49) = true :=
  by decide +kernel
theorem class49 : PoleClass 3 6 A49 E49 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V49 (nat_lit 76) tP49 tQ49 p l :=
  poleClass_of_checks F49 (As := As49) (nz := (nat_lit 8191)) (Es := Es49)
    (Et := Et49) (C := C49) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP49 hQ49 (by decide +kernel)
theorem codes49 : codesOk 3 6 (nat_lit 52) A49 E49 tE49 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 49. -/
def tL49 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 2) (.node (.node .leaf (nat_lit 1118498)
  (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit 2) .leaf)) (nat_lit 1118737) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 1118738) (nat_lit 2) .leaf) (nat_lit 1118753) (nat_lit 2) .leaf)
  (nat_lit 1122577) (nat_lit 3) (.node (.node .leaf (nat_lit 1122593) (nat_lit 2) .leaf) (nat_lit
  1122833) (nat_lit 2) .leaf))) (nat_lit 1184017) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 1184018) (nat_lit 1) .leaf) (nat_lit 1184033) (nat_lit 0) .leaf) (nat_lit 1184273)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1188113) (nat_lit 1) .leaf) (nat_lit 2167057) (nat_lit
  0) .leaf)) (nat_lit 2167058) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 2167073) (nat_lit
  0) .leaf) (nat_lit 2167313) (nat_lit 0) .leaf) (nat_lit 2171153) (nat_lit 1) (.node (.node .leaf
  (nat_lit 2232593) (nat_lit 0) .leaf) (nat_lit 3215633) (nat_lit 0) .leaf)))) (nat_lit 3215649)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf)
  (nat_lit 17895698) (nat_lit 3) .leaf) (nat_lit 17895713) (nat_lit 3) (.node (.node .leaf
  (nat_lit 17895953) (nat_lit 3) .leaf) (nat_lit 17899793) (nat_lit 3) .leaf)) (nat_lit 17900049)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17961233) (nat_lit 3) .leaf) (nat_lit 17961489)
  (nat_lit 2) .leaf) (nat_lit 17965329) (nat_lit 3) (.node (.node .leaf (nat_lit 18944273)
  (nat_lit 3) .leaf) (nat_lit 18944529) (nat_lit 2) .leaf))) (nat_lit 18948369) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 19009809) (nat_lit 0) .leaf) (nat_lit 34672913) (nat_lit 3)
  .leaf) (nat_lit 34672929) (nat_lit 3) (.node (.node .leaf (nat_lit 34677265) (nat_lit 3) .leaf)
  (nat_lit 34738449) (nat_lit 3) .leaf)) (nat_lit 34738705) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 34742545) (nat_lit 3) .leaf) (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit 35721745)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35725585) (nat_lit 3) .leaf) (nat_lit 35787025)
  (nat_lit 3) .leaf)))))
theorem labs49 : tL49.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V49 (nat_lit 76) tP49 tQ49 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 49 with their checks. -/
noncomputable def cert49 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 52), A49, E49, tE49, tL49, _, class49, codes49, labs49⟩

end QED.FourLoop.SetThree.Num.PoleAll
