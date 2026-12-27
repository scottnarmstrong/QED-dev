/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone7
public import QED.FourLoop.SetThree.Num.PoleAll.Cone8

/-!
# Classes of faces: tables of the pole orders

For the classes 24 to 26 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP24 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16)
  (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf))
  (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit
  257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) (.node (.node .leaf (nat_lit 259) (nat_lit 2)
  .leaf) (nat_lit 512) (nat_lit 17) .leaf))) (nat_lit 513) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 514) (nat_lit 2) .leaf) (nat_lit 768) (nat_lit 17) (.node .leaf (nat_lit
  769) (nat_lit 18) .leaf)) (nat_lit 770) (nat_lit 2) (.node (.node .leaf (nat_lit 4096) (nat_lit
  25) .leaf) (nat_lit 4112) (nat_lit 10) .leaf)) (nat_lit 4128) (nat_lit 10) (.node (.node (.node
  .leaf (nat_lit 4352) (nat_lit 18) .leaf) (nat_lit 4608) (nat_lit 18) .leaf) (nat_lit 4864)
  (nat_lit 18) (.node (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8208) (nat_lit 26)
  .leaf)))) (nat_lit 8224) (nat_lit 10) (.node (.node (.node (.node (.node .leaf (nat_lit 8448)
  (nat_lit 26) .leaf) (nat_lit 8704) (nat_lit 18) (.node .leaf (nat_lit 12288) (nat_lit 25)
  .leaf)) (nat_lit 12544) (nat_lit 26) (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)
  (nat_lit 1048576) (nat_lit 41) .leaf)) (nat_lit 1048577) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 1048578) (nat_lit 2) .leaf) (nat_lit 1052672) (nat_lit 26) .leaf) (nat_lit 1056768)
  (nat_lit 26) (.node (.node .leaf (nat_lit 1056784) (nat_lit 26) .leaf) (nat_lit 1060864)
  (nat_lit 26) .leaf))) (nat_lit 1114112) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit
  2097152) (nat_lit 41) .leaf) (nat_lit 2101248) (nat_lit 42) (.node .leaf (nat_lit 2105344)
  (nat_lit 26) .leaf)) (nat_lit 2109440) (nat_lit 26) (.node (.node .leaf (nat_lit 2162688)
  (nat_lit 42) .leaf) (nat_lit 2166784) (nat_lit 42) .leaf)) (nat_lit 2228224) (nat_lit 34) (.node
  (.node (.node .leaf (nat_lit 3149824) (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf)
  (nat_lit 16777232) (nat_lit 10) (.node (.node .leaf (nat_lit 16777472) (nat_lit 18) .leaf)
  (nat_lit 16777728) (nat_lit 18) .leaf))))) (nat_lit 16777729) (nat_lit 18) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16777984) (nat_lit 18) .leaf) (nat_lit 16777985) (nat_lit
  18) (.node .leaf (nat_lit 16777986) (nat_lit 2) .leaf)) (nat_lit 16842752) (nat_lit 34) (.node
  (.node .leaf (nat_lit 17956864) (nat_lit 34) .leaf) (nat_lit 33554432) (nat_lit 49) .leaf))
  (nat_lit 33554688) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 33554944) (nat_lit 18)
  .leaf) (nat_lit 33555200) (nat_lit 18) .leaf) (nat_lit 33555201) (nat_lit 18) (.node (.node
  .leaf (nat_lit 33619968) (nat_lit 50) .leaf) (nat_lit 33620224) (nat_lit 50) .leaf))) (nat_lit
  33685504) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 50331904) (nat_lit 50) .leaf)
  (nat_lit 50332160) (nat_lit 18) (.node .leaf (nat_lit 50332416) (nat_lit 18) .leaf)) (nat_lit
  50397440) (nat_lit 50) (.node (.node .leaf (nat_lit 50397696) (nat_lit 18) .leaf) (nat_lit
  50462976) (nat_lit 34) .leaf)) (nat_lit 268435456) (nat_lit 57) (.node (.node (.node .leaf
  (nat_lit 268435457) (nat_lit 2) .leaf) (nat_lit 268435458) (nat_lit 2) .leaf) (nat_lit
  268435472) (nat_lit 10) (.node (.node .leaf (nat_lit 268435473) (nat_lit 3) .leaf) (nat_lit
  268435712) (nat_lit 18) .leaf)))) (nat_lit 268435713) (nat_lit 3) (.node (.node (.node (.node
  (.node .leaf (nat_lit 268435714) (nat_lit 3) .leaf) (nat_lit 268435968) (nat_lit 18) (.node
  .leaf (nat_lit 268435969) (nat_lit 19) .leaf)) (nat_lit 268435970) (nat_lit 3) (.node (.node
  .leaf (nat_lit 268436224) (nat_lit 18) .leaf) (nat_lit 268436225) (nat_lit 19) .leaf)) (nat_lit
  268436226) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 268439552) (nat_lit 26) .leaf)
  (nat_lit 268439568) (nat_lit 11) .leaf) (nat_lit 268439584) (nat_lit 11) (.node (.node .leaf
  (nat_lit 268439808) (nat_lit 19) .leaf) (nat_lit 268440064) (nat_lit 19) .leaf))) (nat_lit
  268440320) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 268443648) (nat_lit 26)
  .leaf) (nat_lit 268443664) (nat_lit 27) (.node .leaf (nat_lit 268443680) (nat_lit 11) .leaf))
  (nat_lit 268443904) (nat_lit 27) (.node (.node .leaf (nat_lit 268444160) (nat_lit 19) .leaf)
  (nat_lit 268447744) (nat_lit 26) .leaf)) (nat_lit 268447760) (nat_lit 27) (.node (.node (.node
  .leaf (nat_lit 268448000) (nat_lit 27) .leaf) (nat_lit 269484032) (nat_lit 42) .leaf) (nat_lit
  269484033) (nat_lit 3) (.node (.node .leaf (nat_lit 269484034) (nat_lit 3) .leaf) (nat_lit
  269488128) (nat_lit 27) .leaf)))))) (nat_lit 269492224) (nat_lit 27) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 269492240) (nat_lit 27) .leaf) (nat_lit 269496320) (nat_lit
  27) (.node .leaf (nat_lit 269496336) (nat_lit 27) .leaf)) (nat_lit 270532608) (nat_lit 42)
  (.node (.node .leaf (nat_lit 270532609) (nat_lit 43) .leaf) (nat_lit 270536704) (nat_lit 43)
  .leaf)) (nat_lit 270540800) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 270544896) (nat_lit
  27) .leaf) (nat_lit 270544912) (nat_lit 27) .leaf) (nat_lit 270598144) (nat_lit 42) (.node
  (.node .leaf (nat_lit 270602240) (nat_lit 43) .leaf) (nat_lit 271585280) (nat_lit 43) .leaf)))
  (nat_lit 271589376) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 271650816) (nat_lit
  43) .leaf) (nat_lit 285212672) (nat_lit 50) (.node .leaf (nat_lit 285212688) (nat_lit 11)
  .leaf)) (nat_lit 285212928) (nat_lit 19) (.node (.node .leaf (nat_lit 285213184) (nat_lit 19)
  .leaf) (nat_lit 285213185) (nat_lit 19) .leaf)) (nat_lit 285213440) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 285213441) (nat_lit 19) .leaf) (nat_lit 285213442) (nat_lit 3) .leaf)
  (nat_lit 286326784) (nat_lit 35) (.node (.node .leaf (nat_lit 287440896) (nat_lit 35) .leaf)
  (nat_lit 301989888) (nat_lit 50) .leaf)))) (nat_lit 301989904) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 301990144) (nat_lit 51) .leaf) (nat_lit 301990400) (nat_lit 19)
  (.node .leaf (nat_lit 301990656) (nat_lit 19) .leaf)) (nat_lit 301990657) (nat_lit 19) (.node
  (.node .leaf (nat_lit 302055424) (nat_lit 50) .leaf) (nat_lit 302055680) (nat_lit 51) .leaf))
  (nat_lit 303169536) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 318767360) (nat_lit 51)
  .leaf) (nat_lit 318767616) (nat_lit 19) .leaf) (nat_lit 318767872) (nat_lit 19) (.node (.node
  .leaf (nat_lit 318832896) (nat_lit 51) .leaf) (nat_lit 318833152) (nat_lit 19) .leaf))) (nat_lit
  318898432) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 536870912) (nat_lit 57)
  .leaf) (nat_lit 536870913) (nat_lit 58) (.node .leaf (nat_lit 536870928) (nat_lit 58) .leaf))
  (nat_lit 536870929) (nat_lit 59) (.node (.node .leaf (nat_lit 536871168) (nat_lit 58) .leaf)
  (nat_lit 536871169) (nat_lit 59) .leaf)) (nat_lit 536871170) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 536871424) (nat_lit 18) .leaf) (nat_lit 536871425) (nat_lit 19) .leaf) (nat_lit
  536871426) (nat_lit 3) (.node (.node .leaf (nat_lit 536871680) (nat_lit 18) .leaf) (nat_lit
  536871681) (nat_lit 19) .leaf))))) (nat_lit 536871682) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 536875008) (nat_lit 58) .leaf) (nat_lit 536875024) (nat_lit 59)
  (.node .leaf (nat_lit 536875264) (nat_lit 59) .leaf)) (nat_lit 536875520) (nat_lit 19) (.node
  (.node .leaf (nat_lit 536875776) (nat_lit 19) .leaf) (nat_lit 536879104) (nat_lit 26) .leaf))
  (nat_lit 536879120) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 536879360) (nat_lit 27)
  .leaf) (nat_lit 536879616) (nat_lit 19) .leaf) (nat_lit 536883200) (nat_lit 26) (.node (.node
  .leaf (nat_lit 536883216) (nat_lit 27) .leaf) (nat_lit 536883456) (nat_lit 27) .leaf))) (nat_lit
  537919488) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 537919489) (nat_lit 59)
  .leaf) (nat_lit 537919744) (nat_lit 58) (.node .leaf (nat_lit 537919745) (nat_lit 59) .leaf))
  (nat_lit 537919746) (nat_lit 3) (.node (.node .leaf (nat_lit 537923584) (nat_lit 59) .leaf)
  (nat_lit 537923840) (nat_lit 59) .leaf)) (nat_lit 537927680) (nat_lit 27) (.node (.node (.node
  .leaf (nat_lit 537927696) (nat_lit 27) .leaf) (nat_lit 537927936) (nat_lit 27) .leaf) (nat_lit
  537931776) (nat_lit 27) (.node (.node .leaf (nat_lit 537931792) (nat_lit 27) .leaf) (nat_lit
  537932032) (nat_lit 27) .leaf)))) (nat_lit 538968064) (nat_lit 42) (.node (.node (.node (.node
  (.node .leaf (nat_lit 538968065) (nat_lit 43) .leaf) (nat_lit 538972160) (nat_lit 43) (.node
  .leaf (nat_lit 538976256) (nat_lit 27) .leaf)) (nat_lit 538980352) (nat_lit 27) (.node (.node
  .leaf (nat_lit 538980368) (nat_lit 27) .leaf) (nat_lit 540020736) (nat_lit 43) .leaf)) (nat_lit
  540024832) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 540028928) (nat_lit 27) .leaf)
  (nat_lit 540086272) (nat_lit 43) .leaf) (nat_lit 540090368) (nat_lit 27) (.node (.node .leaf
  (nat_lit 553648128) (nat_lit 58) .leaf) (nat_lit 553648144) (nat_lit 59) .leaf))) (nat_lit
  553648384) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 553648640) (nat_lit 19)
  .leaf) (nat_lit 553648641) (nat_lit 19) .leaf) (nat_lit 553648896) (nat_lit 19) (.node (.node
  .leaf (nat_lit 553648897) (nat_lit 19) .leaf) (nat_lit 553648898) (nat_lit 3) .leaf)) (nat_lit
  553652224) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 553652240) (nat_lit 59) .leaf)
  (nat_lit 553652480) (nat_lit 59) .leaf) (nat_lit 553652736) (nat_lit 19) (.node (.node .leaf
  (nat_lit 553652992) (nat_lit 19) .leaf) (nat_lit 554696704) (nat_lit 58) .leaf))))))) (nat_lit
  554696960) (nat_lit 59) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  554700800) (nat_lit 59) .leaf) (nat_lit 554701056) (nat_lit 59) (.node .leaf (nat_lit 555810816)
  (nat_lit 43) .leaf)) (nat_lit 555814912) (nat_lit 43) (.node (.node .leaf (nat_lit 556929024)
  (nat_lit 35) .leaf) (nat_lit 570425344) (nat_lit 50) .leaf)) (nat_lit 570425360) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 570425600) (nat_lit 51) .leaf) (nat_lit 570425856) (nat_lit
  19) .leaf) (nat_lit 570426112) (nat_lit 19) (.node (.node .leaf (nat_lit 570426113) (nat_lit 19)
  .leaf) (nat_lit 571539456) (nat_lit 51) .leaf))) (nat_lit 571539712) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 572653568) (nat_lit 35) .leaf) (nat_lit 587202816) (nat_lit 51)
  (.node .leaf (nat_lit 587203072) (nat_lit 19) .leaf)) (nat_lit 587203328) (nat_lit 19) (.node
  (.node .leaf (nat_lit 587268352) (nat_lit 51) .leaf) (nat_lit 587268608) (nat_lit 19) .leaf))
  (nat_lit 588382464) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 805306368) (nat_lit 57)
  .leaf) (nat_lit 805306624) (nat_lit 58) .leaf) (nat_lit 805306625) (nat_lit 59) (.node (.node
  .leaf (nat_lit 805306880) (nat_lit 18) .leaf) (nat_lit 805306881) (nat_lit 19) .leaf))))
  (nat_lit 805307137) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 805310464)
  (nat_lit 58) .leaf) (nat_lit 805310480) (nat_lit 59) (.node .leaf (nat_lit 805310720) (nat_lit
  59) .leaf)) (nat_lit 805310976) (nat_lit 19) (.node (.node .leaf (nat_lit 805311232) (nat_lit
  19) .leaf) (nat_lit 805314560) (nat_lit 26) .leaf)) (nat_lit 805314576) (nat_lit 27) (.node
  (.node (.node .leaf (nat_lit 805314816) (nat_lit 27) .leaf) (nat_lit 805315072) (nat_lit 19)
  .leaf) (nat_lit 805318672) (nat_lit 27) (.node (.node .leaf (nat_lit 805318912) (nat_lit 27)
  .leaf) (nat_lit 806354944) (nat_lit 58) .leaf))) (nat_lit 806355200) (nat_lit 58) (.node (.node
  (.node (.node .leaf (nat_lit 806355201) (nat_lit 59) .leaf) (nat_lit 806355456) (nat_lit 18)
  (.node .leaf (nat_lit 806355457) (nat_lit 19) .leaf)) (nat_lit 806359040) (nat_lit 59) (.node
  (.node .leaf (nat_lit 806359296) (nat_lit 59) .leaf) (nat_lit 806359552) (nat_lit 19) .leaf))
  (nat_lit 806363136) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 806363152) (nat_lit 27)
  .leaf) (nat_lit 806363392) (nat_lit 27) .leaf) (nat_lit 806363648) (nat_lit 19) (.node (.node
  .leaf (nat_lit 806367232) (nat_lit 27) .leaf) (nat_lit 806367248) (nat_lit 27) .leaf)))))
  (nat_lit 806367488) (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  807403520) (nat_lit 42) .leaf) (nat_lit 807403776) (nat_lit 42) (.node .leaf (nat_lit 807403777)
  (nat_lit 43) .leaf)) (nat_lit 807407616) (nat_lit 43) (.node (.node .leaf (nat_lit 807407872)
  (nat_lit 43) .leaf) (nat_lit 807411712) (nat_lit 27) .leaf)) (nat_lit 807411968) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 807415808) (nat_lit 27) .leaf) (nat_lit 807415824) (nat_lit
  27) .leaf) (nat_lit 807416064) (nat_lit 27) (.node (.node .leaf (nat_lit 808456192) (nat_lit 43)
  .leaf) (nat_lit 808460288) (nat_lit 27) .leaf))) (nat_lit 808464384) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 822083584) (nat_lit 58) .leaf) (nat_lit 822083840) (nat_lit 59)
  (.node .leaf (nat_lit 822084096) (nat_lit 19) .leaf)) (nat_lit 822084097) (nat_lit 19) (.node
  (.node .leaf (nat_lit 822084352) (nat_lit 19) .leaf) (nat_lit 822084353) (nat_lit 19) .leaf))
  (nat_lit 822087680) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 822087696) (nat_lit 59)
  .leaf) (nat_lit 822087936) (nat_lit 59) .leaf) (nat_lit 822088192) (nat_lit 19) (.node (.node
  .leaf (nat_lit 822088448) (nat_lit 19) .leaf) (nat_lit 822091776) (nat_lit 26) .leaf))))
  (nat_lit 822091792) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit 822092032)
  (nat_lit 27) .leaf) (nat_lit 822092288) (nat_lit 19) (.node .leaf (nat_lit 823132160) (nat_lit
  58) .leaf)) (nat_lit 823132416) (nat_lit 59) (.node (.node .leaf (nat_lit 823132672) (nat_lit
  19) .leaf) (nat_lit 823132673) (nat_lit 19) .leaf)) (nat_lit 823136256) (nat_lit 59) (.node
  (.node (.node .leaf (nat_lit 823136512) (nat_lit 59) .leaf) (nat_lit 823136768) (nat_lit 19)
  .leaf) (nat_lit 823140352) (nat_lit 27) (.node (.node .leaf (nat_lit 823140368) (nat_lit 27)
  .leaf) (nat_lit 823140608) (nat_lit 27) .leaf))) (nat_lit 823140864) (nat_lit 19) (.node (.node
  (.node (.node .leaf (nat_lit 824180736) (nat_lit 42) .leaf) (nat_lit 824180992) (nat_lit 43)
  .leaf) (nat_lit 824184832) (nat_lit 43) (.node (.node .leaf (nat_lit 824185088) (nat_lit 43)
  .leaf) (nat_lit 824188928) (nat_lit 27) .leaf)) (nat_lit 824189184) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 825298944) (nat_lit 43) .leaf) (nat_lit 825303040) (nat_lit 27) .leaf)
  (nat_lit 838860800) (nat_lit 50) (.node (.node .leaf (nat_lit 838861056) (nat_lit 51) .leaf)
  (nat_lit 838861312) (nat_lit 19) .leaf)))))) (nat_lit 838861568) (nat_lit 19) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 838861569) (nat_lit 19) .leaf) (nat_lit
  838864896) (nat_lit 50) (.node .leaf (nat_lit 838864912) (nat_lit 51) .leaf)) (nat_lit
  838865152) (nat_lit 51) (.node (.node .leaf (nat_lit 838865408) (nat_lit 19) .leaf) (nat_lit
  838865664) (nat_lit 19) .leaf)) (nat_lit 839909376) (nat_lit 50) (.node (.node (.node .leaf
  (nat_lit 839909632) (nat_lit 51) .leaf) (nat_lit 839909888) (nat_lit 19) .leaf) (nat_lit
  839913472) (nat_lit 51) (.node (.node .leaf (nat_lit 839913728) (nat_lit 51) .leaf) (nat_lit
  839913984) (nat_lit 19) .leaf))) (nat_lit 841023488) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 841023744) (nat_lit 43) .leaf) (nat_lit 841027584) (nat_lit 43) (.node .leaf
  (nat_lit 841027840) (nat_lit 43) .leaf)) (nat_lit 842141696) (nat_lit 35) (.node (.node .leaf
  (nat_lit 855638272) (nat_lit 51) .leaf) (nat_lit 855638528) (nat_lit 19) .leaf)) (nat_lit
  855638784) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 856752128) (nat_lit 51) .leaf)
  (nat_lit 856752384) (nat_lit 51) .leaf) (nat_lit 856752640) (nat_lit 19) (.node (.node .leaf
  (nat_lit 857866496) (nat_lit 35) .leaf) (nat_lit 1073746176) (nat_lit 59) .leaf)))) (nat_lit
  1074790400) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit 1074790656) (nat_lit
  58) .leaf) (nat_lit 1074794496) (nat_lit 59) (.node .leaf (nat_lit 1074794752) (nat_lit 59)
  .leaf)) (nat_lit 1074795008) (nat_lit 19) (.node (.node .leaf (nat_lit 1074798848) (nat_lit 27)
  .leaf) (nat_lit 1075843072) (nat_lit 43) .leaf)) (nat_lit 1075843328) (nat_lit 43) (.node (.node
  (.node .leaf (nat_lit 1075847424) (nat_lit 27) .leaf) (nat_lit 1090519040) (nat_lit 58) .leaf)
  (nat_lit 1090519296) (nat_lit 59) (.node (.node .leaf (nat_lit 1090523136) (nat_lit 58) .leaf)
  (nat_lit 1090523392) (nat_lit 59) .leaf))) (nat_lit 1090527488) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 1091567616) (nat_lit 58) .leaf) (nat_lit 1091567872) (nat_lit 59)
  (.node .leaf (nat_lit 1091568128) (nat_lit 19) .leaf)) (nat_lit 1091571712) (nat_lit 59) (.node
  (.node .leaf (nat_lit 1091571968) (nat_lit 59) .leaf) (nat_lit 1091572224) (nat_lit 19) .leaf))
  (nat_lit 1091572480) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 1091575808) (nat_lit 27)
  .leaf) (nat_lit 1091576064) (nat_lit 27) .leaf) (nat_lit 1091576320) (nat_lit 19) (.node (.node
  .leaf (nat_lit 1091580160) (nat_lit 27) .leaf) (nat_lit 1092616192) (nat_lit 42) .leaf)))))
  (nat_lit 1092616448) (nat_lit 43) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1092620288) (nat_lit 43) .leaf) (nat_lit 1092620544) (nat_lit 43) (.node .leaf (nat_lit
  1092620800) (nat_lit 19) .leaf)) (nat_lit 1092624384) (nat_lit 27) (.node (.node .leaf (nat_lit
  1092624640) (nat_lit 27) .leaf) (nat_lit 1092624896) (nat_lit 19) .leaf)) (nat_lit 1092628480)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1092628736) (nat_lit 27) .leaf) (nat_lit
  1093668864) (nat_lit 43) .leaf) (nat_lit 1093669120) (nat_lit 43) (.node (.node .leaf (nat_lit
  1093672960) (nat_lit 27) .leaf) (nat_lit 1093673216) (nat_lit 27) .leaf))) (nat_lit 1093677056)
  (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 1093677312) (nat_lit 27) .leaf) (nat_lit
  1107296512) (nat_lit 51) (.node .leaf (nat_lit 1107300608) (nat_lit 51) .leaf)) (nat_lit
  1108344832) (nat_lit 50) (.node (.node .leaf (nat_lit 1108345088) (nat_lit 51) .leaf) (nat_lit
  1108345344) (nat_lit 19) .leaf)) (nat_lit 1108345600) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 1108348928) (nat_lit 51) .leaf) (nat_lit 1108349184) (nat_lit 51) .leaf) (nat_lit
  1108349440) (nat_lit 19) (.node (.node .leaf (nat_lit 1108349696) (nat_lit 19) .leaf) (nat_lit
  1108353280) (nat_lit 27) .leaf)))) (nat_lit 1108353536) (nat_lit 19) (.node (.node (.node (.node
  (.node .leaf (nat_lit 1109393408) (nat_lit 42) .leaf) (nat_lit 1109393664) (nat_lit 43) (.node
  .leaf (nat_lit 1109393920) (nat_lit 19) .leaf)) (nat_lit 1109397504) (nat_lit 43) (.node (.node
  .leaf (nat_lit 1109397760) (nat_lit 43) .leaf) (nat_lit 1109398016) (nat_lit 19) .leaf))
  (nat_lit 1109401600) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1109401856) (nat_lit 27)
  .leaf) (nat_lit 1109402112) (nat_lit 19) .leaf) (nat_lit 1110511616) (nat_lit 43) (.node (.node
  .leaf (nat_lit 1110511872) (nat_lit 43) .leaf) (nat_lit 1110515712) (nat_lit 27) .leaf)))
  (nat_lit 1110515968) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 1125122304)
  (nat_lit 51) .leaf) (nat_lit 1125122560) (nat_lit 19) .leaf) (nat_lit 1125122816) (nat_lit 19)
  (.node (.node .leaf (nat_lit 1125126400) (nat_lit 51) .leaf) (nat_lit 1125126656) (nat_lit 19)
  .leaf)) (nat_lit 1125126912) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 1126236416)
  (nat_lit 43) .leaf) (nat_lit 1126236672) (nat_lit 19) .leaf) (nat_lit 1126240512) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1126240768) (nat_lit 19) .leaf) (nat_lit 1127354624) (nat_lit 35)
  .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ24 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914323419392)
  (nat_lit 41) .leaf) (nat_lit 75557863725914323419648) (nat_lit 41) .leaf) (nat_lit
  75557863725914323423232) (nat_lit 41) (.node (.node .leaf (nat_lit 75557863725914323423488)
  (nat_lit 41) .leaf) (nat_lit 75557863725914323423744) (nat_lit 42) .leaf)) (nat_lit
  75557863725914323427328) (nat_lit 41) (.node (.node (.node .leaf (nat_lit
  75557863725914323427584) (nat_lit 42) .leaf) (nat_lit 75557863725914323427840) (nat_lit 42)
  .leaf) (nat_lit 75557863725914324471808) (nat_lit 42) (.node (.node .leaf (nat_lit
  75557863725914324475904) (nat_lit 42) .leaf) (nat_lit 75557863725914324537344) (nat_lit 42)
  .leaf))) (nat_lit 75557863725914340196608) (nat_lit 42) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914340196864) (nat_lit 42) .leaf) (nat_lit 75557863725914340262144) (nat_lit
  42) .leaf) (nat_lit 75557863725914591854849) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914591854850) (nat_lit 43) .leaf) (nat_lit 75557863725914591854865) (nat_lit 43)
  .leaf)) (nat_lit 75557863725914591855105) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914591855106) (nat_lit 43) .leaf) (nat_lit 75557863725914591855361) (nat_lit 43)
  .leaf) (nat_lit 75557863725914591855362) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914591858704) (nat_lit 43) .leaf) (nat_lit 75557863725914591858705) (nat_lit 43)
  .leaf)))) (nat_lit 75557863725914591858944) (nat_lit 42) (.node (.node (.node (.node (.node
  .leaf (nat_lit 75557863725914591858945) (nat_lit 43) .leaf) (nat_lit 75557863725914591858960)
  (nat_lit 43) .leaf) (nat_lit 75557863725914591858961) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914591859200) (nat_lit 43) .leaf) (nat_lit 75557863725914591859201) (nat_lit 43)
  .leaf)) (nat_lit 75557863725914591859456) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914591859457) (nat_lit 43) .leaf) (nat_lit 75557863725914591862800) (nat_lit 43)
  .leaf) (nat_lit 75557863725914591862816) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914591863040) (nat_lit 43) .leaf) (nat_lit 75557863725914591863056) (nat_lit 43)
  .leaf))) (nat_lit 75557863725914591863296) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914591863552) (nat_lit 43) .leaf) (nat_lit 75557863725914591867136) (nat_lit
  43) .leaf) (nat_lit 75557863725914591867392) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914592903425) (nat_lit 43) .leaf) (nat_lit 75557863725914592903426) (nat_lit 43)
  .leaf)) (nat_lit 75557863725914592907264) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914592907265) (nat_lit 43) .leaf) (nat_lit 75557863725914592907520) (nat_lit 43)
  .leaf) (nat_lit 75557863725914592907521) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914592911360) (nat_lit 43) .leaf) (nat_lit 75557863725914592911376) (nat_lit 43)
  .leaf))))) (nat_lit 75557863725914592911616) (nat_lit 43) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 75557863725914592915456) (nat_lit 43) .leaf) (nat_lit
  75557863725914592915712) (nat_lit 43) .leaf) (nat_lit 75557863725914593959936) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725914593964032) (nat_lit 43) .leaf) (nat_lit
  75557863725914594021376) (nat_lit 43) .leaf)) (nat_lit 75557863725914594025472) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 75557863725914608632064) (nat_lit 43) .leaf) (nat_lit
  75557863725914608632080) (nat_lit 43) .leaf) (nat_lit 75557863725914608632320) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725914608632321) (nat_lit 43) .leaf) (nat_lit
  75557863725914608632576) (nat_lit 43) .leaf))) (nat_lit 75557863725914608632577) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 75557863725914608632578) (nat_lit 43) .leaf) (nat_lit
  75557863725914608636160) (nat_lit 43) .leaf) (nat_lit 75557863725914608636176) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725914608636416) (nat_lit 43) .leaf) (nat_lit
  75557863725914608636672) (nat_lit 43) .leaf)) (nat_lit 75557863725914609746176) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 75557863725914609750016) (nat_lit 43) .leaf) (nat_lit
  75557863725914609750272) (nat_lit 43) .leaf) (nat_lit 75557863725914610864128) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725914625409536) (nat_lit 43) .leaf) (nat_lit
  75557863725914625409792) (nat_lit 43) .leaf)))) (nat_lit 75557863725914625409793) (nat_lit 43)
  (.node (.node (.node (.node (.node .leaf (nat_lit 75557863725914625474816) (nat_lit 43) .leaf)
  (nat_lit 75557863725914625475072) (nat_lit 43) .leaf) (nat_lit 75557863725914626588928) (nat_lit
  43) (.node (.node .leaf (nat_lit 75557863725914642252288) (nat_lit 43) .leaf) (nat_lit
  75557863725914642252544) (nat_lit 43) .leaf)) (nat_lit 75557863725914642317824) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 75557863725914860290562) (nat_lit 43) .leaf) (nat_lit
  75557863725914860290818) (nat_lit 43) .leaf) (nat_lit 75557863725914860294417) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725914860294657) (nat_lit 43) .leaf) (nat_lit
  75557863725914860294913) (nat_lit 43) .leaf))) (nat_lit 75557863725914860298512) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 75557863725914860298752) (nat_lit 43) .leaf) (nat_lit
  75557863725914860299008) (nat_lit 43) .leaf) (nat_lit 75557863725914860302608) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725914860302848) (nat_lit 43) .leaf) (nat_lit
  75557863725914861339138) (nat_lit 43) .leaf)) (nat_lit 75557863725914861342977) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 75557863725914861343233) (nat_lit 43) .leaf) (nat_lit
  75557863725914861346832) (nat_lit 43) .leaf) (nat_lit 75557863725914861347072) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725914861347328) (nat_lit 43) .leaf) (nat_lit
  75557863725914861350928) (nat_lit 43) .leaf)))))) (nat_lit 75557863725914861351168) (nat_lit 43)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 75557863725914861351424)
  (nat_lit 43) .leaf) (nat_lit 75557863725914862391553) (nat_lit 43) .leaf) (nat_lit
  75557863725914862395392) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914862395648)
  (nat_lit 43) .leaf) (nat_lit 75557863725914862399488) (nat_lit 43) .leaf)) (nat_lit
  75557863725914862399504) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914862399744) (nat_lit 43) .leaf) (nat_lit 75557863725914877067777) (nat_lit 43)
  .leaf) (nat_lit 75557863725914877068033) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914877068034) (nat_lit 43) .leaf) (nat_lit 75557863725914877071632) (nat_lit 43)
  .leaf))) (nat_lit 75557863725914877071872) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914877072128) (nat_lit 43) .leaf) (nat_lit 75557863725914877075728) (nat_lit
  43) .leaf) (nat_lit 75557863725914877075968) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914877076224) (nat_lit 43) .leaf) (nat_lit 75557863725914878116353) (nat_lit 43)
  .leaf)) (nat_lit 75557863725914878120192) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914878120448) (nat_lit 43) .leaf) (nat_lit 75557863725914878120449) (nat_lit 43)
  .leaf) (nat_lit 75557863725914878124048) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914878124288) (nat_lit 43) .leaf) (nat_lit 75557863725914878124304) (nat_lit 43)
  .leaf)))) (nat_lit 75557863725914878124544) (nat_lit 43) (.node (.node (.node (.node (.node
  .leaf (nat_lit 75557863725914879234304) (nat_lit 43) .leaf) (nat_lit 75557863725914879238144)
  (nat_lit 43) .leaf) (nat_lit 75557863725914879238400) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914893844992) (nat_lit 43) .leaf) (nat_lit 75557863725914893845248) (nat_lit 43)
  .leaf)) (nat_lit 75557863725914893845249) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914893848848) (nat_lit 43) .leaf) (nat_lit 75557863725914893849088) (nat_lit 43)
  .leaf) (nat_lit 75557863725914893849344) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914894959104) (nat_lit 43) .leaf) (nat_lit 75557863725914894962944) (nat_lit 43)
  .leaf))) (nat_lit 75557863725914894963200) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914896077056) (nat_lit 43) .leaf) (nat_lit 75557863725914910687744) (nat_lit
  43) .leaf) (nat_lit 75557863725914910688000) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914911801856) (nat_lit 43) .leaf) (nat_lit 75557863725915146555905) (nat_lit 43)
  .leaf)) (nat_lit 75557863725915146556161) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725915146559760) (nat_lit 43) .leaf) (nat_lit 75557863725915146560000) (nat_lit 43)
  .leaf) (nat_lit 75557863725915146560256) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725915146563856) (nat_lit 43) .leaf) (nat_lit 75557863725915146564096) (nat_lit 43)
  .leaf))))) (nat_lit 75557863725915147604481) (nat_lit 43) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 75557863725915147608320) (nat_lit 43) .leaf) (nat_lit
  75557863725915147608576) (nat_lit 43) .leaf) (nat_lit 75557863725915147612176) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725915147612416) (nat_lit 43) .leaf) (nat_lit
  75557863725915147612672) (nat_lit 43) .leaf)) (nat_lit 75557863725915148722432) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 75557863725915148726272) (nat_lit 43) .leaf) (nat_lit
  75557863725915148726528) (nat_lit 43) .leaf) (nat_lit 75557863725915163329281) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725915163333120) (nat_lit 43) .leaf) (nat_lit
  75557863725915163333376) (nat_lit 43) .leaf))) (nat_lit 75557863725915163336976) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 75557863725915163337216) (nat_lit 43) .leaf) (nat_lit
  75557863725915163337472) (nat_lit 43) .leaf) (nat_lit 75557863725915164447232) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725915164451072) (nat_lit 43) .leaf) (nat_lit
  75557863725915164451328) (nat_lit 43) .leaf)) (nat_lit 75557863725915165565184) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 75557863725915180172032) (nat_lit 43) .leaf) (nat_lit
  75557863725915180175872) (nat_lit 43) .leaf) (nat_lit 75557863725915180176128) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725915181289984) (nat_lit 43) .leaf) (nat_lit
  75557863725915432821248) (nat_lit 43) .leaf)))) (nat_lit 75557863725915432821504) (nat_lit 43)
  (.node (.node (.node (.node (.node .leaf (nat_lit 75557863725915432825344) (nat_lit 43) .leaf)
  (nat_lit 75557863725915433935360) (nat_lit 43) .leaf) (nat_lit 75557863725915433939200) (nat_lit
  43) (.node (.node .leaf (nat_lit 75557863725915433939456) (nat_lit 43) .leaf) (nat_lit
  75557863725915449660160) (nat_lit 43) .leaf)) (nat_lit 75557863725915449664000) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 75557863725915449664256) (nat_lit 43) .leaf) (nat_lit
  75557863725915450778112) (nat_lit 43) .leaf) (nat_lit 151115727451828933173760) (nat_lit 43)
  (.node (.node .leaf (nat_lit 151115727451829201539842) (nat_lit 43) .leaf) (nat_lit
  151115727451829201543697) (nat_lit 43) .leaf))) (nat_lit 151115727451829201543937) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 151115727451829201548032) (nat_lit 43) .leaf)
  (nat_lit 151115727451829202661888) (nat_lit 43) .leaf) (nat_lit 151115727451829218382593)
  (nat_lit 43) (.node (.node .leaf (nat_lit 151115727451829218386688) (nat_lit 43) .leaf) (nat_lit
  151115727451829219500544) (nat_lit 43) .leaf)) (nat_lit 151115727451829235225344) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 151115727451829487870721) (nat_lit 43) .leaf) (nat_lit
  151115727451829487874576) (nat_lit 43) .leaf) (nat_lit 151115727451829487874816) (nat_lit 43)
  (.node (.node .leaf (nat_lit 151115727451829504713472) (nat_lit 43) .leaf) (nat_lit
  151115727451829774201600) (nat_lit 43) .leaf)))))))
theorem hP24 : tP24.all (stepPk (nat_lit 38430716820228232) (nat_lit 511) As24 tP24) = true :=
  by decide +kernel
theorem hQ24 : tQ24.all (stepQk (nat_lit 38430716820228232) (nat_lit 8947848) (nat_lit 56) Et24
  tP24 tQ24) = true :=
  by decide +kernel
theorem class24 : PoleClass 3 5 A24 E24 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V24 (nat_lit 56) tP24 tQ24 p l :=
  poleClass_of_checks F24 (As := As24) (nz := (nat_lit 511)) (Es := Es24)
    (Et := Et24) (C := C24) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP24 hQ24 (by decide +kernel)
theorem codes24 : codesOk 3 5 (nat_lit 27) A24 E24 tE24 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 24. -/
def tL24 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 2) (.node (.node .leaf (nat_lit
  69908) (nat_lit 2) .leaf) (nat_lit 69921) (nat_lit 3) .leaf)) (nat_lit 69922) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 69923) (nat_lit 2) .leaf) (nat_lit 69937) (nat_lit 2) .leaf)
  (nat_lit 69938) (nat_lit 2) (.node .leaf (nat_lit 69953) (nat_lit 2) .leaf))) (nat_lit 70161)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 70162) (nat_lit 2) .leaf) (nat_lit 70163)
  (nat_lit 2) .leaf) (nat_lit 70177) (nat_lit 2) (.node .leaf (nat_lit 70178) (nat_lit 2) .leaf))
  (nat_lit 70193) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 70417) (nat_lit 2) .leaf)
  (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit 74002) (nat_lit 1) (.node .leaf (nat_lit 74003)
  (nat_lit 1) .leaf)))) (nat_lit 74017) (nat_lit 1) (.node (.node (.node (.node (.node .leaf
  (nat_lit 74018) (nat_lit 1) .leaf) (nat_lit 74033) (nat_lit 1) .leaf) (nat_lit 74257) (nat_lit
  2) (.node (.node .leaf (nat_lit 78097) (nat_lit 2) .leaf) (nat_lit 135441) (nat_lit 3) .leaf))
  (nat_lit 135442) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 135443) (nat_lit 1) .leaf)
  (nat_lit 135457) (nat_lit 2) .leaf) (nat_lit 135458) (nat_lit 2) (.node .leaf (nat_lit 135473)
  (nat_lit 2) .leaf))) (nat_lit 135697) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit
  135698) (nat_lit 1) .leaf) (nat_lit 135713) (nat_lit 2) .leaf) (nat_lit 139537) (nat_lit 0)
  (.node .leaf (nat_lit 139538) (nat_lit 0) .leaf)) (nat_lit 139539) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 143633) (nat_lit 0) .leaf) (nat_lit 143634) (nat_lit 0) .leaf) (nat_lit
  200977) (nat_lit 2) (.node .leaf (nat_lit 200978) (nat_lit 1) .leaf))))) (nat_lit 1118481)
  (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118482) (nat_lit 3) .leaf)
  (nat_lit 1118483) (nat_lit 3) .leaf) (nat_lit 1118484) (nat_lit 2) (.node (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf) (nat_lit 1118498) (nat_lit 3) .leaf)) (nat_lit 1118513) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3)
  .leaf) (nat_lit 1118753) (nat_lit 3) (.node .leaf (nat_lit 1118993) (nat_lit 3) .leaf)))
  (nat_lit 1122577) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1122578) (nat_lit 3)
  .leaf) (nat_lit 1122579) (nat_lit 2) .leaf) (nat_lit 1122593) (nat_lit 3) (.node .leaf (nat_lit
  1122833) (nat_lit 3) .leaf)) (nat_lit 1126673) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  1184017) (nat_lit 3) .leaf) (nat_lit 1184018) (nat_lit 3) .leaf) (nat_lit 1184019) (nat_lit 2)
  (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf)))) (nat_lit 1184273) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1188113) (nat_lit 3) .leaf) (nat_lit 1188114) (nat_lit 1)
  .leaf) (nat_lit 1249553) (nat_lit 3) (.node .leaf (nat_lit 1249554) (nat_lit 2) .leaf)) (nat_lit
  2167057) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2167058) (nat_lit 3) .leaf) (nat_lit
  2167059) (nat_lit 3) .leaf) (nat_lit 2167073) (nat_lit 3) (.node .leaf (nat_lit 2167074)
  (nat_lit 3) .leaf))) (nat_lit 2167089) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  2167313) (nat_lit 3) .leaf) (nat_lit 2167329) (nat_lit 3) .leaf) (nat_lit 2171154) (nat_lit 3)
  (.node .leaf (nat_lit 2232593) (nat_lit 3) .leaf)) (nat_lit 2232594) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 2232609) (nat_lit 3) .leaf) (nat_lit 2236689) (nat_lit 3) .leaf) (nat_lit
  2236690) (nat_lit 3) (.node .leaf (nat_lit 2298129) (nat_lit 3) .leaf))))))
theorem labs24 : tL24.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V24
  (nat_lit 56) tP24 tQ24 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 24 with their checks. -/
noncomputable def cert24 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 27), A24, E24, tE24, tL24, _, class24, codes24, labs24⟩

/-- The orders for the states without numerators. -/
def tP25 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3) (nat_lit
  1) .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf)
  (nat_lit 4096) (nat_lit 25) (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf))) (nat_lit 4098)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4099) (nat_lit 2) .leaf) (nat_lit 4112) (nat_lit
  10) (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf)) (nat_lit 8192) (nat_lit 25) (.node (.node
  .leaf (nat_lit 8193) (nat_lit 26) .leaf) (nat_lit 8208) (nat_lit 26) (.node .leaf (nat_lit 8224)
  (nat_lit 10) .leaf)))) (nat_lit 8448) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit
  8464) (nat_lit 26) .leaf) (nat_lit 8704) (nat_lit 18) (.node .leaf (nat_lit 12288) (nat_lit 25)
  .leaf)) (nat_lit 12304) (nat_lit 26) (.node (.node .leaf (nat_lit 12544) (nat_lit 26) .leaf)
  (nat_lit 12560) (nat_lit 26) (.node .leaf (nat_lit 12576) (nat_lit 10) .leaf))) (nat_lit 12816)
  (nat_lit 18) (.node (.node (.node .leaf (nat_lit 16656) (nat_lit 26) .leaf) (nat_lit 1048576)
  (nat_lit 41) (.node .leaf (nat_lit 1048577) (nat_lit 2) .leaf)) (nat_lit 1048592) (nat_lit 10)
  (.node (.node .leaf (nat_lit 1052704) (nat_lit 10) .leaf) (nat_lit 1114112) (nat_lit 34) (.node
  .leaf (nat_lit 2097152) (nat_lit 41) .leaf))))) (nat_lit 2097168) (nat_lit 42) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf) (nat_lit 3145744)
  (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit 49) (.node .leaf (nat_lit 16777217) (nat_lit 2)
  .leaf)) (nat_lit 16777472) (nat_lit 18) (.node (.node .leaf (nat_lit 16781824) (nat_lit 18)
  .leaf) (nat_lit 16842752) (nat_lit 34) (.node .leaf (nat_lit 33554432) (nat_lit 49) .leaf)))
  (nat_lit 33554688) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 33619968) (nat_lit 50)
  .leaf) (nat_lit 50331904) (nat_lit 50) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf))
  (nat_lit 268435457) (nat_lit 2) (.node (.node .leaf (nat_lit 268435458) (nat_lit 2) .leaf)
  (nat_lit 268435459) (nat_lit 2) (.node .leaf (nat_lit 268439552) (nat_lit 26) .leaf)))) (nat_lit
  268439553) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 268439554) (nat_lit 3) .leaf)
  (nat_lit 268439555) (nat_lit 3) (.node .leaf (nat_lit 268443648) (nat_lit 26) .leaf)) (nat_lit
  268443649) (nat_lit 27) (.node (.node .leaf (nat_lit 268443664) (nat_lit 26) .leaf) (nat_lit
  268443904) (nat_lit 26) (.node .leaf (nat_lit 268443920) (nat_lit 26) .leaf))) (nat_lit
  268447744) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 268447745) (nat_lit 27) .leaf)
  (nat_lit 268447760) (nat_lit 26) (.node .leaf (nat_lit 268447776) (nat_lit 10) .leaf)) (nat_lit
  268448000) (nat_lit 26) (.node (.node .leaf (nat_lit 268448016) (nat_lit 26) .leaf) (nat_lit
  268448032) (nat_lit 10) (.node .leaf (nat_lit 268448256) (nat_lit 18) .leaf)))))) (nat_lit
  268448272) (nat_lit 18) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  268452112) (nat_lit 26) .leaf) (nat_lit 268452128) (nat_lit 10) .leaf) (nat_lit 268452368)
  (nat_lit 18) (.node .leaf (nat_lit 269484032) (nat_lit 42) .leaf)) (nat_lit 269484033) (nat_lit
  3) (.node (.node .leaf (nat_lit 269488144) (nat_lit 11) .leaf) (nat_lit 269492256) (nat_lit 11)
  (.node .leaf (nat_lit 270532608) (nat_lit 42) .leaf))) (nat_lit 270532609) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 270532624) (nat_lit 42) .leaf) (nat_lit 270536736) (nat_lit 11)
  (.node .leaf (nat_lit 270598144) (nat_lit 42) .leaf)) (nat_lit 270598160) (nat_lit 42) (.node
  (.node .leaf (nat_lit 271581200) (nat_lit 42) .leaf) (nat_lit 271581216) (nat_lit 10) (.node
  .leaf (nat_lit 271646736) (nat_lit 42) .leaf)))) (nat_lit 285212672) (nat_lit 50) (.node (.node
  (.node (.node .leaf (nat_lit 285212673) (nat_lit 3) .leaf) (nat_lit 285217024) (nat_lit 19)
  (.node .leaf (nat_lit 285221376) (nat_lit 19) .leaf)) (nat_lit 286326784) (nat_lit 35) (.node
  (.node .leaf (nat_lit 301989888) (nat_lit 50) .leaf) (nat_lit 301989889) (nat_lit 51) (.node
  .leaf (nat_lit 301990144) (nat_lit 50) .leaf))) (nat_lit 301994496) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 302055424) (nat_lit 50) .leaf) (nat_lit 302055680) (nat_lit 50) (.node
  .leaf (nat_lit 318767360) (nat_lit 50) .leaf)) (nat_lit 318767616) (nat_lit 18) (.node (.node
  .leaf (nat_lit 318832896) (nat_lit 50) .leaf) (nat_lit 536870912) (nat_lit 57) (.node .leaf
  (nat_lit 536870913) (nat_lit 58) .leaf))))) (nat_lit 536875008) (nat_lit 58) (.node (.node
  (.node (.node (.node .leaf (nat_lit 536875009) (nat_lit 59) .leaf) (nat_lit 536879104) (nat_lit
  26) (.node .leaf (nat_lit 536879105) (nat_lit 27) .leaf)) (nat_lit 536883200) (nat_lit 26)
  (.node (.node .leaf (nat_lit 536883201) (nat_lit 27) .leaf) (nat_lit 536883216) (nat_lit 26)
  (.node .leaf (nat_lit 536883456) (nat_lit 26) .leaf))) (nat_lit 536883472) (nat_lit 26) (.node
  (.node (.node .leaf (nat_lit 536887568) (nat_lit 26) .leaf) (nat_lit 536887584) (nat_lit 10)
  (.node .leaf (nat_lit 536887824) (nat_lit 18) .leaf)) (nat_lit 536887840) (nat_lit 10) (.node
  (.node .leaf (nat_lit 537919488) (nat_lit 58) .leaf) (nat_lit 537919489) (nat_lit 59) (.node
  .leaf (nat_lit 537923584) (nat_lit 58) .leaf)))) (nat_lit 537923585) (nat_lit 59) (.node (.node
  (.node (.node .leaf (nat_lit 537927696) (nat_lit 27) .leaf) (nat_lit 537931808) (nat_lit 11)
  (.node .leaf (nat_lit 537932064) (nat_lit 11) .leaf)) (nat_lit 537936176) (nat_lit 11) (.node
  (.node .leaf (nat_lit 538968064) (nat_lit 42) .leaf) (nat_lit 538968065) (nat_lit 43) (.node
  .leaf (nat_lit 538972176) (nat_lit 43) .leaf))) (nat_lit 538976288) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 538980400) (nat_lit 11) .leaf) (nat_lit 540016656) (nat_lit 42) (.node
  .leaf (nat_lit 540020768) (nat_lit 11) .leaf)) (nat_lit 540024880) (nat_lit 11) (.node (.node
  .leaf (nat_lit 540082176) (nat_lit 42) .leaf) (nat_lit 540082192) (nat_lit 42) (.node .leaf
  (nat_lit 540086304) (nat_lit 11) .leaf))))))) (nat_lit 553648128) (nat_lit 58) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 553648129) (nat_lit 59) .leaf) (nat_lit
  553652224) (nat_lit 58) .leaf) (nat_lit 553652225) (nat_lit 59) (.node .leaf (nat_lit 553656576)
  (nat_lit 27) .leaf)) (nat_lit 553660928) (nat_lit 19) (.node (.node .leaf (nat_lit 553660944)
  (nat_lit 19) .leaf) (nat_lit 553665296) (nat_lit 19) (.node .leaf (nat_lit 554696704) (nat_lit
  58) .leaf))) (nat_lit 554700800) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 554705168)
  (nat_lit 27) .leaf) (nat_lit 555810816) (nat_lit 43) (.node .leaf (nat_lit 555814928) (nat_lit
  43) .leaf)) (nat_lit 556924944) (nat_lit 35) (.node (.node .leaf (nat_lit 570425344) (nat_lit
  50) .leaf) (nat_lit 570425345) (nat_lit 51) (.node .leaf (nat_lit 570429696) (nat_lit 51)
  .leaf)))) (nat_lit 570434048) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 570438400)
  (nat_lit 19) .leaf) (nat_lit 571539456) (nat_lit 51) (.node .leaf (nat_lit 571543808) (nat_lit
  51) .leaf)) (nat_lit 572653568) (nat_lit 35) (.node (.node .leaf (nat_lit 587202816) (nat_lit
  50) .leaf) (nat_lit 587207168) (nat_lit 19) (.node .leaf (nat_lit 587211520) (nat_lit 19)
  .leaf))) (nat_lit 587268096) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 587268352)
  (nat_lit 50) .leaf) (nat_lit 587272704) (nat_lit 19) (.node .leaf (nat_lit 588382464) (nat_lit
  35) .leaf)) (nat_lit 805306368) (nat_lit 57) (.node (.node .leaf (nat_lit 805310464) (nat_lit
  58) .leaf) (nat_lit 805310465) (nat_lit 59) (.node .leaf (nat_lit 805314560) (nat_lit 26)
  .leaf))))) (nat_lit 805314561) (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 805318656) (nat_lit 26) .leaf) (nat_lit 805318657) (nat_lit 27) .leaf) (nat_lit
  805323024) (nat_lit 26) (.node .leaf (nat_lit 806354944) (nat_lit 58) .leaf)) (nat_lit
  806359040) (nat_lit 58) (.node (.node .leaf (nat_lit 806359041) (nat_lit 59) .leaf) (nat_lit
  806363136) (nat_lit 26) (.node .leaf (nat_lit 806363137) (nat_lit 27) .leaf))) (nat_lit
  806367248) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 806371616) (nat_lit 11) .leaf)
  (nat_lit 807403520) (nat_lit 42) (.node .leaf (nat_lit 807407616) (nat_lit 42) .leaf)) (nat_lit
  807407617) (nat_lit 43) (.node (.node .leaf (nat_lit 807411728) (nat_lit 27) .leaf) (nat_lit
  807415840) (nat_lit 11) (.node .leaf (nat_lit 807420208) (nat_lit 11) .leaf)))) (nat_lit
  808452096) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 808456208) (nat_lit 43)
  .leaf) (nat_lit 808460320) (nat_lit 11) (.node .leaf (nat_lit 808464432) (nat_lit 11) .leaf))
  (nat_lit 822083584) (nat_lit 58) (.node (.node .leaf (nat_lit 822087680) (nat_lit 58) .leaf)
  (nat_lit 822087681) (nat_lit 59) (.node .leaf (nat_lit 822091776) (nat_lit 26) .leaf))) (nat_lit
  822091777) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 822096128) (nat_lit 27) .leaf)
  (nat_lit 822100496) (nat_lit 19) (.node .leaf (nat_lit 823132160) (nat_lit 58) .leaf)) (nat_lit
  823136256) (nat_lit 58) (.node (.node .leaf (nat_lit 823136257) (nat_lit 59) .leaf) (nat_lit
  823140352) (nat_lit 26) (.node .leaf (nat_lit 823140353) (nat_lit 27) .leaf)))))) (nat_lit
  823144720) (nat_lit 27) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  823149088) (nat_lit 11) .leaf) (nat_lit 824180736) (nat_lit 42) .leaf) (nat_lit 824184832)
  (nat_lit 42) (.node .leaf (nat_lit 824188944) (nat_lit 27) .leaf)) (nat_lit 824193312) (nat_lit
  11) (.node (.node .leaf (nat_lit 825294848) (nat_lit 43) .leaf) (nat_lit 825298960) (nat_lit 43)
  (.node .leaf (nat_lit 825303072) (nat_lit 11) .leaf))) (nat_lit 838860800) (nat_lit 50) (.node
  (.node (.node .leaf (nat_lit 838864896) (nat_lit 50) .leaf) (nat_lit 838864897) (nat_lit 51)
  (.node .leaf (nat_lit 838869248) (nat_lit 27) .leaf)) (nat_lit 838873600) (nat_lit 19) (.node
  (.node .leaf (nat_lit 838877968) (nat_lit 19) .leaf) (nat_lit 839909376) (nat_lit 50) (.node
  .leaf (nat_lit 839913472) (nat_lit 50) .leaf)))) (nat_lit 839917824) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 839922192) (nat_lit 19) .leaf) (nat_lit 841023488) (nat_lit 43)
  (.node .leaf (nat_lit 841027584) (nat_lit 43) .leaf)) (nat_lit 841031952) (nat_lit 27) (.node
  (.node .leaf (nat_lit 842137600) (nat_lit 35) .leaf) (nat_lit 842141712) (nat_lit 35) (.node
  .leaf (nat_lit 855638016) (nat_lit 50) .leaf))) (nat_lit 855642368) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 855646720) (nat_lit 19) .leaf) (nat_lit 855651072) (nat_lit 19) (.node
  .leaf (nat_lit 856752128) (nat_lit 51) .leaf)) (nat_lit 856756480) (nat_lit 51) (.node (.node
  .leaf (nat_lit 856760832) (nat_lit 19) .leaf) (nat_lit 857866240) (nat_lit 35) (.node .leaf
  (nat_lit 857870592) (nat_lit 35) .leaf))))) (nat_lit 1091571712) (nat_lit 58) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1091575808) (nat_lit 26) .leaf) (nat_lit 1091579904)
  (nat_lit 26) (.node .leaf (nat_lit 1091584272) (nat_lit 27) .leaf)) (nat_lit 1092620288)
  (nat_lit 42) (.node (.node .leaf (nat_lit 1092624384) (nat_lit 26) .leaf) (nat_lit 1092628496)
  (nat_lit 27) (.node .leaf (nat_lit 1092632864) (nat_lit 11) .leaf))) (nat_lit 1093668864)
  (nat_lit 42) (.node (.node (.node .leaf (nat_lit 1093672976) (nat_lit 27) .leaf) (nat_lit
  1093677088) (nat_lit 11) (.node .leaf (nat_lit 1093681456) (nat_lit 11) .leaf)) (nat_lit
  1108348928) (nat_lit 50) (.node (.node .leaf (nat_lit 1108353024) (nat_lit 26) .leaf) (nat_lit
  1108357376) (nat_lit 27) (.node .leaf (nat_lit 1108361744) (nat_lit 19) .leaf)))) (nat_lit
  1109397504) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 1109401600) (nat_lit 26)
  .leaf) (nat_lit 1109405968) (nat_lit 27) (.node .leaf (nat_lit 1109410336) (nat_lit 11) .leaf))
  (nat_lit 1110511616) (nat_lit 43) (.node (.node .leaf (nat_lit 1110515728) (nat_lit 27) .leaf)
  (nat_lit 1110520096) (nat_lit 11) (.node .leaf (nat_lit 1125126144) (nat_lit 50) .leaf)))
  (nat_lit 1125130496) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1125134848) (nat_lit 19)
  .leaf) (nat_lit 1125139216) (nat_lit 19) (.node .leaf (nat_lit 1126240256) (nat_lit 43) .leaf))
  (nat_lit 1126244608) (nat_lit 27) (.node (.node .leaf (nat_lit 1126248976) (nat_lit 19) .leaf)
  (nat_lit 1127354368) (nat_lit 35) (.node .leaf (nat_lit 1127358736) (nat_lit 27) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ25 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914323419138) (nat_lit 41)
  .leaf) (nat_lit 75557863725914323419139) (nat_lit 41) (.node .leaf (nat_lit
  75557863725914323423234) (nat_lit 42) .leaf)) (nat_lit 75557863725914323423235) (nat_lit 42)
  (.node (.node .leaf (nat_lit 75557863725914591854594) (nat_lit 42) .leaf) (nat_lit
  75557863725914591854595) (nat_lit 42) .leaf)) (nat_lit 75557863725914591858690) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 75557863725914591858691) (nat_lit 43) .leaf) (nat_lit
  75557863725914591867424) (nat_lit 42) (.node .leaf (nat_lit 75557863725914592907281) (nat_lit
  43) .leaf)) (nat_lit 75557863725914592911648) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914608640528) (nat_lit 43) .leaf) (nat_lit 75557863725914609750288) (nat_lit 43)
  .leaf))) (nat_lit 75557863725914860302609) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914861346833) (nat_lit 43) .leaf) (nat_lit 75557863725914861351200) (nat_lit
  43) (.node .leaf (nat_lit 75557863725914862391313) (nat_lit 43) .leaf)) (nat_lit
  75557863725914862395424) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914877075713)
  (nat_lit 43) .leaf) (nat_lit 75557863725914877080080) (nat_lit 43) .leaf)) (nat_lit
  75557863725914878119937) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914878124304) (nat_lit 43) .leaf) (nat_lit 75557863725914878124305) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914878128672) (nat_lit 43) .leaf)) (nat_lit
  75557863725914879234064) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914879238432)
  (nat_lit 43) .leaf) (nat_lit 75557863725914893848833) (nat_lit 43) .leaf)))) (nat_lit
  75557863725914893853184) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914894962944) (nat_lit 43) .leaf) (nat_lit 75557863725914894967312) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915146563857) (nat_lit 43) .leaf)) (nat_lit
  75557863725915146568224) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915147608081)
  (nat_lit 43) .leaf) (nat_lit 75557863725915147612448) (nat_lit 43) .leaf)) (nat_lit
  75557863725915147616816) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725915148722208) (nat_lit 43) .leaf) (nat_lit 75557863725915148726576) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915163336961) (nat_lit 43) .leaf)) (nat_lit
  75557863725915163341328) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915163345696)
  (nat_lit 43) .leaf) (nat_lit 75557863725915164451088) (nat_lit 43) .leaf))) (nat_lit
  75557863725915164455456) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  75557863725915165565216) (nat_lit 43) .leaf) (nat_lit 75557863725915180179968) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915180184336) (nat_lit 43) .leaf)) (nat_lit
  75557863725915181294096) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915432829472)
  (nat_lit 43) .leaf) (nat_lit 75557863725915433939232) (nat_lit 43) .leaf)) (nat_lit
  75557863725915433943600) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725915449668112) (nat_lit 43) .leaf) (nat_lit 75557863725915449672480) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915450782240) (nat_lit 43) .leaf)) (nat_lit
  151115727451828915277827) (nat_lit 43) (.node (.node .leaf (nat_lit 151115727451829487874593)
  (nat_lit 43) .leaf) (nat_lit 151115727451829774205744) (nat_lit 43) .leaf)))))
theorem hP25 : tP25.all (stepPk (nat_lit 38430716820228232) (nat_lit 511) As25 tP25) = true :=
  by decide +kernel
theorem hQ25 : tQ25.all (stepQk (nat_lit 38430716820228232) (nat_lit 8947848) (nat_lit 56) Et25
  tP25 tQ25) = true :=
  by decide +kernel
theorem class25 : PoleClass 3 5 A25 E25 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V25 (nat_lit 56) tP25 tQ25 p l :=
  poleClass_of_checks F25 (As := As25) (nz := (nat_lit 511)) (Es := Es25)
    (Et := Et25) (C := C25) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP25 hQ25 (by decide +kernel)
theorem codes25 : codesOk 3 5 (nat_lit 28) A25 E25 tE25 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 25. -/
def tL25 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 2) (.node .leaf (nat_lit 69907) (nat_lit 2) .leaf)) (nat_lit 69921) (nat_lit 2)
  (.node (.node .leaf (nat_lit 69922) (nat_lit 2) .leaf) (nat_lit 69937) (nat_lit 2) .leaf))
  (nat_lit 70161) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 70162) (nat_lit 2) .leaf)
  (nat_lit 70163) (nat_lit 2) (.node .leaf (nat_lit 70177) (nat_lit 2) .leaf)) (nat_lit 70178)
  (nat_lit 2) (.node (.node .leaf (nat_lit 70417) (nat_lit 1) .leaf) (nat_lit 70418) (nat_lit 1)
  .leaf))) (nat_lit 70433) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 70673) (nat_lit
  1) .leaf) (nat_lit 74001) (nat_lit 3) (.node .leaf (nat_lit 74002) (nat_lit 2) .leaf)) (nat_lit
  74003) (nat_lit 2) (.node (.node .leaf (nat_lit 74017) (nat_lit 2) .leaf) (nat_lit 74018)
  (nat_lit 2) .leaf)) (nat_lit 74257) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 74258)
  (nat_lit 1) .leaf) (nat_lit 74273) (nat_lit 1) .leaf) (nat_lit 74513) (nat_lit 1) (.node (.node
  .leaf (nat_lit 78097) (nat_lit 2) .leaf) (nat_lit 135441) (nat_lit 3) .leaf)))) (nat_lit 135442)
  (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 135443) (nat_lit 2) .leaf)
  (nat_lit 135457) (nat_lit 2) (.node .leaf (nat_lit 135697) (nat_lit 1) .leaf)) (nat_lit 135698)
  (nat_lit 1) (.node (.node .leaf (nat_lit 135953) (nat_lit 1) .leaf) (nat_lit 139537) (nat_lit 0)
  .leaf)) (nat_lit 139538) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 200977) (nat_lit 2)
  .leaf) (nat_lit 1118481) (nat_lit 3) (.node .leaf (nat_lit 1118482) (nat_lit 3) .leaf)) (nat_lit
  1118483) (nat_lit 2) (.node (.node .leaf (nat_lit 1118497) (nat_lit 3) .leaf) (nat_lit 1118737)
  (nat_lit 3) .leaf))) (nat_lit 1118993) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  1118994) (nat_lit 2) .leaf) (nat_lit 1119009) (nat_lit 2) (.node .leaf (nat_lit 1119249)
  (nat_lit 1) .leaf)) (nat_lit 1122577) (nat_lit 3) (.node (.node .leaf (nat_lit 1122593) (nat_lit
  3) .leaf) (nat_lit 1122833) (nat_lit 3) .leaf)) (nat_lit 1184017) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf) (nat_lit 1188113) (nat_lit 3) .leaf) (nat_lit
  2167057) (nat_lit 3) (.node (.node .leaf (nat_lit 2167313) (nat_lit 3) .leaf) (nat_lit 2167825)
  (nat_lit 3) .leaf)))))
theorem labs25 : tL25.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V25
  (nat_lit 56) tP25 tQ25 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 25 with their checks. -/
noncomputable def cert25 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 28), A25, E25, tE25, tL25, _, class25, codes25, labs25⟩

/-- The orders for the states without numerators. -/
def tP26 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 256) (nat_lit 17) (.node
  (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097) (nat_lit 2) (.node .leaf (nat_lit
  4098) (nat_lit 2) .leaf))) (nat_lit 4112) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 4128)
  (nat_lit 10) .leaf) (nat_lit 4352) (nat_lit 18) (.node .leaf (nat_lit 4608) (nat_lit 18) .leaf))
  (nat_lit 8192) (nat_lit 25) (.node (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf) (nat_lit
  8194) (nat_lit 2) (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf)))) (nat_lit 8209) (nat_lit 26)
  (.node (.node (.node (.node .leaf (nat_lit 8224) (nat_lit 10) .leaf) (nat_lit 8448) (nat_lit 26)
  (.node .leaf (nat_lit 8449) (nat_lit 26) .leaf)) (nat_lit 8464) (nat_lit 26) (.node (.node .leaf
  (nat_lit 8465) (nat_lit 26) .leaf) (nat_lit 8704) (nat_lit 18) (.node .leaf (nat_lit 12561)
  (nat_lit 26) .leaf))) (nat_lit 12562) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 12577)
  (nat_lit 10) .leaf) (nat_lit 12817) (nat_lit 18) (.node .leaf (nat_lit 65536) (nat_lit 33)
  .leaf)) (nat_lit 65537) (nat_lit 2) (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf)
  (nat_lit 65792) (nat_lit 18) (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf))))) (nat_lit
  69633) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 69634) (nat_lit 3) .leaf)
  (nat_lit 69648) (nat_lit 11) (.node .leaf (nat_lit 69664) (nat_lit 11) .leaf)) (nat_lit 69888)
  (nat_lit 19) (.node (.node .leaf (nat_lit 70144) (nat_lit 19) .leaf) (nat_lit 73728) (nat_lit
  26) (.node .leaf (nat_lit 73729) (nat_lit 27) .leaf))) (nat_lit 73730) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 73744) (nat_lit 27) .leaf) (nat_lit 73745) (nat_lit 27) (.node .leaf
  (nat_lit 73760) (nat_lit 11) .leaf)) (nat_lit 73984) (nat_lit 27) (.node (.node .leaf (nat_lit
  73985) (nat_lit 27) .leaf) (nat_lit 74000) (nat_lit 27) (.node .leaf (nat_lit 74001) (nat_lit
  27) .leaf)))) (nat_lit 74240) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 78097)
  (nat_lit 27) .leaf) (nat_lit 78098) (nat_lit 3) (.node .leaf (nat_lit 78113) (nat_lit 11)
  .leaf)) (nat_lit 78353) (nat_lit 19) (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf)
  (nat_lit 131073) (nat_lit 34) (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf))) (nat_lit
  131328) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit
  135169) (nat_lit 35) (.node .leaf (nat_lit 135184) (nat_lit 35) .leaf)) (nat_lit 135424)
  (nat_lit 35) (.node (.node .leaf (nat_lit 139281) (nat_lit 27) .leaf) (nat_lit 139521) (nat_lit
  27) (.node .leaf (nat_lit 139536) (nat_lit 27) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ26 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 18446744073709625618)
  (nat_lit 43) .leaf) (nat_lit
  18446744073709625633) (nat_lit 43) .leaf) (nat_lit 18446744073709625873) (nat_lit 43) (.node
  (.node .leaf (nat_lit 18446744073709629986) (nat_lit 43) .leaf) (nat_lit 18446744073709686801)
  (nat_lit 43) .leaf)) (nat_lit 18446744073709687041) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 18446744073709687056) (nat_lit 43) .leaf) (nat_lit 18446744073709691154) (nat_lit 43)
  .leaf) (nat_lit 18446744073709691169) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709691409) (nat_lit 43) .leaf) (nat_lit 18446744073709695522) (nat_lit 43) .leaf)))
theorem hP26 : tP26.all (stepPk (nat_lit 9382499223688) (nat_lit 63) As26 tP26) = true :=
  by decide +kernel
theorem hQ26 : tQ26.all (stepQk (nat_lit 9382499223688) (nat_lit 8947848) (nat_lit 44) Et26 tP26
  tQ26) = true :=
  by decide +kernel
theorem class26 : PoleClass 3 5 A26 E26 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V26 (nat_lit 44) tP26 tQ26 p l :=
  poleClass_of_checks F26 (As := As26) (nz := (nat_lit 63)) (Es := Es26)
    (Et := Et26) (C := C26) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP26 hQ26 (by decide +kernel)
theorem codes26 : codesOk 3 5 (nat_lit 29) A26 E26 tE26 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 26. -/
def tL26 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 2) .leaf) (nat_lit 69907) (nat_lit 2) (.node .leaf (nat_lit 69921) (nat_lit 2)
  .leaf)) (nat_lit 69922) (nat_lit 2) (.node (.node .leaf (nat_lit 69937) (nat_lit 2) .leaf)
  (nat_lit 70161) (nat_lit 3) (.node .leaf (nat_lit 70162) (nat_lit 2) .leaf))) (nat_lit 70177)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 70417) (nat_lit 2) .leaf) (nat_lit 74001)
  (nat_lit 3) (.node .leaf (nat_lit 74002) (nat_lit 2) .leaf)) (nat_lit 74017) (nat_lit 2) (.node
  (.node .leaf (nat_lit 74257) (nat_lit 1) .leaf) (nat_lit 78097) (nat_lit 2) (.node .leaf
  (nat_lit 135441) (nat_lit 3) .leaf)))) (nat_lit 135442) (nat_lit 2) (.node (.node (.node (.node
  .leaf (nat_lit 135457) (nat_lit 2) .leaf) (nat_lit 135697) (nat_lit 1) (.node .leaf (nat_lit
  139537) (nat_lit 1) .leaf)) (nat_lit 1118481) (nat_lit 3) (.node (.node .leaf (nat_lit 1118482)
  (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit 1118737) (nat_lit 3)
  .leaf))) (nat_lit 1118753) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1122577) (nat_lit 3)
  .leaf) (nat_lit 1122593) (nat_lit 3) (.node .leaf (nat_lit 1122833) (nat_lit 3) .leaf)) (nat_lit
  1184017) (nat_lit 3) (.node (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf) (nat_lit 1184273)
  (nat_lit 3) (.node .leaf (nat_lit 1188113) (nat_lit 3) .leaf)))))
theorem labs26 : tL26.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V26
  (nat_lit 44) tP26 tQ26 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 26 with their checks. -/
noncomputable def cert26 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 29), A26, E26, tE26, tL26, _, class26, codes26, labs26⟩

end QED.FourLoop.SetThree.Num.PoleAll
