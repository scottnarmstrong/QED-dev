/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone6
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone7

/-!
# Classes of faces: tables of the pole orders

For the classes 22 to 23 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP22 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit
  17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit 33) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 35) (nat_lit 2) .leaf) (nat_lit 256)
  (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 258) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 274) (nat_lit 2) .leaf) (nat_lit 275) (nat_lit 2) .leaf)
  (nat_lit 512) (nat_lit 17) (.node (.node .leaf (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514)
  (nat_lit 2) .leaf)) (nat_lit 515) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4096) (nat_lit
  25) .leaf) (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 4112) (nat_lit 10) (.node .leaf (nat_lit
  4113) (nat_lit 3) .leaf)))) (nat_lit 4114) (nat_lit 3) (.node (.node (.node (.node (.node .leaf
  (nat_lit 4129) (nat_lit 11) .leaf) (nat_lit 4130) (nat_lit 3) .leaf) (nat_lit 4131) (nat_lit 3)
  (.node (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf) (nat_lit 4353) (nat_lit 3) .leaf))
  (nat_lit 4354) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4370) (nat_lit 3) .leaf) (nat_lit
  4371) (nat_lit 3) .leaf) (nat_lit 4388) (nat_lit 3) (.node .leaf (nat_lit 4608) (nat_lit 18)
  .leaf))) (nat_lit 4609) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 4610) (nat_lit
  3) .leaf) (nat_lit 4611) (nat_lit 3) .leaf) (nat_lit 4628) (nat_lit 3) (.node (.node .leaf
  (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8193) (nat_lit 26) .leaf)) (nat_lit 8208) (nat_lit
  26) (.node (.node (.node .leaf (nat_lit 8209) (nat_lit 27) .leaf) (nat_lit 8210) (nat_lit 3)
  .leaf) (nat_lit 8225) (nat_lit 11) (.node .leaf (nat_lit 8226) (nat_lit 3) .leaf))))) (nat_lit
  8448) (nat_lit 26) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 8449) (nat_lit 27)
  .leaf) (nat_lit 8450) (nat_lit 3) .leaf) (nat_lit 8705) (nat_lit 19) (.node (.node .leaf
  (nat_lit 8706) (nat_lit 3) .leaf) (nat_lit 12305) (nat_lit 27) .leaf)) (nat_lit 65536) (nat_lit
  33) (.node (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 65569) (nat_lit 10)
  .leaf) (nat_lit 65570) (nat_lit 2) (.node .leaf (nat_lit 69664) (nat_lit 10) .leaf))) (nat_lit
  69665) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 69666) (nat_lit 3) .leaf)
  (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131088) (nat_lit 34) (.node (.node .leaf (nat_lit
  131104) (nat_lit 10) .leaf) (nat_lit 196608) (nat_lit 33) .leaf)) (nat_lit 196624) (nat_lit 34)
  (.node (.node (.node .leaf (nat_lit 196640) (nat_lit 10) .leaf) (nat_lit 1048576) (nat_lit 41)
  .leaf) (nat_lit 16777216) (nat_lit 49) (.node .leaf (nat_lit 16777472) (nat_lit 18) .leaf))))
  (nat_lit 16842752) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit 16908288)
  (nat_lit 34) .leaf) (nat_lit 16908304) (nat_lit 34) .leaf) (nat_lit 16973824) (nat_lit 34)
  (.node (.node .leaf (nat_lit 16973840) (nat_lit 34) .leaf) (nat_lit 16973856) (nat_lit 10)
  .leaf)) (nat_lit 17825792) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 33554432) (nat_lit
  49) .leaf) (nat_lit 33554688) (nat_lit 50) .leaf) (nat_lit 33619968) (nat_lit 50) (.node .leaf
  (nat_lit 33685504) (nat_lit 34) .leaf))) (nat_lit 33751040) (nat_lit 34) (.node (.node (.node
  (.node .leaf (nat_lit 33751056) (nat_lit 34) .leaf) (nat_lit 34603008) (nat_lit 50) .leaf)
  (nat_lit 34668544) (nat_lit 50) (.node (.node .leaf (nat_lit 35651584) (nat_lit 42) .leaf)
  (nat_lit 50397184) (nat_lit 50) .leaf)) (nat_lit 50462720) (nat_lit 34) (.node (.node (.node
  .leaf (nat_lit 50528256) (nat_lit 34) .leaf) (nat_lit 51445760) (nat_lit 50) .leaf) (nat_lit
  51511296) (nat_lit 34) (.node .leaf (nat_lit 52494336) (nat_lit 42) .leaf)))))) (nat_lit
  4294967296) (nat_lit 65) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4294967552) (nat_lit 18) .leaf) (nat_lit 4295032832) (nat_lit 34) .leaf) (nat_lit 4295098368)
  (nat_lit 34) (.node (.node .leaf (nat_lit 4295098384) (nat_lit 34) .leaf) (nat_lit 4295163904)
  (nat_lit 34) .leaf)) (nat_lit 4295163920) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  4295163936) (nat_lit 10) .leaf) (nat_lit 4311941120) (nat_lit 34) .leaf) (nat_lit 4563402752)
  (nat_lit 58) (.node .leaf (nat_lit 8589934592) (nat_lit 65) .leaf))) (nat_lit 8590000128)
  (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit 8590065664) (nat_lit 34) .leaf) (nat_lit
  8858370048) (nat_lit 66) .leaf) (nat_lit 8858435584) (nat_lit 66) (.node (.node .leaf (nat_lit
  12884967424) (nat_lit 66) .leaf) (nat_lit 12885032960) (nat_lit 34) .leaf)) (nat_lit
  13153402880) (nat_lit 66) (.node (.node (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf)
  (nat_lit 68719480832) (nat_lit 26) .leaf) (nat_lit 68719484928) (nat_lit 26) (.node .leaf
  (nat_lit 68719484929) (nat_lit 26) .leaf)))) (nat_lit 68719484944) (nat_lit 26) (.node (.node
  (.node (.node (.node .leaf (nat_lit 68719485184) (nat_lit 26) .leaf) (nat_lit 68719485185)
  (nat_lit 27) .leaf) (nat_lit 68719489025) (nat_lit 26) (.node (.node .leaf (nat_lit 68719489026)
  (nat_lit 2) .leaf) (nat_lit 68719489040) (nat_lit 26) .leaf)) (nat_lit 68719489041) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 68719489042) (nat_lit 3) .leaf) (nat_lit 68719489057)
  (nat_lit 11) .leaf) (nat_lit 68719489058) (nat_lit 3) (.node .leaf (nat_lit 68720525312)
  (nat_lit 42) .leaf))) (nat_lit 68738351104) (nat_lit 42) (.node (.node (.node (.node .leaf
  (nat_lit 68987912192) (nat_lit 58) .leaf) (nat_lit 137438953472) (nat_lit 73) .leaf) (nat_lit
  137438957568) (nat_lit 74) (.node (.node .leaf (nat_lit 137438961664) (nat_lit 26) .leaf)
  (nat_lit 137440002048) (nat_lit 74) .leaf)) (nat_lit 137707388928) (nat_lit 74) (.node (.node
  (.node .leaf (nat_lit 206158434304) (nat_lit 74) .leaf) (nat_lit 1099511627776) (nat_lit 81)
  .leaf) (nat_lit 1099511628032) (nat_lit 18) (.node .leaf (nat_lit 1099511631872) (nat_lit 26)
  .leaf))))) (nat_lit 1099511632128) (nat_lit 19) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1099511632384) (nat_lit 19) .leaf) (nat_lit 1099511635968) (nat_lit 26) .leaf) (nat_lit
  1099511635984) (nat_lit 26) (.node (.node .leaf (nat_lit 1099511635985) (nat_lit 27) .leaf)
  (nat_lit 1099511636224) (nat_lit 27) .leaf)) (nat_lit 1099511636225) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 1099511636242) (nat_lit 3) .leaf) (nat_lit 1099511636481) (nat_lit 19)
  .leaf) (nat_lit 1099511636482) (nat_lit 3) (.node .leaf (nat_lit 1099511640065) (nat_lit 26)
  .leaf))) (nat_lit 1099511640080) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit
  1099511640081) (nat_lit 27) .leaf) (nat_lit 1099511640082) (nat_lit 3) .leaf) (nat_lit
  1099511640097) (nat_lit 11) (.node (.node .leaf (nat_lit 1099511640098) (nat_lit 3) .leaf)
  (nat_lit 1099511693312) (nat_lit 34) .leaf)) (nat_lit 1099511697424) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 1099511701536) (nat_lit 11) .leaf) (nat_lit 1099511701537) (nat_lit 11)
  .leaf) (nat_lit 1099511701538) (nat_lit 3) (.node .leaf (nat_lit 1099511758848) (nat_lit 34)
  .leaf)))) (nat_lit 1099511758864) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit
  1099511762976) (nat_lit 11) .leaf) (nat_lit 1099511824400) (nat_lit 34) .leaf) (nat_lit
  1099511824416) (nat_lit 10) (.node (.node .leaf (nat_lit 1099528404992) (nat_lit 50) .leaf)
  (nat_lit 1099528405248) (nat_lit 19) .leaf)) (nat_lit 1099528470528) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 1099528536064) (nat_lit 35) .leaf) (nat_lit 1099528536080) (nat_lit 35)
  .leaf) (nat_lit 1099528601600) (nat_lit 35) (.node .leaf (nat_lit 1099528601616) (nat_lit 35)
  .leaf))) (nat_lit 1099528601632) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  1099545182208) (nat_lit 50) .leaf) (nat_lit 1099545182464) (nat_lit 51) .leaf) (nat_lit
  1099545247744) (nat_lit 51) (.node (.node .leaf (nat_lit 1099545313280) (nat_lit 35) .leaf)
  (nat_lit 1099545378816) (nat_lit 35) .leaf)) (nat_lit 1099545378832) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 1099546230784) (nat_lit 50) .leaf) (nat_lit 1099546296320) (nat_lit 51)
  .leaf) (nat_lit 1099562024960) (nat_lit 51) (.node .leaf (nat_lit 1099562090496) (nat_lit 35)
  .leaf))))))) (nat_lit 1099562156032) (nat_lit 35) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 1099563073536) (nat_lit 51) .leaf) (nat_lit 1099563139072) (nat_lit
  35) .leaf) (nat_lit 1099564122112) (nat_lit 43) (.node (.node .leaf (nat_lit 1103806595072)
  (nat_lit 66) .leaf) (nat_lit 1103806595328) (nat_lit 19) .leaf)) (nat_lit 1103806660608)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 1103806726144) (nat_lit 35) .leaf) (nat_lit
  1103806726160) (nat_lit 35) .leaf) (nat_lit 1103806791680) (nat_lit 35) (.node .leaf (nat_lit
  1103806791696) (nat_lit 35) .leaf))) (nat_lit 1103806791712) (nat_lit 11) (.node (.node (.node
  (.node .leaf (nat_lit 1103823503360) (nat_lit 35) .leaf) (nat_lit 1103823568896) (nat_lit 35)
  .leaf) (nat_lit 1103840346112) (nat_lit 35) (.node (.node .leaf (nat_lit 1108101562368) (nat_lit
  66) .leaf) (nat_lit 1108101562624) (nat_lit 67) .leaf)) (nat_lit 1108101627904) (nat_lit 67)
  (.node (.node (.node .leaf (nat_lit 1108101693440) (nat_lit 35) .leaf) (nat_lit 1108101758976)
  (nat_lit 35) .leaf) (nat_lit 1108101758992) (nat_lit 35) (.node .leaf (nat_lit 1108118536192)
  (nat_lit 35) .leaf)))) (nat_lit 1108369997824) (nat_lit 66) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1108370063360) (nat_lit 67) .leaf) (nat_lit 1112396595200) (nat_lit 67) .leaf)
  (nat_lit 1112396660736) (nat_lit 35) (.node (.node .leaf (nat_lit 1112396726272) (nat_lit 35)
  .leaf) (nat_lit 1112665030656) (nat_lit 67) .leaf)) (nat_lit 1112665096192) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 1112933466112) (nat_lit 59) .leaf) (nat_lit 1168231104512) (nat_lit
  74) .leaf) (nat_lit 1168231108608) (nat_lit 27) (.node .leaf (nat_lit 1168231112704) (nat_lit
  27) .leaf))) (nat_lit 1168231112720) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  1168231112960) (nat_lit 27) .leaf) (nat_lit 1168231116801) (nat_lit 27) .leaf) (nat_lit
  1168231116816) (nat_lit 27) (.node (.node .leaf (nat_lit 1168231116817) (nat_lit 27) .leaf)
  (nat_lit 1168231116833) (nat_lit 11) .leaf)) (nat_lit 1168248930304) (nat_lit 43) (.node (.node
  (.node .leaf (nat_lit 1168266756096) (nat_lit 43) .leaf) (nat_lit 1172794507264) (nat_lit 59)
  .leaf) (nat_lit 1177357910016) (nat_lit 59) (.node .leaf (nat_lit 1236950581248) (nat_lit 74)
  .leaf))))) (nat_lit 1236950585344) (nat_lit 75) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1236950589440) (nat_lit 27) .leaf) (nat_lit 1236950593536) (nat_lit 27) .leaf) (nat_lit
  1236950593552) (nat_lit 27) (.node (.node .leaf (nat_lit 1236950593792) (nat_lit 27) .leaf)
  (nat_lit 1236951629824) (nat_lit 74) .leaf)) (nat_lit 1236951633920) (nat_lit 75) (.node (.node
  (.node .leaf (nat_lit 1236969455616) (nat_lit 43) .leaf) (nat_lit 1237219016704) (nat_lit 74)
  .leaf) (nat_lit 1237219020800) (nat_lit 75) (.node .leaf (nat_lit 1241782419456) (nat_lit 59)
  .leaf))) (nat_lit 1305670062080) (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit
  1305670066176) (nat_lit 27) .leaf) (nat_lit 1305671110656) (nat_lit 75) .leaf) (nat_lit
  1305938497536) (nat_lit 75) (.node (.node .leaf (nat_lit 2199023255552) (nat_lit 81) .leaf)
  (nat_lit 2199023255808) (nat_lit 82) .leaf)) (nat_lit 2199023259648) (nat_lit 82) (.node (.node
  (.node .leaf (nat_lit 2199023259904) (nat_lit 83) .leaf) (nat_lit 2199023263744) (nat_lit 26)
  .leaf) (nat_lit 2199023264000) (nat_lit 27) (.node .leaf (nat_lit 2199023267856) (nat_lit 26)
  .leaf)))) (nat_lit 2199023267857) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit
  2199023321088) (nat_lit 82) .leaf) (nat_lit 2199023325184) (nat_lit 82) .leaf) (nat_lit
  2199023329296) (nat_lit 27) (.node (.node .leaf (nat_lit 2199023333409) (nat_lit 11) .leaf)
  (nat_lit 2199023333410) (nat_lit 3) .leaf)) (nat_lit 2199023386624) (nat_lit 34) (.node (.node
  (.node .leaf (nat_lit 2199023390736) (nat_lit 35) .leaf) (nat_lit 2199023394848) (nat_lit 11)
  .leaf) (nat_lit 2199023452176) (nat_lit 34) (.node .leaf (nat_lit 2199023456288) (nat_lit 11)
  .leaf))) (nat_lit 2199040032768) (nat_lit 82) (.node (.node (.node (.node .leaf (nat_lit
  2199040033024) (nat_lit 83) .leaf) (nat_lit 2199040036864) (nat_lit 82) .leaf) (nat_lit
  2199040037120) (nat_lit 83) (.node (.node .leaf (nat_lit 2199040098304) (nat_lit 83) .leaf)
  (nat_lit 2199040102400) (nat_lit 83) .leaf)) (nat_lit 2199040163840) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 2199040167952) (nat_lit 35) .leaf) (nat_lit 2199040229392) (nat_lit 35)
  .leaf) (nat_lit 2199040233504) (nat_lit 11) (.node .leaf (nat_lit 2199056809984) (nat_lit 50)
  .leaf)))))) (nat_lit 2199056810240) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 2199056875520) (nat_lit 51) .leaf) (nat_lit 2199056941056) (nat_lit 35)
  .leaf) (nat_lit 2199057006592) (nat_lit 35) (.node (.node .leaf (nat_lit 2199057006608) (nat_lit
  35) .leaf) (nat_lit 2199073652736) (nat_lit 51) .leaf)) (nat_lit 2199073718272) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 2199073783808) (nat_lit 35) .leaf) (nat_lit 2199074701312)
  (nat_lit 51) .leaf) (nat_lit 2199074766848) (nat_lit 35) (.node .leaf (nat_lit 2203318222848)
  (nat_lit 82) .leaf))) (nat_lit 2203318223104) (nat_lit 83) (.node (.node (.node (.node .leaf
  (nat_lit 2203318226944) (nat_lit 82) .leaf) (nat_lit 2203318227200) (nat_lit 83) .leaf) (nat_lit
  2203318288384) (nat_lit 83) (.node (.node .leaf (nat_lit 2203318292480) (nat_lit 83) .leaf)
  (nat_lit 2203318353920) (nat_lit 35) .leaf)) (nat_lit 2203318358032) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 2203318419472) (nat_lit 35) .leaf) (nat_lit 2203318423584) (nat_lit 11)
  .leaf) (nat_lit 2203335065600) (nat_lit 83) (.node .leaf (nat_lit 2203335131136) (nat_lit 35)
  .leaf)))) (nat_lit 2203335196672) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  2203351908352) (nat_lit 35) .leaf) (nat_lit 2203351973888) (nat_lit 35) .leaf) (nat_lit
  2203368751104) (nat_lit 35) (.node (.node .leaf (nat_lit 2207613190144) (nat_lit 66) .leaf)
  (nat_lit 2207613190400) (nat_lit 67) .leaf)) (nat_lit 2207613255680) (nat_lit 67) (.node (.node
  (.node .leaf (nat_lit 2207613321216) (nat_lit 35) .leaf) (nat_lit 2207613386752) (nat_lit 35)
  .leaf) (nat_lit 2207613386768) (nat_lit 35) (.node .leaf (nat_lit 2207630098432) (nat_lit 35)
  .leaf))) (nat_lit 2207630163968) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  2207646941184) (nat_lit 35) .leaf) (nat_lit 2211908222976) (nat_lit 67) .leaf) (nat_lit
  2211908288512) (nat_lit 35) (.node (.node .leaf (nat_lit 2211908354048) (nat_lit 35) .leaf)
  (nat_lit 2211925131264) (nat_lit 35) .leaf)) (nat_lit 2212176658432) (nat_lit 67) (.node (.node
  (.node .leaf (nat_lit 2212176723968) (nat_lit 35) .leaf) (nat_lit 2267742732288) (nat_lit 82)
  .leaf) (nat_lit 2267742736384) (nat_lit 83) (.node .leaf (nat_lit 2267742740480) (nat_lit 27)
  .leaf))))) (nat_lit 2267742740736) (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 2267742744576) (nat_lit 27) .leaf) (nat_lit 2267742744592) (nat_lit 27) .leaf) (nat_lit
  2267742744832) (nat_lit 27) (.node (.node .leaf (nat_lit 2267742797824) (nat_lit 82) .leaf)
  (nat_lit 2267742801920) (nat_lit 83) .leaf)) (nat_lit 2267742806032) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 2267742810144) (nat_lit 11) .leaf) (nat_lit 2267759509504) (nat_lit 82)
  .leaf) (nat_lit 2267759513600) (nat_lit 83) (.node .leaf (nat_lit 2267759575040) (nat_lit 83)
  .leaf))) (nat_lit 2267759579136) (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit
  2267777335296) (nat_lit 51) .leaf) (nat_lit 2267777400832) (nat_lit 51) .leaf) (nat_lit
  2267795226624) (nat_lit 43) (.node (.node .leaf (nat_lit 2272037699584) (nat_lit 82) .leaf)
  (nat_lit 2272037703680) (nat_lit 83) .leaf)) (nat_lit 2272037765120) (nat_lit 83) (.node (.node
  (.node .leaf (nat_lit 2272037769216) (nat_lit 83) .leaf) (nat_lit 2272054542336) (nat_lit 83)
  .leaf) (nat_lit 2272054546432) (nat_lit 83) (.node .leaf (nat_lit 2276601102336) (nat_lit 67)
  .leaf)))) (nat_lit 2276601167872) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit
  2281164570624) (nat_lit 59) .leaf) (nat_lit 2336462209024) (nat_lit 74) .leaf) (nat_lit
  2336462213120) (nat_lit 75) (.node (.node .leaf (nat_lit 2336462217216) (nat_lit 27) .leaf)
  (nat_lit 2336462221312) (nat_lit 27) .leaf)) (nat_lit 2336462221328) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 2336462221568) (nat_lit 27) .leaf) (nat_lit 2336480034816) (nat_lit 75)
  .leaf) (nat_lit 2336480038912) (nat_lit 75) (.node .leaf (nat_lit 2336497860608) (nat_lit 43)
  .leaf))) (nat_lit 2341025611776) (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit
  2341025615872) (nat_lit 75) .leaf) (nat_lit 2345589014528) (nat_lit 59) .leaf) (nat_lit
  2405181689856) (nat_lit 75) (.node .leaf (nat_lit 2405181693952) (nat_lit 27) .leaf)) (nat_lit
  2405181698048) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 2405182738432) (nat_lit 75)
  .leaf) (nat_lit 2405182742528) (nat_lit 27) .leaf) (nat_lit 2405200564224) (nat_lit 43) (.node
  .leaf (nat_lit 2405450125312) (nat_lit 75) .leaf)))))))) (nat_lit 2405450129408) (nat_lit 27)
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2405451173888)
  (nat_lit 75) .leaf) (nat_lit 2410013528064) (nat_lit 59) .leaf) (nat_lit 3298534883328) (nat_lit
  81) (.node (.node .leaf (nat_lit 3298534887424) (nat_lit 82) .leaf) (nat_lit 3298534887680)
  (nat_lit 83) .leaf)) (nat_lit 3298534891520) (nat_lit 26) (.node (.node (.node .leaf (nat_lit
  3298534891776) (nat_lit 27) .leaf) (nat_lit 3298534895872) (nat_lit 27) .leaf) (nat_lit
  3298534948864) (nat_lit 82) (.node .leaf (nat_lit 3298534952960) (nat_lit 82) .leaf))) (nat_lit
  3298534957056) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 3298534961168) (nat_lit
  27) .leaf) (nat_lit 3298551660544) (nat_lit 82) .leaf) (nat_lit 3298551664640) (nat_lit 82)
  (.node (.node .leaf (nat_lit 3298551664896) (nat_lit 83) .leaf) (nat_lit 3298551668736) (nat_lit
  26) .leaf)) (nat_lit 3298551668992) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  3298551726080) (nat_lit 83) .leaf) (nat_lit 3298551730176) (nat_lit 83) .leaf) (nat_lit
  3298551734272) (nat_lit 27) (.node .leaf (nat_lit 3298551795712) (nat_lit 35) .leaf)))) (nat_lit
  3298551799824) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit 3298568437760)
  (nat_lit 50) .leaf) (nat_lit 3298568441856) (nat_lit 50) .leaf) (nat_lit 3298568442112) (nat_lit
  51) (.node (.node .leaf (nat_lit 3298568503296) (nat_lit 51) .leaf) (nat_lit 3298568507392)
  (nat_lit 51) .leaf)) (nat_lit 3298568568832) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  3298568572928) (nat_lit 35) .leaf) (nat_lit 3298568638480) (nat_lit 35) .leaf) (nat_lit
  3298585280512) (nat_lit 51) (.node .leaf (nat_lit 3298585346048) (nat_lit 35) .leaf))) (nat_lit
  3298585411584) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 3302829850624) (nat_lit
  82) .leaf) (nat_lit 3302829854720) (nat_lit 82) .leaf) (nat_lit 3302829854976) (nat_lit 83)
  (.node (.node .leaf (nat_lit 3302829858816) (nat_lit 26) .leaf) (nat_lit 3302829859072) (nat_lit
  27) .leaf)) (nat_lit 3302829916160) (nat_lit 83) (.node (.node (.node .leaf (nat_lit
  3302829920256) (nat_lit 83) .leaf) (nat_lit 3302829924352) (nat_lit 27) .leaf) (nat_lit
  3302829985792) (nat_lit 35) (.node .leaf (nat_lit 3302829989904) (nat_lit 27) .leaf)))))
  (nat_lit 3302846627840) (nat_lit 82) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  3302846632192) (nat_lit 83) .leaf) (nat_lit 3302846693376) (nat_lit 83) .leaf) (nat_lit
  3302846697472) (nat_lit 83) (.node (.node .leaf (nat_lit 3302846758912) (nat_lit 35) .leaf)
  (nat_lit 3302846763008) (nat_lit 35) .leaf)) (nat_lit 3302846828560) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 3302863470592) (nat_lit 51) .leaf) (nat_lit 3302863536128) (nat_lit 35)
  .leaf) (nat_lit 3302863601664) (nat_lit 35) (.node .leaf (nat_lit 3302880313344) (nat_lit 35)
  .leaf))) (nat_lit 3302880378880) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  3307124817920) (nat_lit 66) .leaf) (nat_lit 3307124822016) (nat_lit 66) .leaf) (nat_lit
  3307124822272) (nat_lit 67) (.node (.node .leaf (nat_lit 3307124883456) (nat_lit 67) .leaf)
  (nat_lit 3307124887552) (nat_lit 67) .leaf)) (nat_lit 3307124948992) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 3307124953088) (nat_lit 35) .leaf) (nat_lit 3307125018640) (nat_lit 35)
  .leaf) (nat_lit 3307141660672) (nat_lit 67) (.node .leaf (nat_lit 3307141726208) (nat_lit 35)
  .leaf)))) (nat_lit 3307141791744) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  3307158503424) (nat_lit 35) .leaf) (nat_lit 3307158568960) (nat_lit 35) .leaf) (nat_lit
  3307175346176) (nat_lit 35) (.node (.node .leaf (nat_lit 3311419850752) (nat_lit 67) .leaf)
  (nat_lit 3311419916288) (nat_lit 35) .leaf)) (nat_lit 3311419981824) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 3311436693504) (nat_lit 35) .leaf) (nat_lit 3311436759040) (nat_lit 35)
  .leaf) (nat_lit 3311453536256) (nat_lit 35) (.node .leaf (nat_lit 3367254360064) (nat_lit 82)
  .leaf))) (nat_lit 3367254364160) (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit
  3367254368256) (nat_lit 27) .leaf) (nat_lit 3367254368512) (nat_lit 27) .leaf) (nat_lit
  3367254372352) (nat_lit 27) (.node (.node .leaf (nat_lit 3367254372608) (nat_lit 27) .leaf)
  (nat_lit 3367254425600) (nat_lit 82) .leaf)) (nat_lit 3367254429696) (nat_lit 83) (.node (.node
  (.node .leaf (nat_lit 3367254433792) (nat_lit 27) .leaf) (nat_lit 3367254437904) (nat_lit 27)
  .leaf) (nat_lit 3367271137280) (nat_lit 82) (.node .leaf (nat_lit 3367271141376) (nat_lit 83)
  .leaf)))))) (nat_lit 3367271145472) (nat_lit 27) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 3367271145728) (nat_lit 27) .leaf) (nat_lit 3367271202816) (nat_lit 83)
  .leaf) (nat_lit 3367271206912) (nat_lit 83) (.node (.node .leaf (nat_lit 3367271211008) (nat_lit
  27) .leaf) (nat_lit 3367271272448) (nat_lit 35) .leaf)) (nat_lit 3367271276560) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 3367287914496) (nat_lit 50) .leaf) (nat_lit 3367287918592)
  (nat_lit 51) .leaf) (nat_lit 3367287980032) (nat_lit 51) (.node .leaf (nat_lit 3367287984128)
  (nat_lit 51) .leaf))) (nat_lit 3367288045568) (nat_lit 35) (.node (.node (.node (.node .leaf
  (nat_lit 3367288049664) (nat_lit 35) .leaf) (nat_lit 3367305805824) (nat_lit 51) .leaf) (nat_lit
  3367305871360) (nat_lit 35) (.node (.node .leaf (nat_lit 3371549327360) (nat_lit 82) .leaf)
  (nat_lit 3371549331456) (nat_lit 83) .leaf)) (nat_lit 3371549335552) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 3371549335808) (nat_lit 27) .leaf) (nat_lit 3371549392896) (nat_lit 83)
  .leaf) (nat_lit 3371549396992) (nat_lit 83) (.node .leaf (nat_lit 3371549401088) (nat_lit 27)
  .leaf)))) (nat_lit 3371549462528) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  3371549466640) (nat_lit 27) .leaf) (nat_lit 3371566104576) (nat_lit 82) .leaf) (nat_lit
  3371566108672) (nat_lit 83) (.node (.node .leaf (nat_lit 3371566113024) (nat_lit 27) .leaf)
  (nat_lit 3371566170112) (nat_lit 83) .leaf)) (nat_lit 3371566174208) (nat_lit 83) (.node (.node
  (.node .leaf (nat_lit 3371566178304) (nat_lit 27) .leaf) (nat_lit 3371566235648) (nat_lit 35)
  .leaf) (nat_lit 3371566239744) (nat_lit 35) (.node .leaf (nat_lit 3371566243856) (nat_lit 27)
  .leaf))) (nat_lit 3371582947328) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  3371582951424) (nat_lit 51) .leaf) (nat_lit 3371583012864) (nat_lit 35) .leaf) (nat_lit
  3371583016960) (nat_lit 35) (.node (.node .leaf (nat_lit 3371600838656) (nat_lit 35) .leaf)
  (nat_lit 3375844294656) (nat_lit 66) .leaf)) (nat_lit 3375844298752) (nat_lit 67) (.node (.node
  (.node .leaf (nat_lit 3375844360192) (nat_lit 67) .leaf) (nat_lit 3375844364288) (nat_lit 67)
  .leaf) (nat_lit 3375844425728) (nat_lit 35) (.node .leaf (nat_lit 3375844429824) (nat_lit 35)
  .leaf))))) (nat_lit 3375861137408) (nat_lit 67) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 3375861141504) (nat_lit 67) .leaf) (nat_lit 3375861202944) (nat_lit 35) .leaf) (nat_lit
  3375861207040) (nat_lit 35) (.node (.node .leaf (nat_lit 3375877980160) (nat_lit 35) .leaf)
  (nat_lit 3380407762944) (nat_lit 67) .leaf)) (nat_lit 3380407828480) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 3380424605696) (nat_lit 35) .leaf) (nat_lit 3435973836800) (nat_lit 74)
  .leaf) (nat_lit 3435973840896) (nat_lit 75) (.node .leaf (nat_lit 3435973844992) (nat_lit 27)
  .leaf))) (nat_lit 3435973849088) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  3435973849344) (nat_lit 27) .leaf) (nat_lit 3435973902336) (nat_lit 74) .leaf) (nat_lit
  3435973906432) (nat_lit 75) (.node (.node .leaf (nat_lit 3435973910528) (nat_lit 27) .leaf)
  (nat_lit 3435973914640) (nat_lit 27) .leaf)) (nat_lit 3435990614016) (nat_lit 74) (.node (.node
  (.node .leaf (nat_lit 3435990618112) (nat_lit 75) .leaf) (nat_lit 3435990622208) (nat_lit 27)
  .leaf) (nat_lit 3435990679552) (nat_lit 75) (.node .leaf (nat_lit 3435990683648) (nat_lit 75)
  .leaf)))) (nat_lit 3435990687744) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit
  3436008439808) (nat_lit 51) .leaf) (nat_lit 3436008443904) (nat_lit 51) .leaf) (nat_lit
  3436008505344) (nat_lit 51) (.node (.node .leaf (nat_lit 3436008509440) (nat_lit 51) .leaf)
  (nat_lit 3436026331136) (nat_lit 43) .leaf)) (nat_lit 3440268804096) (nat_lit 74) (.node (.node
  (.node .leaf (nat_lit 3440268808192) (nat_lit 75) .leaf) (nat_lit 3440268812288) (nat_lit 27)
  .leaf) (nat_lit 3440268869632) (nat_lit 75) (.node .leaf (nat_lit 3440268873728) (nat_lit 75)
  .leaf))) (nat_lit 3440268877824) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  3440285581312) (nat_lit 74) .leaf) (nat_lit 3440285585408) (nat_lit 75) .leaf) (nat_lit
  3440285589504) (nat_lit 27) (.node .leaf (nat_lit 3440285646848) (nat_lit 75) .leaf)) (nat_lit
  3440285650944) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 3440285655040) (nat_lit 27)
  .leaf) (nat_lit 3440303472640) (nat_lit 51) .leaf) (nat_lit 3440303476736) (nat_lit 51) (.node
  .leaf (nat_lit 3444832206848) (nat_lit 67) .leaf))))))) (nat_lit 3444832210944) (nat_lit 67)
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 3444832272384) (nat_lit
  67) .leaf) (nat_lit 3444832276480) (nat_lit 67) .leaf) (nat_lit 3444849049600) (nat_lit 67)
  (.node (.node .leaf (nat_lit 3444849053696) (nat_lit 67) .leaf) (nat_lit 3449395675136) (nat_lit
  59) .leaf)) (nat_lit 3504693317632) (nat_lit 75) (.node (.node (.node .leaf (nat_lit
  3504693321728) (nat_lit 27) .leaf) (nat_lit 3504693325824) (nat_lit 27) .leaf) (nat_lit
  3504711139328) (nat_lit 75) (.node .leaf (nat_lit 3504711143424) (nat_lit 75) .leaf))) (nat_lit
  3504711147520) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 3504728969216) (nat_lit
  43) .leaf) (nat_lit 3509256716288) (nat_lit 75) .leaf) (nat_lit 3509256720384) (nat_lit 75)
  (.node (.node .leaf (nat_lit 3509256724480) (nat_lit 27) .leaf) (nat_lit 3509274542080) (nat_lit
  75) .leaf)) (nat_lit 3509274546176) (nat_lit 75) (.node (.node (.node .leaf (nat_lit
  3509274550272) (nat_lit 27) .leaf) (nat_lit 3513820123136) (nat_lit 59) .leaf) (nat_lit
  4398063288320) (nat_lit 82) (.node .leaf (nat_lit 4398063292416) (nat_lit 82) .leaf)))) (nat_lit
  4398063353856) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit 4398063357952)
  (nat_lit 83) .leaf) (nat_lit 4398080131072) (nat_lit 51) .leaf) (nat_lit 4398080135168) (nat_lit
  51) (.node (.node .leaf (nat_lit 4402341478400) (nat_lit 82) .leaf) (nat_lit 4402341482496)
  (nat_lit 82) .leaf)) (nat_lit 4402341543936) (nat_lit 83) (.node (.node (.node .leaf (nat_lit
  4402341548032) (nat_lit 83) .leaf) (nat_lit 4402358255616) (nat_lit 82) .leaf) (nat_lit
  4402358259712) (nat_lit 82) (.node .leaf (nat_lit 4402358321152) (nat_lit 83) .leaf))) (nat_lit
  4402358325248) (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit 4402358329344) (nat_lit
  27) .leaf) (nat_lit 4402375098368) (nat_lit 51) .leaf) (nat_lit 4402375102464) (nat_lit 51)
  (.node (.node .leaf (nat_lit 4402375168000) (nat_lit 35) .leaf) (nat_lit 4406636511232) (nat_lit
  67) .leaf)) (nat_lit 4406636515328) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  4406653288448) (nat_lit 67) .leaf) (nat_lit 4406653292544) (nat_lit 67) .leaf) (nat_lit
  4406653358080) (nat_lit 35) (.node .leaf (nat_lit 4466765991936) (nat_lit 83) .leaf)))))
  (nat_lit 4466766057472) (nat_lit 83) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4466782765056) (nat_lit 82) .leaf) (nat_lit 4466782769152) (nat_lit 83) .leaf) (nat_lit
  4466782830592) (nat_lit 83) (.node (.node .leaf (nat_lit 4466782834688) (nat_lit 83) .leaf)
  (nat_lit 4466799542272) (nat_lit 50) .leaf)) (nat_lit 4466799546368) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 4466799607808) (nat_lit 51) .leaf) (nat_lit 4466799611904) (nat_lit 51)
  .leaf) (nat_lit 4466816385024) (nat_lit 51) (.node .leaf (nat_lit 4466816389120) (nat_lit 51)
  .leaf))) (nat_lit 4466816454656) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  4471060955136) (nat_lit 82) .leaf) (nat_lit 4471060959232) (nat_lit 83) .leaf) (nat_lit
  4471061020672) (nat_lit 83) (.node (.node .leaf (nat_lit 4471061024768) (nat_lit 83) .leaf)
  (nat_lit 4471077732352) (nat_lit 82) .leaf)) (nat_lit 4471077736448) (nat_lit 83) (.node (.node
  (.node .leaf (nat_lit 4471077740544) (nat_lit 27) .leaf) (nat_lit 4471077797888) (nat_lit 83)
  .leaf) (nat_lit 4471077801984) (nat_lit 83) (.node .leaf (nat_lit 4471077806080) (nat_lit 27)
  .leaf)))) (nat_lit 4471077810176) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit
  4471094509568) (nat_lit 50) .leaf) (nat_lit 4471094513664) (nat_lit 51) .leaf) (nat_lit
  4471094575104) (nat_lit 51) (.node (.node .leaf (nat_lit 4471094579200) (nat_lit 51) .leaf)
  (nat_lit 4471094583296) (nat_lit 27) .leaf)) (nat_lit 4471094644736) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 4471094648832) (nat_lit 27) .leaf) (nat_lit 4471111352320) (nat_lit 51)
  .leaf) (nat_lit 4471111356416) (nat_lit 51) (.node .leaf (nat_lit 4471111417856) (nat_lit 35)
  .leaf))) (nat_lit 4471111421952) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  4471111487488) (nat_lit 35) .leaf) (nat_lit 4475355922432) (nat_lit 66) .leaf) (nat_lit
  4475355926528) (nat_lit 67) (.node (.node .leaf (nat_lit 4475355987968) (nat_lit 67) .leaf)
  (nat_lit 4475355992064) (nat_lit 67) .leaf)) (nat_lit 4475372699648) (nat_lit 66) (.node (.node
  (.node .leaf (nat_lit 4475372703744) (nat_lit 67) .leaf) (nat_lit 4475372765184) (nat_lit 67)
  .leaf) (nat_lit 4475372769280) (nat_lit 67) (.node .leaf (nat_lit 4475372773376) (nat_lit 27)
  .leaf)))))) (nat_lit 4475372834816) (nat_lit 35) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 4475372838912) (nat_lit 27) .leaf) (nat_lit 4475389542400) (nat_lit 51)
  .leaf) (nat_lit 4475389546496) (nat_lit 51) (.node (.node .leaf (nat_lit 4475389607936) (nat_lit
  35) .leaf) (nat_lit 4475389612032) (nat_lit 35) .leaf)) (nat_lit 4475389677568) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 4475406385152) (nat_lit 35) .leaf) (nat_lit 4475406450688)
  (nat_lit 35) .leaf) (nat_lit 4479650955264) (nat_lit 67) (.node .leaf (nat_lit 4479650959360)
  (nat_lit 67) .leaf))) (nat_lit 4479651024896) (nat_lit 35) (.node (.node (.node (.node .leaf
  (nat_lit 4479667732480) (nat_lit 67) .leaf) (nat_lit 4479667736576) (nat_lit 67) .leaf) (nat_lit
  4479667798016) (nat_lit 35) (.node (.node .leaf (nat_lit 4479667802112) (nat_lit 35) .leaf)
  (nat_lit 4479667867648) (nat_lit 35) .leaf)) (nat_lit 4479684575232) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 4479684640768) (nat_lit 35) .leaf) (nat_lit 4479701417984) (nat_lit 35)
  .leaf) (nat_lit 4535502245888) (nat_lit 75) (.node .leaf (nat_lit 4535502311424) (nat_lit 75)
  .leaf)))) (nat_lit 4535519023104) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  4535519088640) (nat_lit 51) .leaf) (nat_lit 4535536914432) (nat_lit 51) .leaf) (nat_lit
  4539780435968) (nat_lit 75) (.node (.node .leaf (nat_lit 4539780501504) (nat_lit 75) .leaf)
  (nat_lit 4539797209088) (nat_lit 74) .leaf)) (nat_lit 4539797213184) (nat_lit 75) (.node (.node
  (.node .leaf (nat_lit 4539797217280) (nat_lit 27) .leaf) (nat_lit 4539797221376) (nat_lit 27)
  .leaf) (nat_lit 4539797274624) (nat_lit 75) (.node .leaf (nat_lit 4539797278720) (nat_lit 75)
  .leaf))) (nat_lit 4539797282816) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  4539797286912) (nat_lit 27) .leaf) (nat_lit 4539813986304) (nat_lit 50) .leaf) (nat_lit
  4539813990400) (nat_lit 51) (.node (.node .leaf (nat_lit 4539813994496) (nat_lit 27) .leaf)
  (nat_lit 4539814051840) (nat_lit 51) .leaf)) (nat_lit 4539814055936) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 4539814060032) (nat_lit 27) .leaf) (nat_lit 4539814121472) (nat_lit 35)
  .leaf) (nat_lit 4539814125568) (nat_lit 27) (.node .leaf (nat_lit 4539831877632) (nat_lit 51)
  .leaf))))) (nat_lit 4539831881728) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4539831947264) (nat_lit 35) .leaf) (nat_lit 4544075403264) (nat_lit 67) .leaf) (nat_lit
  4544075468800) (nat_lit 67) (.node (.node .leaf (nat_lit 4544092176384) (nat_lit 66) .leaf)
  (nat_lit 4544092180480) (nat_lit 67) .leaf)) (nat_lit 4544092184576) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 4544092241920) (nat_lit 67) .leaf) (nat_lit 4544092246016) (nat_lit 67)
  .leaf) (nat_lit 4544092250112) (nat_lit 27) (.node .leaf (nat_lit 4544092311552) (nat_lit 35)
  .leaf))) (nat_lit 4544092315648) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  4544109019136) (nat_lit 51) .leaf) (nat_lit 4544109023232) (nat_lit 51) .leaf) (nat_lit
  4544109027328) (nat_lit 27) (.node (.node .leaf (nat_lit 4544109088768) (nat_lit 35) .leaf)
  (nat_lit 4544109092864) (nat_lit 27) .leaf)) (nat_lit 4544126910464) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 4544126914560) (nat_lit 35) .leaf) (nat_lit 4548638871552) (nat_lit 67)
  .leaf) (nat_lit 4548655644672) (nat_lit 67) (.node .leaf (nat_lit 4548655648768) (nat_lit 67)
  .leaf)))) (nat_lit 4548655714304) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  4548672487424) (nat_lit 35) .leaf) (nat_lit 4548672491520) (nat_lit 35) .leaf) (nat_lit
  4608516689920) (nat_lit 75) (.node (.node .leaf (nat_lit 4608516694016) (nat_lit 27) .leaf)
  (nat_lit 4608516698112) (nat_lit 27) .leaf)) (nat_lit 4608516755456) (nat_lit 75) (.node (.node
  (.node .leaf (nat_lit 4608516759552) (nat_lit 27) .leaf) (nat_lit 4608516763648) (nat_lit 27)
  .leaf) (nat_lit 4608534515712) (nat_lit 51) (.node .leaf (nat_lit 4608534519808) (nat_lit 27)
  .leaf))) (nat_lit 4608534581248) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  4608534585344) (nat_lit 27) .leaf) (nat_lit 4608552407040) (nat_lit 43) .leaf) (nat_lit
  4613080092672) (nat_lit 67) (.node .leaf (nat_lit 4613080096768) (nat_lit 27) .leaf)) (nat_lit
  4613080158208) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 4613080162304) (nat_lit 27)
  .leaf) (nat_lit 4613097984000) (nat_lit 51) .leaf) (nat_lit 4613097988096) (nat_lit 27) (.node
  .leaf (nat_lit 4617643560960) (nat_lit 59) .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ22 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  309485009821346168236413184) (nat_lit 43) .leaf) (nat_lit 309485009821346168236417538) (nat_lit
  43) .leaf) (nat_lit 309485009821346168236478464) (nat_lit 42) (.node (.node .leaf (nat_lit
  309485009821346168236478720) (nat_lit 43) .leaf) (nat_lit 309485009821346168236482577) (nat_lit
  43) .leaf)) (nat_lit 309485009821346168236482834) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 309485009821346168236544016) (nat_lit 43) .leaf) (nat_lit 309485009821346168236548129)
  (nat_lit 43) .leaf) (nat_lit 309485009821346168236548130) (nat_lit 43) (.node .leaf (nat_lit
  309485009821346168236609568) (nat_lit 43) .leaf))) (nat_lit 309485009821346168253190400)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 309485009821346168253251584) (nat_lit
  43) .leaf) (nat_lit 309485009821346168253251840) (nat_lit 43) .leaf) (nat_lit
  309485009821346168253255680) (nat_lit 43) (.node .leaf (nat_lit 309485009821346168253255936)
  (nat_lit 43) .leaf)) (nat_lit 309485009821346168253317120) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 309485009821346168253321232) (nat_lit 43) .leaf) (nat_lit
  309485009821346168253382672) (nat_lit 43) .leaf) (nat_lit 309485009821346168253386784) (nat_lit
  43) (.node .leaf (nat_lit 309485009821346168270029056) (nat_lit 43) .leaf)))) (nat_lit
  309485009821346168270094336) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821346168270159872) (nat_lit 43) .leaf) (nat_lit 309485009821346168270159888) (nat_lit
  43) .leaf) (nat_lit 309485009821346168271077376) (nat_lit 43) (.node .leaf (nat_lit
  309485009821346168271142912) (nat_lit 43) .leaf)) (nat_lit 309485009821346168287920128) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821346168287985664) (nat_lit 43) .leaf)
  (nat_lit 309485009821346168288968704) (nat_lit 43) .leaf) (nat_lit 309485009821346172531441664)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821346172531441920) (nat_lit 43) .leaf))) (nat_lit
  309485009821346172531507200) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  309485009821346172531511312) (nat_lit 43) .leaf) (nat_lit 309485009821346172531572752) (nat_lit
  43) .leaf) (nat_lit 309485009821346172531576864) (nat_lit 43) (.node .leaf (nat_lit
  309485009821346172548284416) (nat_lit 43) .leaf)) (nat_lit 309485009821346172548349952) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821346172565127168) (nat_lit 43) .leaf)
  (nat_lit 309485009821346236955889664) (nat_lit 43) .leaf) (nat_lit 309485009821346236955893760)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821346236955894016) (nat_lit 43) .leaf))))) (nat_lit
  309485009821346236955894017) (nat_lit 43) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 309485009821346236955897874) (nat_lit 43) .leaf) (nat_lit 309485009821346236955955200)
  (nat_lit 43) .leaf) (nat_lit 309485009821346236955959312) (nat_lit 43) (.node .leaf (nat_lit
  309485009821346236955963426) (nat_lit 43) .leaf)) (nat_lit 309485009821346236973715456) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821346236973776896) (nat_lit 43) .leaf)
  (nat_lit 309485009821346236973780992) (nat_lit 43) .leaf) (nat_lit 309485009821346236991602688)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821346241519357952) (nat_lit 43) .leaf))) (nat_lit
  309485009821347267748180002) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  309485009821347267764887808) (nat_lit 43) .leaf) (nat_lit 309485009821347267764953104) (nat_lit
  43) .leaf) (nat_lit 309485009821347267765018656) (nat_lit 43) (.node .leaf (nat_lit
  309485009821347267781660928) (nat_lit 43) .leaf)) (nat_lit 309485009821347267781726208) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821347267781791760) (nat_lit 43) .leaf)
  (nat_lit 309485009821347267799547904) (nat_lit 43) .leaf) (nat_lit 309485009821347267799613440)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821347272043077888) (nat_lit 43) .leaf)))) (nat_lit
  309485009821347272043143184) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821347272043208736) (nat_lit 43) .leaf) (nat_lit 309485009821347272059851008) (nat_lit
  43) .leaf) (nat_lit 309485009821347272059916288) (nat_lit 43) (.node .leaf (nat_lit
  309485009821347272059981840) (nat_lit 43) .leaf)) (nat_lit 309485009821347272076689408) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821347272076754944) (nat_lit 43) .leaf)
  (nat_lit 309485009821347272094580736) (nat_lit 43) .leaf) (nat_lit 309485009821347276338041088)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821347276338106368) (nat_lit 43) .leaf))) (nat_lit
  309485009821347276338171920) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  309485009821347276354879488) (nat_lit 43) .leaf) (nat_lit 309485009821347276354945024) (nat_lit
  43) .leaf) (nat_lit 309485009821347276371722240) (nat_lit 43) (.node .leaf (nat_lit
  309485009821347280901505024) (nat_lit 43) .leaf)) (nat_lit 309485009821347280901570560) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821347280918347776) (nat_lit 43) .leaf)
  (nat_lit 309485009821347336467591185) (nat_lit 43) .leaf) (nat_lit 309485009821347336467656737)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821347336484299008) (nat_lit 43) .leaf))))))
  (nat_lit 309485009821347336484364288) (nat_lit 43) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 309485009821347336484429840) (nat_lit 43) .leaf) (nat_lit
  309485009821347336502185984) (nat_lit 43) .leaf) (nat_lit 309485009821347336502251520) (nat_lit
  43) (.node .leaf (nat_lit 309485009821347336520073216) (nat_lit 43) .leaf)) (nat_lit
  309485009821347340762489088) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  309485009821347340762554368) (nat_lit 43) .leaf) (nat_lit 309485009821347340762619920) (nat_lit
  43) .leaf) (nat_lit 309485009821347340779327488) (nat_lit 43) (.node .leaf (nat_lit
  309485009821347340779331840) (nat_lit 43) .leaf))) (nat_lit 309485009821347340779393024)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 309485009821347340779397136) (nat_lit
  43) .leaf) (nat_lit 309485009821347340797214720) (nat_lit 43) .leaf) (nat_lit
  309485009821347340797218816) (nat_lit 43) (.node .leaf (nat_lit 309485009821347345325953024)
  (nat_lit 43) .leaf)) (nat_lit 309485009821347345326018560) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 309485009821347345342791680) (nat_lit 43) .leaf) (nat_lit
  309485009821347345342795776) (nat_lit 43) .leaf) (nat_lit 309485009821347349889417216) (nat_lit
  43) (.node .leaf (nat_lit 309485009821347405187002368) (nat_lit 43) .leaf)))) (nat_lit
  309485009821347405187002624) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821347405187067920) (nat_lit 43) .leaf) (nat_lit 309485009821347405204824064) (nat_lit
  43) .leaf) (nat_lit 309485009821347405204889600) (nat_lit 43) (.node .leaf (nat_lit
  309485009821347405222711296) (nat_lit 43) .leaf)) (nat_lit 309485009821347409750401024) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821347409750466560) (nat_lit 43) .leaf)
  (nat_lit 309485009821347409768288256) (nat_lit 43) .leaf) (nat_lit 309485009821347409768292352)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821347414313865216) (nat_lit 43) .leaf))) (nat_lit
  309485009821348440290963712) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  309485009821348440291029008) (nat_lit 43) .leaf) (nat_lit 309485009821348440307736832) (nat_lit
  43) .leaf) (nat_lit 309485009821348440307802112) (nat_lit 43) (.node .leaf (nat_lit
  309485009821348440307867664) (nat_lit 43) .leaf)) (nat_lit 309485009821348440325623808) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821348440325689344) (nat_lit 43) .leaf)
  (nat_lit 309485009821348444585926912) (nat_lit 43) .leaf) (nat_lit 309485009821348444585992192)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821348444586057744) (nat_lit 43) .leaf))))) (nat_lit
  309485009821348444602765312) (nat_lit 43) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 309485009821348444602830848) (nat_lit 43) .leaf) (nat_lit 309485009821348444620652544)
  (nat_lit 43) .leaf) (nat_lit 309485009821348449149390848) (nat_lit 43) (.node .leaf (nat_lit
  309485009821348449149456384) (nat_lit 43) .leaf)) (nat_lit 309485009821348449166229504) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821348509010374912) (nat_lit 43) .leaf)
  (nat_lit 309485009821348509010440192) (nat_lit 43) .leaf) (nat_lit 309485009821348509010505744)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821348509028261888) (nat_lit 43) .leaf))) (nat_lit
  309485009821348509028327424) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  309485009821348509046149120) (nat_lit 43) .leaf) (nat_lit 309485009821348513573838848) (nat_lit
  43) .leaf) (nat_lit 309485009821348513573904384) (nat_lit 43) (.node .leaf (nat_lit
  309485009821348513591726080) (nat_lit 43) .leaf)) (nat_lit 309485009821348513591730176) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821348518137303040) (nat_lit 43) .leaf)
  (nat_lit 309485009821348577999335424) (nat_lit 43) .leaf) (nat_lit 309485009821348577999400960)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821348578017222656) (nat_lit 43) .leaf)))) (nat_lit
  309485009821348582562799616) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821349612833878016) (nat_lit 43) .leaf) (nat_lit 309485009821349612851699712) (nat_lit
  43) .leaf) (nat_lit 309485009821349612851765248) (nat_lit 43) (.node .leaf (nat_lit
  309485009821349617397276672) (nat_lit 43) .leaf)) (nat_lit 309485009821349617397342208) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821349617415163904) (nat_lit 43) .leaf)
  (nat_lit 309485009821349681822773248) (nat_lit 43) .leaf) (nat_lit 309485009821349681822838784)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821349681840660480) (nat_lit 43) .leaf))) (nat_lit
  309485009821349686386237440) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  618970019642692409504247842) (nat_lit 43) .leaf) (nat_lit 618970019642692409522004224) (nat_lit
  43) .leaf) (nat_lit 618970019642692409522069520) (nat_lit 43) (.node .leaf (nat_lit
  618970019642692409539891200) (nat_lit 43) .leaf)) (nat_lit 618970019642693582316515584) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 618970019642693582316580880) (nat_lit 43) .leaf)
  (nat_lit 618970019642693582334402560) (nat_lit 43) .leaf) (nat_lit 618970019642693586879979520)
  (nat_lit 43) (.node .leaf (nat_lit 618970019642694755128913920) (nat_lit 43) .leaf)))))))
theorem hP22 : tP22.all (stepPk (nat_lit 157412216095654840456) (nat_lit 4095) As22 tP22) = true :=
  by decide +kernel
theorem hQ22 : tQ22.all (stepQk (nat_lit 157412216095654840456) (nat_lit 8947848) (nat_lit 68)
  Et22 tP22 tQ22) = true :=
  by decide +kernel
theorem class22 : PoleClass 3 5 A22 E22 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V22 (nat_lit 68) tP22 tQ22 p l :=
  poleClass_of_checks F22 (As := As22) (nz := (nat_lit 4095)) (Es := Es22)
    (Et := Et22) (C := C22) (mk := (nat_lit 1486337164665566081771673940372138214195227490509816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP22 hQ22 (by decide +kernel)
theorem codes22 : codesOk 3 5 (nat_lit 26) A22 E22 tE22 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 22. -/
def tL22 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node .leaf (nat_lit 69921)
  (nat_lit 3) .leaf)) (nat_lit 69922) (nat_lit 3) (.node (.node .leaf (nat_lit 69923) (nat_lit 3)
  .leaf) (nat_lit 69937) (nat_lit 3) (.node .leaf (nat_lit 69938) (nat_lit 3) .leaf))) (nat_lit
  70161) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 70162) (nat_lit 2) .leaf) (nat_lit
  70163) (nat_lit 2) .leaf) (nat_lit 70177) (nat_lit 1) (.node .leaf (nat_lit 70178) (nat_lit 2)
  .leaf)) (nat_lit 70193) (nat_lit 2) (.node (.node .leaf (nat_lit 70417) (nat_lit 2) .leaf)
  (nat_lit 70418) (nat_lit 2) (.node .leaf (nat_lit 70433) (nat_lit 1) .leaf)))) (nat_lit 70673)
  (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit
  74002) (nat_lit 2) .leaf) (nat_lit 74003) (nat_lit 2) (.node .leaf (nat_lit 74017) (nat_lit 1)
  .leaf)) (nat_lit 74018) (nat_lit 2) (.node (.node .leaf (nat_lit 74033) (nat_lit 2) .leaf)
  (nat_lit 74257) (nat_lit 1) (.node .leaf (nat_lit 74258) (nat_lit 2) .leaf))) (nat_lit 74273)
  (nat_lit 1) (.node (.node (.node .leaf (nat_lit 74513) (nat_lit 1) .leaf) (nat_lit 135441)
  (nat_lit 3) (.node .leaf (nat_lit 135442) (nat_lit 3) .leaf)) (nat_lit 135443) (nat_lit 3)
  (.node (.node .leaf (nat_lit 135457) (nat_lit 3) .leaf) (nat_lit 135458) (nat_lit 3) (.node
  .leaf (nat_lit 135473) (nat_lit 3) .leaf))))) (nat_lit 135697) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 135698) (nat_lit 2) .leaf) (nat_lit 135713) (nat_lit 2)
  .leaf) (nat_lit 135953) (nat_lit 0) (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf)) (nat_lit
  139538) (nat_lit 2) (.node (.node .leaf (nat_lit 139553) (nat_lit 2) .leaf) (nat_lit 139793)
  (nat_lit 0) (.node .leaf (nat_lit 200977) (nat_lit 2) .leaf))) (nat_lit 1118481) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483)
  (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit 1118498) (nat_lit 3)
  .leaf)) (nat_lit 1118513) (nat_lit 3) (.node (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf)
  (nat_lit 1118738) (nat_lit 3) (.node .leaf (nat_lit 1118753) (nat_lit 3) .leaf)))) (nat_lit
  1118993) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 1122577) (nat_lit 3)
  .leaf) (nat_lit 1122578) (nat_lit 3) .leaf) (nat_lit 1122833) (nat_lit 3) (.node .leaf (nat_lit
  1184017) (nat_lit 3) .leaf)) (nat_lit 1184033) (nat_lit 3) (.node (.node .leaf (nat_lit 1184273)
  (nat_lit 3) .leaf) (nat_lit 1188113) (nat_lit 3) (.node .leaf (nat_lit 2167057) (nat_lit 3)
  .leaf))) (nat_lit 2167058) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2167059) (nat_lit 3)
  .leaf) (nat_lit 2167073) (nat_lit 3) (.node .leaf (nat_lit 2167313) (nat_lit 3) .leaf)) (nat_lit
  2167314) (nat_lit 3) (.node (.node .leaf (nat_lit 2167329) (nat_lit 3) .leaf) (nat_lit 2167569)
  (nat_lit 3) (.node .leaf (nat_lit 2171153) (nat_lit 3) .leaf))))))
theorem labs22 : tL22.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V22
  (nat_lit 68) tP22 tQ22 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 22 with their checks. -/
noncomputable def cert22 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 26), A22, E22, tE22, tL22, _, class22, codes22, labs22⟩

/-- The orders for the states without numerators. -/
def tP23 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit 16)
  (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node
  (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258)
  (nat_lit 2) (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18)
  .leaf))) (nat_lit 514) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 768) (nat_lit 17)
  .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4112) (nat_lit 10) (.node (.node .leaf
  (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit 4352) (nat_lit 18) .leaf)) (nat_lit 4608) (nat_lit
  18) (.node (.node (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8208) (nat_lit 26)
  .leaf) (nat_lit 8224) (nat_lit 10) (.node .leaf (nat_lit 8448) (nat_lit 26) .leaf)))) (nat_lit
  65536) (nat_lit 33) (.node (.node (.node (.node (.node .leaf (nat_lit 1048576) (nat_lit 41)
  .leaf) (nat_lit 1048577) (nat_lit 2) .leaf) (nat_lit 1052672) (nat_lit 26) (.node (.node .leaf
  (nat_lit 1056768) (nat_lit 26) .leaf) (nat_lit 1114112) (nat_lit 34) .leaf)) (nat_lit 2097152)
  (nat_lit 41) (.node (.node (.node .leaf (nat_lit 2101248) (nat_lit 42) .leaf) (nat_lit 2105344)
  (nat_lit 26) .leaf) (nat_lit 2162688) (nat_lit 42) (.node (.node .leaf (nat_lit 2166784)
  (nat_lit 42) .leaf) (nat_lit 2228224) (nat_lit 34) .leaf))) (nat_lit 3149824) (nat_lit 42)
  (.node (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777232)
  (nat_lit 10) .leaf) (nat_lit 16777472) (nat_lit 18) (.node (.node .leaf (nat_lit 16777728)
  (nat_lit 18) .leaf) (nat_lit 16777729) (nat_lit 18) .leaf)) (nat_lit 16777984) (nat_lit 18)
  (.node (.node (.node .leaf (nat_lit 16842752) (nat_lit 34) .leaf) (nat_lit 17956864) (nat_lit
  34) .leaf) (nat_lit 33554432) (nat_lit 49) (.node .leaf (nat_lit 33554688) (nat_lit 50)
  .leaf))))) (nat_lit 33554944) (nat_lit 18) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 33555200) (nat_lit 18) .leaf) (nat_lit 33619968) (nat_lit 50) .leaf) (nat_lit 33620224)
  (nat_lit 50) (.node (.node .leaf (nat_lit 33685504) (nat_lit 34) .leaf) (nat_lit 50331904)
  (nat_lit 50) .leaf)) (nat_lit 50332160) (nat_lit 18) (.node (.node (.node .leaf (nat_lit
  50332416) (nat_lit 18) .leaf) (nat_lit 50397440) (nat_lit 50) .leaf) (nat_lit 50397696) (nat_lit
  18) (.node (.node .leaf (nat_lit 50462976) (nat_lit 34) .leaf) (nat_lit 268435456) (nat_lit 57)
  .leaf))) (nat_lit 268435457) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 268435472)
  (nat_lit 10) .leaf) (nat_lit 268435473) (nat_lit 3) .leaf) (nat_lit 268435712) (nat_lit 18)
  (.node (.node .leaf (nat_lit 268435713) (nat_lit 3) .leaf) (nat_lit 268435714) (nat_lit 3)
  .leaf)) (nat_lit 268435968) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 268435969) (nat_lit
  19) .leaf) (nat_lit 268435970) (nat_lit 3) .leaf) (nat_lit 268436224) (nat_lit 18) (.node .leaf
  (nat_lit 268436225) (nat_lit 19) .leaf)))) (nat_lit 268439552) (nat_lit 26) (.node (.node (.node
  (.node (.node .leaf (nat_lit 268439568) (nat_lit 11) .leaf) (nat_lit 268439584) (nat_lit 11)
  .leaf) (nat_lit 268439808) (nat_lit 19) (.node (.node .leaf (nat_lit 268440064) (nat_lit 19)
  .leaf) (nat_lit 268443648) (nat_lit 26) .leaf)) (nat_lit 268443664) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 268443680) (nat_lit 11) .leaf) (nat_lit 268443904) (nat_lit 27) .leaf)
  (nat_lit 269484032) (nat_lit 42) (.node .leaf (nat_lit 269484033) (nat_lit 3) .leaf))) (nat_lit
  269488128) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 269492224) (nat_lit 27)
  .leaf) (nat_lit 269492240) (nat_lit 27) .leaf) (nat_lit 270532608) (nat_lit 42) (.node (.node
  .leaf (nat_lit 270532609) (nat_lit 43) .leaf) (nat_lit 270536704) (nat_lit 43) .leaf)) (nat_lit
  270540800) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 270598144) (nat_lit 42) .leaf)
  (nat_lit 270602240) (nat_lit 43) .leaf) (nat_lit 271585280) (nat_lit 43) (.node .leaf (nat_lit
  271589376) (nat_lit 27) .leaf)))))) (nat_lit 271650816) (nat_lit 43) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 285212672) (nat_lit 50) .leaf) (nat_lit 285212688) (nat_lit
  11) .leaf) (nat_lit 285212928) (nat_lit 19) (.node (.node .leaf (nat_lit 285213184) (nat_lit 19)
  .leaf) (nat_lit 285213185) (nat_lit 19) .leaf)) (nat_lit 285213440) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 285213441) (nat_lit 19) .leaf) (nat_lit 286326784) (nat_lit 35) .leaf)
  (nat_lit 287440896) (nat_lit 35) (.node (.node .leaf (nat_lit 301989888) (nat_lit 50) .leaf)
  (nat_lit 301990144) (nat_lit 51) .leaf))) (nat_lit 301990400) (nat_lit 19) (.node (.node (.node
  (.node .leaf (nat_lit 301990656) (nat_lit 19) .leaf) (nat_lit 301990657) (nat_lit 19) .leaf)
  (nat_lit 302055424) (nat_lit 50) (.node (.node .leaf (nat_lit 302055680) (nat_lit 51) .leaf)
  (nat_lit 303169536) (nat_lit 35) .leaf)) (nat_lit 318767360) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 318767616) (nat_lit 19) .leaf) (nat_lit 318767872) (nat_lit 19) .leaf) (nat_lit
  318832896) (nat_lit 51) (.node .leaf (nat_lit 318833152) (nat_lit 19) .leaf)))) (nat_lit
  318898432) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit 536870912) (nat_lit
  57) .leaf) (nat_lit 536870913) (nat_lit 58) .leaf) (nat_lit 536871168) (nat_lit 58) (.node
  (.node .leaf (nat_lit 536871169) (nat_lit 59) .leaf) (nat_lit 536871424) (nat_lit 18) .leaf))
  (nat_lit 536871425) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 536871680) (nat_lit 18)
  .leaf) (nat_lit 536871681) (nat_lit 19) .leaf) (nat_lit 536875008) (nat_lit 58) (.node .leaf
  (nat_lit 536875024) (nat_lit 59) .leaf))) (nat_lit 536875264) (nat_lit 59) (.node (.node (.node
  (.node .leaf (nat_lit 536875520) (nat_lit 19) .leaf) (nat_lit 536875776) (nat_lit 19) .leaf)
  (nat_lit 536879104) (nat_lit 26) (.node (.node .leaf (nat_lit 536879120) (nat_lit 27) .leaf)
  (nat_lit 536879360) (nat_lit 27) .leaf)) (nat_lit 536879616) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 536883200) (nat_lit 26) .leaf) (nat_lit 536883456) (nat_lit 27) .leaf) (nat_lit
  537919488) (nat_lit 58) (.node .leaf (nat_lit 537919489) (nat_lit 59) .leaf))))) (nat_lit
  537919744) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 537919745)
  (nat_lit 59) .leaf) (nat_lit 537923584) (nat_lit 59) .leaf) (nat_lit 537923840) (nat_lit 59)
  (.node (.node .leaf (nat_lit 537927680) (nat_lit 27) .leaf) (nat_lit 537927696) (nat_lit 27)
  .leaf)) (nat_lit 537927936) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 537931776) (nat_lit
  27) .leaf) (nat_lit 537932032) (nat_lit 27) .leaf) (nat_lit 538968064) (nat_lit 42) (.node
  (.node .leaf (nat_lit 538968065) (nat_lit 43) .leaf) (nat_lit 538972160) (nat_lit 43) .leaf)))
  (nat_lit 538976256) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 538980352) (nat_lit
  27) .leaf) (nat_lit 540020736) (nat_lit 43) .leaf) (nat_lit 540024832) (nat_lit 27) (.node
  (.node .leaf (nat_lit 540028928) (nat_lit 27) .leaf) (nat_lit 540086272) (nat_lit 43) .leaf))
  (nat_lit 540090368) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 553648128) (nat_lit 58)
  .leaf) (nat_lit 553648384) (nat_lit 59) .leaf) (nat_lit 553648640) (nat_lit 19) (.node .leaf
  (nat_lit 553648641) (nat_lit 19) .leaf)))) (nat_lit 553648896) (nat_lit 19) (.node (.node (.node
  (.node (.node .leaf (nat_lit 553648897) (nat_lit 19) .leaf) (nat_lit 553652224) (nat_lit 58)
  .leaf) (nat_lit 553652240) (nat_lit 59) (.node (.node .leaf (nat_lit 553652480) (nat_lit 59)
  .leaf) (nat_lit 553652736) (nat_lit 19) .leaf)) (nat_lit 553652992) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 554696704) (nat_lit 58) .leaf) (nat_lit 554696960) (nat_lit 59) .leaf)
  (nat_lit 554700800) (nat_lit 59) (.node .leaf (nat_lit 554701056) (nat_lit 59) .leaf))) (nat_lit
  555810816) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 555814912) (nat_lit 43)
  .leaf) (nat_lit 556929024) (nat_lit 35) .leaf) (nat_lit 570425344) (nat_lit 50) (.node (.node
  .leaf (nat_lit 570425600) (nat_lit 51) .leaf) (nat_lit 570425856) (nat_lit 19) .leaf)) (nat_lit
  570426112) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 570426113) (nat_lit 19) .leaf)
  (nat_lit 571539456) (nat_lit 51) .leaf) (nat_lit 571539712) (nat_lit 51) (.node .leaf (nat_lit
  572653568) (nat_lit 35) .leaf))))))) (nat_lit 587202816) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 587203072) (nat_lit 19) .leaf) (nat_lit
  587203328) (nat_lit 19) .leaf) (nat_lit 587268352) (nat_lit 51) (.node (.node .leaf (nat_lit
  587268608) (nat_lit 19) .leaf) (nat_lit 588382464) (nat_lit 35) .leaf)) (nat_lit 805306368)
  (nat_lit 57) (.node (.node (.node .leaf (nat_lit 805306624) (nat_lit 58) .leaf) (nat_lit
  805306625) (nat_lit 59) .leaf) (nat_lit 805306880) (nat_lit 18) (.node (.node .leaf (nat_lit
  805306881) (nat_lit 19) .leaf) (nat_lit 805307137) (nat_lit 19) .leaf))) (nat_lit 805310464)
  (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 805310720) (nat_lit 59) .leaf) (nat_lit
  805310976) (nat_lit 19) .leaf) (nat_lit 805311232) (nat_lit 19) (.node (.node .leaf (nat_lit
  805314560) (nat_lit 26) .leaf) (nat_lit 805314816) (nat_lit 27) .leaf)) (nat_lit 805315072)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 805318912) (nat_lit 27) .leaf) (nat_lit
  806354944) (nat_lit 58) .leaf) (nat_lit 806355200) (nat_lit 58) (.node .leaf (nat_lit 806355201)
  (nat_lit 59) .leaf)))) (nat_lit 806355456) (nat_lit 18) (.node (.node (.node (.node (.node .leaf
  (nat_lit 806355457) (nat_lit 19) .leaf) (nat_lit 806359040) (nat_lit 59) .leaf) (nat_lit
  806359296) (nat_lit 59) (.node (.node .leaf (nat_lit 806359552) (nat_lit 19) .leaf) (nat_lit
  806363136) (nat_lit 27) .leaf)) (nat_lit 806363392) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 806363648) (nat_lit 19) .leaf) (nat_lit 806367232) (nat_lit 27) .leaf) (nat_lit
  806367488) (nat_lit 27) (.node (.node .leaf (nat_lit 807403520) (nat_lit 42) .leaf) (nat_lit
  807403776) (nat_lit 42) .leaf))) (nat_lit 807403777) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 807407616) (nat_lit 43) .leaf) (nat_lit 807407872) (nat_lit 43) .leaf) (nat_lit
  807411712) (nat_lit 27) (.node (.node .leaf (nat_lit 807411968) (nat_lit 27) .leaf) (nat_lit
  807415808) (nat_lit 27) .leaf)) (nat_lit 807416064) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 808456192) (nat_lit 43) .leaf) (nat_lit 808460288) (nat_lit 27) .leaf) (nat_lit
  808464384) (nat_lit 27) (.node .leaf (nat_lit 822083584) (nat_lit 58) .leaf))))) (nat_lit
  822083840) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 822084096)
  (nat_lit 19) .leaf) (nat_lit 822084097) (nat_lit 19) .leaf) (nat_lit 822084352) (nat_lit 19)
  (.node (.node .leaf (nat_lit 822084353) (nat_lit 19) .leaf) (nat_lit 822087680) (nat_lit 58)
  .leaf)) (nat_lit 822087936) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 822088192) (nat_lit
  19) .leaf) (nat_lit 822088448) (nat_lit 19) .leaf) (nat_lit 822091776) (nat_lit 26) (.node
  (.node .leaf (nat_lit 822092032) (nat_lit 27) .leaf) (nat_lit 822092288) (nat_lit 19) .leaf)))
  (nat_lit 823132160) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 823132416) (nat_lit
  59) .leaf) (nat_lit 823132672) (nat_lit 19) .leaf) (nat_lit 823132673) (nat_lit 19) (.node
  (.node .leaf (nat_lit 823136256) (nat_lit 59) .leaf) (nat_lit 823136512) (nat_lit 59) .leaf))
  (nat_lit 823136768) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 823140352) (nat_lit 27)
  .leaf) (nat_lit 823140608) (nat_lit 27) .leaf) (nat_lit 823140864) (nat_lit 19) (.node .leaf
  (nat_lit 824180736) (nat_lit 42) .leaf)))) (nat_lit 824180992) (nat_lit 43) (.node (.node (.node
  (.node (.node .leaf (nat_lit 824184832) (nat_lit 43) .leaf) (nat_lit 824185088) (nat_lit 43)
  .leaf) (nat_lit 824188928) (nat_lit 27) (.node (.node .leaf (nat_lit 824189184) (nat_lit 27)
  .leaf) (nat_lit 825298944) (nat_lit 43) .leaf)) (nat_lit 825303040) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 838860800) (nat_lit 50) .leaf) (nat_lit 838861056) (nat_lit 51) .leaf)
  (nat_lit 838861312) (nat_lit 19) (.node .leaf (nat_lit 838861568) (nat_lit 19) .leaf))) (nat_lit
  838861569) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 838864896) (nat_lit 50)
  .leaf) (nat_lit 838865152) (nat_lit 51) .leaf) (nat_lit 838865408) (nat_lit 19) (.node (.node
  .leaf (nat_lit 838865664) (nat_lit 19) .leaf) (nat_lit 839909376) (nat_lit 50) .leaf)) (nat_lit
  839909632) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 839909888) (nat_lit 19) .leaf)
  (nat_lit 839913472) (nat_lit 51) .leaf) (nat_lit 839913728) (nat_lit 51) (.node .leaf (nat_lit
  839913984) (nat_lit 19) .leaf)))))) (nat_lit 841023488) (nat_lit 43) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 841023744) (nat_lit 43) .leaf) (nat_lit 841027584) (nat_lit
  43) .leaf) (nat_lit 841027840) (nat_lit 43) (.node (.node .leaf (nat_lit 842141696) (nat_lit 35)
  .leaf) (nat_lit 855638272) (nat_lit 51) .leaf)) (nat_lit 855638528) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 855638784) (nat_lit 19) .leaf) (nat_lit 856752128) (nat_lit 51) .leaf)
  (nat_lit 856752384) (nat_lit 51) (.node (.node .leaf (nat_lit 856752640) (nat_lit 19) .leaf)
  (nat_lit 857866496) (nat_lit 35) .leaf))) (nat_lit 1073746176) (nat_lit 59) (.node (.node (.node
  (.node .leaf (nat_lit 1074790400) (nat_lit 58) .leaf) (nat_lit 1074790656) (nat_lit 58) .leaf)
  (nat_lit 1074794496) (nat_lit 59) (.node (.node .leaf (nat_lit 1074794752) (nat_lit 59) .leaf)
  (nat_lit 1074795008) (nat_lit 19) .leaf)) (nat_lit 1074798848) (nat_lit 27) (.node (.node (.node
  .leaf (nat_lit 1075843072) (nat_lit 43) .leaf) (nat_lit 1075843328) (nat_lit 43) .leaf) (nat_lit
  1075847424) (nat_lit 27) (.node .leaf (nat_lit 1090519040) (nat_lit 58) .leaf)))) (nat_lit
  1090519296) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit 1090523136) (nat_lit
  58) .leaf) (nat_lit 1090523392) (nat_lit 59) .leaf) (nat_lit 1090527488) (nat_lit 27) (.node
  (.node .leaf (nat_lit 1091567616) (nat_lit 58) .leaf) (nat_lit 1091567872) (nat_lit 59) .leaf))
  (nat_lit 1091568128) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 1091571712) (nat_lit 59)
  .leaf) (nat_lit 1091571968) (nat_lit 59) .leaf) (nat_lit 1091572224) (nat_lit 19) (.node .leaf
  (nat_lit 1091572480) (nat_lit 19) .leaf))) (nat_lit 1091575808) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 1091576064) (nat_lit 27) .leaf) (nat_lit 1091576320) (nat_lit 19)
  .leaf) (nat_lit 1091580160) (nat_lit 27) (.node (.node .leaf (nat_lit 1092616192) (nat_lit 42)
  .leaf) (nat_lit 1092616448) (nat_lit 43) .leaf)) (nat_lit 1092620288) (nat_lit 43) (.node (.node
  (.node .leaf (nat_lit 1092620544) (nat_lit 43) .leaf) (nat_lit 1092620800) (nat_lit 19) .leaf)
  (nat_lit 1092624384) (nat_lit 27) (.node .leaf (nat_lit 1092624640) (nat_lit 27) .leaf)))))
  (nat_lit 1092624896) (nat_lit 19) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1092628480) (nat_lit 27) .leaf) (nat_lit 1092628736) (nat_lit 27) .leaf) (nat_lit 1093668864)
  (nat_lit 43) (.node (.node .leaf (nat_lit 1093669120) (nat_lit 43) .leaf) (nat_lit 1093672960)
  (nat_lit 27) .leaf)) (nat_lit 1093673216) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  1093677056) (nat_lit 27) .leaf) (nat_lit 1093677312) (nat_lit 27) .leaf) (nat_lit 1107296512)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1107300608) (nat_lit 51) .leaf) (nat_lit 1108344832)
  (nat_lit 50) .leaf))) (nat_lit 1108345088) (nat_lit 51) (.node (.node (.node (.node .leaf
  (nat_lit 1108345344) (nat_lit 19) .leaf) (nat_lit 1108345600) (nat_lit 19) .leaf) (nat_lit
  1108348928) (nat_lit 51) (.node (.node .leaf (nat_lit 1108349184) (nat_lit 51) .leaf) (nat_lit
  1108349440) (nat_lit 19) .leaf)) (nat_lit 1108349696) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 1108353280) (nat_lit 27) .leaf) (nat_lit 1108353536) (nat_lit 19) .leaf) (nat_lit
  1109393408) (nat_lit 42) (.node .leaf (nat_lit 1109393664) (nat_lit 43) .leaf)))) (nat_lit
  1109393920) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 1109397504) (nat_lit
  43) .leaf) (nat_lit 1109397760) (nat_lit 43) .leaf) (nat_lit 1109398016) (nat_lit 19) (.node
  (.node .leaf (nat_lit 1109401600) (nat_lit 27) .leaf) (nat_lit 1109401856) (nat_lit 27) .leaf))
  (nat_lit 1109402112) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 1110511616) (nat_lit 43)
  .leaf) (nat_lit 1110511872) (nat_lit 43) .leaf) (nat_lit 1110515712) (nat_lit 27) (.node .leaf
  (nat_lit 1110515968) (nat_lit 27) .leaf))) (nat_lit 1125122304) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 1125122560) (nat_lit 19) .leaf) (nat_lit 1125122816) (nat_lit 19)
  .leaf) (nat_lit 1125126400) (nat_lit 51) (.node (.node .leaf (nat_lit 1125126656) (nat_lit 19)
  .leaf) (nat_lit 1125126912) (nat_lit 19) .leaf)) (nat_lit 1126236416) (nat_lit 43) (.node (.node
  (.node .leaf (nat_lit 1126236672) (nat_lit 19) .leaf) (nat_lit 1126240512) (nat_lit 43) .leaf)
  (nat_lit 1126240768) (nat_lit 19) (.node .leaf (nat_lit 1127354624) (nat_lit 35) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ23 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914323419392)
  (nat_lit 41) .leaf) (nat_lit 75557863725914323419648) (nat_lit 41) .leaf) (nat_lit
  75557863725914323423232) (nat_lit 41) (.node .leaf (nat_lit 75557863725914323423488) (nat_lit
  41) .leaf)) (nat_lit 75557863725914323423744) (nat_lit 42) (.node (.node .leaf (nat_lit
  75557863725914323427328) (nat_lit 41) .leaf) (nat_lit 75557863725914323427584) (nat_lit 42)
  (.node .leaf (nat_lit 75557863725914324471808) (nat_lit 42) .leaf))) (nat_lit
  75557863725914324475904) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  75557863725914324537344) (nat_lit 42) .leaf) (nat_lit 75557863725914340196608) (nat_lit 42)
  (.node .leaf (nat_lit 75557863725914340196864) (nat_lit 42) .leaf)) (nat_lit
  75557863725914340262144) (nat_lit 42) (.node (.node .leaf (nat_lit 75557863725914591855106)
  (nat_lit 43) .leaf) (nat_lit 75557863725914591858944) (nat_lit 42) (.node .leaf (nat_lit
  75557863725914591858961) (nat_lit 43) .leaf)))) (nat_lit 75557863725914591859200) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 75557863725914591859201) (nat_lit 43) .leaf) (nat_lit
  75557863725914591859456) (nat_lit 43) (.node .leaf (nat_lit 75557863725914591862816) (nat_lit
  43) .leaf)) (nat_lit 75557863725914591863040) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914591863056) (nat_lit 43) .leaf) (nat_lit 75557863725914591863296) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914592907264) (nat_lit 43) .leaf))) (nat_lit
  75557863725914592907520) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914592911360) (nat_lit 43) .leaf) (nat_lit 75557863725914592911616) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914594021376) (nat_lit 43) .leaf)) (nat_lit
  75557863725914594025472) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914608632064)
  (nat_lit 43) .leaf) (nat_lit 75557863725914608632320) (nat_lit 43) (.node .leaf (nat_lit
  75557863725914608632321) (nat_lit 43) .leaf))))) (nat_lit 75557863725914608632576) (nat_lit 43)
  (.node (.node (.node (.node (.node .leaf (nat_lit 75557863725914608636160) (nat_lit 43) .leaf)
  (nat_lit 75557863725914608636176) (nat_lit 43) (.node .leaf (nat_lit 75557863725914608636416)
  (nat_lit 43) .leaf)) (nat_lit 75557863725914608636672) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914609746176) (nat_lit 43) .leaf) (nat_lit 75557863725914609750016) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914609750272) (nat_lit 43) .leaf))) (nat_lit
  75557863725914610864128) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914625409536) (nat_lit 43) .leaf) (nat_lit 75557863725914625409792) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914625474816) (nat_lit 43) .leaf)) (nat_lit
  75557863725914625475072) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914626588928)
  (nat_lit 43) .leaf) (nat_lit 75557863725914642252288) (nat_lit 43) (.node .leaf (nat_lit
  75557863725914642252544) (nat_lit 43) .leaf)))) (nat_lit 75557863725914642317824) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 75557863725914860294657) (nat_lit 43) .leaf) (nat_lit
  75557863725914860294913) (nat_lit 43) (.node .leaf (nat_lit 75557863725914860298752) (nat_lit
  43) .leaf)) (nat_lit 75557863725914861342977) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914861343233) (nat_lit 43) .leaf) (nat_lit 75557863725914861347072) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914861347328) (nat_lit 43) .leaf))) (nat_lit
  75557863725914862391553) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914862395392) (nat_lit 43) .leaf) (nat_lit 75557863725914862395648) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914877067777) (nat_lit 43) .leaf)) (nat_lit
  75557863725914877068033) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914877071872)
  (nat_lit 43) .leaf) (nat_lit 75557863725914877072128) (nat_lit 43) (.node .leaf (nat_lit
  75557863725914877075968) (nat_lit 43) .leaf)))))) (nat_lit 75557863725914878116353) (nat_lit 43)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 75557863725914878120192) (nat_lit 43)
  .leaf) (nat_lit 75557863725914878120448) (nat_lit 43) (.node .leaf (nat_lit
  75557863725914878120449) (nat_lit 43) .leaf)) (nat_lit 75557863725914878124288) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725914878124304) (nat_lit 43) .leaf) (nat_lit
  75557863725914878124544) (nat_lit 43) (.node .leaf (nat_lit 75557863725914879234304) (nat_lit
  43) .leaf))) (nat_lit 75557863725914879238144) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914879238400) (nat_lit 43) .leaf) (nat_lit 75557863725914893844992) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914893845248) (nat_lit 43) .leaf)) (nat_lit
  75557863725914893845249) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914893849088)
  (nat_lit 43) .leaf) (nat_lit 75557863725914893849344) (nat_lit 43) (.node .leaf (nat_lit
  75557863725914894959104) (nat_lit 43) .leaf)))) (nat_lit 75557863725914894962944) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 75557863725914894963200) (nat_lit 43) .leaf) (nat_lit
  75557863725914896077056) (nat_lit 43) (.node .leaf (nat_lit 75557863725914910687744) (nat_lit
  43) .leaf)) (nat_lit 75557863725914910688000) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914911801856) (nat_lit 43) .leaf) (nat_lit 75557863725915146555905) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915146556161) (nat_lit 43) .leaf))) (nat_lit
  75557863725915146560000) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725915146560256) (nat_lit 43) .leaf) (nat_lit 75557863725915146564096) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915147604481) (nat_lit 43) .leaf)) (nat_lit
  75557863725915147608320) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915147608576)
  (nat_lit 43) .leaf) (nat_lit 75557863725915147612416) (nat_lit 43) (.node .leaf (nat_lit
  75557863725915147612672) (nat_lit 43) .leaf))))) (nat_lit 75557863725915148722432) (nat_lit 43)
  (.node (.node (.node (.node (.node .leaf (nat_lit 75557863725915148726272) (nat_lit 43) .leaf)
  (nat_lit 75557863725915148726528) (nat_lit 43) (.node .leaf (nat_lit 75557863725915163329281)
  (nat_lit 43) .leaf)) (nat_lit 75557863725915163333120) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725915163333376) (nat_lit 43) .leaf) (nat_lit 75557863725915163337216) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915163337472) (nat_lit 43) .leaf))) (nat_lit
  75557863725915164447232) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725915164451072) (nat_lit 43) .leaf) (nat_lit 75557863725915164451328) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915165565184) (nat_lit 43) .leaf)) (nat_lit
  75557863725915180172032) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915180175872)
  (nat_lit 43) .leaf) (nat_lit 75557863725915180176128) (nat_lit 43) (.node .leaf (nat_lit
  75557863725915181289984) (nat_lit 43) .leaf)))) (nat_lit 75557863725915432821248) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 75557863725915432821504) (nat_lit 43) .leaf) (nat_lit
  75557863725915432825344) (nat_lit 43) (.node .leaf (nat_lit 75557863725915433935360) (nat_lit
  43) .leaf)) (nat_lit 75557863725915433939200) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725915433939456) (nat_lit 43) .leaf) (nat_lit 75557863725915449660160) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915449664000) (nat_lit 43) .leaf))) (nat_lit
  75557863725915449664256) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725915450778112) (nat_lit 43) .leaf) (nat_lit 151115727451828933173760) (nat_lit 43)
  (.node .leaf (nat_lit 151115727451829218386688) (nat_lit 43) .leaf)) (nat_lit
  151115727451829219500544) (nat_lit 43) (.node (.node .leaf (nat_lit 151115727451829235225344)
  (nat_lit 43) .leaf) (nat_lit 151115727451829487870721) (nat_lit 43) (.node .leaf (nat_lit
  151115727451829774201600) (nat_lit 43) .leaf)))))))
theorem hP23 : tP23.all (stepPk (nat_lit 38430716820228232) (nat_lit 511) As23 tP23) = true :=
  by decide +kernel
theorem hQ23 : tQ23.all (stepQk (nat_lit 38430716820228232) (nat_lit 8947848) (nat_lit 56) Et23
  tP23 tQ23) = true :=
  by decide +kernel
theorem class23 : PoleClass 3 5 A23 E23 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V23 (nat_lit 56) tP23 tQ23 p l :=
  poleClass_of_checks F23 (As := As23) (nz := (nat_lit 511)) (Es := Es23)
    (Et := Et23) (C := C23) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP23 hQ23 (by decide +kernel)
theorem codes23 : codesOk 3 5 (nat_lit 27) A23 E23 tE23 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 23. -/
def tL23 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) (.node .leaf (nat_lit 69907) (nat_lit 2) .leaf)) (nat_lit 69908) (nat_lit 2)
  (.node (.node .leaf (nat_lit 69921) (nat_lit 3) .leaf) (nat_lit 69922) (nat_lit 2) (.node .leaf
  (nat_lit 69923) (nat_lit 2) .leaf))) (nat_lit 69937) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 69938) (nat_lit 2) .leaf) (nat_lit 70161) (nat_lit 3) (.node .leaf (nat_lit 70162)
  (nat_lit 2) .leaf)) (nat_lit 70163) (nat_lit 2) (.node (.node .leaf (nat_lit 70177) (nat_lit 2)
  .leaf) (nat_lit 70178) (nat_lit 2) .leaf))) (nat_lit 74001) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 74002) (nat_lit 1) .leaf) (nat_lit 74017) (nat_lit 1) (.node .leaf
  (nat_lit 74018) (nat_lit 1) .leaf)) (nat_lit 74033) (nat_lit 1) (.node (.node .leaf (nat_lit
  74257) (nat_lit 2) .leaf) (nat_lit 135441) (nat_lit 3) (.node .leaf (nat_lit 135442) (nat_lit 1)
  .leaf))) (nat_lit 135443) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 135457) (nat_lit 2)
  .leaf) (nat_lit 135458) (nat_lit 2) (.node .leaf (nat_lit 135473) (nat_lit 2) .leaf)) (nat_lit
  135697) (nat_lit 1) (.node (.node .leaf (nat_lit 135698) (nat_lit 1) .leaf) (nat_lit 139537)
  (nat_lit 0) .leaf)))) (nat_lit 139538) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 200977) (nat_lit 2) .leaf) (nat_lit 200978) (nat_lit 1) (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf)) (nat_lit 1118482) (nat_lit 3) (.node (.node .leaf (nat_lit 1118483) (nat_lit
  3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit 1118498) (nat_lit 3) .leaf)))
  (nat_lit 1118513) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf)
  (nat_lit 1118738) (nat_lit 3) (.node .leaf (nat_lit 1118753) (nat_lit 3) .leaf)) (nat_lit
  1118993) (nat_lit 3) (.node (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit 1122578)
  (nat_lit 3) .leaf))) (nat_lit 1184017) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  1184018) (nat_lit 3) .leaf) (nat_lit 1184019) (nat_lit 2) (.node .leaf (nat_lit 1184033)
  (nat_lit 3) .leaf)) (nat_lit 1184273) (nat_lit 3) (.node (.node .leaf (nat_lit 1188113) (nat_lit
  3) .leaf) (nat_lit 1188114) (nat_lit 1) (.node .leaf (nat_lit 1249553) (nat_lit 3) .leaf)))
  (nat_lit 1249554) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 2167057) (nat_lit 3) .leaf)
  (nat_lit 2167073) (nat_lit 3) (.node .leaf (nat_lit 2232594) (nat_lit 3) .leaf)) (nat_lit
  2236689) (nat_lit 3) (.node (.node .leaf (nat_lit 2236690) (nat_lit 3) .leaf) (nat_lit 2298129)
  (nat_lit 3) .leaf)))))
theorem labs23 : tL23.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V23
  (nat_lit 56) tP23 tQ23 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 23 with their checks. -/
noncomputable def cert23 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 27), A23, E23, tE23, tL23, _, class23, codes23, labs23⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
