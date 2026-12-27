/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone9

/-!
# Classes of faces: tables of the pole orders

For the classes 29 to 29 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP29 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 256)
  (nat_lit 17) .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit 4097) (nat_lit 2)
  .leaf) (nat_lit 4098) (nat_lit 2) (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf))) (nat_lit
  4128) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf) (nat_lit
  4608) (nat_lit 18) .leaf) (nat_lit 8192) (nat_lit 25) (.node .leaf (nat_lit 8193) (nat_lit 26)
  .leaf)) (nat_lit 8194) (nat_lit 2) (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf)
  (nat_lit 8209) (nat_lit 26) (.node .leaf (nat_lit 8224) (nat_lit 10) .leaf)))) (nat_lit 8448)
  (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 8449) (nat_lit 26) .leaf)
  (nat_lit 8464) (nat_lit 26) .leaf) (nat_lit 8465) (nat_lit 26) (.node .leaf (nat_lit 8704)
  (nat_lit 18) .leaf)) (nat_lit 12288) (nat_lit 25) (.node (.node .leaf (nat_lit 12289) (nat_lit
  26) .leaf) (nat_lit 12290) (nat_lit 2) (.node .leaf (nat_lit 12304) (nat_lit 26) .leaf)))
  (nat_lit 12305) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 12306) (nat_lit 2)
  .leaf) (nat_lit 12320) (nat_lit 10) .leaf) (nat_lit 12321) (nat_lit 10) (.node .leaf (nat_lit
  12544) (nat_lit 26) .leaf)) (nat_lit 12545) (nat_lit 26) (.node (.node .leaf (nat_lit 12546)
  (nat_lit 2) .leaf) (nat_lit 12560) (nat_lit 26) (.node .leaf (nat_lit 12561) (nat_lit 26)
  .leaf))))) (nat_lit 12562) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  12576) (nat_lit 10) .leaf) (nat_lit 12577) (nat_lit 10) .leaf) (nat_lit 12800) (nat_lit 18)
  (.node .leaf (nat_lit 12801) (nat_lit 18) .leaf)) (nat_lit 12816) (nat_lit 18) (.node (.node
  .leaf (nat_lit 12817) (nat_lit 18) .leaf) (nat_lit 16657) (nat_lit 26) (.node .leaf (nat_lit
  16658) (nat_lit 2) .leaf))) (nat_lit 16673) (nat_lit 10) (.node (.node (.node (.node .leaf
  (nat_lit 16913) (nat_lit 18) .leaf) (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 1048576)
  (nat_lit 41) (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf)) (nat_lit 16777217) (nat_lit 2)
  (.node (.node .leaf (nat_lit 16777218) (nat_lit 2) .leaf) (nat_lit 16781314) (nat_lit 2) (.node
  .leaf (nat_lit 16842752) (nat_lit 34) .leaf)))) (nat_lit 17825792) (nat_lit 42) (.node (.node
  (.node (.node (.node .leaf (nat_lit 33554432) (nat_lit 49) .leaf) (nat_lit 33554433) (nat_lit
  50) .leaf) (nat_lit 33554434) (nat_lit 2) (.node .leaf (nat_lit 33619968) (nat_lit 50) .leaf))
  (nat_lit 33619969) (nat_lit 50) (.node (.node .leaf (nat_lit 34603008) (nat_lit 50) .leaf)
  (nat_lit 34603009) (nat_lit 50) (.node .leaf (nat_lit 50331649) (nat_lit 50) .leaf))) (nat_lit
  50331650) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 50397185) (nat_lit 50) .leaf) (nat_lit
  51380225) (nat_lit 50) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf)) (nat_lit
  4294967296) (nat_lit 65) (.node (.node .leaf (nat_lit 4294967312) (nat_lit 10) .leaf) (nat_lit
  4294967328) (nat_lit 10) (.node .leaf (nat_lit 4294971424) (nat_lit 10) .leaf)))))) (nat_lit
  4295032832) (nat_lit 34) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4563402752) (nat_lit 58) .leaf) (nat_lit 8589934592) (nat_lit 65) .leaf) (nat_lit 8589934608)
  (nat_lit 66) (.node .leaf (nat_lit 8589934624) (nat_lit 10) .leaf)) (nat_lit 8590000128)
  (nat_lit 66) (.node (.node .leaf (nat_lit 8590000144) (nat_lit 66) .leaf) (nat_lit 8858370048)
  (nat_lit 66) (.node .leaf (nat_lit 8858370064) (nat_lit 66) .leaf))) (nat_lit 12884901904)
  (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit 12884901920) (nat_lit 10) .leaf)
  (nat_lit 12884967440) (nat_lit 66) .leaf) (nat_lit 13153337360) (nat_lit 66) (.node .leaf
  (nat_lit 68719476736) (nat_lit 73) .leaf)) (nat_lit 68719476992) (nat_lit 18) (.node (.node
  .leaf (nat_lit 68719477248) (nat_lit 18) .leaf) (nat_lit 68719481344) (nat_lit 18) (.node .leaf
  (nat_lit 68720525312) (nat_lit 42) .leaf)))) (nat_lit 68987912192) (nat_lit 58) (.node (.node
  (.node (.node (.node .leaf (nat_lit 137438953472) (nat_lit 73) .leaf) (nat_lit 137438953728)
  (nat_lit 74) .leaf) (nat_lit 137438953984) (nat_lit 18) (.node .leaf (nat_lit 137440002048)
  (nat_lit 74) .leaf)) (nat_lit 137707388928) (nat_lit 74) (.node (.node .leaf (nat_lit
  206158430464) (nat_lit 74) .leaf) (nat_lit 1099511627776) (nat_lit 81) (.node .leaf (nat_lit
  1099511631872) (nat_lit 26) .leaf))) (nat_lit 1099511635968) (nat_lit 26) (.node (.node (.node
  .leaf (nat_lit 1099511635969) (nat_lit 26) .leaf) (nat_lit 1099511635984) (nat_lit 26) (.node
  .leaf (nat_lit 1099511635985) (nat_lit 26) .leaf)) (nat_lit 1099511636224) (nat_lit 26) (.node
  (.node .leaf (nat_lit 1099511636225) (nat_lit 26) .leaf) (nat_lit 1099511636240) (nat_lit 26)
  (.node .leaf (nat_lit 1099511636241) (nat_lit 26) .leaf))))) (nat_lit 1099511640064) (nat_lit
  26) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1099511640065) (nat_lit 26) .leaf)
  (nat_lit 1099511640066) (nat_lit 2) .leaf) (nat_lit 1099511640080) (nat_lit 26) (.node .leaf
  (nat_lit 1099511640081) (nat_lit 26) .leaf)) (nat_lit 1099511640082) (nat_lit 2) (.node (.node
  .leaf (nat_lit 1099511640096) (nat_lit 10) .leaf) (nat_lit 1099511640097) (nat_lit 10) (.node
  .leaf (nat_lit 1099511640320) (nat_lit 26) .leaf))) (nat_lit 1099511640321) (nat_lit 26) (.node
  (.node (.node (.node .leaf (nat_lit 1099511640322) (nat_lit 2) .leaf) (nat_lit 1099511640336)
  (nat_lit 26) .leaf) (nat_lit 1099511640337) (nat_lit 26) (.node .leaf (nat_lit 1099511640338)
  (nat_lit 2) .leaf)) (nat_lit 1099511640352) (nat_lit 10) (.node (.node .leaf (nat_lit
  1099511640353) (nat_lit 10) .leaf) (nat_lit 1099511640576) (nat_lit 18) (.node .leaf (nat_lit
  1099511640577) (nat_lit 18) .leaf)))) (nat_lit 1099511640592) (nat_lit 18) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1099511640593) (nat_lit 18) .leaf) (nat_lit 1099511644433) (nat_lit
  26) .leaf) (nat_lit 1099511644434) (nat_lit 2) (.node .leaf (nat_lit 1099511644435) (nat_lit 2)
  .leaf)) (nat_lit 1099511644449) (nat_lit 10) (.node (.node .leaf (nat_lit 1099511644450)
  (nat_lit 2) .leaf) (nat_lit 1099511644465) (nat_lit 10) (.node .leaf (nat_lit 1099511644689)
  (nat_lit 18) .leaf))) (nat_lit 1099511644690) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  1099511644705) (nat_lit 10) .leaf) (nat_lit 1099511644945) (nat_lit 18) (.node .leaf (nat_lit
  1099528404992) (nat_lit 50) .leaf)) (nat_lit 1099528409089) (nat_lit 3) (.node (.node .leaf
  (nat_lit 1099528413186) (nat_lit 3) .leaf) (nat_lit 1099528417283) (nat_lit 3) (.node .leaf
  (nat_lit 1099545182208) (nat_lit 50) .leaf))))))) (nat_lit 1099545182209) (nat_lit 50) (.node
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1099545186306) (nat_lit 3)
  .leaf) (nat_lit 1099545190403) (nat_lit 3) .leaf) (nat_lit 1099545247744) (nat_lit 50) (.node
  .leaf (nat_lit 1099545247745) (nat_lit 50) .leaf)) (nat_lit 1099546230784) (nat_lit 50) (.node
  (.node .leaf (nat_lit 1099546230785) (nat_lit 50) .leaf) (nat_lit 1099561959425) (nat_lit 50)
  (.node .leaf (nat_lit 1099561959426) (nat_lit 2) .leaf))) (nat_lit 1099561963523) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 1099562024961) (nat_lit 50) .leaf) (nat_lit
  1099562024962) (nat_lit 2) .leaf) (nat_lit 1099562090497) (nat_lit 34) (.node .leaf (nat_lit
  1099563008001) (nat_lit 50) .leaf)) (nat_lit 1099563008002) (nat_lit 2) (.node (.node .leaf
  (nat_lit 1099563073537) (nat_lit 50) .leaf) (nat_lit 1099564056577) (nat_lit 42) (.node .leaf
  (nat_lit 1103806595072) (nat_lit 66) .leaf)))) (nat_lit 1103806599184) (nat_lit 11) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1103806603296) (nat_lit 11) .leaf) (nat_lit
  1103806607408) (nat_lit 11) .leaf) (nat_lit 1103823437824) (nat_lit 35) (.node .leaf (nat_lit
  1103840280576) (nat_lit 35) .leaf)) (nat_lit 1108101562368) (nat_lit 66) (.node (.node .leaf
  (nat_lit 1108101562384) (nat_lit 66) .leaf) (nat_lit 1108101566496) (nat_lit 11) (.node .leaf
  (nat_lit 1108101570608) (nat_lit 11) .leaf))) (nat_lit 1108101627904) (nat_lit 66) (.node (.node
  (.node .leaf (nat_lit 1108101627920) (nat_lit 66) .leaf) (nat_lit 1108118470656) (nat_lit 35)
  (.node .leaf (nat_lit 1108369997824) (nat_lit 66) .leaf)) (nat_lit 1108369997840) (nat_lit 66)
  (.node (.node .leaf (nat_lit 1112396529680) (nat_lit 66) .leaf) (nat_lit 1112396529696) (nat_lit
  10) (.node .leaf (nat_lit 1112396533808) (nat_lit 11) .leaf))))) (nat_lit 1112396595216)
  (nat_lit 66) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1112396595232) (nat_lit
  10) .leaf) (nat_lit 1112396660752) (nat_lit 34) .leaf) (nat_lit 1112664965136) (nat_lit 66)
  (.node .leaf (nat_lit 1112664965152) (nat_lit 10) .leaf)) (nat_lit 1112665030672) (nat_lit 66)
  (.node (.node .leaf (nat_lit 1112933400592) (nat_lit 58) .leaf) (nat_lit 1168231104512) (nat_lit
  74) (.node .leaf (nat_lit 1168231108864) (nat_lit 19) .leaf))) (nat_lit 1168231113216) (nat_lit
  19) (.node (.node (.node (.node .leaf (nat_lit 1168231117568) (nat_lit 19) .leaf) (nat_lit
  1168248930304) (nat_lit 43) .leaf) (nat_lit 1168266756096) (nat_lit 43) (.node .leaf (nat_lit
  1172794507264) (nat_lit 59) .leaf)) (nat_lit 1177357910016) (nat_lit 59) (.node (.node .leaf
  (nat_lit 1236950581248) (nat_lit 74) .leaf) (nat_lit 1236950581504) (nat_lit 74) (.node .leaf
  (nat_lit 1236950585856) (nat_lit 19) .leaf)))) (nat_lit 1236950590208) (nat_lit 19) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1236951629824) (nat_lit 74) .leaf) (nat_lit
  1236951630080) (nat_lit 74) .leaf) (nat_lit 1236969455616) (nat_lit 43) (.node .leaf (nat_lit
  1237219016704) (nat_lit 74) .leaf)) (nat_lit 1237219016960) (nat_lit 74) (.node (.node .leaf
  (nat_lit 1241782419456) (nat_lit 59) .leaf) (nat_lit 1305670058240) (nat_lit 74) (.node .leaf
  (nat_lit 1305670058496) (nat_lit 18) .leaf))) (nat_lit 1305671106816) (nat_lit 74) (.node (.node
  (.node .leaf (nat_lit 1305938493696) (nat_lit 74) .leaf) (nat_lit 2199023255552) (nat_lit 81)
  (.node .leaf (nat_lit 2199023259648) (nat_lit 82) .leaf)) (nat_lit 2199023263744) (nat_lit 26)
  (.node (.node .leaf (nat_lit 2199023267840) (nat_lit 26) .leaf) (nat_lit 2199023267841) (nat_lit
  26) (.node .leaf (nat_lit 2199023267856) (nat_lit 26) .leaf)))))) (nat_lit 2199023267857)
  (nat_lit 26) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2199023268096)
  (nat_lit 26) .leaf) (nat_lit 2199023268097) (nat_lit 26) .leaf) (nat_lit 2199023268112) (nat_lit
  26) (.node .leaf (nat_lit 2199023268113) (nat_lit 26) .leaf)) (nat_lit 2199023272209) (nat_lit
  26) (.node (.node .leaf (nat_lit 2199023272210) (nat_lit 2) .leaf) (nat_lit 2199023272225)
  (nat_lit 10) (.node .leaf (nat_lit 2199023272226) (nat_lit 2) .leaf))) (nat_lit 2199023272465)
  (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 2199023272466) (nat_lit 2) .leaf)
  (nat_lit 2199023272481) (nat_lit 10) .leaf) (nat_lit 2199023272482) (nat_lit 2) (.node .leaf
  (nat_lit 2199040032768) (nat_lit 82) .leaf)) (nat_lit 2199040036864) (nat_lit 82) (.node (.node
  .leaf (nat_lit 2199040040961) (nat_lit 27) .leaf) (nat_lit 2199040045058) (nat_lit 3) (.node
  .leaf (nat_lit 2199040045074) (nat_lit 3) .leaf)))) (nat_lit 2199040045314) (nat_lit 3) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2199040045330) (nat_lit 3) .leaf) (nat_lit
  2199040049427) (nat_lit 3) .leaf) (nat_lit 2199056809984) (nat_lit 50) (.node .leaf (nat_lit
  2199056814081) (nat_lit 51) .leaf)) (nat_lit 2199056818178) (nat_lit 3) (.node (.node .leaf
  (nat_lit 2199056822275) (nat_lit 3) .leaf) (nat_lit 2199073587201) (nat_lit 50) (.node .leaf
  (nat_lit 2199073591298) (nat_lit 3) .leaf))) (nat_lit 2199073595395) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 2199073652736) (nat_lit 50) .leaf) (nat_lit 2199073652737) (nat_lit 50)
  (.node .leaf (nat_lit 2199073656834) (nat_lit 3) .leaf)) (nat_lit 2199074635776) (nat_lit 50)
  (.node (.node .leaf (nat_lit 2199074635777) (nat_lit 50) .leaf) (nat_lit 2199074639874) (nat_lit
  3) (.node .leaf (nat_lit 2199074701313) (nat_lit 50) .leaf))))) (nat_lit 2199074705410) (nat_lit
  3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2203318222848) (nat_lit 82) .leaf)
  (nat_lit 2203318226944) (nat_lit 82) .leaf) (nat_lit 2203318231056) (nat_lit 27) (.node .leaf
  (nat_lit 2203318235168) (nat_lit 11) .leaf)) (nat_lit 2203318235169) (nat_lit 11) (.node (.node
  .leaf (nat_lit 2203318235424) (nat_lit 11) .leaf) (nat_lit 2203318235425) (nat_lit 11) (.node
  .leaf (nat_lit 2203318239537) (nat_lit 11) .leaf))) (nat_lit 2203335000064) (nat_lit 82) (.node
  (.node (.node (.node .leaf (nat_lit 2203335004160) (nat_lit 82) .leaf) (nat_lit 2203335008273)
  (nat_lit 27) .leaf) (nat_lit 2203351842816) (nat_lit 51) (.node .leaf (nat_lit 2203351846913)
  (nat_lit 51) .leaf)) (nat_lit 2203368685569) (nat_lit 35) (.node (.node .leaf (nat_lit
  2207613190144) (nat_lit 66) .leaf) (nat_lit 2207613194256) (nat_lit 67) (.node .leaf (nat_lit
  2207613198368) (nat_lit 11) .leaf)))) (nat_lit 2207613202480) (nat_lit 11) (.node (.node (.node
  (.node (.node .leaf (nat_lit 2207630032896) (nat_lit 67) .leaf) (nat_lit 2207630037008) (nat_lit
  67) .leaf) (nat_lit 2207646875648) (nat_lit 35) (.node .leaf (nat_lit 2211908157456) (nat_lit
  66) .leaf)) (nat_lit 2211908161568) (nat_lit 11) (.node (.node .leaf (nat_lit 2211908165680)
  (nat_lit 11) .leaf) (nat_lit 2211908222976) (nat_lit 66) (.node .leaf (nat_lit 2211908222992)
  (nat_lit 66) .leaf))) (nat_lit 2211908227104) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  2211925065744) (nat_lit 35) .leaf) (nat_lit 2212176592896) (nat_lit 66) (.node .leaf (nat_lit
  2212176592912) (nat_lit 66) .leaf)) (nat_lit 2212176597024) (nat_lit 11) (.node (.node .leaf
  (nat_lit 2212176658448) (nat_lit 66) .leaf) (nat_lit 2212176662560) (nat_lit 11) (.node .leaf
  (nat_lit 2267742732288) (nat_lit 82) .leaf)))))))) (nat_lit 2267742736384) (nat_lit 82) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2267742740736) (nat_lit
  27) .leaf) (nat_lit 2267742745088) (nat_lit 19) .leaf) (nat_lit 2267742745089) (nat_lit 19)
  (.node .leaf (nat_lit 2267742745104) (nat_lit 19) .leaf)) (nat_lit 2267742745105) (nat_lit 19)
  (.node (.node .leaf (nat_lit 2267742749457) (nat_lit 19) .leaf) (nat_lit 2267759509504) (nat_lit
  82) (.node .leaf (nat_lit 2267759513600) (nat_lit 82) .leaf))) (nat_lit 2267759517953) (nat_lit
  27) (.node (.node (.node (.node .leaf (nat_lit 2267777335296) (nat_lit 51) .leaf) (nat_lit
  2267777339393) (nat_lit 51) .leaf) (nat_lit 2267795161089) (nat_lit 43) (.node .leaf (nat_lit
  2272037699584) (nat_lit 82) .leaf)) (nat_lit 2272037703680) (nat_lit 82) (.node (.node .leaf
  (nat_lit 2272037708048) (nat_lit 27) .leaf) (nat_lit 2272054476800) (nat_lit 82) (.node .leaf
  (nat_lit 2272054480896) (nat_lit 82) .leaf)))) (nat_lit 2272054485265) (nat_lit 27) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2276601102336) (nat_lit 67) .leaf) (nat_lit
  2276601106448) (nat_lit 67) .leaf) (nat_lit 2281164505104) (nat_lit 59) (.node .leaf (nat_lit
  2336462209024) (nat_lit 74) .leaf)) (nat_lit 2336462213376) (nat_lit 75) (.node (.node .leaf
  (nat_lit 2336462217728) (nat_lit 19) .leaf) (nat_lit 2336462222080) (nat_lit 19) (.node .leaf
  (nat_lit 2336480034816) (nat_lit 75) .leaf))) (nat_lit 2336480039168) (nat_lit 75) (.node (.node
  (.node (.node .leaf (nat_lit 2336497860608) (nat_lit 43) .leaf) (nat_lit 2341025611776) (nat_lit
  75) .leaf) (nat_lit 2341025616128) (nat_lit 75) (.node .leaf (nat_lit 2345589014528) (nat_lit
  59) .leaf)) (nat_lit 2405181686016) (nat_lit 74) (.node (.node .leaf (nat_lit 2405181690368)
  (nat_lit 19) .leaf) (nat_lit 2405181694720) (nat_lit 19) (.node .leaf (nat_lit 2405182734336)
  (nat_lit 74) .leaf))))) (nat_lit 2405182734592) (nat_lit 74) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 2405182738944) (nat_lit 19) .leaf) (nat_lit 2405200560384) (nat_lit 43)
  .leaf) (nat_lit 2405450121216) (nat_lit 74) (.node .leaf (nat_lit 2405450121472) (nat_lit 74)
  .leaf)) (nat_lit 2405450125824) (nat_lit 19) (.node (.node .leaf (nat_lit 2405451170048)
  (nat_lit 74) .leaf) (nat_lit 2410013524224) (nat_lit 59) (.node .leaf (nat_lit 3298534883328)
  (nat_lit 81) .leaf))) (nat_lit 3298534887424) (nat_lit 82) (.node (.node (.node (.node .leaf
  (nat_lit 3298534891520) (nat_lit 26) .leaf) (nat_lit 3298534895616) (nat_lit 26) .leaf) (nat_lit
  3298534899985) (nat_lit 26) (.node .leaf (nat_lit 3298551660544) (nat_lit 82) .leaf)) (nat_lit
  3298551664640) (nat_lit 82) (.node (.node .leaf (nat_lit 3298551668736) (nat_lit 26) .leaf)
  (nat_lit 3298551672833) (nat_lit 27) (.node .leaf (nat_lit 3298551677202) (nat_lit 3) .leaf))))
  (nat_lit 3298568437760) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  3298568441856) (nat_lit 50) .leaf) (nat_lit 3298568445953) (nat_lit 27) .leaf) (nat_lit
  3298568450050) (nat_lit 3) (.node .leaf (nat_lit 3298568454419) (nat_lit 3) .leaf)) (nat_lit
  3298585214976) (nat_lit 50) (.node (.node .leaf (nat_lit 3298585219073) (nat_lit 51) .leaf)
  (nat_lit 3298585223170) (nat_lit 3) (.node .leaf (nat_lit 3298585227267) (nat_lit 3) .leaf)))
  (nat_lit 3302829850624) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 3302829854720) (nat_lit
  82) .leaf) (nat_lit 3302829858816) (nat_lit 26) (.node .leaf (nat_lit 3302829862928) (nat_lit
  27) .leaf)) (nat_lit 3302829867297) (nat_lit 11) (.node (.node .leaf (nat_lit 3302846627840)
  (nat_lit 82) .leaf) (nat_lit 3302846631936) (nat_lit 82) (.node .leaf (nat_lit 3302846636032)
  (nat_lit 26) .leaf)))))) (nat_lit 3302846640145) (nat_lit 27) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 3302846644514) (nat_lit 3) .leaf) (nat_lit 3302863405056) (nat_lit
  50) .leaf) (nat_lit 3302863409152) (nat_lit 50) (.node .leaf (nat_lit 3302863413249) (nat_lit
  27) .leaf)) (nat_lit 3302863417362) (nat_lit 3) (.node (.node .leaf (nat_lit 3302880247808)
  (nat_lit 51) .leaf) (nat_lit 3302880251905) (nat_lit 51) (.node .leaf (nat_lit 3302880256002)
  (nat_lit 3) .leaf))) (nat_lit 3307124817920) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 3307124822016) (nat_lit 66) .leaf) (nat_lit 3307124826128) (nat_lit 27) .leaf) (nat_lit
  3307124830240) (nat_lit 11) (.node .leaf (nat_lit 3307124834609) (nat_lit 11) .leaf)) (nat_lit
  3307141595136) (nat_lit 66) (.node (.node .leaf (nat_lit 3307141599232) (nat_lit 66) .leaf)
  (nat_lit 3307141603344) (nat_lit 27) (.node .leaf (nat_lit 3307141607457) (nat_lit 11) .leaf))))
  (nat_lit 3307158437888) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  3307158441984) (nat_lit 51) .leaf) (nat_lit 3307158446097) (nat_lit 27) .leaf) (nat_lit
  3307175280640) (nat_lit 35) (.node .leaf (nat_lit 3307175284737) (nat_lit 35) .leaf)) (nat_lit
  3311419785216) (nat_lit 66) (.node (.node .leaf (nat_lit 3311419789328) (nat_lit 67) .leaf)
  (nat_lit 3311419793440) (nat_lit 11) (.node .leaf (nat_lit 3311419797552) (nat_lit 11) .leaf)))
  (nat_lit 3311436627968) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 3311436632080) (nat_lit
  67) .leaf) (nat_lit 3311436636192) (nat_lit 11) (.node .leaf (nat_lit 3311453470720) (nat_lit
  35) .leaf)) (nat_lit 3311453474832) (nat_lit 35) (.node (.node .leaf (nat_lit 3367254360064)
  (nat_lit 82) .leaf) (nat_lit 3367254364160) (nat_lit 82) (.node .leaf (nat_lit 3367254368256)
  (nat_lit 26) .leaf))))) (nat_lit 3367254372608) (nat_lit 27) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 3367254376977) (nat_lit 19) .leaf) (nat_lit 3367271137280) (nat_lit 82)
  .leaf) (nat_lit 3367271141376) (nat_lit 82) (.node .leaf (nat_lit 3367271145472) (nat_lit 26)
  .leaf)) (nat_lit 3367271149825) (nat_lit 27) (.node (.node .leaf (nat_lit 3367271154194)
  (nat_lit 3) .leaf) (nat_lit 3367287914496) (nat_lit 50) (.node .leaf (nat_lit 3367287918592)
  (nat_lit 50) .leaf))) (nat_lit 3367287922689) (nat_lit 27) (.node (.node (.node (.node .leaf
  (nat_lit 3367287927042) (nat_lit 3) .leaf) (nat_lit 3367305740288) (nat_lit 51) .leaf) (nat_lit
  3367305744385) (nat_lit 51) (.node .leaf (nat_lit 3367305748482) (nat_lit 3) .leaf)) (nat_lit
  3371549327360) (nat_lit 82) (.node (.node .leaf (nat_lit 3371549331456) (nat_lit 82) .leaf)
  (nat_lit 3371549335552) (nat_lit 26) (.node .leaf (nat_lit 3371549339920) (nat_lit 27) .leaf))))
  (nat_lit 3371549344289) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  3371566104576) (nat_lit 82) .leaf) (nat_lit 3371566108672) (nat_lit 82) .leaf) (nat_lit
  3371566112768) (nat_lit 26) (.node .leaf (nat_lit 3371566117137) (nat_lit 27) .leaf)) (nat_lit
  3371566121506) (nat_lit 3) (.node (.node .leaf (nat_lit 3371582881792) (nat_lit 50) .leaf)
  (nat_lit 3371582885888) (nat_lit 50) (.node .leaf (nat_lit 3371582889985) (nat_lit 27) .leaf)))
  (nat_lit 3371582894354) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 3371600773120) (nat_lit
  51) .leaf) (nat_lit 3371600777217) (nat_lit 51) (.node .leaf (nat_lit 3371600781314) (nat_lit 3)
  .leaf)) (nat_lit 3375844294656) (nat_lit 66) (.node (.node .leaf (nat_lit 3375844298752)
  (nat_lit 66) .leaf) (nat_lit 3375844302864) (nat_lit 27) (.node .leaf (nat_lit 3375844307232)
  (nat_lit 11) .leaf))))))) (nat_lit 3375861071872) (nat_lit 66) (.node (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 3375861075968) (nat_lit 66) .leaf) (nat_lit
  3375861080080) (nat_lit 27) .leaf) (nat_lit 3375861084449) (nat_lit 11) (.node .leaf (nat_lit
  3375877914624) (nat_lit 51) .leaf)) (nat_lit 3375877918720) (nat_lit 51) (.node (.node .leaf
  (nat_lit 3375877922833) (nat_lit 27) .leaf) (nat_lit 3380407697408) (nat_lit 67) (.node .leaf
  (nat_lit 3380407701520) (nat_lit 67) .leaf))) (nat_lit 3380407705632) (nat_lit 11) (.node (.node
  (.node (.node .leaf (nat_lit 3380424540160) (nat_lit 67) .leaf) (nat_lit 3380424544272) (nat_lit
  67) .leaf) (nat_lit 3380424548384) (nat_lit 11) (.node .leaf (nat_lit 3435973836800) (nat_lit
  74) .leaf)) (nat_lit 3435973840896) (nat_lit 74) (.node (.node .leaf (nat_lit 3435973845248)
  (nat_lit 27) .leaf) (nat_lit 3435973849600) (nat_lit 19) (.node .leaf (nat_lit 3435973853969)
  (nat_lit 19) .leaf)))) (nat_lit 3435990614016) (nat_lit 74) (.node (.node (.node (.node (.node
  .leaf (nat_lit 3435990618112) (nat_lit 74) .leaf) (nat_lit 3435990622464) (nat_lit 27) .leaf)
  (nat_lit 3435990626817) (nat_lit 19) (.node .leaf (nat_lit 3436008439808) (nat_lit 51) .leaf))
  (nat_lit 3436008443904) (nat_lit 51) (.node (.node .leaf (nat_lit 3436008448257) (nat_lit 27)
  .leaf) (nat_lit 3436026265600) (nat_lit 43) (.node .leaf (nat_lit 3436026269697) (nat_lit 43)
  .leaf))) (nat_lit 3440268804096) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 3440268808192)
  (nat_lit 74) .leaf) (nat_lit 3440268812544) (nat_lit 27) (.node .leaf (nat_lit 3440268816912)
  (nat_lit 19) .leaf)) (nat_lit 3440285581312) (nat_lit 74) (.node (.node .leaf (nat_lit
  3440285585408) (nat_lit 74) .leaf) (nat_lit 3440285589760) (nat_lit 27) (.node .leaf (nat_lit
  3440285594129) (nat_lit 19) .leaf))))) (nat_lit 3440303407104) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 3440303411200) (nat_lit 51) .leaf) (nat_lit 3440303415553)
  (nat_lit 27) .leaf) (nat_lit 3444832206848) (nat_lit 67) (.node .leaf (nat_lit 3444832210944)
  (nat_lit 67) .leaf)) (nat_lit 3444832215312) (nat_lit 27) (.node (.node .leaf (nat_lit
  3444848984064) (nat_lit 67) .leaf) (nat_lit 3444848988160) (nat_lit 67) (.node .leaf (nat_lit
  3444848992528) (nat_lit 27) .leaf))) (nat_lit 3449395609600) (nat_lit 59) (.node (.node (.node
  (.node .leaf (nat_lit 3449395613712) (nat_lit 59) .leaf) (nat_lit 3504693313536) (nat_lit 74)
  .leaf) (nat_lit 3504693317888) (nat_lit 75) (.node .leaf (nat_lit 3504693322240) (nat_lit 19)
  .leaf)) (nat_lit 3504693326592) (nat_lit 19) (.node (.node .leaf (nat_lit 3504711139328)
  (nat_lit 75) .leaf) (nat_lit 3504711143680) (nat_lit 75) (.node .leaf (nat_lit 3504711148032)
  (nat_lit 19) .leaf)))) (nat_lit 3504728965120) (nat_lit 43) (.node (.node (.node (.node (.node
  .leaf (nat_lit 3504728969472) (nat_lit 43) .leaf) (nat_lit 3509256716288) (nat_lit 75) .leaf)
  (nat_lit 3509256720640) (nat_lit 75) (.node .leaf (nat_lit 3509256724992) (nat_lit 19) .leaf))
  (nat_lit 3509274542080) (nat_lit 75) (.node (.node .leaf (nat_lit 3509274546432) (nat_lit 75)
  .leaf) (nat_lit 3509274550784) (nat_lit 19) (.node .leaf (nat_lit 3513820119040) (nat_lit 59)
  .leaf))) (nat_lit 3513820123392) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 4471077736448)
  (nat_lit 82) .leaf) (nat_lit 4471077740544) (nat_lit 26) (.node .leaf (nat_lit 4471077744640)
  (nat_lit 26) .leaf)) (nat_lit 4471077749009) (nat_lit 27) (.node (.node .leaf (nat_lit
  4471094513664) (nat_lit 50) .leaf) (nat_lit 4471094517760) (nat_lit 26) (.node .leaf (nat_lit
  4471094521857) (nat_lit 27) .leaf)))))) (nat_lit 4471094526226) (nat_lit 3) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 4471111290880) (nat_lit 50) .leaf) (nat_lit
  4471111294977) (nat_lit 27) .leaf) (nat_lit 4471111299074) (nat_lit 3) (.node .leaf (nat_lit
  4471111303443) (nat_lit 3) .leaf)) (nat_lit 4475372703744) (nat_lit 66) (.node (.node .leaf
  (nat_lit 4475372707840) (nat_lit 26) .leaf) (nat_lit 4475372711952) (nat_lit 27) (.node .leaf
  (nat_lit 4475372716321) (nat_lit 11) .leaf))) (nat_lit 4475389480960) (nat_lit 50) (.node (.node
  (.node (.node .leaf (nat_lit 4475389485056) (nat_lit 26) .leaf) (nat_lit 4475389489169) (nat_lit
  27) .leaf) (nat_lit 4475389493538) (nat_lit 3) (.node .leaf (nat_lit 4475406323712) (nat_lit 51)
  .leaf)) (nat_lit 4475406327809) (nat_lit 27) (.node (.node .leaf (nat_lit 4475406331922)
  (nat_lit 3) .leaf) (nat_lit 4479667671040) (nat_lit 66) (.node .leaf (nat_lit 4479667675152)
  (nat_lit 27) .leaf)))) (nat_lit 4479667679264) (nat_lit 11) (.node (.node (.node (.node (.node
  .leaf (nat_lit 4479667683633) (nat_lit 11) .leaf) (nat_lit 4479684513792) (nat_lit 51) .leaf)
  (nat_lit 4479684517904) (nat_lit 27) (.node .leaf (nat_lit 4479684522017) (nat_lit 11) .leaf))
  (nat_lit 4479701356544) (nat_lit 35) (.node (.node .leaf (nat_lit 4479701360657) (nat_lit 27)
  .leaf) (nat_lit 4539797213184) (nat_lit 74) (.node .leaf (nat_lit 4539797217280) (nat_lit 26)
  .leaf))) (nat_lit 4539797221632) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 4539797226001)
  (nat_lit 19) .leaf) (nat_lit 4539813990400) (nat_lit 50) (.node .leaf (nat_lit 4539813994496)
  (nat_lit 26) .leaf)) (nat_lit 4539813998849) (nat_lit 27) (.node (.node .leaf (nat_lit
  4539814003218) (nat_lit 3) .leaf) (nat_lit 4539831816192) (nat_lit 51) (.node .leaf (nat_lit
  4539831820289) (nat_lit 27) .leaf))))) (nat_lit 4539831824642) (nat_lit 3) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 4544092180480) (nat_lit 66) .leaf) (nat_lit 4544092184576)
  (nat_lit 26) .leaf) (nat_lit 4544092188944) (nat_lit 27) (.node .leaf (nat_lit 4544092193313)
  (nat_lit 11) .leaf)) (nat_lit 4544108957696) (nat_lit 50) (.node (.node .leaf (nat_lit
  4544108961792) (nat_lit 26) .leaf) (nat_lit 4544108966161) (nat_lit 27) (.node .leaf (nat_lit
  4544108970530) (nat_lit 3) .leaf))) (nat_lit 4544126849024) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 4544126853121) (nat_lit 27) .leaf) (nat_lit 4544126857490) (nat_lit 3)
  .leaf) (nat_lit 4548655583232) (nat_lit 67) (.node .leaf (nat_lit 4548655587344) (nat_lit 27)
  .leaf)) (nat_lit 4548655591712) (nat_lit 11) (.node (.node .leaf (nat_lit 4548672425984)
  (nat_lit 51) .leaf) (nat_lit 4548672430096) (nat_lit 27) (.node .leaf (nat_lit 4548672434465)
  (nat_lit 11) .leaf)))) (nat_lit 4608516689920) (nat_lit 74) (.node (.node (.node (.node (.node
  .leaf (nat_lit 4608516694272) (nat_lit 27) .leaf) (nat_lit 4608516698624) (nat_lit 19) .leaf)
  (nat_lit 4608516702993) (nat_lit 19) (.node .leaf (nat_lit 4608534515712) (nat_lit 51) .leaf))
  (nat_lit 4608534520064) (nat_lit 27) (.node (.node .leaf (nat_lit 4608534524417) (nat_lit 19)
  .leaf) (nat_lit 4608552341504) (nat_lit 43) (.node .leaf (nat_lit 4608552345857) (nat_lit 27)
  .leaf))) (nat_lit 4613080092672) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 4613080097024)
  (nat_lit 27) .leaf) (nat_lit 4613080101392) (nat_lit 19) (.node .leaf (nat_lit 4613097918464)
  (nat_lit 51) .leaf)) (nat_lit 4613097922816) (nat_lit 27) (.node (.node .leaf (nat_lit
  4613097927185) (nat_lit 19) .leaf) (nat_lit 4617643495424) (nat_lit 59) (.node .leaf (nat_lit
  4617643499792) (nat_lit 27) .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ29 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724781056)
  (nat_lit 40) .leaf) (nat_lit 309485009821345068724785153) (nat_lit 42) (.node .leaf (nat_lit
  309485009821345068724785168) (nat_lit 42) .leaf)) (nat_lit 309485009821345068724785169) (nat_lit
  42) (.node (.node .leaf (nat_lit 309485009821345068724785408) (nat_lit 42) .leaf) (nat_lit
  309485009821345068724785409) (nat_lit 42) .leaf)) (nat_lit 309485009821345068724785424) (nat_lit
  42) (.node (.node (.node .leaf (nat_lit 309485009821345068724789266) (nat_lit 42) .leaf)
  (nat_lit 309485009821345068724789281) (nat_lit 42) (.node .leaf (nat_lit
  309485009821345068724789506) (nat_lit 42) .leaf)) (nat_lit 309485009821345068724789521) (nat_lit
  42) (.node (.node .leaf (nat_lit 309485009821345068724789536) (nat_lit 42) .leaf) (nat_lit
  309485009821345068724789761) (nat_lit 42) .leaf))) (nat_lit 309485009821345068724789776)
  (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 309485009821345068741558273) (nat_lit
  42) .leaf) (nat_lit 309485009821345068741562370) (nat_lit 42) (.node .leaf (nat_lit
  309485009821345068741623809) (nat_lit 42) .leaf)) (nat_lit 309485009821345068742606849) (nat_lit
  42) (.node (.node .leaf (nat_lit 309485009821345073019748368) (nat_lit 42) .leaf) (nat_lit
  309485009821345073019752480) (nat_lit 42) .leaf)) (nat_lit 309485009821345073019813904) (nat_lit
  42) (.node (.node (.node .leaf (nat_lit 309485009821345073288183824) (nat_lit 42) .leaf)
  (nat_lit 309485009821345137444258048) (nat_lit 42) .leaf) (nat_lit 309485009821345137444262400)
  (nat_lit 42) (.node (.node .leaf (nat_lit 309485009821345137445306624) (nat_lit 42) .leaf)
  (nat_lit 309485009821345137712693504) (nat_lit 42) .leaf)))) (nat_lit
  309485009821346168236417297) (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821346168236421666) (nat_lit 42) .leaf) (nat_lit 309485009821346168253190145) (nat_lit
  43) (.node .leaf (nat_lit 309485009821346168253194258) (nat_lit 43) .leaf)) (nat_lit
  309485009821346168253194498) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821346168253194514) (nat_lit 43) .leaf) (nat_lit 309485009821346168271081474) (nat_lit
  43) .leaf)) (nat_lit 309485009821346172531380240) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 309485009821346172531384353) (nat_lit 43) .leaf) (nat_lit 309485009821346172531384608)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821346172531384609) (nat_lit 43) .leaf)) (nat_lit
  309485009821346172548222993) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821346236955889920) (nat_lit 43) .leaf) (nat_lit 309485009821346236955894273) (nat_lit
  43) .leaf))) (nat_lit 309485009821346236955894288) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 309485009821346236955894289) (nat_lit 43) .leaf) (nat_lit
  309485009821346236973715713) (nat_lit 43) (.node .leaf (nat_lit 309485009821346241519292688)
  (nat_lit 43) .leaf)) (nat_lit 309485009821347267764830755) (nat_lit 43) (.node (.node .leaf
  (nat_lit 309485009821347267781603603) (nat_lit 43) .leaf) (nat_lit 309485009821347267799490563)
  (nat_lit 43) .leaf)) (nat_lit 309485009821347272043020850) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 309485009821347272059793698) (nat_lit 43) .leaf) (nat_lit
  309485009821347272076632082) (nat_lit 43) .leaf) (nat_lit 309485009821347272094519298) (nat_lit
  43) (.node (.node .leaf (nat_lit 309485009821347276337983793) (nat_lit 43) .leaf) (nat_lit
  309485009821347276354822177) (nat_lit 43) .leaf))))) (nat_lit 309485009821347276371660817)
  (nat_lit 43) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821347280901447728) (nat_lit 43) .leaf) (nat_lit 309485009821347280918286368) (nat_lit
  43) (.node .leaf (nat_lit 309485009821347336467530530) (nat_lit 43) .leaf)) (nat_lit
  309485009821347336484303378) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821347336502124802) (nat_lit 43) .leaf) (nat_lit 309485009821347336520011778) (nat_lit
  43) .leaf)) (nat_lit 309485009821347340762493473) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 309485009821347340779266321) (nat_lit 43) .leaf) (nat_lit 309485009821347340779270690)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821347340797153281) (nat_lit 43) .leaf)) (nat_lit
  309485009821347340797157650) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821347345325891872) (nat_lit 43) .leaf) (nat_lit 309485009821347345342730256) (nat_lit
  43) .leaf))) (nat_lit 309485009821347345342734625) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 309485009821347349889355808) (nat_lit 43) .leaf) (nat_lit
  309485009821347405187003153) (nat_lit 43) (.node .leaf (nat_lit 309485009821347405204824577)
  (nat_lit 43) .leaf)) (nat_lit 309485009821347405222646017) (nat_lit 43) (.node (.node .leaf
  (nat_lit 309485009821347409750401552) (nat_lit 43) .leaf) (nat_lit 309485009821347409768222976)
  (nat_lit 43) .leaf)) (nat_lit 309485009821347409768227345) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 309485009821347414313799952) (nat_lit 43) .leaf) (nat_lit
  309485009821348440307679779) (nat_lit 43) .leaf) (nat_lit 309485009821348440325566739) (nat_lit
  43) (.node (.node .leaf (nat_lit 309485009821348444585869874) (nat_lit 43) .leaf) (nat_lit
  309485009821348444602708258) (nat_lit 43) .leaf)))) (nat_lit 309485009821348444620595218)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 309485009821348449149333809)
  (nat_lit 43) .leaf) (nat_lit 309485009821348449166172193) (nat_lit 43) (.node .leaf (nat_lit
  309485009821348509010379554) (nat_lit 43) .leaf)) (nat_lit 309485009821348509028200978) (nat_lit
  43) (.node (.node .leaf (nat_lit 309485009821348509046087938) (nat_lit 43) .leaf) (nat_lit
  309485009821348513573777953) (nat_lit 43) .leaf)) (nat_lit 309485009821348513591664913) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821348513591669282) (nat_lit 43) .leaf)
  (nat_lit 309485009821348518137241888) (nat_lit 43) .leaf) (nat_lit 309485009821348577999336209)
  (nat_lit 43) (.node (.node .leaf (nat_lit 309485009821348578017157633) (nat_lit 43) .leaf)
  (nat_lit 309485009821348582562734608) (nat_lit 43) .leaf))) (nat_lit
  309485009821349612851642915) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  309485009821349617397219890) (nat_lit 43) .leaf) (nat_lit 309485009821349617415106850) (nat_lit
  43) (.node .leaf (nat_lit 309485009821349681822712610) (nat_lit 43) .leaf)) (nat_lit
  309485009821349681840599570) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821349686386176545) (nat_lit 43) .leaf) (nat_lit 618970019642691241273008418) (nat_lit
  43) .leaf)) (nat_lit 618970019642691305698501138) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 618970019642691310244078113) (nat_lit 43) .leaf) (nat_lit 618970019642693582316454707)
  (nat_lit 43) .leaf) (nat_lit 618970019642693582334341667) (nat_lit 43) (.node (.node .leaf
  (nat_lit 618970019642693586879918642) (nat_lit 43) .leaf) (nat_lit 618970019642694755128853299)
  (nat_lit 43) .leaf))))))
theorem hP29 : tP29.all (stepPk (nat_lit 157412216095654840456) (nat_lit 4095) As29 tP29) = true :=
  by decide +kernel
theorem hQ29 : tQ29.all (stepQk (nat_lit 157412216095654840456) (nat_lit 8947848) (nat_lit 68)
  Et29 tP29 tQ29) = true :=
  by decide +kernel
theorem class29 : PoleClass 3 5 A29 E29 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V29 (nat_lit 68) tP29 tQ29 p l :=
  poleClass_of_checks F29 (As := As29) (nz := (nat_lit 4095)) (Es := Es29)
    (Et := Et29) (C := C29) (mk := (nat_lit 1486337164665566081771673940372138214195227490509816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP29 hQ29 (by decide +kernel)
theorem codes29 : codesOk 3 5 (nat_lit 33) A29 E29 tE29 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 29. -/
def tL29 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 2) .leaf) (nat_lit 69907) (nat_lit 2) (.node .leaf (nat_lit 69908)
  (nat_lit 2) .leaf)) (nat_lit 69921) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 69922)
  (nat_lit 2) .leaf) (nat_lit 69923) (nat_lit 2) .leaf) (nat_lit 69937) (nat_lit 2) (.node .leaf
  (nat_lit 69938) (nat_lit 2) .leaf))) (nat_lit 69953) (nat_lit 2) (.node (.node (.node (.node
  .leaf (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit 70162) (nat_lit 2) .leaf) (nat_lit 70163)
  (nat_lit 2) (.node .leaf (nat_lit 70177) (nat_lit 2) .leaf)) (nat_lit 70178) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 70193) (nat_lit 2) .leaf) (nat_lit 70417) (nat_lit 2) .leaf)
  (nat_lit 70418) (nat_lit 1) (.node .leaf (nat_lit 70673) (nat_lit 2) .leaf)))) (nat_lit 74001)
  (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 74002) (nat_lit 2) .leaf) (nat_lit
  74003) (nat_lit 2) .leaf) (nat_lit 74017) (nat_lit 2) (.node .leaf (nat_lit 74018) (nat_lit 2)
  .leaf)) (nat_lit 74033) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 74257) (nat_lit 0)
  .leaf) (nat_lit 74258) (nat_lit 0) .leaf) (nat_lit 74273) (nat_lit 0) (.node .leaf (nat_lit
  74513) (nat_lit 0) .leaf))) (nat_lit 78097) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 78098) (nat_lit 1) .leaf) (nat_lit 78113) (nat_lit 1) .leaf) (nat_lit 78353) (nat_lit
  0) (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf)) (nat_lit 135442) (nat_lit 2) (.node (.node
  .leaf (nat_lit 135443) (nat_lit 2) .leaf) (nat_lit 135457) (nat_lit 2) (.node .leaf (nat_lit
  135458) (nat_lit 2) .leaf))))) (nat_lit 135473) (nat_lit 2) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 135697) (nat_lit 0) .leaf) (nat_lit 135698) (nat_lit 0) .leaf) (nat_lit
  135713) (nat_lit 0) (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf)) (nat_lit 139538) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 139553) (nat_lit 0) .leaf) (nat_lit 139793) (nat_lit 0)
  .leaf) (nat_lit 143633) (nat_lit 0) (.node .leaf (nat_lit 205073) (nat_lit 0) .leaf))) (nat_lit
  205074) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf)) (nat_lit 1118498) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  1118513) (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3)
  (.node .leaf (nat_lit 1118753) (nat_lit 3) .leaf)))) (nat_lit 1118993) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3)
  .leaf) (nat_lit 1122833) (nat_lit 3) (.node .leaf (nat_lit 1122849) (nat_lit 2) .leaf)) (nat_lit
  1184017) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf) (nat_lit
  1184273) (nat_lit 3) .leaf) (nat_lit 1184289) (nat_lit 2) (.node .leaf (nat_lit 1188113)
  (nat_lit 3) .leaf))) (nat_lit 1188129) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit
  2167057) (nat_lit 3) .leaf) (nat_lit 2167058) (nat_lit 3) .leaf) (nat_lit 2167073) (nat_lit 3)
  (.node .leaf (nat_lit 2167313) (nat_lit 3) .leaf)) (nat_lit 2171153) (nat_lit 3) (.node (.node
  .leaf (nat_lit 2171425) (nat_lit 3) .leaf) (nat_lit 2232865) (nat_lit 3) (.node .leaf (nat_lit
  2236705) (nat_lit 3) .leaf))))))
theorem labs29 : tL29.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V29
  (nat_lit 68) tP29 tQ29 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 29 with their checks. -/
noncomputable def cert29 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 33), A29, E29, tE29, tL29, _, class29, codes29, labs29⟩

end QED.FourLoop.SetThree.Num.PoleAll
