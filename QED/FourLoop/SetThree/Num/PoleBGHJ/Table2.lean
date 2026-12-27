/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone2
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone3

/-!
# Classes of faces: tables of the pole orders

For the classes 8 to 12 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP8 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 256)
  (nat_lit 17) .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node (.node .leaf (nat_lit 4097)
  (nat_lit 2) .leaf) (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4352) (nat_lit 18) (.node .leaf
  (nat_lit 8192) (nat_lit 25) .leaf))) (nat_lit 8193) (nat_lit 26) (.node (.node (.node (.node
  .leaf (nat_lit 8194) (nat_lit 2) .leaf) (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8209)
  (nat_lit 26) (.node .leaf (nat_lit 8224) (nat_lit 10) .leaf)) (nat_lit 8448) (nat_lit 26) (.node
  (.node (.node .leaf (nat_lit 8449) (nat_lit 26) .leaf) (nat_lit 8464) (nat_lit 26) .leaf)
  (nat_lit 8465) (nat_lit 26) (.node .leaf (nat_lit 8704) (nat_lit 18) .leaf)))) (nat_lit 12561)
  (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 12562) (nat_lit 2) .leaf)
  (nat_lit 12577) (nat_lit 10) .leaf) (nat_lit 12817) (nat_lit 18) (.node .leaf (nat_lit 16777216)
  (nat_lit 49) .leaf)) (nat_lit 16777217) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  16781314) (nat_lit 2) .leaf) (nat_lit 16842752) (nat_lit 34) .leaf) (nat_lit 17825792) (nat_lit
  42) (.node .leaf (nat_lit 33554432) (nat_lit 49) .leaf))) (nat_lit 33554433) (nat_lit 50) (.node
  (.node (.node (.node .leaf (nat_lit 33619968) (nat_lit 50) .leaf) (nat_lit 34603008) (nat_lit
  50) .leaf) (nat_lit 4294967296) (nat_lit 65) (.node .leaf (nat_lit 4294967312) (nat_lit 10)
  .leaf)) (nat_lit 4295032832) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 4563402752)
  (nat_lit 58) .leaf) (nat_lit 8589934592) (nat_lit 65) .leaf) (nat_lit 8589934608) (nat_lit 66)
  (.node .leaf (nat_lit 8590000128) (nat_lit 66) .leaf))))) (nat_lit 8858370048) (nat_lit 66)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf)
  (nat_lit 68719476992) (nat_lit 18) .leaf) (nat_lit 68720525312) (nat_lit 42) (.node .leaf
  (nat_lit 68987912192) (nat_lit 58) .leaf)) (nat_lit 137438953472) (nat_lit 73) (.node (.node
  (.node .leaf (nat_lit 137438953728) (nat_lit 74) .leaf) (nat_lit 137440002048) (nat_lit 74)
  .leaf) (nat_lit 137707388928) (nat_lit 74) (.node .leaf (nat_lit 1099511627776) (nat_lit 81)
  .leaf))) (nat_lit 1099511631872) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit
  1099511635968) (nat_lit 26) .leaf) (nat_lit 1099511635969) (nat_lit 26) .leaf) (nat_lit
  1099511635984) (nat_lit 26) (.node .leaf (nat_lit 1099511635985) (nat_lit 26) .leaf)) (nat_lit
  1099511636224) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 1099511636225) (nat_lit 26)
  .leaf) (nat_lit 1099511636240) (nat_lit 26) .leaf) (nat_lit 1099511636241) (nat_lit 26) (.node
  .leaf (nat_lit 1099511640337) (nat_lit 26) .leaf)))) (nat_lit 1099511640338) (nat_lit 2) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1099511640353) (nat_lit 10) .leaf) (nat_lit
  1099511640593) (nat_lit 18) .leaf) (nat_lit 1099528404992) (nat_lit 50) (.node .leaf (nat_lit
  1099528409089) (nat_lit 3) .leaf)) (nat_lit 1099528413186) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 1099545182208) (nat_lit 50) .leaf) (nat_lit 1099545182209) (nat_lit 50) .leaf)
  (nat_lit 1099545186306) (nat_lit 3) (.node .leaf (nat_lit 1099545247744) (nat_lit 50) .leaf)))
  (nat_lit 1099545247745) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 1099546230784)
  (nat_lit 50) .leaf) (nat_lit 1099546230785) (nat_lit 50) .leaf) (nat_lit 1099546296320) (nat_lit
  50) (.node .leaf (nat_lit 1099546296321) (nat_lit 50) .leaf)) (nat_lit 1099563073537) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 1103806595072) (nat_lit 66) .leaf) (nat_lit
  1103806599184) (nat_lit 11) .leaf) (nat_lit 1103806603296) (nat_lit 11) (.node .leaf (nat_lit
  1103823437824) (nat_lit 35) .leaf)))))) (nat_lit 1108101562368) (nat_lit 66) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 1108101562384) (nat_lit 66) .leaf) (nat_lit
  1108101566496) (nat_lit 11) .leaf) (nat_lit 1108101627904) (nat_lit 66) (.node .leaf (nat_lit
  1108101627920) (nat_lit 66) .leaf)) (nat_lit 1108369997824) (nat_lit 66) (.node (.node (.node
  .leaf (nat_lit 1108369997840) (nat_lit 66) .leaf) (nat_lit 1108370063360) (nat_lit 66) .leaf)
  (nat_lit 1108370063376) (nat_lit 66) (.node .leaf (nat_lit 1112665030672) (nat_lit 66) .leaf)))
  (nat_lit 1168231104512) (nat_lit 74) (.node (.node (.node (.node .leaf (nat_lit 1168231108864)
  (nat_lit 19) .leaf) (nat_lit 1168231113216) (nat_lit 19) .leaf) (nat_lit 1168248930304) (nat_lit
  43) (.node .leaf (nat_lit 1172794507264) (nat_lit 59) .leaf)) (nat_lit 1236950581248) (nat_lit
  74) (.node (.node (.node .leaf (nat_lit 1236950581504) (nat_lit 74) .leaf) (nat_lit
  1236951629824) (nat_lit 74) .leaf) (nat_lit 1236951630080) (nat_lit 74) (.node .leaf (nat_lit
  1237219016704) (nat_lit 74) .leaf)))) (nat_lit 1237219016960) (nat_lit 74) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1237220065280) (nat_lit 74) .leaf) (nat_lit 1305939542272) (nat_lit
  74) .leaf) (nat_lit 2199023255552) (nat_lit 81) (.node .leaf (nat_lit 2199023259648) (nat_lit
  82) .leaf)) (nat_lit 2199023263744) (nat_lit 26) (.node (.node (.node .leaf (nat_lit
  2199023268113) (nat_lit 26) .leaf) (nat_lit 2199040032768) (nat_lit 82) .leaf) (nat_lit
  2199040036864) (nat_lit 82) (.node .leaf (nat_lit 2199040040961) (nat_lit 27) .leaf))) (nat_lit
  2199040045330) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 2199056809984) (nat_lit
  50) .leaf) (nat_lit 2199056814081) (nat_lit 51) .leaf) (nat_lit 2199056818178) (nat_lit 3)
  (.node .leaf (nat_lit 2199073652737) (nat_lit 50) .leaf)) (nat_lit 2199074635777) (nat_lit 50)
  (.node (.node (.node .leaf (nat_lit 2199074701312) (nat_lit 50) .leaf) (nat_lit 2199074701313)
  (nat_lit 50) .leaf) (nat_lit 2199074705410) (nat_lit 3) (.node .leaf (nat_lit 2203318222848)
  (nat_lit 82) .leaf))))) (nat_lit 2203318226944) (nat_lit 82) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 2203318231056) (nat_lit 27) .leaf) (nat_lit 2203318235425) (nat_lit 11)
  .leaf) (nat_lit 2203335000064) (nat_lit 82) (.node .leaf (nat_lit 2203335004160) (nat_lit 82)
  .leaf)) (nat_lit 2203335008273) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 2203351842816)
  (nat_lit 51) .leaf) (nat_lit 2203351846913) (nat_lit 51) .leaf) (nat_lit 2203369734145) (nat_lit
  35) (.node .leaf (nat_lit 2207613190144) (nat_lit 66) .leaf))) (nat_lit 2207613194256) (nat_lit
  67) (.node (.node (.node (.node .leaf (nat_lit 2207613198368) (nat_lit 11) .leaf) (nat_lit
  2207630032896) (nat_lit 67) .leaf) (nat_lit 2207630037008) (nat_lit 67) (.node .leaf (nat_lit
  2207646875648) (nat_lit 35) .leaf)) (nat_lit 2211908222992) (nat_lit 66) (.node (.node (.node
  .leaf (nat_lit 2212176592896) (nat_lit 66) .leaf) (nat_lit 2212176592912) (nat_lit 66) .leaf)
  (nat_lit 2212176658432) (nat_lit 66) (.node .leaf (nat_lit 2212176658448) (nat_lit 66) .leaf))))
  (nat_lit 2212176662560) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  2212193501200) (nat_lit 35) .leaf) (nat_lit 2267742732288) (nat_lit 82) .leaf) (nat_lit
  2267742736384) (nat_lit 82) (.node .leaf (nat_lit 2267742740736) (nat_lit 27) .leaf)) (nat_lit
  2267742745105) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 2267759509504) (nat_lit 82)
  .leaf) (nat_lit 2267759513600) (nat_lit 82) .leaf) (nat_lit 2267759517953) (nat_lit 27) (.node
  .leaf (nat_lit 2267777335296) (nat_lit 51) .leaf))) (nat_lit 2267777339393) (nat_lit 51) (.node
  (.node (.node (.node .leaf (nat_lit 2267795226625) (nat_lit 43) .leaf) (nat_lit 2272037699584)
  (nat_lit 82) .leaf) (nat_lit 2272037703680) (nat_lit 82) (.node .leaf (nat_lit 2272037708048)
  (nat_lit 27) .leaf)) (nat_lit 2272054476800) (nat_lit 82) (.node (.node .leaf (nat_lit
  2272054480896) (nat_lit 82) .leaf) (nat_lit 2272054485265) (nat_lit 27) (.node .leaf (nat_lit
  2272072368128) (nat_lit 51) .leaf))))))) (nat_lit 2272072372225) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2276601102336) (nat_lit 67) .leaf)
  (nat_lit 2276601106448) (nat_lit 67) .leaf) (nat_lit 2276617945088) (nat_lit 67) (.node .leaf
  (nat_lit 2276617949200) (nat_lit 67) .leaf)) (nat_lit 2281164570640) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 2336462209024) (nat_lit 74) .leaf) (nat_lit 2336462213376) (nat_lit 75)
  .leaf) (nat_lit 2336462217728) (nat_lit 19) (.node .leaf (nat_lit 2336480034816) (nat_lit 75)
  .leaf))) (nat_lit 2336480039168) (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit
  2336497860608) (nat_lit 43) .leaf) (nat_lit 2341025611776) (nat_lit 75) .leaf) (nat_lit
  2341025616128) (nat_lit 75) (.node .leaf (nat_lit 2341043437568) (nat_lit 75) .leaf)) (nat_lit
  2341043441920) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 2345589014528) (nat_lit 59)
  .leaf) (nat_lit 2405182734592) (nat_lit 74) .leaf) (nat_lit 2405450121216) (nat_lit 74) (.node
  .leaf (nat_lit 2405450121472) (nat_lit 74) .leaf)))) (nat_lit 2405451169792) (nat_lit 74) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2405451170048) (nat_lit 74) .leaf) (nat_lit
  2405451174400) (nat_lit 19) .leaf) (nat_lit 2405468995840) (nat_lit 43) (.node .leaf (nat_lit
  2410014572800) (nat_lit 59) .leaf)) (nat_lit 3298534883328) (nat_lit 81) (.node (.node (.node
  .leaf (nat_lit 3298534887424) (nat_lit 82) .leaf) (nat_lit 3298551660544) (nat_lit 82) .leaf)
  (nat_lit 3302829850624) (nat_lit 82) (.node .leaf (nat_lit 3302829854720) (nat_lit 82) .leaf)))
  (nat_lit 3302846627840) (nat_lit 82) (.node (.node (.node (.node .leaf (nat_lit 3302846631936)
  (nat_lit 82) .leaf) (nat_lit 3302863409152) (nat_lit 50) .leaf) (nat_lit 3302863413249) (nat_lit
  27) (.node .leaf (nat_lit 3302880251905) (nat_lit 51) .leaf)) (nat_lit 3307124822016) (nat_lit
  66) (.node (.node (.node .leaf (nat_lit 3307141595136) (nat_lit 66) .leaf) (nat_lit
  3307141599232) (nat_lit 66) .leaf) (nat_lit 3307141603344) (nat_lit 27) (.node .leaf (nat_lit
  3307158437888) (nat_lit 51) .leaf))))) (nat_lit 3307158441984) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 3307158446097) (nat_lit 27) .leaf) (nat_lit 3307175284737)
  (nat_lit 35) .leaf) (nat_lit 3311436627968) (nat_lit 67) (.node .leaf (nat_lit 3311436632080)
  (nat_lit 67) .leaf)) (nat_lit 3311453474832) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  3367254360064) (nat_lit 82) .leaf) (nat_lit 3367254364160) (nat_lit 82) .leaf) (nat_lit
  3367271137280) (nat_lit 82) (.node .leaf (nat_lit 3367271141376) (nat_lit 82) .leaf))) (nat_lit
  3367287918592) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 3367287922689) (nat_lit
  27) .leaf) (nat_lit 3367305744385) (nat_lit 51) .leaf) (nat_lit 3371549327360) (nat_lit 82)
  (.node .leaf (nat_lit 3371549331456) (nat_lit 82) .leaf)) (nat_lit 3371566104576) (nat_lit 82)
  (.node (.node (.node .leaf (nat_lit 3371566108672) (nat_lit 82) .leaf) (nat_lit 3371566112768)
  (nat_lit 26) .leaf) (nat_lit 3371566117137) (nat_lit 27) (.node .leaf (nat_lit 3371582881792)
  (nat_lit 50) .leaf)))) (nat_lit 3371582885888) (nat_lit 50) (.node (.node (.node (.node (.node
  .leaf (nat_lit 3371582889985) (nat_lit 27) .leaf) (nat_lit 3371582894354) (nat_lit 3) .leaf)
  (nat_lit 3371600773120) (nat_lit 51) (.node .leaf (nat_lit 3371600777217) (nat_lit 51) .leaf))
  (nat_lit 3371600781314) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 3375844294656) (nat_lit
  66) .leaf) (nat_lit 3375844298752) (nat_lit 66) .leaf) (nat_lit 3375844302864) (nat_lit 27)
  (.node .leaf (nat_lit 3375861071872) (nat_lit 66) .leaf))) (nat_lit 3375861075968) (nat_lit 66)
  (.node (.node (.node (.node .leaf (nat_lit 3375861080080) (nat_lit 27) .leaf) (nat_lit
  3375861084449) (nat_lit 11) .leaf) (nat_lit 3375877914624) (nat_lit 51) (.node .leaf (nat_lit
  3375877918720) (nat_lit 51) .leaf)) (nat_lit 3375877922833) (nat_lit 27) (.node (.node (.node
  .leaf (nat_lit 3375895805952) (nat_lit 35) .leaf) (nat_lit 3375895810049) (nat_lit 35) .leaf)
  (nat_lit 3380407697408) (nat_lit 67) (.node .leaf (nat_lit 3380407701520) (nat_lit 67)
  .leaf)))))) (nat_lit 3380424540160) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 3380424544272) (nat_lit 67) .leaf) (nat_lit 3380424548384) (nat_lit 11)
  .leaf) (nat_lit 3380441382912) (nat_lit 35) (.node .leaf (nat_lit 3380441387024) (nat_lit 35)
  .leaf)) (nat_lit 3435973836800) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 3435973840896)
  (nat_lit 74) .leaf) (nat_lit 3435990614016) (nat_lit 74) .leaf) (nat_lit 3435990618112) (nat_lit
  74) (.node .leaf (nat_lit 3435990622464) (nat_lit 27) .leaf))) (nat_lit 3436008439808) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 3436008443904) (nat_lit 51) .leaf) (nat_lit
  3436008448257) (nat_lit 27) .leaf) (nat_lit 3436026269697) (nat_lit 43) (.node .leaf (nat_lit
  3440268804096) (nat_lit 74) .leaf)) (nat_lit 3440268808192) (nat_lit 74) (.node (.node (.node
  .leaf (nat_lit 3440268812544) (nat_lit 27) .leaf) (nat_lit 3440285581312) (nat_lit 74) .leaf)
  (nat_lit 3440285585408) (nat_lit 74) (.node .leaf (nat_lit 3440285589760) (nat_lit 27) .leaf))))
  (nat_lit 3440285594129) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  3440303407104) (nat_lit 51) .leaf) (nat_lit 3440303411200) (nat_lit 51) .leaf) (nat_lit
  3440303415553) (nat_lit 27) (.node .leaf (nat_lit 3440321298432) (nat_lit 43) .leaf)) (nat_lit
  3440321302529) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 3444832206848) (nat_lit 67)
  .leaf) (nat_lit 3444832210944) (nat_lit 67) .leaf) (nat_lit 3444832215312) (nat_lit 27) (.node
  .leaf (nat_lit 3444848984064) (nat_lit 67) .leaf))) (nat_lit 3444848988160) (nat_lit 67) (.node
  (.node (.node (.node .leaf (nat_lit 3444848992528) (nat_lit 27) .leaf) (nat_lit 3444866875392)
  (nat_lit 51) .leaf) (nat_lit 3444866879488) (nat_lit 51) (.node .leaf (nat_lit 3444866883857)
  (nat_lit 27) .leaf)) (nat_lit 3449395609600) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  3449395613712) (nat_lit 59) .leaf) (nat_lit 3449412452352) (nat_lit 59) .leaf) (nat_lit
  3449412456464) (nat_lit 59) (.node .leaf (nat_lit 3504693313536) (nat_lit 74) .leaf)))))
  (nat_lit 3504711139328) (nat_lit 75) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  3504711143680) (nat_lit 75) .leaf) (nat_lit 3504728969472) (nat_lit 43) .leaf) (nat_lit
  3509256716288) (nat_lit 75) (.node .leaf (nat_lit 3509256720640) (nat_lit 75) .leaf)) (nat_lit
  3509274542080) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 3509274546432) (nat_lit 75)
  .leaf) (nat_lit 3509274550784) (nat_lit 19) .leaf) (nat_lit 3509292367872) (nat_lit 43) (.node
  .leaf (nat_lit 3509292372224) (nat_lit 43) .leaf))) (nat_lit 3513820119040) (nat_lit 59) (.node
  (.node (.node (.node .leaf (nat_lit 3513820123392) (nat_lit 59) .leaf) (nat_lit 3513837944832)
  (nat_lit 59) .leaf) (nat_lit 3513837949184) (nat_lit 59) (.node .leaf (nat_lit 4471077736448)
  (nat_lit 82) .leaf)) (nat_lit 4539797213184) (nat_lit 74) (.node (.node (.node .leaf (nat_lit
  4544092180480) (nat_lit 66) .leaf) (nat_lit 4544108957696) (nat_lit 50) .leaf) (nat_lit
  4544108961792) (nat_lit 26) (.node .leaf (nat_lit 4544108966161) (nat_lit 27) .leaf)))) (nat_lit
  4544126849024) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit 4544126853121)
  (nat_lit 27) .leaf) (nat_lit 4544126857490) (nat_lit 3) .leaf) (nat_lit 4548655583232) (nat_lit
  67) (.node .leaf (nat_lit 4548672425984) (nat_lit 51) .leaf)) (nat_lit 4548672430096) (nat_lit
  27) (.node (.node (.node .leaf (nat_lit 4548672434465) (nat_lit 11) .leaf) (nat_lit
  4548690317312) (nat_lit 35) .leaf) (nat_lit 4548690321425) (nat_lit 27) (.node .leaf (nat_lit
  4608516689920) (nat_lit 74) .leaf))) (nat_lit 4613080092672) (nat_lit 67) (.node (.node (.node
  (.node .leaf (nat_lit 4613097918464) (nat_lit 51) .leaf) (nat_lit 4613097922816) (nat_lit 27)
  .leaf) (nat_lit 4613097927185) (nat_lit 19) (.node .leaf (nat_lit 4613115809792) (nat_lit 43)
  .leaf)) (nat_lit 4613115814145) (nat_lit 27) (.node (.node .leaf (nat_lit 4617643495424)
  (nat_lit 59) .leaf) (nat_lit 4617661386752) (nat_lit 51) (.node .leaf (nat_lit 4617661391120)
  (nat_lit 27) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ8 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit
  1208925819615728686346786) (nat_lit 34) .leaf)
  (nat_lit 1208925819615728703119634) (nat_lit 35) .leaf) (nat_lit 1208925819616901229195810)
  (nat_lit 35) (.node (.node .leaf (nat_lit 1208925819616901247082770) (nat_lit 35) .leaf)
  (nat_lit 1208925819616905792659745) (nat_lit 35) .leaf)) (nat_lit 1208925819618074041594402)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 1208925819618074059481362) (nat_lit 35) .leaf)
  (nat_lit 1208925819618078605058337) (nat_lit 35) .leaf) (nat_lit 1208925819618143030551057)
  (nat_lit 35) (.node .leaf (nat_lit 1208925819619246853992994) (nat_lit 35) .leaf)))
theorem hP8 : tP8.all (stepPk (nat_lit 9838263505978427528) (nat_lit 4095) As8 tP8) = true :=
  by decide +kernel
theorem hQ8 : tQ8.all (stepQk (nat_lit 9838263505978427528) (nat_lit 559240) (nat_lit 64) Et8 tP8
  tQ8) = true :=
  by decide +kernel
theorem class8 : PoleClass 3 4 A8 E8 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V8 (nat_lit 64)
  tP8 tQ8 p l :=
  poleClass_of_checks F8 (As := As8) (nz := (nat_lit 4095)) (Es := Es8)
    (Et := Et8) (C := C8) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP8 hQ8 (by decide +kernel)
theorem codes8 : codesOk 3 4 (nat_lit 17) A8 E8 tE8 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 8. -/
def tL8 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4369)
  (nat_lit 3) .leaf) (nat_lit 4370)
  (nat_lit 3) .leaf) (nat_lit 4371) (nat_lit 2) (.node .leaf (nat_lit 4372) (nat_lit 2) .leaf))
  (nat_lit 4385) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4386) (nat_lit 3) .leaf) (nat_lit
  4387) (nat_lit 2) .leaf) (nat_lit 4401) (nat_lit 2) (.node .leaf (nat_lit 4402) (nat_lit 2)
  .leaf))) (nat_lit 4625) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 4626) (nat_lit 3)
  .leaf) (nat_lit 4627) (nat_lit 2) .leaf) (nat_lit 4641) (nat_lit 3) (.node .leaf (nat_lit 4642)
  (nat_lit 0) .leaf)) (nat_lit 4657) (nat_lit 2) (.node (.node .leaf (nat_lit 4881) (nat_lit 2)
  .leaf) (nat_lit 4882) (nat_lit 2) (.node .leaf (nat_lit 4897) (nat_lit 2) .leaf)))) (nat_lit
  8465) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 8466) (nat_lit 3) .leaf)
  (nat_lit 8467) (nat_lit 2) .leaf) (nat_lit 8481) (nat_lit 3) (.node .leaf (nat_lit 8482)
  (nat_lit 0) .leaf)) (nat_lit 8497) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 8721)
  (nat_lit 3) .leaf) (nat_lit 8722) (nat_lit 0) .leaf) (nat_lit 8737) (nat_lit 0) (.node .leaf
  (nat_lit 69905) (nat_lit 3) .leaf))) (nat_lit 69906) (nat_lit 3) (.node (.node (.node (.node
  .leaf (nat_lit 69907) (nat_lit 3) .leaf) (nat_lit 69908) (nat_lit 2) .leaf) (nat_lit 69921)
  (nat_lit 3) (.node .leaf (nat_lit 69922) (nat_lit 3) .leaf)) (nat_lit 69923) (nat_lit 3) (.node
  (.node .leaf (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit 70162) (nat_lit 3) (.node .leaf
  (nat_lit 74001) (nat_lit 3) .leaf)))))
theorem labs8 : tL8.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V8 (nat_lit 64) tP8 tQ8 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 8 with their checks. -/
noncomputable def cert8 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 17), A8, E8, tE8, tL8, _, class8, codes8, labs8⟩

/-- The orders for the states without numerators. -/
def tP9 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2) (.node
  (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node .leaf (nat_lit
  258) (nat_lit 2) .leaf))) (nat_lit 272) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 273)
  (nat_lit 3) .leaf) (nat_lit 289) (nat_lit 11) (.node .leaf (nat_lit 512) (nat_lit 17) .leaf))
  (nat_lit 513) (nat_lit 18) (.node (.node .leaf (nat_lit 514) (nat_lit 2) .leaf) (nat_lit 515)
  (nat_lit 2) .leaf))) (nat_lit 528) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 529)
  (nat_lit 19) .leaf) (nat_lit 530) (nat_lit 3) (.node .leaf (nat_lit 544) (nat_lit 10) .leaf))
  (nat_lit 545) (nat_lit 11) (.node (.node .leaf (nat_lit 546) (nat_lit 3) .leaf) (nat_lit 768)
  (nat_lit 17) .leaf)) (nat_lit 769) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 770)
  (nat_lit 2) .leaf) (nat_lit 784) (nat_lit 18) (.node .leaf (nat_lit 785) (nat_lit 19) .leaf))
  (nat_lit 786) (nat_lit 3) (.node (.node .leaf (nat_lit 800) (nat_lit 10) .leaf) (nat_lit 801)
  (nat_lit 11) .leaf)))) (nat_lit 802) (nat_lit 3) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1024) (nat_lit 17) .leaf) (nat_lit 1025) (nat_lit 18) (.node .leaf (nat_lit 1026)
  (nat_lit 2) .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit 4097) (nat_lit 2)
  .leaf) (nat_lit 4098) (nat_lit 2) (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf))) (nat_lit
  4353) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4354) (nat_lit 3) .leaf) (nat_lit 4355)
  (nat_lit 3) (.node .leaf (nat_lit 4608) (nat_lit 18) .leaf)) (nat_lit 4609) (nat_lit 19) (.node
  (.node .leaf (nat_lit 4610) (nat_lit 3) .leaf) (nat_lit 4611) (nat_lit 3) .leaf))) (nat_lit
  4612) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 4864) (nat_lit 18) .leaf) (nat_lit
  4865) (nat_lit 19) (.node .leaf (nat_lit 4866) (nat_lit 3) .leaf)) (nat_lit 5120) (nat_lit 18)
  (.node (.node .leaf (nat_lit 5121) (nat_lit 19) .leaf) (nat_lit 5122) (nat_lit 3) .leaf))
  (nat_lit 8192) (nat_lit 25) (.node (.node (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf)
  (nat_lit 8448) (nat_lit 26) (.node .leaf (nat_lit 8449) (nat_lit 27) .leaf)) (nat_lit 8450)
  (nat_lit 3) (.node (.node .leaf (nat_lit 8704) (nat_lit 18) .leaf) (nat_lit 8705) (nat_lit 19)
  .leaf))))) (nat_lit 8706) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  8960) (nat_lit 18) .leaf) (nat_lit 8961) (nat_lit 19) (.node .leaf (nat_lit 8962) (nat_lit 3)
  .leaf)) (nat_lit 12288) (nat_lit 25) (.node (.node .leaf (nat_lit 12289) (nat_lit 26) .leaf)
  (nat_lit 12290) (nat_lit 2) (.node .leaf (nat_lit 12544) (nat_lit 26) .leaf))) (nat_lit 12545)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 12546) (nat_lit 3) .leaf) (nat_lit 12800)
  (nat_lit 18) (.node .leaf (nat_lit 12801) (nat_lit 19) .leaf)) (nat_lit 12802) (nat_lit 3)
  (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65552) (nat_lit 10) .leaf)))
  (nat_lit 65792) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 65808) (nat_lit 11)
  .leaf) (nat_lit 65824) (nat_lit 11) (.node .leaf (nat_lit 66048) (nat_lit 18) .leaf)) (nat_lit
  66064) (nat_lit 19) (.node (.node .leaf (nat_lit 66080) (nat_lit 11) .leaf) (nat_lit 66304)
  (nat_lit 18) .leaf)) (nat_lit 66320) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 66336)
  (nat_lit 11) .leaf) (nat_lit 66560) (nat_lit 18) (.node .leaf (nat_lit 69632) (nat_lit 26)
  .leaf)) (nat_lit 69888) (nat_lit 19) (.node (.node .leaf (nat_lit 70144) (nat_lit 19) .leaf)
  (nat_lit 70400) (nat_lit 19) .leaf)))) (nat_lit 70656) (nat_lit 19) (.node (.node (.node (.node
  (.node .leaf (nat_lit 73728) (nat_lit 26) .leaf) (nat_lit 73984) (nat_lit 27) (.node .leaf
  (nat_lit 74240) (nat_lit 19) .leaf)) (nat_lit 74496) (nat_lit 19) (.node (.node .leaf (nat_lit
  77824) (nat_lit 26) .leaf) (nat_lit 78080) (nat_lit 27) (.node .leaf (nat_lit 78336) (nat_lit
  19) .leaf))) (nat_lit 131072) (nat_lit 33) (.node (.node (.node .leaf (nat_lit 131088) (nat_lit
  34) .leaf) (nat_lit 131328) (nat_lit 34) (.node .leaf (nat_lit 131344) (nat_lit 35) .leaf))
  (nat_lit 131360) (nat_lit 11) (.node (.node .leaf (nat_lit 131584) (nat_lit 18) .leaf) (nat_lit
  131600) (nat_lit 19) .leaf))) (nat_lit 131616) (nat_lit 11) (.node (.node (.node (.node .leaf
  (nat_lit 131840) (nat_lit 18) .leaf) (nat_lit 135168) (nat_lit 34) (.node .leaf (nat_lit 135424)
  (nat_lit 35) .leaf)) (nat_lit 135680) (nat_lit 19) (.node (.node .leaf (nat_lit 135936) (nat_lit
  19) .leaf) (nat_lit 139264) (nat_lit 26) .leaf)) (nat_lit 139520) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 139776) (nat_lit 19) .leaf) (nat_lit 196864) (nat_lit 34) (.node .leaf
  (nat_lit 197120) (nat_lit 18) .leaf)) (nat_lit 200704) (nat_lit 34) (.node (.node .leaf (nat_lit
  200960) (nat_lit 35) .leaf) (nat_lit 201216) (nat_lit 19) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ9 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  18446744073709560834) (nat_lit 43)
  .leaf) (nat_lit 18446744073709564674) (nat_lit 43) .leaf) (nat_lit 18446744073709617953)
  (nat_lit 43) (.node .leaf (nat_lit 18446744073709621777) (nat_lit 43) .leaf)) (nat_lit
  18446744073709622033) (nat_lit 43) (.node (.node .leaf (nat_lit 18446744073709622050) (nat_lit
  43) .leaf) (nat_lit 18446744073709622273) (nat_lit 43) (.node .leaf (nat_lit
  18446744073709622274) (nat_lit 43) .leaf))) (nat_lit 18446744073709625857) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 18446744073709626113) (nat_lit 43) .leaf) (nat_lit
  18446744073709626114) (nat_lit 43) .leaf) (nat_lit 18446744073709626368) (nat_lit 43) (.node
  .leaf (nat_lit 18446744073709626369) (nat_lit 43) .leaf)) (nat_lit 18446744073709626370)
  (nat_lit 43) (.node (.node .leaf (nat_lit 18446744073709629953) (nat_lit 43) .leaf) (nat_lit
  18446744073709629954) (nat_lit 43) (.node .leaf (nat_lit 18446744073709630208) (nat_lit 43)
  .leaf)))) (nat_lit 18446744073709630209) (nat_lit 43) (.node (.node (.node (.node (.node .leaf
  (nat_lit 18446744073709630210) (nat_lit 43) .leaf) (nat_lit 18446744073709683488) (nat_lit 43)
  .leaf) (nat_lit 18446744073709687312) (nat_lit 43) (.node .leaf (nat_lit 18446744073709687552)
  (nat_lit 43) .leaf)) (nat_lit 18446744073709687584) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709687808) (nat_lit 43) .leaf) (nat_lit 18446744073709691392) (nat_lit 43) (.node
  .leaf (nat_lit 18446744073709691648) (nat_lit 43) .leaf))) (nat_lit 18446744073709691904)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 18446744073709695488) (nat_lit 43) .leaf)
  (nat_lit 18446744073709695744) (nat_lit 43) (.node .leaf (nat_lit 18446744073709753088) (nat_lit
  43) .leaf)) (nat_lit 18446744073709756928) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709757184) (nat_lit 43) .leaf) (nat_lit 36893488147419247618) (nat_lit 43) (.node
  .leaf (nat_lit 36893488147419313152) (nat_lit 43) .leaf)))))
theorem hP9 : tP9.all (stepPk (nat_lit 9382499223688) (nat_lit 63) As9 tP9) = true :=
  by decide +kernel
theorem hQ9 : tQ9.all (stepQk (nat_lit 9382499223688) (nat_lit 8947848) (nat_lit 44) Et9 tP9 tQ9)
  = true :=
  by decide +kernel
theorem class9 : PoleClass 3 5 A9 E9 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V9 (nat_lit 44) tP9 tQ9 p l :=
  poleClass_of_checks F9 (As := As9) (nz := (nat_lit 63)) (Es := Es9)
    (Et := Et9) (C := C9) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP9 hQ9 (by decide +kernel)
theorem codes9 : codesOk 3 5 (nat_lit 12) A9 E9 tE9 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 9. -/
def tL9 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 69905) (nat_lit
  3) .leaf) (nat_lit 69906)
  (nat_lit 3) (.node .leaf (nat_lit 69907) (nat_lit 3) .leaf)) (nat_lit 69921) (nat_lit 3) (.node
  (.node .leaf (nat_lit 69922) (nat_lit 3) .leaf) (nat_lit 70161) (nat_lit 3) .leaf)) (nat_lit
  70417) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit 74257)
  (nat_lit 3) (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf)) (nat_lit 135442) (nat_lit 3)
  (.node (.node .leaf (nat_lit 135697) (nat_lit 3) .leaf) (nat_lit 139537) (nat_lit 3) .leaf)))
  (nat_lit 139793) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1118481) (nat_lit 3)
  .leaf) (nat_lit 1118482) (nat_lit 3) (.node .leaf (nat_lit 1118497) (nat_lit 3) .leaf)) (nat_lit
  1118498) (nat_lit 3) (.node (.node .leaf (nat_lit 1118993) (nat_lit 3) .leaf) (nat_lit 1122833)
  (nat_lit 3) .leaf)) (nat_lit 1123089) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1184017)
  (nat_lit 3) .leaf) (nat_lit 1184273) (nat_lit 3) (.node .leaf (nat_lit 1188113) (nat_lit 3)
  .leaf)) (nat_lit 1188369) (nat_lit 3) (.node (.node .leaf (nat_lit 2167057) (nat_lit 3) .leaf)
  (nat_lit 2167058) (nat_lit 3) .leaf))))
theorem labs9 : tL9.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V9
  (nat_lit 44) tP9 tQ9 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 9 with their checks. -/
noncomputable def cert9 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 12), A9, E9, tE9, tL9, _, class9, codes9, labs9⟩

/-- The orders for the states without numerators. -/
def tP10 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2)
  (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10) (.node .leaf
  (nat_lit 48) (nat_lit 9) .leaf))) (nat_lit 49) (nat_lit 10) (.node (.node (.node .leaf (nat_lit
  256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node .leaf (nat_lit 513) (nat_lit 18)
  .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf)
  (nat_lit 4112) (nat_lit 10) (.node .leaf (nat_lit 4113) (nat_lit 3) .leaf)))) (nat_lit 4128)
  (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 4129) (nat_lit 11) .leaf) (nat_lit 4130)
  (nat_lit 3) (.node .leaf (nat_lit 4144) (nat_lit 10) .leaf)) (nat_lit 4145) (nat_lit 11) (.node
  (.node .leaf (nat_lit 4161) (nat_lit 11) .leaf) (nat_lit 4352) (nat_lit 18) (.node .leaf
  (nat_lit 4353) (nat_lit 3) .leaf))) (nat_lit 4354) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 4370) (nat_lit 3) .leaf) (nat_lit 4609) (nat_lit 19) (.node .leaf (nat_lit 4610)
  (nat_lit 3) .leaf)) (nat_lit 8192) (nat_lit 25) (.node (.node .leaf (nat_lit 8193) (nat_lit 26)
  .leaf) (nat_lit 8194) (nat_lit 2) (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf))))) (nat_lit
  8209) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit 8210) (nat_lit 3) .leaf)
  (nat_lit 8224) (nat_lit 10) (.node .leaf (nat_lit 8225) (nat_lit 11) .leaf)) (nat_lit 8226)
  (nat_lit 3) (.node (.node .leaf (nat_lit 8240) (nat_lit 10) .leaf) (nat_lit 8241) (nat_lit 11)
  (.node .leaf (nat_lit 8242) (nat_lit 3) .leaf))) (nat_lit 8257) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 8258) (nat_lit 3) .leaf) (nat_lit 8448) (nat_lit 26) (.node .leaf (nat_lit
  8449) (nat_lit 27) .leaf)) (nat_lit 8450) (nat_lit 3) (.node (.node .leaf (nat_lit 8466)
  (nat_lit 3) .leaf) (nat_lit 8483) (nat_lit 3) (.node .leaf (nat_lit 8705) (nat_lit 19) .leaf))))
  (nat_lit 8706) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 8707) (nat_lit 3) .leaf)
  (nat_lit 12288) (nat_lit 25) (.node .leaf (nat_lit 12289) (nat_lit 26) .leaf)) (nat_lit 12290)
  (nat_lit 2) (.node (.node .leaf (nat_lit 12304) (nat_lit 26) .leaf) (nat_lit 12305) (nat_lit 27)
  (.node .leaf (nat_lit 12306) (nat_lit 3) .leaf))) (nat_lit 12320) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 12321) (nat_lit 11) .leaf) (nat_lit 12322) (nat_lit 3) (.node .leaf
  (nat_lit 12323) (nat_lit 3) .leaf)) (nat_lit 12336) (nat_lit 10) (.node (.node .leaf (nat_lit
  12337) (nat_lit 11) .leaf) (nat_lit 12338) (nat_lit 3) .leaf))))) (nat_lit 12339) (nat_lit 3)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 12353) (nat_lit 11) .leaf) (nat_lit
  12354) (nat_lit 3) (.node .leaf (nat_lit 12355) (nat_lit 3) .leaf)) (nat_lit 12544) (nat_lit 26)
  (.node (.node .leaf (nat_lit 12545) (nat_lit 27) .leaf) (nat_lit 12546) (nat_lit 3) (.node .leaf
  (nat_lit 12547) (nat_lit 3) .leaf))) (nat_lit 12562) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 12563) (nat_lit 3) .leaf) (nat_lit 12579) (nat_lit 3) (.node .leaf (nat_lit 12801)
  (nat_lit 19) .leaf)) (nat_lit 12802) (nat_lit 3) (.node (.node .leaf (nat_lit 12803) (nat_lit 3)
  .leaf) (nat_lit 16384) (nat_lit 25) (.node .leaf (nat_lit 16385) (nat_lit 26) .leaf)))) (nat_lit
  16386) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 16400) (nat_lit 26) .leaf)
  (nat_lit 16401) (nat_lit 27) (.node .leaf (nat_lit 16402) (nat_lit 3) .leaf)) (nat_lit 16416)
  (nat_lit 10) (.node (.node .leaf (nat_lit 16417) (nat_lit 11) .leaf) (nat_lit 16418) (nat_lit 3)
  (.node .leaf (nat_lit 16640) (nat_lit 26) .leaf))) (nat_lit 16641) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65552) (nat_lit 10) (.node .leaf
  (nat_lit 65568) (nat_lit 10) .leaf)) (nat_lit 65569) (nat_lit 10) (.node (.node .leaf (nat_lit
  65584) (nat_lit 10) .leaf) (nat_lit 65585) (nat_lit 10) (.node .leaf (nat_lit 65601) (nat_lit
  10) .leaf))))) (nat_lit 69632) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit
  69648) (nat_lit 11) .leaf) (nat_lit 69664) (nat_lit 11) (.node .leaf (nat_lit 69665) (nat_lit
  11) .leaf)) (nat_lit 69680) (nat_lit 11) (.node (.node .leaf (nat_lit 69681) (nat_lit 11) .leaf)
  (nat_lit 69682) (nat_lit 3) (.node .leaf (nat_lit 69697) (nat_lit 11) .leaf))) (nat_lit 69698)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 73728) (nat_lit 26) .leaf) (nat_lit 73744)
  (nat_lit 27) (.node .leaf (nat_lit 73760) (nat_lit 11) .leaf)) (nat_lit 73761) (nat_lit 11)
  (.node (.node .leaf (nat_lit 73776) (nat_lit 11) .leaf) (nat_lit 73777) (nat_lit 11) (.node
  .leaf (nat_lit 73778) (nat_lit 3) .leaf)))) (nat_lit 73793) (nat_lit 11) (.node (.node (.node
  (.node .leaf (nat_lit 73794) (nat_lit 3) .leaf) (nat_lit 73795) (nat_lit 3) (.node .leaf
  (nat_lit 77824) (nat_lit 26) .leaf)) (nat_lit 77840) (nat_lit 27) (.node (.node .leaf (nat_lit
  77856) (nat_lit 11) .leaf) (nat_lit 77857) (nat_lit 11) (.node .leaf (nat_lit 77872) (nat_lit
  11) .leaf))) (nat_lit 77873) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 77874) (nat_lit 3)
  .leaf) (nat_lit 77889) (nat_lit 11) (.node .leaf (nat_lit 77890) (nat_lit 3) .leaf)) (nat_lit
  77891) (nat_lit 3) (.node (.node .leaf (nat_lit 81920) (nat_lit 26) .leaf) (nat_lit 81936)
  (nat_lit 27) .leaf)))))) (nat_lit 81952) (nat_lit 11) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 81953) (nat_lit 11) .leaf) (nat_lit 131072) (nat_lit 33) (.node .leaf
  (nat_lit 131088) (nat_lit 34) .leaf)) (nat_lit 131104) (nat_lit 10) (.node (.node .leaf (nat_lit
  131120) (nat_lit 10) .leaf) (nat_lit 135168) (nat_lit 34) (.node .leaf (nat_lit 135184) (nat_lit
  35) .leaf))) (nat_lit 135200) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 135216) (nat_lit
  11) .leaf) (nat_lit 135233) (nat_lit 11) (.node .leaf (nat_lit 139264) (nat_lit 26) .leaf))
  (nat_lit 139280) (nat_lit 27) (.node (.node .leaf (nat_lit 139296) (nat_lit 11) .leaf) (nat_lit
  139312) (nat_lit 11) (.node .leaf (nat_lit 139329) (nat_lit 11) .leaf)))) (nat_lit 143360)
  (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 143376) (nat_lit 27) .leaf) (nat_lit
  143392) (nat_lit 11) (.node .leaf (nat_lit 200704) (nat_lit 34) .leaf)) (nat_lit 200720)
  (nat_lit 35) (.node (.node .leaf (nat_lit 204816) (nat_lit 27) .leaf) (nat_lit 204832) (nat_lit
  11) (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf))) (nat_lit 1052672) (nat_lit 26) (.node
  (.node (.node .leaf (nat_lit 1056768) (nat_lit 26) .leaf) (nat_lit 1060864) (nat_lit 26) (.node
  .leaf (nat_lit 2101248) (nat_lit 42) .leaf)) (nat_lit 2105344) (nat_lit 26) (.node (.node .leaf
  (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777472) (nat_lit 18) (.node .leaf (nat_lit
  16781312) (nat_lit 26) .leaf))))) (nat_lit 16781568) (nat_lit 19) (.node (.node (.node (.node
  (.node .leaf (nat_lit 16785408) (nat_lit 26) .leaf) (nat_lit 16785664) (nat_lit 27) (.node .leaf
  (nat_lit 16789504) (nat_lit 26) .leaf)) (nat_lit 16789760) (nat_lit 27) (.node (.node .leaf
  (nat_lit 16793600) (nat_lit 26) .leaf) (nat_lit 16842752) (nat_lit 34) (.node .leaf (nat_lit
  16846848) (nat_lit 27) .leaf))) (nat_lit 16850944) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 16855040) (nat_lit 27) .leaf) (nat_lit 16859136) (nat_lit 27) (.node .leaf (nat_lit
  16908288) (nat_lit 34) .leaf)) (nat_lit 16908304) (nat_lit 34) (.node (.node .leaf (nat_lit
  16912384) (nat_lit 35) .leaf) (nat_lit 16912400) (nat_lit 35) (.node .leaf (nat_lit 16912416)
  (nat_lit 11) .leaf)))) (nat_lit 16916480) (nat_lit 27) (.node (.node (.node (.node .leaf
  (nat_lit 16916496) (nat_lit 27) .leaf) (nat_lit 16916512) (nat_lit 11) (.node .leaf (nat_lit
  16920576) (nat_lit 27) .leaf)) (nat_lit 16920592) (nat_lit 27) (.node (.node .leaf (nat_lit
  16920608) (nat_lit 11) .leaf) (nat_lit 16973824) (nat_lit 34) (.node .leaf (nat_lit 16973840)
  (nat_lit 34) .leaf))) (nat_lit 16977920) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  16977936) (nat_lit 35) .leaf) (nat_lit 16977952) (nat_lit 11) (.node .leaf (nat_lit 16982016)
  (nat_lit 27) .leaf)) (nat_lit 16982032) (nat_lit 27) (.node (.node .leaf (nat_lit 16982048)
  (nat_lit 11) .leaf) (nat_lit 17825792) (nat_lit 42) .leaf))))) (nat_lit 17829888) (nat_lit 27)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17833984) (nat_lit 27) .leaf) (nat_lit
  17838080) (nat_lit 27) (.node .leaf (nat_lit 18874368) (nat_lit 42) .leaf)) (nat_lit 18878464)
  (nat_lit 43) (.node (.node .leaf (nat_lit 18882560) (nat_lit 27) .leaf) (nat_lit 33554432)
  (nat_lit 49) (.node .leaf (nat_lit 33554688) (nat_lit 50) .leaf))) (nat_lit 33558528) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 33558784) (nat_lit 51) .leaf) (nat_lit 33562624)
  (nat_lit 26) (.node .leaf (nat_lit 33562880) (nat_lit 27) .leaf)) (nat_lit 33566720) (nat_lit
  26) (.node (.node .leaf (nat_lit 33619968) (nat_lit 50) .leaf) (nat_lit 33624064) (nat_lit 51)
  (.node .leaf (nat_lit 33628160) (nat_lit 27) .leaf)))) (nat_lit 33632256) (nat_lit 27) (.node
  (.node (.node (.node .leaf (nat_lit 33685504) (nat_lit 34) .leaf) (nat_lit 33689600) (nat_lit
  35) (.node .leaf (nat_lit 33693696) (nat_lit 27) .leaf)) (nat_lit 33697792) (nat_lit 27) (.node
  (.node .leaf (nat_lit 33751040) (nat_lit 34) .leaf) (nat_lit 33751056) (nat_lit 34) (.node .leaf
  (nat_lit 33751072) (nat_lit 10) .leaf))) (nat_lit 33755136) (nat_lit 35) (.node (.node (.node
  .leaf (nat_lit 33755152) (nat_lit 35) .leaf) (nat_lit 33755168) (nat_lit 11) (.node .leaf
  (nat_lit 33759232) (nat_lit 27) .leaf)) (nat_lit 33759248) (nat_lit 27) (.node (.node .leaf
  (nat_lit 33759264) (nat_lit 11) .leaf) (nat_lit 34603008) (nat_lit 50) (.node .leaf (nat_lit
  34607104) (nat_lit 51) .leaf))))) (nat_lit 34611200) (nat_lit 27) (.node (.node (.node (.node
  (.node .leaf (nat_lit 34615296) (nat_lit 27) .leaf) (nat_lit 34668544) (nat_lit 50) (.node .leaf
  (nat_lit 34672640) (nat_lit 51) .leaf)) (nat_lit 34676736) (nat_lit 27) (.node (.node .leaf
  (nat_lit 34680832) (nat_lit 27) .leaf) (nat_lit 35651584) (nat_lit 42) (.node .leaf (nat_lit
  35655680) (nat_lit 43) .leaf))) (nat_lit 35659776) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 50335744) (nat_lit 50) .leaf) (nat_lit 50397184) (nat_lit 50) (.node .leaf (nat_lit
  50401280) (nat_lit 51) .leaf)) (nat_lit 50405376) (nat_lit 27) (.node (.node .leaf (nat_lit
  50462720) (nat_lit 34) .leaf) (nat_lit 50466816) (nat_lit 35) (.node .leaf (nat_lit 50470912)
  (nat_lit 27) .leaf)))) (nat_lit 50528256) (nat_lit 34) (.node (.node (.node (.node .leaf
  (nat_lit 50532352) (nat_lit 35) .leaf) (nat_lit 50536448) (nat_lit 27) (.node .leaf (nat_lit
  51380224) (nat_lit 50) .leaf)) (nat_lit 51384320) (nat_lit 51) (.node (.node .leaf (nat_lit
  51445760) (nat_lit 50) .leaf) (nat_lit 51449856) (nat_lit 51) (.node .leaf (nat_lit 51453952)
  (nat_lit 27) .leaf))) (nat_lit 51511296) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  51515392) (nat_lit 35) .leaf) (nat_lit 51519488) (nat_lit 27) (.node .leaf (nat_lit 52432896)
  (nat_lit 43) .leaf)) (nat_lit 52494336) (nat_lit 42) (.node (.node .leaf (nat_lit 52498432)
  (nat_lit 43) .leaf) (nat_lit 52502528) (nat_lit 27) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ10 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4722366482869645221888) (nat_lit
  41) .leaf) (nat_lit 4722366482869645225984) (nat_lit 41) (.node .leaf (nat_lit
  4722366482869645225985) (nat_lit 42) .leaf)) (nat_lit 4722366482869645226001) (nat_lit 43)
  (.node (.node .leaf (nat_lit 4722366482869645226002) (nat_lit 43) .leaf) (nat_lit
  4722366482869645226242) (nat_lit 43) (.node .leaf (nat_lit 4722366482869645226499) (nat_lit 43)
  .leaf))) (nat_lit 4722366482869645230080) (nat_lit 41) (.node (.node (.node .leaf (nat_lit
  4722366482869645230081) (nat_lit 42) .leaf) (nat_lit 4722366482869645230082) (nat_lit 42) (.node
  .leaf (nat_lit 4722366482869645230097) (nat_lit 43) .leaf)) (nat_lit 4722366482869645230098)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4722366482869645230114) (nat_lit 43) .leaf) (nat_lit
  4722366482869645230337) (nat_lit 43) (.node .leaf (nat_lit 4722366482869645287424) (nat_lit 42)
  .leaf)))) (nat_lit 4722366482869645287440) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 4722366482869645287441) (nat_lit 43) .leaf) (nat_lit 4722366482869645291520) (nat_lit
  42) (.node .leaf (nat_lit 4722366482869645291536) (nat_lit 43) .leaf)) (nat_lit
  4722366482869645291537) (nat_lit 43) (.node (.node .leaf (nat_lit 4722366482869645291553)
  (nat_lit 43) .leaf) (nat_lit 4722366482869645291554) (nat_lit 43) (.node .leaf (nat_lit
  4722366482869645291794) (nat_lit 43) .leaf))) (nat_lit 4722366482869645291811) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 4722366482869645295616) (nat_lit 42) .leaf) (nat_lit
  4722366482869645295632) (nat_lit 43) (.node .leaf (nat_lit 4722366482869645295633) (nat_lit 43)
  .leaf)) (nat_lit 4722366482869645295649) (nat_lit 43) (.node (.node .leaf (nat_lit
  4722366482869645295650) (nat_lit 43) .leaf) (nat_lit 4722366482869645295873) (nat_lit 43) (.node
  .leaf (nat_lit 4722366482869645352976) (nat_lit 43) .leaf))))) (nat_lit 4722366482869645352992)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 4722366482869645352993) (nat_lit
  43) .leaf) (nat_lit 4722366482869645357072) (nat_lit 43) (.node .leaf (nat_lit
  4722366482869645357088) (nat_lit 43) .leaf)) (nat_lit 4722366482869645357089) (nat_lit 43)
  (.node (.node .leaf (nat_lit 4722366482869645357106) (nat_lit 43) .leaf) (nat_lit
  4722366482869645357123) (nat_lit 43) (.node .leaf (nat_lit 4722366482869645361168) (nat_lit 43)
  .leaf))) (nat_lit 4722366482869645361184) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  4722366482869645361185) (nat_lit 43) .leaf) (nat_lit 4722366482869646270464) (nat_lit 42) (.node
  .leaf (nat_lit 4722366482869646274560) (nat_lit 42) .leaf)) (nat_lit 4722366482869646274561)
  (nat_lit 42) (.node (.node .leaf (nat_lit 4722366482869646278656) (nat_lit 42) .leaf) (nat_lit
  4722366482869646278657) (nat_lit 42) (.node .leaf (nat_lit 4722366482869647323136) (nat_lit 42)
  .leaf)))) (nat_lit 4722366482869662003456) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 4722366482869662007552) (nat_lit 43) .leaf) (nat_lit 4722366482869662060544) (nat_lit
  42) (.node .leaf (nat_lit 4722366482869662064640) (nat_lit 43) .leaf)) (nat_lit
  4722366482869662068736) (nat_lit 43) (.node (.node .leaf (nat_lit 4722366482869662068992)
  (nat_lit 43) .leaf) (nat_lit 4722366482869662068993) (nat_lit 43) (.node .leaf (nat_lit
  4722366482869662072832) (nat_lit 43) .leaf))) (nat_lit 4722366482869662073088) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 4722366482869662073089) (nat_lit 43) .leaf) (nat_lit
  4722366482869662126080) (nat_lit 42) (.node .leaf (nat_lit 4722366482869662126096) (nat_lit 43)
  .leaf)) (nat_lit 4722366482869662130176) (nat_lit 43) (.node (.node .leaf (nat_lit
  4722366482869662130192) (nat_lit 43) .leaf) (nat_lit 4722366482869662134272) (nat_lit 43)
  .leaf))))) (nat_lit 4722366482869662134288) (nat_lit 43) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 4722366482869662134304) (nat_lit 43) .leaf) (nat_lit
  4722366482869662134305) (nat_lit 43) (.node .leaf (nat_lit 4722366482869662138368) (nat_lit 43)
  .leaf)) (nat_lit 4722366482869662138384) (nat_lit 43) (.node (.node .leaf (nat_lit
  4722366482869662138400) (nat_lit 43) .leaf) (nat_lit 4722366482869662138401) (nat_lit 43) (.node
  .leaf (nat_lit 4722366482869662195728) (nat_lit 43) .leaf))) (nat_lit 4722366482869662199824)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4722366482869662199840) (nat_lit 43) .leaf)
  (nat_lit 4722366482869663047680) (nat_lit 43) (.node .leaf (nat_lit 4722366482869663051776)
  (nat_lit 43) .leaf)) (nat_lit 4722366482869663055872) (nat_lit 43) (.node (.node .leaf (nat_lit
  4722366482869663109120) (nat_lit 42) .leaf) (nat_lit 4722366482869663113216) (nat_lit 43) (.node
  .leaf (nat_lit 4722366482869663117312) (nat_lit 43) .leaf)))) (nat_lit 4722366482869663121408)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 4722366482869664096256) (nat_lit 43)
  .leaf) (nat_lit 4722366482869664100352) (nat_lit 43) (.node .leaf (nat_lit
  4722366482869678842112) (nat_lit 43) .leaf)) (nat_lit 4722366482869678846208) (nat_lit 43)
  (.node (.node .leaf (nat_lit 4722366482869678903296) (nat_lit 43) .leaf) (nat_lit
  4722366482869678907392) (nat_lit 43) (.node .leaf (nat_lit 4722366482869678911488) (nat_lit 43)
  .leaf))) (nat_lit 4722366482869678915584) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  4722366482869678968832) (nat_lit 43) .leaf) (nat_lit 4722366482869678968848) (nat_lit 43) (.node
  .leaf (nat_lit 4722366482869678972928) (nat_lit 43) .leaf)) (nat_lit 4722366482869678972944)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4722366482869678972960) (nat_lit 43) .leaf) (nat_lit
  4722366482869678977024) (nat_lit 43) .leaf)))) (nat_lit 4722366482869678977040) (nat_lit 43)
  (.node (.node (.node (.node (.node .leaf (nat_lit 4722366482869678977056) (nat_lit 43) .leaf)
  (nat_lit 4722366482869679886336) (nat_lit 42) (.node .leaf (nat_lit 4722366482869679890432)
  (nat_lit 43) .leaf)) (nat_lit 4722366482869679894528) (nat_lit 43) (.node (.node .leaf (nat_lit
  4722366482869679898624) (nat_lit 43) .leaf) (nat_lit 4722366482869679951872) (nat_lit 43) (.node
  .leaf (nat_lit 4722366482869679955968) (nat_lit 43) .leaf))) (nat_lit 4722366482869679960064)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4722366482869679964160) (nat_lit 43) .leaf)
  (nat_lit 4722366482869680934912) (nat_lit 43) (.node .leaf (nat_lit 4722366482869680939008)
  (nat_lit 43) .leaf)) (nat_lit 4722366482869680943104) (nat_lit 43) (.node (.node .leaf (nat_lit
  4722366482869696733184) (nat_lit 43) .leaf) (nat_lit 4722366482869696737280) (nat_lit 43) (.node
  .leaf (nat_lit 4722366482869696798720) (nat_lit 43) .leaf)))) (nat_lit 4722366482869696802816)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 4722366482869697781760) (nat_lit 43)
  .leaf) (nat_lit 4722366482869697785856) (nat_lit 43) (.node .leaf (nat_lit
  9444732965739290574882) (nat_lit 43) .leaf)) (nat_lit 9444732965739291557906) (nat_lit 43)
  (.node (.node .leaf (nat_lit 9444732965739308396561) (nat_lit 43) .leaf) (nat_lit
  9444732965739308400657) (nat_lit 43) (.node .leaf (nat_lit 9444732965739309383681) (nat_lit 43)
  .leaf))) (nat_lit 9444732965739325178113) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  9444732965739325239312) (nat_lit 43) .leaf) (nat_lit 9444732965739325243408) (nat_lit 43) (.node
  .leaf (nat_lit 9444732965739325243425) (nat_lit 43) .leaf)) (nat_lit 9444732965739326222336)
  (nat_lit 43) (.node (.node .leaf (nat_lit 9444732965739326226432) (nat_lit 43) .leaf) (nat_lit
  9444732965739343069184) (nat_lit 43) .leaf))))))
theorem hP10 : tP10.all (stepPk (nat_lit 2401919801264264) (nat_lit 255) As10 tP10) = true :=
  by decide +kernel
theorem hQ10 : tQ10.all (stepQk (nat_lit 2401919801264264) (nat_lit 8947848) (nat_lit 52) Et10
  tP10 tQ10) = true :=
  by decide +kernel
theorem class10 : PoleClass 3 5 A10 E10 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V10 (nat_lit 52) tP10 tQ10 p l :=
  poleClass_of_checks F10 (As := As10) (nz := (nat_lit 255)) (Es := Es10)
    (Et := Et10) (C := C10) (mk := (nat_lit 1351815776311528754169261392573515162616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP10 hQ10 (by decide +kernel)
theorem codes10 : codesOk 3 5 (nat_lit 16) A10 E10 tE10 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 10. -/
def tL10 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) (.node .leaf (nat_lit 69907) (nat_lit 3) .leaf)) (nat_lit 69921) (nat_lit 3)
  (.node (.node .leaf (nat_lit 69922) (nat_lit 3) .leaf) (nat_lit 69937) (nat_lit 3) (.node .leaf
  (nat_lit 70161) (nat_lit 3) .leaf))) (nat_lit 70162) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 70177) (nat_lit 3) .leaf) (nat_lit 70417) (nat_lit 3) (.node .leaf (nat_lit 74001)
  (nat_lit 1) .leaf)) (nat_lit 74002) (nat_lit 3) (.node (.node .leaf (nat_lit 74017) (nat_lit 3)
  .leaf) (nat_lit 74257) (nat_lit 3) .leaf))) (nat_lit 78097) (nat_lit 2) (.node (.node (.node
  (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf) (nat_lit 135442) (nat_lit 3) (.node .leaf
  (nat_lit 135457) (nat_lit 3) .leaf)) (nat_lit 135473) (nat_lit 3) (.node (.node .leaf (nat_lit
  135697) (nat_lit 3) .leaf) (nat_lit 139537) (nat_lit 1) (.node .leaf (nat_lit 139553) (nat_lit
  3) .leaf))) (nat_lit 200977) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1118481) (nat_lit
  3) .leaf) (nat_lit 1118482) (nat_lit 3) (.node .leaf (nat_lit 1118483) (nat_lit 3) .leaf))
  (nat_lit 1118497) (nat_lit 3) (.node (.node .leaf (nat_lit 1118498) (nat_lit 3) .leaf) (nat_lit
  1118513) (nat_lit 3) .leaf)))) (nat_lit 1118737) (nat_lit 3) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1118738) (nat_lit 3) .leaf) (nat_lit 1118753) (nat_lit 3) (.node .leaf (nat_lit
  1118993) (nat_lit 3) .leaf)) (nat_lit 1122577) (nat_lit 3) (.node (.node .leaf (nat_lit 1122578)
  (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3) (.node .leaf (nat_lit 1122609) (nat_lit 3)
  .leaf))) (nat_lit 1122833) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1126673) (nat_lit 2)
  .leaf) (nat_lit 1126689) (nat_lit 3) (.node .leaf (nat_lit 1184017) (nat_lit 3) .leaf)) (nat_lit
  1184033) (nat_lit 3) (.node (.node .leaf (nat_lit 1184049) (nat_lit 3) .leaf) (nat_lit 1188113)
  (nat_lit 3) .leaf))) (nat_lit 1188129) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  1249553) (nat_lit 3) .leaf) (nat_lit 2167057) (nat_lit 3) (.node .leaf (nat_lit 2167058)
  (nat_lit 3) .leaf)) (nat_lit 2167073) (nat_lit 3) (.node (.node .leaf (nat_lit 2167313) (nat_lit
  3) .leaf) (nat_lit 2171153) (nat_lit 3) .leaf)) (nat_lit 2171169) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 2171185) (nat_lit 3) .leaf) (nat_lit 2175249) (nat_lit 3) (.node .leaf
  (nat_lit 2175265) (nat_lit 3) .leaf)) (nat_lit 2232609) (nat_lit 3) (.node (.node .leaf (nat_lit
  2236689) (nat_lit 3) .leaf) (nat_lit 2236705) (nat_lit 3) .leaf)))))
theorem labs10 : tL10.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V10
  (nat_lit 52) tP10 tQ10 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 10 with their checks. -/
noncomputable def cert10 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 16), A10, E10, tE10, tL10, _, class10, codes10, labs10⟩

/-- The orders for the states without numerators. -/
def tP11 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) (.node .leaf (nat_lit 32) (nat_lit 9) .leaf))
  (nat_lit 33) (nat_lit 10) (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 48)
  (nat_lit 9) (.node .leaf (nat_lit 49) (nat_lit 10) .leaf))) (nat_lit 50) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 64) (nat_lit 9) .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf
  (nat_lit 257) (nat_lit 2) .leaf)) (nat_lit 272) (nat_lit 10) (.node (.node .leaf (nat_lit 273)
  (nat_lit 3) .leaf) (nat_lit 274) (nat_lit 3) (.node .leaf (nat_lit 288) (nat_lit 10) .leaf))))
  (nat_lit 289) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 290) (nat_lit 3)
  .leaf) (nat_lit 304) (nat_lit 10) .leaf) (nat_lit 305) (nat_lit 11) (.node .leaf (nat_lit 306)
  (nat_lit 3) .leaf)) (nat_lit 320) (nat_lit 10) (.node (.node .leaf (nat_lit 512) (nat_lit 17)
  .leaf) (nat_lit 513) (nat_lit 18) (.node .leaf (nat_lit 528) (nat_lit 18) .leaf))) (nat_lit 529)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 530) (nat_lit 3) .leaf) (nat_lit 544) (nat_lit
  10) (.node .leaf (nat_lit 545) (nat_lit 11) .leaf)) (nat_lit 546) (nat_lit 3) (.node (.node
  .leaf (nat_lit 560) (nat_lit 10) .leaf) (nat_lit 784) (nat_lit 18) (.node .leaf (nat_lit 800)
  (nat_lit 10) .leaf))))) (nat_lit 4096) (nat_lit 25) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit 4144)
  (nat_lit 10) (.node .leaf (nat_lit 4160) (nat_lit 10) .leaf)) (nat_lit 4352) (nat_lit 18) (.node
  (.node .leaf (nat_lit 4368) (nat_lit 11) .leaf) (nat_lit 4384) (nat_lit 11) (.node .leaf
  (nat_lit 4400) (nat_lit 11) .leaf))) (nat_lit 4416) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 4608) (nat_lit 18) .leaf) (nat_lit 4624) (nat_lit 19) (.node .leaf (nat_lit 4640)
  (nat_lit 11) .leaf)) (nat_lit 4656) (nat_lit 11) (.node (.node .leaf (nat_lit 4864) (nat_lit 18)
  .leaf) (nat_lit 4880) (nat_lit 19) (.node .leaf (nat_lit 4896) (nat_lit 11) .leaf)))) (nat_lit
  8192) (nat_lit 25) (.node (.node (.node (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf)
  (nat_lit 8224) (nat_lit 10) .leaf) (nat_lit 8240) (nat_lit 10) (.node .leaf (nat_lit 8448)
  (nat_lit 26) .leaf)) (nat_lit 8464) (nat_lit 27) (.node (.node .leaf (nat_lit 8480) (nat_lit 11)
  .leaf) (nat_lit 8496) (nat_lit 11) (.node .leaf (nat_lit 8704) (nat_lit 18) .leaf))) (nat_lit
  8720) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 8736) (nat_lit 11) .leaf) (nat_lit 12288)
  (nat_lit 25) (.node .leaf (nat_lit 12304) (nat_lit 26) .leaf)) (nat_lit 12320) (nat_lit 10)
  (.node (.node .leaf (nat_lit 12544) (nat_lit 26) .leaf) (nat_lit 12560) (nat_lit 27) (.node
  .leaf (nat_lit 12576) (nat_lit 11) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ11 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit
  1152921504606847282) (nat_lit 43) .leaf)
  (nat_lit 1152921504606847538) (nat_lit 43) (.node .leaf (nat_lit 1152921504606851121) (nat_lit
  42) .leaf)) (nat_lit 1152921504606851361) (nat_lit 43) (.node (.node .leaf (nat_lit
  1152921504606851377) (nat_lit 43) .leaf) (nat_lit 1152921504606851378) (nat_lit 43) (.node .leaf
  (nat_lit 1152921504606851392) (nat_lit 42) .leaf))) (nat_lit 1152921504606851617) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1152921504606851632) (nat_lit 43) .leaf) (nat_lit
  1152921504606851634) (nat_lit 43) (.node .leaf (nat_lit 1152921504606851648) (nat_lit 43)
  .leaf)) (nat_lit 1152921504606851888) (nat_lit 43) (.node (.node .leaf (nat_lit
  1152921504606855216) (nat_lit 42) .leaf) (nat_lit 1152921504606855232) (nat_lit 42) .leaf)))
  (nat_lit 1152921504606855456) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  1152921504606855472) (nat_lit 43) .leaf) (nat_lit 1152921504606855488) (nat_lit 43) (.node .leaf
  (nat_lit 1152921504606855712) (nat_lit 43) .leaf)) (nat_lit 1152921504606855728) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1152921504606855744) (nat_lit 43) .leaf) (nat_lit
  1152921504606855968) (nat_lit 43) (.node .leaf (nat_lit 1152921504606855984) (nat_lit 43)
  .leaf))) (nat_lit 1152921504606859312) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  1152921504606859552) (nat_lit 43) .leaf) (nat_lit 1152921504606859568) (nat_lit 43) (.node .leaf
  (nat_lit 1152921504606859808) (nat_lit 43) .leaf)) (nat_lit 1152921504606859824) (nat_lit 43)
  (.node (.node .leaf (nat_lit 2305843009213706816) (nat_lit 43) .leaf) (nat_lit
  2305843009213707072) (nat_lit 43) .leaf))))
theorem hP11 : tP11.all (stepPk (nat_lit 586406201480) (nat_lit 31) As11 tP11) = true :=
  by decide +kernel
theorem hQ11 : tQ11.all (stepQk (nat_lit 586406201480) (nat_lit 8947848) (nat_lit 40) Et11 tP11
  tQ11) = true :=
  by decide +kernel
theorem class11 : PoleClass 3 5 A11 E11 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V11 (nat_lit 40) tP11 tQ11 p l :=
  poleClass_of_checks F11 (As := As11) (nz := (nat_lit 31)) (Es := Es11)
    (Et := Et11) (C := C11) (mk := (nat_lit 1258976549200274752610606507000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP11 hQ11 (by decide +kernel)
theorem codes11 : codesOk 3 5 (nat_lit 16) A11 E11 tE11 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 11. -/
def tL11 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 69905) (nat_lit
  3) .leaf) (nat_lit 69906)
  (nat_lit 3) (.node .leaf (nat_lit 69921) (nat_lit 2) .leaf)) (nat_lit 69922) (nat_lit 2) (.node
  (.node .leaf (nat_lit 69937) (nat_lit 2) .leaf) (nat_lit 70161) (nat_lit 2) (.node .leaf
  (nat_lit 70177) (nat_lit 2) .leaf))) (nat_lit 70417) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit 74257) (nat_lit 2) (.node .leaf (nat_lit 78097)
  (nat_lit 3) .leaf)) (nat_lit 135441) (nat_lit 3) (.node (.node .leaf (nat_lit 135697) (nat_lit
  2) .leaf) (nat_lit 139537) (nat_lit 3) (.node .leaf (nat_lit 139793) (nat_lit 2) .leaf))))
  (nat_lit 1118481) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1118482) (nat_lit 3)
  .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit 1118498) (nat_lit 3) .leaf)) (nat_lit
  1118993) (nat_lit 2) (.node (.node .leaf (nat_lit 1122833) (nat_lit 3) .leaf) (nat_lit 1123089)
  (nat_lit 2) (.node .leaf (nat_lit 1126673) (nat_lit 3) .leaf))) (nat_lit 1126929) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 1184017) (nat_lit 3) .leaf) (nat_lit 1184273) (nat_lit 3)
  (.node .leaf (nat_lit 1188113) (nat_lit 3) .leaf)) (nat_lit 1188369) (nat_lit 3) (.node (.node
  .leaf (nat_lit 2167057) (nat_lit 3) .leaf) (nat_lit 2167073) (nat_lit 3) .leaf))))
theorem labs11 : tL11.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V11
  (nat_lit 40) tP11 tQ11 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 11 with their checks. -/
noncomputable def cert11 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 16), A11, E11, tE11, tL11, _, class11, codes11, labs11⟩

/-- The orders for the states without numerators. -/
def tP12 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 16)
  (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 33) (nat_lit 10) (.node
  (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) .leaf)) (nat_lit 65536)
  (nat_lit 33) (.node (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 65792)
  (nat_lit 18) .leaf) (nat_lit 69632) (nat_lit 26) (.node (.node .leaf (nat_lit 73728) (nat_lit
  26) .leaf) (nat_lit 131072) (nat_lit 33) .leaf))) (nat_lit 131088) (nat_lit 34) (.node (.node
  (.node (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf) (nat_lit 135168) (nat_lit 34) .leaf)
  (nat_lit 139264) (nat_lit 26) (.node (.node .leaf (nat_lit 200704) (nat_lit 34) .leaf) (nat_lit
  204800) (nat_lit 26) .leaf)) (nat_lit 1048576) (nat_lit 41) (.node (.node (.node .leaf (nat_lit
  1048592) (nat_lit 10) .leaf) (nat_lit 1048593) (nat_lit 3) .leaf) (nat_lit 1048609) (nat_lit 11)
  (.node (.node .leaf (nat_lit 1048610) (nat_lit 3) .leaf) (nat_lit 1048832) (nat_lit 18)
  .leaf)))) (nat_lit 1048833) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  1048850) (nat_lit 3) .leaf) (nat_lit 1052672) (nat_lit 26) (.node .leaf (nat_lit 1114112)
  (nat_lit 34) .leaf)) (nat_lit 1114128) (nat_lit 11) (.node (.node .leaf (nat_lit 1114368)
  (nat_lit 19) .leaf) (nat_lit 1118208) (nat_lit 27) .leaf)) (nat_lit 1122304) (nat_lit 27) (.node
  (.node (.node .leaf (nat_lit 1179648) (nat_lit 34) .leaf) (nat_lit 1179664) (nat_lit 35) .leaf)
  (nat_lit 1179904) (nat_lit 35) (.node (.node .leaf (nat_lit 1183744) (nat_lit 35) .leaf)
  (nat_lit 1187840) (nat_lit 27) .leaf))) (nat_lit 1249280) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 1253376) (nat_lit 27) .leaf) (nat_lit 2097152) (nat_lit 41) .leaf)
  (nat_lit 2097168) (nat_lit 42) (.node (.node .leaf (nat_lit 2097408) (nat_lit 42) .leaf)
  (nat_lit 2101248) (nat_lit 42) .leaf)) (nat_lit 2162688) (nat_lit 42) (.node (.node (.node .leaf
  (nat_lit 2162704) (nat_lit 43) .leaf) (nat_lit 2162944) (nat_lit 43) .leaf) (nat_lit 2166784)
  (nat_lit 43) (.node (.node .leaf (nat_lit 2228224) (nat_lit 34) .leaf) (nat_lit 2232320)
  (nat_lit 35) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ12 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 295147905179354009616)
  (nat_lit 43) .leaf) (nat_lit
  295147905179354009856) (nat_lit 43) .leaf) (nat_lit 295147905179354013696) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179354079232) (nat_lit 43) .leaf)) (nat_lit 295147905179355058192)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179355058432) (nat_lit 43) .leaf) (nat_lit
  295147905179355062272) (nat_lit 43) (.node .leaf (nat_lit 295147905179355127808) (nat_lit 43)
  .leaf)))
theorem hP12 : tP12.all (stepPk (nat_lit 150119987579016) (nat_lit 127) As12 tP12) = true :=
  by decide +kernel
theorem hQ12 : tQ12.all (stepQk (nat_lit 150119987579016) (nat_lit 8947848) (nat_lit 48) Et12 tP12
  tQ12) = true :=
  by decide +kernel
theorem class12 : PoleClass 3 5 A12 E12 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V12 (nat_lit 48) tP12 tQ12 p l :=
  poleClass_of_checks F12 (As := As12) (nz := (nat_lit 127)) (Es := Es12)
    (Et := Et12) (C := C12) (mk := (nat_lit 1320132594054227298993419328685073400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP12 hQ12 (by decide +kernel)
theorem codes12 : codesOk 3 5 (nat_lit 19) A12 E12 tE12 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 12. -/
def tL12 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 69905) (nat_lit
  3) .leaf) (nat_lit 69906)
  (nat_lit 2) .leaf) (nat_lit 69921) (nat_lit 2) (.node (.node .leaf (nat_lit 70161) (nat_lit 3)
  .leaf) (nat_lit 70162) (nat_lit 2) .leaf)) (nat_lit 70417) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit 74002) (nat_lit 2) .leaf) (nat_lit 74257)
  (nat_lit 3) (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf))) (nat_lit 135457) (nat_lit 2)
  (.node (.node (.node (.node .leaf (nat_lit 135697) (nat_lit 3) .leaf) (nat_lit 1118481) (nat_lit
  3) .leaf) (nat_lit 1118482) (nat_lit 3) (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf))
  (nat_lit 1118738) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf)
  (nat_lit 1122578) (nat_lit 3) .leaf) (nat_lit 1184017) (nat_lit 3) (.node .leaf (nat_lit
  1184033) (nat_lit 3) .leaf))))
theorem labs12 : tL12.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V12
  (nat_lit 48) tP12 tQ12 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 12 with their checks. -/
noncomputable def cert12 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 19), A12, E12, tE12, tL12, _, class12, codes12, labs12⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
