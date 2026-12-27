/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone9
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone10

/-!
# Classes of faces: tables of the pole orders

For the classes 28 to 31 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP28 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16)
  (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf))
  (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit
  65536) (nat_lit 33) (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf)) (nat_lit 65792) (nat_lit
  18) (.node (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 131072) (nat_lit 33)
  .leaf))) (nat_lit 131073) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 131328)
  (nat_lit 34) .leaf) (nat_lit 135168) (nat_lit 34) (.node .leaf (nat_lit 196609) (nat_lit 34)
  .leaf)) (nat_lit 16777216) (nat_lit 49) (.node (.node .leaf (nat_lit 16777232) (nat_lit 10)
  .leaf) (nat_lit 16777248) (nat_lit 10) .leaf)) (nat_lit 16777472) (nat_lit 18) (.node (.node
  (.node .leaf (nat_lit 17825792) (nat_lit 42) .leaf) (nat_lit 33554432) (nat_lit 49) .leaf)
  (nat_lit 33554448) (nat_lit 50) (.node (.node .leaf (nat_lit 33554464) (nat_lit 10) .leaf)
  (nat_lit 33554688) (nat_lit 50) .leaf)))) (nat_lit 33554704) (nat_lit 50) (.node (.node (.node
  (.node (.node .leaf (nat_lit 34603008) (nat_lit 50) .leaf) (nat_lit 34603024) (nat_lit 50)
  (.node .leaf (nat_lit 50331664) (nat_lit 50) .leaf)) (nat_lit 50331680) (nat_lit 10) (.node
  (.node .leaf (nat_lit 50331920) (nat_lit 50) .leaf) (nat_lit 51380240) (nat_lit 50) .leaf))
  (nat_lit 4294967296) (nat_lit 65) (.node (.node (.node .leaf (nat_lit 4294967312) (nat_lit 10)
  .leaf) (nat_lit 4294967328) (nat_lit 10) .leaf) (nat_lit 4294971392) (nat_lit 26) (.node (.node
  .leaf (nat_lit 4563402752) (nat_lit 58) .leaf) (nat_lit 8589934592) (nat_lit 65) .leaf)))
  (nat_lit 8589934608) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit 8589934624)
  (nat_lit 10) .leaf) (nat_lit 8589938688) (nat_lit 66) (.node .leaf (nat_lit 8589938704) (nat_lit
  66) .leaf)) (nat_lit 8858370048) (nat_lit 66) (.node (.node .leaf (nat_lit 8858370064) (nat_lit
  66) .leaf) (nat_lit 12884901904) (nat_lit 66) .leaf)) (nat_lit 12884901920) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 12884906000) (nat_lit 66) .leaf) (nat_lit 13153337360) (nat_lit 66)
  .leaf) (nat_lit 68719476736) (nat_lit 73) (.node (.node .leaf (nat_lit 68719476737) (nat_lit 2)
  .leaf) (nat_lit 68719476738) (nat_lit 2) .leaf))))) (nat_lit 68720525312) (nat_lit 42) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 68987912192) (nat_lit 58) .leaf) (nat_lit
  137438953472) (nat_lit 73) (.node .leaf (nat_lit 137438953473) (nat_lit 74) .leaf)) (nat_lit
  137440002048) (nat_lit 74) (.node (.node .leaf (nat_lit 137707388928) (nat_lit 74) .leaf)
  (nat_lit 206158430209) (nat_lit 74) .leaf)) (nat_lit 1099511627776) (nat_lit 81) (.node (.node
  (.node .leaf (nat_lit 1099511627777) (nat_lit 2) .leaf) (nat_lit 1099511627778) (nat_lit 2)
  .leaf) (nat_lit 1099511627792) (nat_lit 10) (.node (.node .leaf (nat_lit 1099511627793) (nat_lit
  3) .leaf) (nat_lit 1099511627794) (nat_lit 3) .leaf))) (nat_lit 1099511627808) (nat_lit 10)
  (.node (.node (.node (.node .leaf (nat_lit 1099511627809) (nat_lit 11) .leaf) (nat_lit
  1099511627824) (nat_lit 10) (.node .leaf (nat_lit 1099511693312) (nat_lit 34) .leaf)) (nat_lit
  1099511693313) (nat_lit 3) (.node (.node .leaf (nat_lit 1099511693314) (nat_lit 3) .leaf)
  (nat_lit 1099511758848) (nat_lit 34) .leaf)) (nat_lit 1099511758849) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 1099511758850) (nat_lit 3) .leaf) (nat_lit 1099511759104) (nat_lit 34)
  .leaf) (nat_lit 1099511759105) (nat_lit 35) (.node (.node .leaf (nat_lit 1099511762944) (nat_lit
  34) .leaf) (nat_lit 1099511762945) (nat_lit 35) .leaf)))) (nat_lit 1099511824385) (nat_lit 35)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1099511824386) (nat_lit 3) .leaf) (nat_lit
  1099511824641) (nat_lit 35) (.node .leaf (nat_lit 1099511828481) (nat_lit 35) .leaf)) (nat_lit
  1099528404992) (nat_lit 50) (.node (.node .leaf (nat_lit 1099528405008) (nat_lit 11) .leaf)
  (nat_lit 1099528405024) (nat_lit 11) .leaf)) (nat_lit 1099528405040) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 1099528470784) (nat_lit 19) .leaf) (nat_lit 1099528536576) (nat_lit 19)
  .leaf) (nat_lit 1099545182208) (nat_lit 50) (.node (.node .leaf (nat_lit 1099545182224) (nat_lit
  51) .leaf) (nat_lit 1099545182240) (nat_lit 11) .leaf))) (nat_lit 1099545182256) (nat_lit 11)
  (.node (.node (.node (.node .leaf (nat_lit 1099545182464) (nat_lit 50) .leaf) (nat_lit
  1099545182480) (nat_lit 51) (.node .leaf (nat_lit 1099545248256) (nat_lit 19) .leaf)) (nat_lit
  1099546230784) (nat_lit 50) (.node (.node .leaf (nat_lit 1099546230800) (nat_lit 51) .leaf)
  (nat_lit 1099561959440) (nat_lit 51) .leaf)) (nat_lit 1099561959456) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 1099561959472) (nat_lit 11) .leaf) (nat_lit 1099561959696) (nat_lit 51)
  .leaf) (nat_lit 1099561959712) (nat_lit 11) (.node (.node .leaf (nat_lit 1099561959952) (nat_lit
  19) .leaf) (nat_lit 1099563008016) (nat_lit 51) .leaf)))))) (nat_lit 1099563008032) (nat_lit 11)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1099563008272) (nat_lit 51)
  .leaf) (nat_lit 1099564056592) (nat_lit 43) (.node .leaf (nat_lit 1103806595072) (nat_lit 66)
  .leaf)) (nat_lit 1103806595088) (nat_lit 11) (.node (.node .leaf (nat_lit 1103806595104)
  (nat_lit 11) .leaf) (nat_lit 1103806595120) (nat_lit 11) .leaf)) (nat_lit 1103806664704)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1103806734336) (nat_lit 27) .leaf) (nat_lit
  1103823372320) (nat_lit 11) (.node .leaf (nat_lit 1103823372336) (nat_lit 11) .leaf)) (nat_lit
  1103840149552) (nat_lit 11) (.node (.node .leaf (nat_lit 1108101562368) (nat_lit 66) .leaf)
  (nat_lit 1108101562384) (nat_lit 67) .leaf))) (nat_lit 1108101562400) (nat_lit 11) (.node (.node
  (.node (.node .leaf (nat_lit 1108101562416) (nat_lit 11) .leaf) (nat_lit 1108101566464) (nat_lit
  66) (.node .leaf (nat_lit 1108101566480) (nat_lit 67) .leaf)) (nat_lit 1108101636096) (nat_lit
  27) (.node (.node .leaf (nat_lit 1108118339632) (nat_lit 11) .leaf) (nat_lit 1108369997824)
  (nat_lit 66) .leaf)) (nat_lit 1108369997840) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1112396529680) (nat_lit 67) .leaf) (nat_lit 1112396529696) (nat_lit 11) .leaf) (nat_lit
  1112396529712) (nat_lit 11) (.node (.node .leaf (nat_lit 1112396533776) (nat_lit 67) .leaf)
  (nat_lit 1112396533792) (nat_lit 11) .leaf)))) (nat_lit 1112396537872) (nat_lit 27) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1112664965136) (nat_lit 67) .leaf) (nat_lit
  1112664965152) (nat_lit 11) (.node .leaf (nat_lit 1112664969232) (nat_lit 67) .leaf)) (nat_lit
  1112933400592) (nat_lit 59) (.node (.node .leaf (nat_lit 1168231104512) (nat_lit 74) .leaf)
  (nat_lit 1168231104513) (nat_lit 3) .leaf)) (nat_lit 1168231104514) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 1168231170050) (nat_lit 3) .leaf) (nat_lit 1168248930304) (nat_lit 43)
  .leaf) (nat_lit 1168266756096) (nat_lit 43) (.node (.node .leaf (nat_lit 1172794507264) (nat_lit
  59) .leaf) (nat_lit 1177357910016) (nat_lit 59) .leaf))) (nat_lit 1236950581248) (nat_lit 74)
  (.node (.node (.node (.node .leaf (nat_lit 1236950581249) (nat_lit 75) .leaf) (nat_lit
  1236950581250) (nat_lit 3) (.node .leaf (nat_lit 1236951629824) (nat_lit 74) .leaf)) (nat_lit
  1236951629825) (nat_lit 75) (.node (.node .leaf (nat_lit 1236969455616) (nat_lit 43) .leaf)
  (nat_lit 1237219016704) (nat_lit 74) .leaf)) (nat_lit 1237219016705) (nat_lit 75) (.node (.node
  (.node .leaf (nat_lit 1241782419456) (nat_lit 59) .leaf) (nat_lit 1305670057985) (nat_lit 75)
  .leaf) (nat_lit 1305670057986) (nat_lit 3) (.node (.node .leaf (nat_lit 1305671106561) (nat_lit
  75) .leaf) (nat_lit 1305938493441) (nat_lit 75) .leaf))))) (nat_lit 2199023255552) (nat_lit 81)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2199023255553) (nat_lit 82) .leaf)
  (nat_lit 2199023255554) (nat_lit 2) (.node .leaf (nat_lit 2199023255568) (nat_lit 82) .leaf))
  (nat_lit 2199023255569) (nat_lit 83) (.node (.node .leaf (nat_lit 2199023255570) (nat_lit 3)
  .leaf) (nat_lit 2199023255571) (nat_lit 3) .leaf)) (nat_lit 2199023255584) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 2199023255585) (nat_lit 11) .leaf) (nat_lit 2199023255586) (nat_lit
  3) .leaf) (nat_lit 2199023255601) (nat_lit 11) (.node (.node .leaf (nat_lit 2199023321088)
  (nat_lit 82) .leaf) (nat_lit 2199023321089) (nat_lit 83) .leaf))) (nat_lit 2199023321090)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 2199023321091) (nat_lit 3) .leaf)
  (nat_lit 2199023321104) (nat_lit 82) (.node .leaf (nat_lit 2199023321105) (nat_lit 83) .leaf))
  (nat_lit 2199023321106) (nat_lit 3) (.node (.node .leaf (nat_lit 2199023321107) (nat_lit 3)
  .leaf) (nat_lit 2199023386624) (nat_lit 34) .leaf)) (nat_lit 2199023386625) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 2199023386626) (nat_lit 3) .leaf) (nat_lit 2199023386627) (nat_lit
  3) .leaf) (nat_lit 2199023452161) (nat_lit 35) (.node (.node .leaf (nat_lit 2199023452162)
  (nat_lit 3) .leaf) (nat_lit 2199023452163) (nat_lit 3) .leaf)))) (nat_lit 2199023452417)
  (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit 2199023452418) (nat_lit 3) .leaf)
  (nat_lit 2199023456257) (nat_lit 35) (.node .leaf (nat_lit 2199023456258) (nat_lit 3) .leaf))
  (nat_lit 2199023456513) (nat_lit 35) (.node (.node .leaf (nat_lit 2199040032768) (nat_lit 82)
  .leaf) (nat_lit 2199040032769) (nat_lit 82) .leaf)) (nat_lit 2199040032784) (nat_lit 83) (.node
  (.node (.node .leaf (nat_lit 2199040032785) (nat_lit 83) .leaf) (nat_lit 2199040032800) (nat_lit
  11) .leaf) (nat_lit 2199040032801) (nat_lit 11) (.node (.node .leaf (nat_lit 2199040032816)
  (nat_lit 11) .leaf) (nat_lit 2199040032817) (nat_lit 11) .leaf))) (nat_lit 2199040098304)
  (nat_lit 82) (.node (.node (.node (.node .leaf (nat_lit 2199040098305) (nat_lit 83) .leaf)
  (nat_lit 2199040098320) (nat_lit 83) (.node .leaf (nat_lit 2199040098321) (nat_lit 83) .leaf))
  (nat_lit 2199040164096) (nat_lit 35) (.node (.node .leaf (nat_lit 2199040164097) (nat_lit 35)
  .leaf) (nat_lit 2199040229889) (nat_lit 19) .leaf)) (nat_lit 2199056809984) (nat_lit 50) (.node
  (.node (.node .leaf (nat_lit 2199056810000) (nat_lit 51) .leaf) (nat_lit 2199056810016) (nat_lit
  11) .leaf) (nat_lit 2199056810032) (nat_lit 11) (.node (.node .leaf (nat_lit 2199056875776)
  (nat_lit 51) .leaf) (nat_lit 2199056875792) (nat_lit 51) .leaf))))))) (nat_lit 2199056941568)
  (nat_lit 19) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  2199073587216) (nat_lit 51) .leaf) (nat_lit 2199073587232) (nat_lit 11) (.node .leaf (nat_lit
  2199073587248) (nat_lit 11) .leaf)) (nat_lit 2199073587472) (nat_lit 51) (.node (.node .leaf
  (nat_lit 2199073587488) (nat_lit 11) .leaf) (nat_lit 2199073653264) (nat_lit 19) .leaf))
  (nat_lit 2199074635792) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 2199074635808) (nat_lit
  11) .leaf) (nat_lit 2199074636048) (nat_lit 51) (.node .leaf (nat_lit 2199074636064) (nat_lit
  11) .leaf)) (nat_lit 2203318222848) (nat_lit 82) (.node (.node .leaf (nat_lit 2203318222849)
  (nat_lit 82) .leaf) (nat_lit 2203318222864) (nat_lit 83) .leaf))) (nat_lit 2203318222865)
  (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit 2203318222880) (nat_lit 11) .leaf)
  (nat_lit 2203318222881) (nat_lit 11) (.node .leaf (nat_lit 2203318222896) (nat_lit 11) .leaf))
  (nat_lit 2203318222897) (nat_lit 11) (.node (.node .leaf (nat_lit 2203318288384) (nat_lit 82)
  .leaf) (nat_lit 2203318288385) (nat_lit 83) .leaf)) (nat_lit 2203318288400) (nat_lit 83) (.node
  (.node (.node .leaf (nat_lit 2203318288401) (nat_lit 83) .leaf) (nat_lit 2203318358016) (nat_lit
  35) .leaf) (nat_lit 2203318358017) (nat_lit 35) (.node (.node .leaf (nat_lit 2203318427649)
  (nat_lit 27) .leaf) (nat_lit 2203335000080) (nat_lit 83) .leaf)))) (nat_lit 2203335000096)
  (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 2203335000112) (nat_lit 11)
  .leaf) (nat_lit 2203335065616) (nat_lit 83) (.node .leaf (nat_lit 2203351777312) (nat_lit 11)
  .leaf)) (nat_lit 2203351777328) (nat_lit 11) (.node (.node .leaf (nat_lit 2203368554544)
  (nat_lit 11) .leaf) (nat_lit 2207613190144) (nat_lit 66) .leaf)) (nat_lit 2207613190160)
  (nat_lit 67) (.node (.node (.node .leaf (nat_lit 2207613190176) (nat_lit 11) .leaf) (nat_lit
  2207613190192) (nat_lit 11) .leaf) (nat_lit 2207613259776) (nat_lit 67) (.node (.node .leaf
  (nat_lit 2207613259792) (nat_lit 67) .leaf) (nat_lit 2207613329408) (nat_lit 27) .leaf)))
  (nat_lit 2207629967392) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 2207629967408)
  (nat_lit 11) .leaf) (nat_lit 2207646744624) (nat_lit 11) (.node .leaf (nat_lit 2211908157456)
  (nat_lit 67) .leaf)) (nat_lit 2211908157472) (nat_lit 11) (.node (.node .leaf (nat_lit
  2211908157488) (nat_lit 11) .leaf) (nat_lit 2211908161552) (nat_lit 67) .leaf)) (nat_lit
  2211908161568) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 2211908231184) (nat_lit 27)
  .leaf) (nat_lit 2211924934704) (nat_lit 11) .leaf) (nat_lit 2212176592912) (nat_lit 67) (.node
  (.node .leaf (nat_lit 2212176592928) (nat_lit 11) .leaf) (nat_lit 2212176597008) (nat_lit 67)
  .leaf))))) (nat_lit 2212176597024) (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 2267742732288) (nat_lit 82) .leaf) (nat_lit 2267742732289) (nat_lit 83) (.node .leaf
  (nat_lit 2267742732290) (nat_lit 3) .leaf)) (nat_lit 2267742732291) (nat_lit 3) (.node (.node
  .leaf (nat_lit 2267742732304) (nat_lit 82) .leaf) (nat_lit 2267742732305) (nat_lit 83) .leaf))
  (nat_lit 2267742732306) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2267742732307) (nat_lit
  3) .leaf) (nat_lit 2267742797825) (nat_lit 83) .leaf) (nat_lit 2267742797826) (nat_lit 3) (.node
  (.node .leaf (nat_lit 2267742797827) (nat_lit 3) .leaf) (nat_lit 2267742863362) (nat_lit 3)
  .leaf))) (nat_lit 2267742863363) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  2267742928899) (nat_lit 3) .leaf) (nat_lit 2267759509504) (nat_lit 82) (.node .leaf (nat_lit
  2267759509505) (nat_lit 83) .leaf)) (nat_lit 2267759509520) (nat_lit 83) (.node (.node .leaf
  (nat_lit 2267759509521) (nat_lit 83) .leaf) (nat_lit 2267759575041) (nat_lit 83) .leaf))
  (nat_lit 2267777335296) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 2267777335312) (nat_lit
  51) .leaf) (nat_lit 2267795161104) (nat_lit 43) .leaf) (nat_lit 2272037699584) (nat_lit 82)
  (.node (.node .leaf (nat_lit 2272037699585) (nat_lit 83) .leaf) (nat_lit 2272037699600) (nat_lit
  83) .leaf)))) (nat_lit 2272037699601) (nat_lit 83) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2272037765121) (nat_lit 83) .leaf) (nat_lit 2272054476816) (nat_lit 83) (.node .leaf
  (nat_lit 2272054542353) (nat_lit 83) .leaf)) (nat_lit 2276601102336) (nat_lit 67) (.node (.node
  .leaf (nat_lit 2276601102352) (nat_lit 67) .leaf) (nat_lit 2281164505104) (nat_lit 59) .leaf))
  (nat_lit 2336462209024) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 2336462209025) (nat_lit
  75) .leaf) (nat_lit 2336462209026) (nat_lit 3) .leaf) (nat_lit 2336462209027) (nat_lit 3) (.node
  (.node .leaf (nat_lit 2336462274562) (nat_lit 3) .leaf) (nat_lit 2336462274563) (nat_lit 3)
  .leaf))) (nat_lit 2336462340099) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  2336480034816) (nat_lit 75) .leaf) (nat_lit 2336480034817) (nat_lit 75) (.node .leaf (nat_lit
  2336497860608) (nat_lit 43) .leaf)) (nat_lit 2341025611776) (nat_lit 75) (.node (.node .leaf
  (nat_lit 2341025611777) (nat_lit 75) .leaf) (nat_lit 2345589014528) (nat_lit 59) .leaf))
  (nat_lit 2405181685761) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 2405181685762) (nat_lit
  3) .leaf) (nat_lit 2405181685763) (nat_lit 3) .leaf) (nat_lit 2405181751299) (nat_lit 3) (.node
  (.node .leaf (nat_lit 2405182734337) (nat_lit 75) .leaf) (nat_lit 2405182734338) (nat_lit 3)
  .leaf)))))) (nat_lit 2405200560129) (nat_lit 43) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 2405450121217) (nat_lit 75) .leaf) (nat_lit 2405450121218) (nat_lit 3)
  (.node .leaf (nat_lit 2405451169793) (nat_lit 75) .leaf)) (nat_lit 2410013523969) (nat_lit 59)
  (.node (.node .leaf (nat_lit 3298534883328) (nat_lit 81) .leaf) (nat_lit 3298534883329) (nat_lit
  82) .leaf)) (nat_lit 3298534883344) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  3298534883345) (nat_lit 83) .leaf) (nat_lit 3298534948864) (nat_lit 82) .leaf) (nat_lit
  3298534948865) (nat_lit 83) (.node (.node .leaf (nat_lit 3298534948880) (nat_lit 82) .leaf)
  (nat_lit 3298534948881) (nat_lit 83) .leaf))) (nat_lit 3298534948882) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 3298535014400) (nat_lit 34) .leaf) (nat_lit 3298535014401) (nat_lit
  35) (.node .leaf (nat_lit 3298535014402) (nat_lit 3) .leaf)) (nat_lit 3298535014416) (nat_lit
  34) (.node (.node .leaf (nat_lit 3298535014417) (nat_lit 35) .leaf) (nat_lit 3298535014418)
  (nat_lit 3) .leaf)) (nat_lit 3298535014419) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  3298535079937) (nat_lit 35) .leaf) (nat_lit 3298535079938) (nat_lit 3) .leaf) (nat_lit
  3298535079939) (nat_lit 3) (.node (.node .leaf (nat_lit 3298551660544) (nat_lit 82) .leaf)
  (nat_lit 3298551660545) (nat_lit 82) .leaf)))) (nat_lit 3298551660560) (nat_lit 83) (.node
  (.node (.node (.node (.node .leaf (nat_lit 3298551660561) (nat_lit 83) .leaf) (nat_lit
  3298551660577) (nat_lit 11) (.node .leaf (nat_lit 3298551726080) (nat_lit 82) .leaf)) (nat_lit
  3298551726081) (nat_lit 83) (.node (.node .leaf (nat_lit 3298551726096) (nat_lit 83) .leaf)
  (nat_lit 3298551726097) (nat_lit 83) .leaf)) (nat_lit 3298551726098) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 3298551726113) (nat_lit 11) .leaf) (nat_lit 3298551726114) (nat_lit 3)
  .leaf) (nat_lit 3298551791616) (nat_lit 34) (.node (.node .leaf (nat_lit 3298551791617) (nat_lit
  35) .leaf) (nat_lit 3298551791618) (nat_lit 3) .leaf))) (nat_lit 3298551791632) (nat_lit 35)
  (.node (.node (.node (.node .leaf (nat_lit 3298551791633) (nat_lit 35) .leaf) (nat_lit
  3298551791634) (nat_lit 3) (.node .leaf (nat_lit 3298551857409) (nat_lit 35) .leaf)) (nat_lit
  3298551857410) (nat_lit 3) (.node (.node .leaf (nat_lit 3298568437760) (nat_lit 50) .leaf)
  (nat_lit 3298568437761) (nat_lit 50) .leaf)) (nat_lit 3298568437776) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 3298568437777) (nat_lit 51) .leaf) (nat_lit 3298568437792) (nat_lit 11)
  .leaf) (nat_lit 3298568437793) (nat_lit 11) (.node (.node .leaf (nat_lit 3298568437809) (nat_lit
  11) .leaf) (nat_lit 3298568503296) (nat_lit 50) .leaf))))) (nat_lit 3298568503297) (nat_lit 51)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 3298568503312) (nat_lit 51) .leaf)
  (nat_lit 3298568503313) (nat_lit 51) (.node .leaf (nat_lit 3298568503328) (nat_lit 11) .leaf))
  (nat_lit 3298568503329) (nat_lit 11) (.node (.node .leaf (nat_lit 3298568569088) (nat_lit 35)
  .leaf) (nat_lit 3298568569089) (nat_lit 35) .leaf)) (nat_lit 3298568569104) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 3298568569105) (nat_lit 35) .leaf) (nat_lit 3298568634881) (nat_lit
  19) .leaf) (nat_lit 3298585214992) (nat_lit 51) (.node (.node .leaf (nat_lit 3298585215008)
  (nat_lit 11) .leaf) (nat_lit 3298585215024) (nat_lit 11) .leaf))) (nat_lit 3298585280768)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 3298585280784) (nat_lit 51) .leaf)
  (nat_lit 3298585280800) (nat_lit 11) (.node .leaf (nat_lit 3298585346576) (nat_lit 19) .leaf))
  (nat_lit 3302829850624) (nat_lit 82) (.node (.node .leaf (nat_lit 3302829850625) (nat_lit 82)
  .leaf) (nat_lit 3302829850640) (nat_lit 83) .leaf)) (nat_lit 3302829850641) (nat_lit 83) (.node
  (.node (.node .leaf (nat_lit 3302829850657) (nat_lit 11) .leaf) (nat_lit 3302829916160) (nat_lit
  82) .leaf) (nat_lit 3302829916161) (nat_lit 83) (.node (.node .leaf (nat_lit 3302829916176)
  (nat_lit 83) .leaf) (nat_lit 3302829916177) (nat_lit 83) .leaf)))) (nat_lit 3302829916178)
  (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 3302829916193) (nat_lit 11) .leaf)
  (nat_lit 3302829916194) (nat_lit 3) (.node .leaf (nat_lit 3302829981696) (nat_lit 34) .leaf))
  (nat_lit 3302829981697) (nat_lit 35) (.node (.node .leaf (nat_lit 3302829981698) (nat_lit 3)
  .leaf) (nat_lit 3302829981712) (nat_lit 35) .leaf)) (nat_lit 3302829981713) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 3302829981714) (nat_lit 3) .leaf) (nat_lit 3302830051329) (nat_lit
  35) .leaf) (nat_lit 3302830051330) (nat_lit 3) (.node (.node .leaf (nat_lit 3302846627840)
  (nat_lit 82) .leaf) (nat_lit 3302846627856) (nat_lit 83) .leaf))) (nat_lit 3302846627872)
  (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 3302846627889) (nat_lit 11) .leaf)
  (nat_lit 3302846693376) (nat_lit 82) (.node .leaf (nat_lit 3302846693392) (nat_lit 83) .leaf))
  (nat_lit 3302846693408) (nat_lit 11) (.node (.node .leaf (nat_lit 3302846693409) (nat_lit 11)
  .leaf) (nat_lit 3302846758912) (nat_lit 34) .leaf)) (nat_lit 3302846758928) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 3302846758929) (nat_lit 35) .leaf) (nat_lit 3302846828801) (nat_lit
  35) .leaf) (nat_lit 3302863405072) (nat_lit 51) (.node (.node .leaf (nat_lit 3302863405088)
  (nat_lit 11) .leaf) (nat_lit 3302863405104) (nat_lit 11) .leaf)))))))) (nat_lit 3302863470608)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  3302863470624) (nat_lit 11) .leaf) (nat_lit 3302863536400) (nat_lit 35) (.node .leaf (nat_lit
  3302880182304) (nat_lit 11) .leaf)) (nat_lit 3302880182320) (nat_lit 11) (.node (.node .leaf
  (nat_lit 3302880248096) (nat_lit 11) .leaf) (nat_lit 3307124817920) (nat_lit 66) .leaf))
  (nat_lit 3307124817921) (nat_lit 66) (.node (.node (.node .leaf (nat_lit 3307124817936) (nat_lit
  67) .leaf) (nat_lit 3307124817937) (nat_lit 67) (.node .leaf (nat_lit 3307124817952) (nat_lit
  11) .leaf)) (nat_lit 3307124817953) (nat_lit 11) (.node (.node .leaf (nat_lit 3307124817969)
  (nat_lit 11) .leaf) (nat_lit 3307124883456) (nat_lit 66) .leaf))) (nat_lit 3307124883457)
  (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 3307124883472) (nat_lit 67) .leaf)
  (nat_lit 3307124883473) (nat_lit 67) (.node .leaf (nat_lit 3307124883488) (nat_lit 11) .leaf))
  (nat_lit 3307124883489) (nat_lit 11) (.node (.node .leaf (nat_lit 3307124953088) (nat_lit 35)
  .leaf) (nat_lit 3307124953089) (nat_lit 35) .leaf)) (nat_lit 3307124953104) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 3307124953105) (nat_lit 35) .leaf) (nat_lit 3307125022721) (nat_lit
  27) .leaf) (nat_lit 3307141595152) (nat_lit 67) (.node (.node .leaf (nat_lit 3307141595168)
  (nat_lit 11) .leaf) (nat_lit 3307141595184) (nat_lit 11) .leaf)))) (nat_lit 3307141660688)
  (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit 3307141660704) (nat_lit 11)
  .leaf) (nat_lit 3307141730320) (nat_lit 35) (.node .leaf (nat_lit 3307158372384) (nat_lit 11)
  .leaf)) (nat_lit 3307158372400) (nat_lit 11) (.node (.node .leaf (nat_lit 3307158437920)
  (nat_lit 11) .leaf) (nat_lit 3307175149616) (nat_lit 11) .leaf)) (nat_lit 3311419785232)
  (nat_lit 67) (.node (.node (.node .leaf (nat_lit 3311419785248) (nat_lit 11) .leaf) (nat_lit
  3311419785264) (nat_lit 11) .leaf) (nat_lit 3311419854848) (nat_lit 67) (.node (.node .leaf
  (nat_lit 3311419854864) (nat_lit 67) .leaf) (nat_lit 3311419854880) (nat_lit 11) .leaf)))
  (nat_lit 3311419924496) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 3311436562464)
  (nat_lit 11) .leaf) (nat_lit 3311436562480) (nat_lit 11) (.node .leaf (nat_lit 3311436632096)
  (nat_lit 11) .leaf)) (nat_lit 3311453339696) (nat_lit 11) (.node (.node .leaf (nat_lit
  3367254360064) (nat_lit 82) .leaf) (nat_lit 3367254360065) (nat_lit 83) .leaf)) (nat_lit
  3367254360080) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 3367254360081) (nat_lit 83)
  .leaf) (nat_lit 3367254360082) (nat_lit 3) .leaf) (nat_lit 3367254425600) (nat_lit 82) (.node
  (.node .leaf (nat_lit 3367254425601) (nat_lit 83) .leaf) (nat_lit 3367254425602) (nat_lit 3)
  .leaf))))) (nat_lit 3367254425619) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 3367254491137) (nat_lit 35) .leaf) (nat_lit 3367254491138) (nat_lit 3) (.node .leaf
  (nat_lit 3367254491139) (nat_lit 3) .leaf)) (nat_lit 3367254556674) (nat_lit 3) (.node (.node
  .leaf (nat_lit 3367254556675) (nat_lit 3) .leaf) (nat_lit 3367271137280) (nat_lit 82) .leaf))
  (nat_lit 3367271137281) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 3367271137296) (nat_lit
  83) .leaf) (nat_lit 3367271137297) (nat_lit 83) .leaf) (nat_lit 3367271137298) (nat_lit 3)
  (.node (.node .leaf (nat_lit 3367271137313) (nat_lit 11) .leaf) (nat_lit 3367271137314) (nat_lit
  3) .leaf))) (nat_lit 3367271202816) (nat_lit 82) (.node (.node (.node (.node .leaf (nat_lit
  3367271202817) (nat_lit 83) .leaf) (nat_lit 3367271202818) (nat_lit 3) (.node .leaf (nat_lit
  3367271202834) (nat_lit 3) .leaf)) (nat_lit 3367271268353) (nat_lit 35) (.node (.node .leaf
  (nat_lit 3367271268354) (nat_lit 3) .leaf) (nat_lit 3367271334146) (nat_lit 3) .leaf)) (nat_lit
  3367287914496) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 3367287914497) (nat_lit 51)
  .leaf) (nat_lit 3367287914512) (nat_lit 51) .leaf) (nat_lit 3367287914513) (nat_lit 51) (.node
  (.node .leaf (nat_lit 3367287914528) (nat_lit 11) .leaf) (nat_lit 3367287914529) (nat_lit 11)
  .leaf)))) (nat_lit 3367287980032) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  3367287980033) (nat_lit 51) .leaf) (nat_lit 3367287980049) (nat_lit 51) (.node .leaf (nat_lit
  3367288045825) (nat_lit 35) .leaf)) (nat_lit 3367305740304) (nat_lit 51) (.node (.node .leaf
  (nat_lit 3367305740320) (nat_lit 11) .leaf) (nat_lit 3367305806080) (nat_lit 51) .leaf))
  (nat_lit 3367305806096) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 3371549327360) (nat_lit
  82) .leaf) (nat_lit 3371549327361) (nat_lit 83) .leaf) (nat_lit 3371549327376) (nat_lit 83)
  (.node (.node .leaf (nat_lit 3371549327377) (nat_lit 83) .leaf) (nat_lit 3371549327378) (nat_lit
  3) .leaf))) (nat_lit 3371549327393) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  3371549327394) (nat_lit 3) .leaf) (nat_lit 3371549392896) (nat_lit 82) (.node .leaf (nat_lit
  3371549392897) (nat_lit 83) .leaf)) (nat_lit 3371549392898) (nat_lit 3) (.node (.node .leaf
  (nat_lit 3371549392914) (nat_lit 3) .leaf) (nat_lit 3371549458433) (nat_lit 35) .leaf)) (nat_lit
  3371549458434) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 3371549528066) (nat_lit 3) .leaf)
  (nat_lit 3371566104576) (nat_lit 82) .leaf) (nat_lit 3371566104592) (nat_lit 83) (.node (.node
  .leaf (nat_lit 3371566104608) (nat_lit 11) .leaf) (nat_lit 3371566104609) (nat_lit 11)
  .leaf)))))) (nat_lit 3371566170112) (nat_lit 82) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 3371566170129) (nat_lit 83) .leaf) (nat_lit 3371566170146) (nat_lit 3)
  (.node .leaf (nat_lit 3371566235649) (nat_lit 35) .leaf)) (nat_lit 3371566235666) (nat_lit 3)
  (.node (.node .leaf (nat_lit 3371566305538) (nat_lit 3) .leaf) (nat_lit 3371582881808) (nat_lit
  51) .leaf)) (nat_lit 3371582881824) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  3371582947344) (nat_lit 51) .leaf) (nat_lit 3371582947361) (nat_lit 11) (.node .leaf (nat_lit
  3371583013137) (nat_lit 35) .leaf)) (nat_lit 3371600707616) (nat_lit 11) (.node (.node .leaf
  (nat_lit 3371600773408) (nat_lit 11) .leaf) (nat_lit 3375844294656) (nat_lit 66) .leaf)))
  (nat_lit 3375844294657) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 3375844294672)
  (nat_lit 67) .leaf) (nat_lit 3375844294673) (nat_lit 67) (.node .leaf (nat_lit 3375844294688)
  (nat_lit 11) .leaf)) (nat_lit 3375844294689) (nat_lit 11) (.node (.node .leaf (nat_lit
  3375844360192) (nat_lit 66) .leaf) (nat_lit 3375844360193) (nat_lit 67) .leaf)) (nat_lit
  3375844360209) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 3375844429825) (nat_lit 35)
  .leaf) (nat_lit 3375861071888) (nat_lit 67) .leaf) (nat_lit 3375861071904) (nat_lit 11) (.node
  (.node .leaf (nat_lit 3375861137424) (nat_lit 67) .leaf) (nat_lit 3375861137441) (nat_lit 11)
  .leaf)))) (nat_lit 3375861207057) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  3375877849120) (nat_lit 11) .leaf) (nat_lit 3375877914656) (nat_lit 11) (.node .leaf (nat_lit
  3380407697424) (nat_lit 67) .leaf)) (nat_lit 3380407697440) (nat_lit 11) (.node (.node .leaf
  (nat_lit 3380407767040) (nat_lit 67) .leaf) (nat_lit 3380407767056) (nat_lit 67) .leaf))
  (nat_lit 3380424474656) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 3380424544288) (nat_lit
  11) .leaf) (nat_lit 3435973836800) (nat_lit 74) .leaf) (nat_lit 3435973836801) (nat_lit 75)
  (.node (.node .leaf (nat_lit 3435973836802) (nat_lit 3) .leaf) (nat_lit 3435973836816) (nat_lit
  74) .leaf))) (nat_lit 3435973836817) (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit
  3435973836818) (nat_lit 3) .leaf) (nat_lit 3435973836819) (nat_lit 3) (.node .leaf (nat_lit
  3435973902337) (nat_lit 75) .leaf)) (nat_lit 3435973902338) (nat_lit 3) (.node (.node .leaf
  (nat_lit 3435973902339) (nat_lit 3) .leaf) (nat_lit 3435973967874) (nat_lit 3) .leaf)) (nat_lit
  3435973967875) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 3435974033411) (nat_lit 3) .leaf)
  (nat_lit 3435990614016) (nat_lit 74) .leaf) (nat_lit 3435990614017) (nat_lit 75) (.node (.node
  .leaf (nat_lit 3435990614018) (nat_lit 3) .leaf) (nat_lit 3435990614032) (nat_lit 75) .leaf)))))
  (nat_lit 3435990614033) (nat_lit 75) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  3435990614034) (nat_lit 3) .leaf) (nat_lit 3435990679553) (nat_lit 75) (.node .leaf (nat_lit
  3435990679554) (nat_lit 3) .leaf)) (nat_lit 3435990745090) (nat_lit 3) (.node (.node .leaf
  (nat_lit 3436008439808) (nat_lit 51) .leaf) (nat_lit 3436008439809) (nat_lit 51) .leaf))
  (nat_lit 3436008439824) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 3436008439825) (nat_lit
  51) .leaf) (nat_lit 3436008505345) (nat_lit 51) .leaf) (nat_lit 3436026265616) (nat_lit 43)
  (.node (.node .leaf (nat_lit 3440268804096) (nat_lit 74) .leaf) (nat_lit 3440268804097) (nat_lit
  75) .leaf))) (nat_lit 3440268804098) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  3440268804112) (nat_lit 75) .leaf) (nat_lit 3440268804113) (nat_lit 75) (.node .leaf (nat_lit
  3440268804114) (nat_lit 3) .leaf)) (nat_lit 3440268869633) (nat_lit 75) (.node (.node .leaf
  (nat_lit 3440268869634) (nat_lit 3) .leaf) (nat_lit 3440268935170) (nat_lit 3) .leaf)) (nat_lit
  3440285581312) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 3440285581328) (nat_lit 75)
  .leaf) (nat_lit 3440285581329) (nat_lit 75) .leaf) (nat_lit 3440285646849) (nat_lit 75) (.node
  (.node .leaf (nat_lit 3440285646866) (nat_lit 3) .leaf) (nat_lit 3440285712386) (nat_lit 3)
  .leaf)))) (nat_lit 3440303407120) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  3440303472657) (nat_lit 51) .leaf) (nat_lit 3444832206848) (nat_lit 67) (.node .leaf (nat_lit
  3444832206849) (nat_lit 67) .leaf)) (nat_lit 3444832206864) (nat_lit 67) (.node (.node .leaf
  (nat_lit 3444832206865) (nat_lit 67) .leaf) (nat_lit 3444832272385) (nat_lit 67) .leaf))
  (nat_lit 3444848984080) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 3444849049617) (nat_lit
  67) .leaf) (nat_lit 3449395609616) (nat_lit 59) .leaf) (nat_lit 3504693313537) (nat_lit 75)
  (.node (.node .leaf (nat_lit 3504693313538) (nat_lit 3) .leaf) (nat_lit 3504693313539) (nat_lit
  3) .leaf))) (nat_lit 3504693379074) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  3504693379075) (nat_lit 3) .leaf) (nat_lit 3504693444611) (nat_lit 3) (.node .leaf (nat_lit
  3504711139328) (nat_lit 75) .leaf)) (nat_lit 3504711139329) (nat_lit 75) (.node (.node .leaf
  (nat_lit 3504711139330) (nat_lit 3) .leaf) (nat_lit 3504711204866) (nat_lit 3) .leaf)) (nat_lit
  3504728965121) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 3509256716288) (nat_lit 75)
  .leaf) (nat_lit 3509256716289) (nat_lit 75) .leaf) (nat_lit 3509256716290) (nat_lit 3) (.node
  (.node .leaf (nat_lit 3509256781826) (nat_lit 3) .leaf) (nat_lit 3509274542080) (nat_lit 75)
  .leaf))))))) (nat_lit 3509274542081) (nat_lit 75) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 3509274607618) (nat_lit 3) .leaf) (nat_lit 3513820119041) (nat_lit
  59) (.node .leaf (nat_lit 4398046576641) (nat_lit 83) .leaf)) (nat_lit 4398046576657) (nat_lit
  83) (.node (.node .leaf (nat_lit 4398063288336) (nat_lit 83) .leaf) (nat_lit 4398063288337)
  (nat_lit 83) .leaf)) (nat_lit 4398063353856) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  4398063353857) (nat_lit 83) .leaf) (nat_lit 4398063353872) (nat_lit 83) (.node .leaf (nat_lit
  4398063353873) (nat_lit 83) .leaf)) (nat_lit 4398063419393) (nat_lit 35) (.node (.node .leaf
  (nat_lit 4398063419409) (nat_lit 35) .leaf) (nat_lit 4398080131088) (nat_lit 51) .leaf)))
  (nat_lit 4398080131089) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 4398080196625)
  (nat_lit 35) .leaf) (nat_lit 4402341478416) (nat_lit 83) (.node .leaf (nat_lit 4402341478417)
  (nat_lit 83) .leaf)) (nat_lit 4402341543936) (nat_lit 82) (.node (.node .leaf (nat_lit
  4402341543937) (nat_lit 83) .leaf) (nat_lit 4402341543952) (nat_lit 83) .leaf)) (nat_lit
  4402341543953) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 4402341609473) (nat_lit 35)
  .leaf) (nat_lit 4402341609489) (nat_lit 35) .leaf) (nat_lit 4402358255632) (nat_lit 83) (.node
  (.node .leaf (nat_lit 4402358321152) (nat_lit 82) .leaf) (nat_lit 4402358321168) (nat_lit 83)
  .leaf)))) (nat_lit 4402358386688) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit
  4402358386704) (nat_lit 35) .leaf) (nat_lit 4402358386705) (nat_lit 35) (.node .leaf (nat_lit
  4402358452225) (nat_lit 35) .leaf)) (nat_lit 4402358452241) (nat_lit 35) (.node (.node .leaf
  (nat_lit 4402358452242) (nat_lit 3) .leaf) (nat_lit 4402375098384) (nat_lit 51) .leaf)) (nat_lit
  4402375163920) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 4402375163937) (nat_lit 11)
  .leaf) (nat_lit 4402375229713) (nat_lit 35) .leaf) (nat_lit 4406636511248) (nat_lit 67) (.node
  (.node .leaf (nat_lit 4406636511249) (nat_lit 67) .leaf) (nat_lit 4406636576785) (nat_lit 35)
  .leaf))) (nat_lit 4406653288464) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  4406653354000) (nat_lit 35) .leaf) (nat_lit 4406653354017) (nat_lit 11) (.node .leaf (nat_lit
  4406653423633) (nat_lit 35) .leaf)) (nat_lit 4466765987841) (nat_lit 83) (.node (.node .leaf
  (nat_lit 4466765987857) (nat_lit 83) .leaf) (nat_lit 4466766053377) (nat_lit 83) .leaf))
  (nat_lit 4466782765056) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 4466782765057) (nat_lit
  83) .leaf) (nat_lit 4466782765072) (nat_lit 83) .leaf) (nat_lit 4466782765073) (nat_lit 83)
  (.node (.node .leaf (nat_lit 4466782830592) (nat_lit 82) .leaf) (nat_lit 4466782830593) (nat_lit
  83) .leaf))))) (nat_lit 4466782896129) (nat_lit 35) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 4466799542288) (nat_lit 51) .leaf) (nat_lit 4466799542289) (nat_lit 51) (.node
  .leaf (nat_lit 4466799607808) (nat_lit 50) .leaf)) (nat_lit 4466799607809) (nat_lit 51) (.node
  (.node .leaf (nat_lit 4466799607825) (nat_lit 51) .leaf) (nat_lit 4466799673345) (nat_lit 35)
  .leaf)) (nat_lit 4466816385040) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 4466816385041)
  (nat_lit 51) .leaf) (nat_lit 4466816385057) (nat_lit 11) .leaf) (nat_lit 4466816450833) (nat_lit
  35) (.node (.node .leaf (nat_lit 4471060955136) (nat_lit 82) .leaf) (nat_lit 4471060955137)
  (nat_lit 83) .leaf))) (nat_lit 4471060955152) (nat_lit 83) (.node (.node (.node (.node .leaf
  (nat_lit 4471060955153) (nat_lit 83) .leaf) (nat_lit 4471061020672) (nat_lit 82) (.node .leaf
  (nat_lit 4471061020673) (nat_lit 83) .leaf)) (nat_lit 4471061086209) (nat_lit 35) (.node (.node
  .leaf (nat_lit 4471077732352) (nat_lit 82) .leaf) (nat_lit 4471077732368) (nat_lit 83) .leaf))
  (nat_lit 4471077797888) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 4471077797905) (nat_lit
  83) .leaf) (nat_lit 4471077863424) (nat_lit 34) .leaf) (nat_lit 4471077863425) (nat_lit 35)
  (.node (.node .leaf (nat_lit 4471077863442) (nat_lit 3) .leaf) (nat_lit 4471077928961) (nat_lit
  35) .leaf)))) (nat_lit 4471077928962) (nat_lit 3) (.node (.node (.node (.node (.node .leaf
  (nat_lit 4471077928979) (nat_lit 3) .leaf) (nat_lit 4471094509584) (nat_lit 51) (.node .leaf
  (nat_lit 4471094575104) (nat_lit 50) .leaf)) (nat_lit 4471094575120) (nat_lit 51) (.node (.node
  .leaf (nat_lit 4471094575137) (nat_lit 11) .leaf) (nat_lit 4471094640640) (nat_lit 34) .leaf))
  (nat_lit 4471094640657) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 4471094640674) (nat_lit
  3) .leaf) (nat_lit 4471094706433) (nat_lit 35) .leaf) (nat_lit 4471094706450) (nat_lit 3) (.node
  (.node .leaf (nat_lit 4471111352336) (nat_lit 51) .leaf) (nat_lit 4471111352352) (nat_lit 11)
  .leaf))) (nat_lit 4471111352369) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  4471111418128) (nat_lit 35) .leaf) (nat_lit 4471111418145) (nat_lit 11) (.node .leaf (nat_lit
  4471111483921) (nat_lit 19) .leaf)) (nat_lit 4475355922448) (nat_lit 67) (.node (.node .leaf
  (nat_lit 4475355922449) (nat_lit 67) .leaf) (nat_lit 4475355987968) (nat_lit 66) .leaf))
  (nat_lit 4475355987969) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 4475355987985) (nat_lit
  67) .leaf) (nat_lit 4475356053505) (nat_lit 35) .leaf) (nat_lit 4475372699664) (nat_lit 67)
  (.node (.node .leaf (nat_lit 4475372765184) (nat_lit 66) .leaf) (nat_lit 4475372765200) (nat_lit
  67) .leaf)))))) (nat_lit 4475372765217) (nat_lit 11) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 4475372830720) (nat_lit 34) .leaf) (nat_lit 4475372830737) (nat_lit 35)
  (.node .leaf (nat_lit 4475372830754) (nat_lit 3) .leaf)) (nat_lit 4475372900353) (nat_lit 35)
  (.node (.node .leaf (nat_lit 4475372900370) (nat_lit 3) .leaf) (nat_lit 4475389542416) (nat_lit
  51) .leaf)) (nat_lit 4475389542432) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  4475389542449) (nat_lit 11) .leaf) (nat_lit 4475389607952) (nat_lit 35) .leaf) (nat_lit
  4475389607969) (nat_lit 11) (.node (.node .leaf (nat_lit 4475389677841) (nat_lit 35) .leaf)
  (nat_lit 4475406319648) (nat_lit 11) .leaf))) (nat_lit 4475406319664) (nat_lit 11) (.node (.node
  (.node (.node .leaf (nat_lit 4475406385440) (nat_lit 11) .leaf) (nat_lit 4479650955280) (nat_lit
  67) (.node .leaf (nat_lit 4479650955281) (nat_lit 67) .leaf)) (nat_lit 4479650955297) (nat_lit
  11) (.node (.node .leaf (nat_lit 4479651024913) (nat_lit 35) .leaf) (nat_lit 4479667732496)
  (nat_lit 67) .leaf)) (nat_lit 4479667732512) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  4479667732529) (nat_lit 11) .leaf) (nat_lit 4479667802128) (nat_lit 35) .leaf) (nat_lit
  4479667802145) (nat_lit 11) (.node (.node .leaf (nat_lit 4479667871761) (nat_lit 27) .leaf)
  (nat_lit 4479684509728) (nat_lit 11) .leaf)))) (nat_lit 4479684509744) (nat_lit 11) (.node
  (.node (.node (.node (.node .leaf (nat_lit 4479684579360) (nat_lit 11) .leaf) (nat_lit
  4479701286960) (nat_lit 11) (.node .leaf (nat_lit 4535502241793) (nat_lit 75) .leaf)) (nat_lit
  4535502241809) (nat_lit 75) (.node (.node .leaf (nat_lit 4535502307329) (nat_lit 75) .leaf)
  (nat_lit 4535519019025) (nat_lit 51) .leaf)) (nat_lit 4535519084545) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 4535536910353) (nat_lit 51) .leaf) (nat_lit 4539780431873) (nat_lit 75)
  .leaf) (nat_lit 4539780431889) (nat_lit 75) (.node (.node .leaf (nat_lit 4539780497409) (nat_lit
  75) .leaf) (nat_lit 4539797209088) (nat_lit 74) .leaf))) (nat_lit 4539797209104) (nat_lit 75)
  (.node (.node (.node (.node .leaf (nat_lit 4539797209105) (nat_lit 75) .leaf) (nat_lit
  4539797274624) (nat_lit 74) (.node .leaf (nat_lit 4539797274625) (nat_lit 75) .leaf)) (nat_lit
  4539797274642) (nat_lit 3) (.node (.node .leaf (nat_lit 4539797340161) (nat_lit 35) .leaf)
  (nat_lit 4539797340162) (nat_lit 3) .leaf)) (nat_lit 4539797340179) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 4539797405698) (nat_lit 3) .leaf) (nat_lit 4539797405699) (nat_lit 3)
  .leaf) (nat_lit 4539813986320) (nat_lit 51) (.node (.node .leaf (nat_lit 4539813986337) (nat_lit
  11) .leaf) (nat_lit 4539814051840) (nat_lit 50) .leaf))))) (nat_lit 4539814051857) (nat_lit 51)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4539814051874) (nat_lit 3) .leaf)
  (nat_lit 4539814117377) (nat_lit 35) (.node .leaf (nat_lit 4539814117394) (nat_lit 3) .leaf))
  (nat_lit 4539814183170) (nat_lit 3) (.node (.node .leaf (nat_lit 4539831877648) (nat_lit 51)
  .leaf) (nat_lit 4539831877665) (nat_lit 11) .leaf)) (nat_lit 4539831943441) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 4544075399185) (nat_lit 67) .leaf) (nat_lit 4544075464705) (nat_lit
  67) .leaf) (nat_lit 4544092176400) (nat_lit 67) (.node (.node .leaf (nat_lit 4544092176417)
  (nat_lit 11) .leaf) (nat_lit 4544092241920) (nat_lit 66) .leaf))) (nat_lit 4544092241937)
  (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 4544092241954) (nat_lit 3) .leaf)
  (nat_lit 4544092307457) (nat_lit 35) (.node .leaf (nat_lit 4544092307474) (nat_lit 3) .leaf))
  (nat_lit 4544092377090) (nat_lit 3) (.node (.node .leaf (nat_lit 4544109019152) (nat_lit 51)
  .leaf) (nat_lit 4544109019169) (nat_lit 11) .leaf)) (nat_lit 4544109084689) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 4544109084706) (nat_lit 3) .leaf) (nat_lit 4544109154578) (nat_lit
  3) .leaf) (nat_lit 4544126844960) (nat_lit 11) (.node (.node .leaf (nat_lit 4544126910753)
  (nat_lit 11) .leaf) (nat_lit 4548638867473) (nat_lit 67) .leaf)))) (nat_lit 4548655644688)
  (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit 4548655644705) (nat_lit 11)
  .leaf) (nat_lit 4548655714321) (nat_lit 35) (.node .leaf (nat_lit 4548672421920) (nat_lit 11)
  .leaf)) (nat_lit 4548672491553) (nat_lit 11) (.node (.node .leaf (nat_lit 4608516685825)
  (nat_lit 75) .leaf) (nat_lit 4608516685841) (nat_lit 75) .leaf)) (nat_lit 4608516685842)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4608516751361) (nat_lit 75) .leaf) (nat_lit
  4608516751362) (nat_lit 3) .leaf) (nat_lit 4608516751379) (nat_lit 3) (.node (.node .leaf
  (nat_lit 4608516816898) (nat_lit 3) .leaf) (nat_lit 4608516816899) (nat_lit 3) .leaf))) (nat_lit
  4608516882435) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 4608534511633) (nat_lit
  51) .leaf) (nat_lit 4608534577153) (nat_lit 51) (.node .leaf (nat_lit 4608534577170) (nat_lit 3)
  .leaf)) (nat_lit 4608534642690) (nat_lit 3) (.node (.node .leaf (nat_lit 4608552402961) (nat_lit
  43) .leaf) (nat_lit 4613080088593) (nat_lit 67) .leaf)) (nat_lit 4613080154113) (nat_lit 67)
  (.node (.node (.node .leaf (nat_lit 4613080154130) (nat_lit 3) .leaf) (nat_lit 4613080219650)
  (nat_lit 3) .leaf) (nat_lit 4613097979921) (nat_lit 51) (.node (.node .leaf (nat_lit
  4613098045458) (nat_lit 3) .leaf) (nat_lit 4617643556881) (nat_lit 59) .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ28 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724781073)
  (nat_lit 41) .leaf) (nat_lit 309485009821345068724781088) (nat_lit 41) (.node .leaf (nat_lit
  309485009821345068724781089) (nat_lit 42) .leaf)) (nat_lit 309485009821346168236408866) (nat_lit
  43) (.node (.node .leaf (nat_lit 309485009821346168253186081) (nat_lit 43) .leaf) (nat_lit
  309485009821346172531376161) (nat_lit 43) .leaf)) (nat_lit 309485009821346172548153376) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821346236955885586) (nat_lit 43) .leaf)
  (nat_lit 309485009821346236973711377) (nat_lit 43) (.node .leaf (nat_lit
  309485009821346241519288337) (nat_lit 43) .leaf)) (nat_lit 309485009821347267764879394) (nat_lit
  43) (.node (.node .leaf (nat_lit 309485009821347267764945170) (nat_lit 43) .leaf) (nat_lit
  309485009821347267781591089) (nat_lit 43) .leaf))) (nat_lit 309485009821347267781656865)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 309485009821347267781722641) (nat_lit
  43) .leaf) (nat_lit 309485009821347267799417136) (nat_lit 43) (.node .leaf (nat_lit
  309485009821347267799482912) (nat_lit 43) .leaf)) (nat_lit 309485009821347272043069474) (nat_lit
  43) (.node (.node .leaf (nat_lit 309485009821347272043139090) (nat_lit 43) .leaf) (nat_lit
  309485009821347272059781169) (nat_lit 43) .leaf)) (nat_lit 309485009821347272059846689) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821347272059916561) (nat_lit 43) .leaf)
  (nat_lit 309485009821347272076558384) (nat_lit 43) .leaf) (nat_lit 309485009821347272076624160)
  (nat_lit 43) (.node (.node .leaf (nat_lit 309485009821347272094384432) (nat_lit 43) .leaf)
  (nat_lit 309485009821347276337971249) (nat_lit 43) .leaf)))) (nat_lit
  309485009821347276338040865) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821347276338110481) (nat_lit 43) .leaf) (nat_lit 309485009821347276354748464) (nat_lit
  43) (.node .leaf (nat_lit 309485009821347276354818080) (nat_lit 43) .leaf)) (nat_lit
  309485009821347276371525680) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821347280901378096) (nat_lit 43) .leaf) (nat_lit 309485009821347280901447712) (nat_lit
  43) .leaf)) (nat_lit 309485009821347280918155312) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 309485009821347336484290594) (nat_lit 43) .leaf) (nat_lit 309485009821347336484356114)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821347336484421890) (nat_lit 43) .leaf)) (nat_lit
  309485009821347336502116385) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821347336502182161) (nat_lit 43) .leaf) (nat_lit 309485009821347336519942432) (nat_lit
  43) .leaf))) (nat_lit 309485009821347340762480674) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 309485009821347340762546194) (nat_lit 43) .leaf) (nat_lit
  309485009821347340762615810) (nat_lit 43) (.node .leaf (nat_lit 309485009821347340779257889)
  (nat_lit 43) .leaf)) (nat_lit 309485009821347340779323409) (nat_lit 43) (.node (.node .leaf
  (nat_lit 309485009821347340779323426) (nat_lit 43) .leaf) (nat_lit 309485009821347340779393298)
  (nat_lit 43) .leaf)) (nat_lit 309485009821347340797083680) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 309485009821347340797149473) (nat_lit 43) .leaf) (nat_lit
  309485009821347345325883425) (nat_lit 43) .leaf) (nat_lit 309485009821347345325953041) (nat_lit
  43) (.node (.node .leaf (nat_lit 309485009821347345342660640) (nat_lit 43) .leaf) (nat_lit
  309485009821347345342730273) (nat_lit 43) .leaf))))) (nat_lit 309485009821347349889290272)
  (nat_lit 43) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821347405204815890) (nat_lit 43) .leaf) (nat_lit 309485009821347405204881410) (nat_lit
  43) (.node .leaf (nat_lit 309485009821347405222641681) (nat_lit 43) .leaf)) (nat_lit
  309485009821347409750392850) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821347409750458370) (nat_lit 43) .leaf) (nat_lit 309485009821347409768218641) (nat_lit
  43) .leaf)) (nat_lit 309485009821347409768284178) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 309485009821347414313795601) (nat_lit 43) .leaf) (nat_lit 309485009821348440291016739)
  (nat_lit 43) (.node .leaf (nat_lit 309485009821348440291086611) (nat_lit 43) .leaf)) (nat_lit
  309485009821348440307728434) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821348440307794210) (nat_lit 43) .leaf) (nat_lit 309485009821348440307864082) (nat_lit
  43) .leaf))) (nat_lit 309485009821348440325554481) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 309485009821348440325620257) (nat_lit 43) .leaf) (nat_lit
  309485009821348444585918514) (nat_lit 43) (.node .leaf (nat_lit 309485009821348444585988130)
  (nat_lit 43) .leaf)) (nat_lit 309485009821348444586058002) (nat_lit 43) (.node (.node .leaf
  (nat_lit 309485009821348444602695729) (nat_lit 43) .leaf) (nat_lit 309485009821348444602765601)
  (nat_lit 43) .leaf)) (nat_lit 309485009821348444620521776) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 309485009821348449149325361) (nat_lit 43) .leaf) (nat_lit
  309485009821348449149394977) (nat_lit 43) .leaf) (nat_lit 309485009821348449166102576) (nat_lit
  43) (.node (.node .leaf (nat_lit 309485009821348509010427939) (nat_lit 43) .leaf) (nat_lit
  309485009821348509010493459) (nat_lit 43) .leaf)))) (nat_lit 309485009821348509010563331)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 309485009821348509028253730)
  (nat_lit 43) .leaf) (nat_lit 309485009821348509028319506) (nat_lit 43) (.node .leaf (nat_lit
  309485009821348509046079777) (nat_lit 43) .leaf)) (nat_lit 309485009821348513573830690) (nat_lit
  43) (.node (.node .leaf (nat_lit 309485009821348513573900306) (nat_lit 43) .leaf) (nat_lit
  309485009821348513591656481) (nat_lit 43) .leaf)) (nat_lit 309485009821348513591726370) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 309485009821348518137237537) (nat_lit 43) .leaf)
  (nat_lit 309485009821348577999388691) (nat_lit 43) .leaf) (nat_lit 309485009821348577999454211)
  (nat_lit 43) (.node (.node .leaf (nat_lit 309485009821348578017214482) (nat_lit 43) .leaf)
  (nat_lit 309485009821348582562791442) (nat_lit 43) .leaf))) (nat_lit
  309485009821349612833935651) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  309485009821349612851691826) (nat_lit 43) .leaf) (nat_lit 309485009821349612851761698) (nat_lit
  43) (.node .leaf (nat_lit 309485009821349617397272626) (nat_lit 43) .leaf)) (nat_lit
  309485009821349617397342498) (nat_lit 43) (.node (.node .leaf (nat_lit
  309485009821349617415098673) (nat_lit 43) .leaf) (nat_lit 309485009821349681822826531) (nat_lit
  43) .leaf)) (nat_lit 309485009821349681822896403) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 309485009821349681840652578) (nat_lit 43) .leaf) (nat_lit 309485009821349686386233378)
  (nat_lit 43) .leaf) (nat_lit 618970019642693582334333490) (nat_lit 43) (.node (.node .leaf
  (nat_lit 618970019642693586879914290) (nat_lit 43) .leaf) (nat_lit 618970019642694755128910387)
  (nat_lit 43) .leaf))))))
theorem hP28 : tP28.all (stepPk (nat_lit 157412216095654840456) (nat_lit 4095) As28 tP28) = true :=
  by decide +kernel
theorem hQ28 : tQ28.all (stepQk (nat_lit 157412216095654840456) (nat_lit 8947848) (nat_lit 68)
  Et28 tP28 tQ28) = true :=
  by decide +kernel
theorem class28 : PoleClass 3 5 A28 E28 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V28 (nat_lit 68) tP28 tQ28 p l :=
  poleClass_of_checks F28 (As := As28) (nz := (nat_lit 4095)) (Es := Es28)
    (Et := Et28) (C := C28) (mk := (nat_lit 1486337164665566081771673940372138214195227490509816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP28 hQ28 (by decide +kernel)
theorem codes28 : codesOk 3 5 (nat_lit 37) A28 E28 tE28 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 28. -/
def tL28 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) (.node .leaf (nat_lit 69907) (nat_lit 2) .leaf)) (nat_lit 69921) (nat_lit 3)
  (.node (.node .leaf (nat_lit 69922) (nat_lit 1) .leaf) (nat_lit 69923) (nat_lit 1) (.node .leaf
  (nat_lit 69937) (nat_lit 2) .leaf))) (nat_lit 70161) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 70162) (nat_lit 1) .leaf) (nat_lit 70163) (nat_lit 1) (.node .leaf (nat_lit 70177)
  (nat_lit 0) .leaf)) (nat_lit 70178) (nat_lit 0) (.node (.node .leaf (nat_lit 70193) (nat_lit 0)
  .leaf) (nat_lit 70417) (nat_lit 2) (.node .leaf (nat_lit 70418) (nat_lit 1) .leaf)))) (nat_lit
  70433) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 70673) (nat_lit 2) .leaf) (nat_lit
  74001) (nat_lit 3) (.node .leaf (nat_lit 74002) (nat_lit 1) .leaf)) (nat_lit 74003) (nat_lit 1)
  (.node (.node .leaf (nat_lit 74017) (nat_lit 0) .leaf) (nat_lit 74018) (nat_lit 0) (.node .leaf
  (nat_lit 74257) (nat_lit 1) .leaf))) (nat_lit 74258) (nat_lit 1) (.node (.node (.node .leaf
  (nat_lit 74273) (nat_lit 0) .leaf) (nat_lit 74513) (nat_lit 1) (.node .leaf (nat_lit 78097)
  (nat_lit 2) .leaf)) (nat_lit 78353) (nat_lit 1) (.node (.node .leaf (nat_lit 135441) (nat_lit 3)
  .leaf) (nat_lit 135442) (nat_lit 1) (.node .leaf (nat_lit 135457) (nat_lit 1) .leaf)))))
  (nat_lit 135697) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 135698) (nat_lit
  0) .leaf) (nat_lit 135713) (nat_lit 0) (.node .leaf (nat_lit 135953) (nat_lit 0) .leaf))
  (nat_lit 139537) (nat_lit 0) (.node (.node .leaf (nat_lit 139538) (nat_lit 0) .leaf) (nat_lit
  139553) (nat_lit 0) (.node .leaf (nat_lit 139793) (nat_lit 0) .leaf))) (nat_lit 200977) (nat_lit
  2) (.node (.node (.node .leaf (nat_lit 200993) (nat_lit 1) .leaf) (nat_lit 201233) (nat_lit 0)
  (.node .leaf (nat_lit 1118481) (nat_lit 3) .leaf)) (nat_lit 1118482) (nat_lit 3) (.node (.node
  .leaf (nat_lit 1118483) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit
  1118737) (nat_lit 3) .leaf)))) (nat_lit 1118738) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 1118739) (nat_lit 2) .leaf) (nat_lit 1122577) (nat_lit 3) (.node .leaf (nat_lit
  1122578) (nat_lit 3) .leaf)) (nat_lit 1122579) (nat_lit 2) (.node (.node .leaf (nat_lit 1122833)
  (nat_lit 3) .leaf) (nat_lit 1122834) (nat_lit 1) (.node .leaf (nat_lit 1184017) (nat_lit 3)
  .leaf))) (nat_lit 1184018) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1184273) (nat_lit 3)
  .leaf) (nat_lit 1184274) (nat_lit 1) (.node .leaf (nat_lit 1188113) (nat_lit 3) .leaf)) (nat_lit
  1188114) (nat_lit 1) (.node (.node .leaf (nat_lit 2167057) (nat_lit 3) .leaf) (nat_lit 2167313)
  (nat_lit 3) (.node .leaf (nat_lit 2171153) (nat_lit 3) .leaf))))))
theorem labs28 : tL28.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V28
  (nat_lit 68) tP28 tQ28 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 28 with their checks. -/
noncomputable def cert28 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 37), A28, E28, tE28, tL28, _, class28, codes28, labs28⟩

/-- The orders for the states without numerators. -/
def tP29 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 16)
  (nat_lit 9) .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf))
  (nat_lit 4097) (nat_lit 2) (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4113)
  (nat_lit 3) (.node .leaf (nat_lit 4129) (nat_lit 11) .leaf))) (nat_lit 4352) (nat_lit 18) (.node
  (.node (.node (.node .leaf (nat_lit 4353) (nat_lit 3) .leaf) (nat_lit 4609) (nat_lit 19) .leaf)
  (nat_lit 8192) (nat_lit 25) (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf)) (nat_lit 8208)
  (nat_lit 26) (.node (.node .leaf (nat_lit 8209) (nat_lit 27) .leaf) (nat_lit 8225) (nat_lit 11)
  (.node .leaf (nat_lit 8226) (nat_lit 3) .leaf)))) (nat_lit 8448) (nat_lit 26) (.node (.node
  (.node (.node (.node .leaf (nat_lit 8449) (nat_lit 27) .leaf) (nat_lit 8705) (nat_lit 19) .leaf)
  (nat_lit 8706) (nat_lit 3) (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)) (nat_lit 65552)
  (nat_lit 10) (.node (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 69648) (nat_lit
  11) (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf))) (nat_lit 1048832) (nat_lit 18) (.node
  (.node (.node (.node .leaf (nat_lit 1052672) (nat_lit 26) .leaf) (nat_lit 1052928) (nat_lit 19)
  .leaf) (nat_lit 268435456) (nat_lit 57) (.node .leaf (nat_lit 268439552) (nat_lit 26) .leaf))
  (nat_lit 268500992) (nat_lit 34) (.node (.node .leaf (nat_lit 268505088) (nat_lit 27) .leaf)
  (nat_lit 269484032) (nat_lit 42) (.node .leaf (nat_lit 269488128) (nat_lit 27) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ29 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 19342813113834066795307009)
  (nat_lit 50) .leaf) (nat_lit
  19342813113834066795372561) (nat_lit 51) .leaf) (nat_lit 19342813113834066796355841) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067064856576) (nat_lit 51) .leaf))
theorem hP29 : tP29.all (stepPk (nat_lit 614891469123651720) (nat_lit 511) As29 tP29) = true :=
  by decide +kernel
theorem hQ29 : tQ29.all (stepQk (nat_lit 614891469123651720) (nat_lit 143165576) (nat_lit 60) Et29
  tP29 tQ29) = true :=
  by decide +kernel
theorem class29 : PoleClass 3 6 A29 E29 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V29 (nat_lit 60) tP29 tQ29 p l :=
  poleClass_of_checks F29 (As := As29) (nz := (nat_lit 511)) (Es := Es29)
    (Et := Et29) (C := C29) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP29 hQ29 (by decide +kernel)
theorem codes29 : codesOk 3 6 (nat_lit 29) A29 E29 tE29 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 29. -/
def tL29 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 1118481) (nat_lit 1)
  .leaf) (nat_lit 1118482)
  (nat_lit 3) (.node .leaf (nat_lit 1118497) (nat_lit 3) .leaf)) (nat_lit 1118737) (nat_lit 3)
  (.node (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit 1184017) (nat_lit 2) (.node
  .leaf (nat_lit 2167057) (nat_lit 1) .leaf))) (nat_lit 2167313) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 2171153) (nat_lit 3) .leaf) (nat_lit 2232593) (nat_lit 2) (.node .leaf (nat_lit
  18944273) (nat_lit 3) .leaf)) (nat_lit 18944529) (nat_lit 3) (.node (.node .leaf (nat_lit
  18948369) (nat_lit 3) .leaf) (nat_lit 19009809) (nat_lit 2) .leaf)))
theorem labs29 : tL29.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V29 (nat_lit 60) tP29 tQ29 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 29 with their checks. -/
noncomputable def cert29 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 29), A29, E29, tE29, tL29, _, class29, codes29, labs29⟩

/-- The orders for the states without numerators. -/
def tP30 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2) (.node
  (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10) (.node .leaf (nat_lit
  256) (nat_lit 17) .leaf))) (nat_lit 257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 258)
  (nat_lit 2) .leaf) (nat_lit 272) (nat_lit 10) (.node .leaf (nat_lit 273) (nat_lit 3) .leaf))
  (nat_lit 274) (nat_lit 3) (.node (.node .leaf (nat_lit 288) (nat_lit 10) .leaf) (nat_lit 289)
  (nat_lit 11) .leaf))) (nat_lit 290) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 512)
  (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node .leaf (nat_lit 514) (nat_lit 2) .leaf))
  (nat_lit 528) (nat_lit 18) (.node (.node .leaf (nat_lit 529) (nat_lit 19) .leaf) (nat_lit 530)
  (nat_lit 3) (.node .leaf (nat_lit 545) (nat_lit 11) .leaf))) (nat_lit 546) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 769) (nat_lit 18) .leaf) (nat_lit 785) (nat_lit 19) (.node .leaf
  (nat_lit 4096) (nat_lit 25) .leaf)) (nat_lit 4097) (nat_lit 2) (.node (.node .leaf (nat_lit
  4098) (nat_lit 2) .leaf) (nat_lit 4352) (nat_lit 18) .leaf)))) (nat_lit 4353) (nat_lit 3) (.node
  (.node (.node (.node (.node .leaf (nat_lit 4354) (nat_lit 3) .leaf) (nat_lit 4608) (nat_lit 18)
  (.node .leaf (nat_lit 4609) (nat_lit 19) .leaf)) (nat_lit 4610) (nat_lit 3) (.node (.node .leaf
  (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8193) (nat_lit 26) (.node .leaf (nat_lit 8194)
  (nat_lit 2) .leaf))) (nat_lit 8448) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 8449)
  (nat_lit 27) .leaf) (nat_lit 8450) (nat_lit 3) (.node .leaf (nat_lit 12288) (nat_lit 25) .leaf))
  (nat_lit 12289) (nat_lit 26) (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit
  65552) (nat_lit 10) .leaf))) (nat_lit 69632) (nat_lit 26) (.node (.node (.node (.node .leaf
  (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10) (.node .leaf (nat_lit
  1052672) (nat_lit 26) .leaf)) (nat_lit 1056768) (nat_lit 26) (.node (.node .leaf (nat_lit
  2097152) (nat_lit 41) .leaf) (nat_lit 2097168) (nat_lit 42) (.node .leaf (nat_lit 2101248)
  (nat_lit 42) .leaf))) (nat_lit 16777216) (nat_lit 49) (.node (.node (.node .leaf (nat_lit
  16777232) (nat_lit 10) .leaf) (nat_lit 16777248) (nat_lit 10) (.node .leaf (nat_lit 16777472)
  (nat_lit 18) .leaf)) (nat_lit 16777488) (nat_lit 11) (.node (.node .leaf (nat_lit 16777504)
  (nat_lit 11) .leaf) (nat_lit 16777728) (nat_lit 18) .leaf))))) (nat_lit 16777729) (nat_lit 18)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16777730) (nat_lit 2) .leaf) (nat_lit
  16777744) (nat_lit 19) (.node .leaf (nat_lit 16777745) (nat_lit 19) .leaf)) (nat_lit 16777746)
  (nat_lit 3) (.node (.node .leaf (nat_lit 16777760) (nat_lit 11) .leaf) (nat_lit 16777761)
  (nat_lit 11) (.node .leaf (nat_lit 16777762) (nat_lit 3) .leaf))) (nat_lit 16777984) (nat_lit
  18) (.node (.node (.node .leaf (nat_lit 16777985) (nat_lit 18) .leaf) (nat_lit 16778000)
  (nat_lit 19) (.node .leaf (nat_lit 16778001) (nat_lit 19) .leaf)) (nat_lit 16781312) (nat_lit
  26) (.node (.node .leaf (nat_lit 16781568) (nat_lit 19) .leaf) (nat_lit 16781824) (nat_lit 19)
  .leaf))) (nat_lit 16781825) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 16781826)
  (nat_lit 3) .leaf) (nat_lit 16785408) (nat_lit 26) (.node .leaf (nat_lit 16785664) (nat_lit 27)
  .leaf)) (nat_lit 16842752) (nat_lit 34) (.node (.node .leaf (nat_lit 16842768) (nat_lit 11)
  .leaf) (nat_lit 16842784) (nat_lit 11) (.node .leaf (nat_lit 16846848) (nat_lit 27) .leaf)))
  (nat_lit 17825792) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 17825808) (nat_lit 11)
  .leaf) (nat_lit 17825824) (nat_lit 11) (.node .leaf (nat_lit 17829888) (nat_lit 27) .leaf))
  (nat_lit 17833984) (nat_lit 27) (.node (.node .leaf (nat_lit 18874368) (nat_lit 42) .leaf)
  (nat_lit 18874384) (nat_lit 43) .leaf)))) (nat_lit 18878464) (nat_lit 43) (.node (.node (.node
  (.node (.node .leaf (nat_lit 33554688) (nat_lit 50) .leaf) (nat_lit 33554704) (nat_lit 51)
  (.node .leaf (nat_lit 33554944) (nat_lit 18) .leaf)) (nat_lit 33554960) (nat_lit 19) (.node
  (.node .leaf (nat_lit 33554976) (nat_lit 11) .leaf) (nat_lit 33555200) (nat_lit 18) (.node .leaf
  (nat_lit 33555201) (nat_lit 18) .leaf))) (nat_lit 33555216) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 33555217) (nat_lit 19) .leaf) (nat_lit 33558784) (nat_lit 51) (.node .leaf
  (nat_lit 33559040) (nat_lit 19) .leaf)) (nat_lit 33619968) (nat_lit 50) (.node (.node .leaf
  (nat_lit 33619984) (nat_lit 51) .leaf) (nat_lit 33620224) (nat_lit 50) .leaf))) (nat_lit
  33620240) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 33620256) (nat_lit 11) .leaf)
  (nat_lit 33624064) (nat_lit 51) (.node .leaf (nat_lit 33624320) (nat_lit 51) .leaf)) (nat_lit
  34603008) (nat_lit 50) (.node (.node .leaf (nat_lit 34603024) (nat_lit 51) .leaf) (nat_lit
  34603264) (nat_lit 50) .leaf)) (nat_lit 34603280) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 34603296) (nat_lit 11) .leaf) (nat_lit 34607104) (nat_lit 51) (.node .leaf (nat_lit
  34607360) (nat_lit 51) .leaf)) (nat_lit 35651584) (nat_lit 42) (.node (.node .leaf (nat_lit
  35651600) (nat_lit 43) .leaf) (nat_lit 35655680) (nat_lit 43) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ30 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1208925819614629174710545)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629174710802) (nat_lit 51) .leaf) (nat_lit
  1208925819614629174714368) (nat_lit 49) (.node .leaf (nat_lit 1208925819614629174714624)
  (nat_lit 50) .leaf)) (nat_lit 1208925819614629174714625) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 1208925819614629174714881) (nat_lit 51) .leaf) (nat_lit 1208925819614629174714882)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629174718464) (nat_lit 49) (.node .leaf (nat_lit
  1208925819614629174718465) (nat_lit 50) .leaf))) (nat_lit 1208925819614629174718720) (nat_lit
  50) (.node (.node (.node (.node .leaf (nat_lit 1208925819614629174718721) (nat_lit 51) .leaf)
  (nat_lit 1208925819614629175762944) (nat_lit 50) .leaf) (nat_lit 1208925819614629175767040)
  (nat_lit 50) (.node .leaf (nat_lit 1208925819614629191487744) (nat_lit 50) .leaf)) (nat_lit
  1208925819614629191487760) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629191488000)
  (nat_lit 50) .leaf) (nat_lit 1208925819614629191488001) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629191488016) (nat_lit 51) .leaf)))) (nat_lit 1208925819614629191488017) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614629191488034) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629191488257) (nat_lit 51) .leaf) (nat_lit
  1208925819614629191488273) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629191491840)
  (nat_lit 51) .leaf)) (nat_lit 1208925819614629191492096) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1208925819614629191492097) (nat_lit 51) .leaf) (nat_lit 1208925819614629191492098)
  (nat_lit 51) (.node .leaf (nat_lit 1208925819614629191495936) (nat_lit 51) .leaf))) (nat_lit
  1208925819614629191553024) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  1208925819614629191553040) (nat_lit 51) .leaf) (nat_lit 1208925819614629191553280) (nat_lit 50)
  .leaf) (nat_lit 1208925819614629191553296) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629191557120) (nat_lit 51) .leaf)) (nat_lit 1208925819614629191557376) (nat_lit 51)
  (.node (.node .leaf (nat_lit 1208925819614629192536064) (nat_lit 50) .leaf) (nat_lit
  1208925819614629192536080) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629192536320)
  (nat_lit 50) .leaf))))) (nat_lit 1208925819614629192536336) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 1208925819614629192540160) (nat_lit 51) .leaf) (nat_lit
  1208925819614629192540416) (nat_lit 51) .leaf) (nat_lit 1208925819614629192544256) (nat_lit 51)
  (.node .leaf (nat_lit 1208925819614629192544512) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629193584640) (nat_lit 50) (.node (.node .leaf (nat_lit 1208925819614629193584656)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629193588736) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629208261392) (nat_lit 51) .leaf))) (nat_lit 1208925819614629208261393) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 1208925819614629208265472) (nat_lit 51) .leaf)
  (nat_lit 1208925819614629208265473) (nat_lit 51) .leaf) (nat_lit 1208925819614629208265488)
  (nat_lit 51) (.node .leaf (nat_lit 1208925819614629208265489) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629208326672) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629208330752)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629208330768) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629209309712) (nat_lit 51) .leaf)))) (nat_lit 1208925819614629209313792) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614629209313808) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629209317888) (nat_lit 51) .leaf) (nat_lit
  1208925819614629209374992) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629209379072)
  (nat_lit 50) .leaf)) (nat_lit 1208925819614629209379088) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1208925819614629209379344) (nat_lit 51) .leaf) (nat_lit 1208925819614629209379360)
  (nat_lit 51) (.node .leaf (nat_lit 1208925819614629209383168) (nat_lit 51) .leaf))) (nat_lit
  1208925819614629209383424) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1208925819614629210358032) (nat_lit 51) .leaf) (nat_lit 1208925819614629210362112) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629210362128) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629210366208) (nat_lit 51) .leaf)) (nat_lit 2417851639229258367250945) (nat_lit 51)
  (.node (.node .leaf (nat_lit 2417851639229258384089873) (nat_lit 51) .leaf) (nat_lit
  2417851639229258385138192) (nat_lit 51) (.node .leaf (nat_lit 2417851639229258385142272)
  (nat_lit 51) .leaf))))))
theorem hP30 : tP30.all (stepPk (nat_lit 38430716820228232) (nat_lit 255) As30 tP30) = true :=
  by decide +kernel
theorem hQ30 : tQ30.all (stepQk (nat_lit 38430716820228232) (nat_lit 143165576) (nat_lit 56) Et30
  tP30 tQ30) = true :=
  by decide +kernel
theorem class30 : PoleClass 3 6 A30 E30 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V30 (nat_lit 56) tP30 tQ30 p l :=
  poleClass_of_checks F30 (As := As30) (nz := (nat_lit 255)) (Es := Es30)
    (Et := Et30) (C := C30) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP30 hQ30 (by decide +kernel)
theorem codes30 : codesOk 3 6 (nat_lit 35) A30 E30 tE30 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 30. -/
def tL30 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit 1118513)
  (nat_lit 3) .leaf)) (nat_lit 1118737) (nat_lit 3) (.node (.node .leaf (nat_lit 1118738) (nat_lit
  3) .leaf) (nat_lit 1122577) (nat_lit 3) (.node .leaf (nat_lit 1122578) (nat_lit 3) .leaf)))
  (nat_lit 1122593) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1184017) (nat_lit 1) .leaf)
  (nat_lit 2167057) (nat_lit 1) (.node .leaf (nat_lit 2167073) (nat_lit 2) .leaf)) (nat_lit
  2171153) (nat_lit 1) (.node (.node .leaf (nat_lit 2171169) (nat_lit 2) .leaf) (nat_lit 17895697)
  (nat_lit 3) (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf)))) (nat_lit 17895713) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 17895729) (nat_lit 3) .leaf) (nat_lit 17895953)
  (nat_lit 3) (.node .leaf (nat_lit 17895954) (nat_lit 3) .leaf)) (nat_lit 17899793) (nat_lit 3)
  (.node (.node .leaf (nat_lit 17899809) (nat_lit 3) .leaf) (nat_lit 17899825) (nat_lit 3) (.node
  .leaf (nat_lit 17961233) (nat_lit 3) .leaf))) (nat_lit 18944273) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 18944289) (nat_lit 3) .leaf) (nat_lit 18948369) (nat_lit 3) (.node .leaf
  (nat_lit 18948385) (nat_lit 3) .leaf)) (nat_lit 34677025) (nat_lit 3) (.node (.node .leaf
  (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit 35721505) (nat_lit 3) (.node .leaf (nat_lit
  35725585) (nat_lit 3) .leaf)))))
theorem labs30 : tL30.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V30 (nat_lit 56) tP30 tQ30 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 30 with their checks. -/
noncomputable def cert30 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 35), A30, E30, tE30, tL30, _, class30, codes30, labs30⟩

/-- The orders for the states without numerators. -/
def tP31 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1)
  .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 32)
  (nat_lit 9) (.node (.node (.node .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 34) (nat_lit 2)
  .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 272)
  (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 273) (nat_lit 3) .leaf) (nat_lit 4096)
  (nat_lit 25) .leaf) (nat_lit 4112) (nat_lit 10) (.node .leaf (nat_lit 1048576) (nat_lit 41)
  .leaf)) (nat_lit 1048592) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 1048832) (nat_lit 18)
  .leaf) (nat_lit 1048848) (nat_lit 11) .leaf) (nat_lit 1052672) (nat_lit 26) (.node .leaf
  (nat_lit 1052688) (nat_lit 11) .leaf))))
/-- The orders for the states with numerators. -/
def tQ31 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 75557863725914323419168)
  (nat_lit 49) .leaf) (nat_lit
  75557863725914323419169) (nat_lit 50) .leaf) (nat_lit 75557863725914323419425) (nat_lit 51)
  (.node (.node .leaf (nat_lit 75557863725914323423264) (nat_lit 50) .leaf) (nat_lit
  75557863725914324472096) (nat_lit 51) .leaf))
theorem hP31 : tP31.all (stepPk (nat_lit 2401919801264264) (nat_lit 127) As31 tP31) = true :=
  by decide +kernel
theorem hQ31 : tQ31.all (stepQk (nat_lit 2401919801264264) (nat_lit 143165576) (nat_lit 52) Et31
  tP31 tQ31) = true :=
  by decide +kernel
theorem class31 : PoleClass 3 6 A31 E31 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V31 (nat_lit 52) tP31 tQ31 p l :=
  poleClass_of_checks F31 (As := As31) (nz := (nat_lit 127)) (Es := Es31)
    (Et := Et31) (C := C31) (mk := (nat_lit 1351815776311528754169261392573515162616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP31 hQ31 (by decide +kernel)
theorem codes31 : codesOk 3 6 (nat_lit 36) A31 E31 tE31 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 31. -/
def tL31 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 1) .leaf) (nat_lit 1118482)
  (nat_lit 2) (.node .leaf (nat_lit 1118497) (nat_lit 1) .leaf)) (nat_lit 1118737) (nat_lit 1)
  (.node (.node .leaf (nat_lit 1118993) (nat_lit 1) .leaf) (nat_lit 1122577) (nat_lit 2) .leaf))
  (nat_lit 1122833) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1184017) (nat_lit 1) .leaf)
  (nat_lit 1184273) (nat_lit 1) .leaf) (nat_lit 1188113) (nat_lit 2) (.node (.node .leaf (nat_lit
  1249553) (nat_lit 1) .leaf) (nat_lit 2167057) (nat_lit 1) .leaf))) (nat_lit 2167313) (nat_lit 1)
  (.node (.node (.node (.node .leaf (nat_lit 2171153) (nat_lit 2) .leaf) (nat_lit 2171409)
  (nat_lit 2) (.node .leaf (nat_lit 2232593) (nat_lit 1) .leaf)) (nat_lit 2232849) (nat_lit 1)
  (.node (.node .leaf (nat_lit 2236689) (nat_lit 2) .leaf) (nat_lit 18944273) (nat_lit 3) .leaf))
  (nat_lit 18944529) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 18948369) (nat_lit 3) .leaf)
  (nat_lit 18948625) (nat_lit 2) .leaf) (nat_lit 19009809) (nat_lit 1) (.node (.node .leaf
  (nat_lit 19010065) (nat_lit 1) .leaf) (nat_lit 19013905) (nat_lit 2) .leaf))))
theorem labs31 : tL31.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V31 (nat_lit 52) tP31 tQ31 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 31 with their checks. -/
noncomputable def cert31 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 36), A31, E31, tE31, tL31, _, class31, codes31, labs31⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
