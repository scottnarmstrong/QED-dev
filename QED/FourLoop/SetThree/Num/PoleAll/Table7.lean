/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone7

/-!
# Classes of faces: tables of the pole orders

For the classes 23 to 23 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP23 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit
  3) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 17) (nat_lit
  2) .leaf) (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 19) (nat_lit 2) (.node .leaf (nat_lit 32)
  (nat_lit 9) .leaf))) (nat_lit 33) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 34)
  (nat_lit 2) .leaf) (nat_lit 49) (nat_lit 10) .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf
  (nat_lit 257) (nat_lit 2) .leaf)) (nat_lit 258) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  259) (nat_lit 2) .leaf) (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node
  .leaf (nat_lit 514) (nat_lit 2) .leaf)))) (nat_lit 769) (nat_lit 18) (.node (.node (.node (.node
  (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 4098)
  (nat_lit 2) (.node .leaf (nat_lit 4099) (nat_lit 2) .leaf)) (nat_lit 8192) (nat_lit 25) (.node
  (.node (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf) (nat_lit 8194) (nat_lit 2) .leaf)
  (nat_lit 12289) (nat_lit 26) (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf))) (nat_lit 65537)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 65538) (nat_lit 2) .leaf) (nat_lit 65539)
  (nat_lit 2) .leaf) (nat_lit 65552) (nat_lit 10) (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf))
  (nat_lit 65554) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 65555) (nat_lit 3) .leaf)
  (nat_lit 65556) (nat_lit 3) .leaf) (nat_lit 65568) (nat_lit 10) (.node .leaf (nat_lit 65569)
  (nat_lit 11) .leaf))))) (nat_lit 65570) (nat_lit 3) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 65571) (nat_lit 3) .leaf) (nat_lit 65585) (nat_lit 11) .leaf) (nat_lit 65586)
  (nat_lit 3) (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf)) (nat_lit 65793) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 65794) (nat_lit 3) .leaf) (nat_lit 65795) (nat_lit 3) .leaf)
  (nat_lit 65796) (nat_lit 3) (.node .leaf (nat_lit 66048) (nat_lit 18) .leaf))) (nat_lit 66049)
  (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 66050) (nat_lit 3) .leaf) (nat_lit
  66051) (nat_lit 3) .leaf) (nat_lit 66305) (nat_lit 19) (.node .leaf (nat_lit 66306) (nat_lit 3)
  .leaf)) (nat_lit 69632) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 69633) (nat_lit 3)
  .leaf) (nat_lit 69634) (nat_lit 3) .leaf) (nat_lit 69635) (nat_lit 3) (.node .leaf (nat_lit
  69636) (nat_lit 3) .leaf)))) (nat_lit 73728) (nat_lit 26) (.node (.node (.node (.node (.node
  .leaf (nat_lit 73729) (nat_lit 27) .leaf) (nat_lit 73730) (nat_lit 3) .leaf) (nat_lit 73731)
  (nat_lit 3) (.node .leaf (nat_lit 77825) (nat_lit 27) .leaf)) (nat_lit 77826) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131073) (nat_lit 34) .leaf)
  (nat_lit 131074) (nat_lit 2) (.node .leaf (nat_lit 131075) (nat_lit 2) .leaf))) (nat_lit 131088)
  (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 131089) (nat_lit 35) .leaf) (nat_lit
  131090) (nat_lit 3) .leaf) (nat_lit 131091) (nat_lit 3) (.node .leaf (nat_lit 131092) (nat_lit
  3) .leaf)) (nat_lit 131104) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 131105) (nat_lit
  11) .leaf) (nat_lit 131106) (nat_lit 3) .leaf) (nat_lit 131107) (nat_lit 3) (.node .leaf
  (nat_lit 131108) (nat_lit 3) .leaf)))))) (nat_lit 131121) (nat_lit 11) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 131122) (nat_lit 3) .leaf) (nat_lit 131123) (nat_lit
  3) .leaf) (nat_lit 131328) (nat_lit 34) (.node .leaf (nat_lit 131329) (nat_lit 35) .leaf))
  (nat_lit 131330) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 131331) (nat_lit 3) .leaf)
  (nat_lit 131332) (nat_lit 3) .leaf) (nat_lit 131344) (nat_lit 34) (.node .leaf (nat_lit 131345)
  (nat_lit 35) .leaf))) (nat_lit 131346) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  131347) (nat_lit 3) .leaf) (nat_lit 131348) (nat_lit 3) .leaf) (nat_lit 131584) (nat_lit 18)
  (.node .leaf (nat_lit 131585) (nat_lit 19) .leaf)) (nat_lit 131586) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 131587) (nat_lit 3) .leaf) (nat_lit 131588) (nat_lit 3) .leaf) (nat_lit
  131841) (nat_lit 19) (.node .leaf (nat_lit 131842) (nat_lit 3) .leaf)))) (nat_lit 131843)
  (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf)
  (nat_lit 135169) (nat_lit 35) .leaf) (nat_lit 135170) (nat_lit 3) (.node .leaf (nat_lit 135171)
  (nat_lit 3) .leaf)) (nat_lit 135172) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 135184)
  (nat_lit 34) .leaf) (nat_lit 135185) (nat_lit 35) .leaf) (nat_lit 135186) (nat_lit 3) (.node
  .leaf (nat_lit 135187) (nat_lit 3) .leaf))) (nat_lit 135188) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 135424) (nat_lit 34) .leaf) (nat_lit 135425) (nat_lit 35) .leaf) (nat_lit
  135426) (nat_lit 3) (.node .leaf (nat_lit 135427) (nat_lit 3) .leaf)) (nat_lit 135428) (nat_lit
  3) (.node (.node (.node .leaf (nat_lit 135442) (nat_lit 3) .leaf) (nat_lit 135443) (nat_lit 3)
  .leaf) (nat_lit 135444) (nat_lit 3) (.node .leaf (nat_lit 139264) (nat_lit 26) .leaf)))))
  (nat_lit 139265) (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 139266)
  (nat_lit 3) .leaf) (nat_lit 139267) (nat_lit 3) .leaf) (nat_lit 139268) (nat_lit 3) (.node .leaf
  (nat_lit 143361) (nat_lit 27) .leaf)) (nat_lit 143362) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 143363) (nat_lit 3) .leaf) (nat_lit 196608) (nat_lit 33) .leaf) (nat_lit 196609)
  (nat_lit 34) (.node .leaf (nat_lit 196624) (nat_lit 34) .leaf))) (nat_lit 196625) (nat_lit 35)
  (.node (.node (.node (.node .leaf (nat_lit 196626) (nat_lit 3) .leaf) (nat_lit 196640) (nat_lit
  10) .leaf) (nat_lit 196641) (nat_lit 11) (.node .leaf (nat_lit 196642) (nat_lit 3) .leaf))
  (nat_lit 196643) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 196657) (nat_lit 11) .leaf)
  (nat_lit 196658) (nat_lit 3) .leaf) (nat_lit 196659) (nat_lit 3) (.node .leaf (nat_lit 196660)
  (nat_lit 3) .leaf)))) (nat_lit 196864) (nat_lit 34) (.node (.node (.node (.node (.node .leaf
  (nat_lit 196865) (nat_lit 35) .leaf) (nat_lit 196866) (nat_lit 3) .leaf) (nat_lit 196880)
  (nat_lit 34) (.node .leaf (nat_lit 196881) (nat_lit 35) .leaf)) (nat_lit 196882) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 196883) (nat_lit 3) .leaf) (nat_lit 196896) (nat_lit 10)
  .leaf) (nat_lit 196897) (nat_lit 11) (.node .leaf (nat_lit 196898) (nat_lit 3) .leaf))) (nat_lit
  196899) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 196900) (nat_lit 3) .leaf)
  (nat_lit 197120) (nat_lit 18) .leaf) (nat_lit 197121) (nat_lit 19) (.node .leaf (nat_lit 197122)
  (nat_lit 3) .leaf)) (nat_lit 197123) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 197136)
  (nat_lit 18) .leaf) (nat_lit 197137) (nat_lit 19) .leaf) (nat_lit 197138) (nat_lit 3) (.node
  .leaf (nat_lit 197139) (nat_lit 3) .leaf))))))) (nat_lit 197140) (nat_lit 3) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 197377) (nat_lit 19) .leaf) (nat_lit
  197378) (nat_lit 3) .leaf) (nat_lit 197379) (nat_lit 3) (.node .leaf (nat_lit 197380) (nat_lit
  3) .leaf)) (nat_lit 200704) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 200705) (nat_lit
  35) .leaf) (nat_lit 200706) (nat_lit 3) .leaf) (nat_lit 200720) (nat_lit 34) (.node .leaf
  (nat_lit 200721) (nat_lit 35) .leaf))) (nat_lit 200722) (nat_lit 3) (.node (.node (.node (.node
  .leaf (nat_lit 200723) (nat_lit 3) .leaf) (nat_lit 200736) (nat_lit 10) .leaf) (nat_lit 200737)
  (nat_lit 11) (.node .leaf (nat_lit 200738) (nat_lit 3) .leaf)) (nat_lit 200739) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 200740) (nat_lit 3) .leaf) (nat_lit 200960) (nat_lit 34)
  .leaf) (nat_lit 200961) (nat_lit 35) (.node .leaf (nat_lit 200962) (nat_lit 3) .leaf))))
  (nat_lit 200963) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 200977) (nat_lit
  35) .leaf) (nat_lit 200978) (nat_lit 3) .leaf) (nat_lit 200979) (nat_lit 3) (.node .leaf
  (nat_lit 200980) (nat_lit 3) .leaf)) (nat_lit 200994) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 200995) (nat_lit 3) .leaf) (nat_lit 200996) (nat_lit 3) .leaf) (nat_lit 201216)
  (nat_lit 18) (.node .leaf (nat_lit 201217) (nat_lit 19) .leaf))) (nat_lit 201218) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 201219) (nat_lit 3) .leaf) (nat_lit 201220) (nat_lit
  3) .leaf) (nat_lit 201234) (nat_lit 3) (.node .leaf (nat_lit 201235) (nat_lit 3) .leaf))
  (nat_lit 201236) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 204800) (nat_lit 26) .leaf)
  (nat_lit 204801) (nat_lit 27) .leaf) (nat_lit 204802) (nat_lit 3) (.node .leaf (nat_lit 204803)
  (nat_lit 3) .leaf))))) (nat_lit 204816) (nat_lit 26) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 204817) (nat_lit 27) .leaf) (nat_lit 204818) (nat_lit 3) .leaf) (nat_lit 204819)
  (nat_lit 3) (.node .leaf (nat_lit 204820) (nat_lit 3) .leaf)) (nat_lit 205056) (nat_lit 26)
  (.node (.node (.node .leaf (nat_lit 205057) (nat_lit 27) .leaf) (nat_lit 205058) (nat_lit 3)
  .leaf) (nat_lit 205059) (nat_lit 3) (.node .leaf (nat_lit 205060) (nat_lit 3) .leaf))) (nat_lit
  205074) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 205075) (nat_lit 3) .leaf)
  (nat_lit 205076) (nat_lit 3) .leaf) (nat_lit 208897) (nat_lit 27) (.node .leaf (nat_lit 208898)
  (nat_lit 3) .leaf)) (nat_lit 208899) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 208900)
  (nat_lit 3) .leaf) (nat_lit 262160) (nat_lit 34) .leaf) (nat_lit 262161) (nat_lit 35) (.node
  .leaf (nat_lit 262176) (nat_lit 10) .leaf)))) (nat_lit 262177) (nat_lit 11) (.node (.node (.node
  (.node (.node .leaf (nat_lit 262193) (nat_lit 11) .leaf) (nat_lit 262194) (nat_lit 3) .leaf)
  (nat_lit 262400) (nat_lit 34) (.node .leaf (nat_lit 262401) (nat_lit 35) .leaf)) (nat_lit
  262416) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 262417) (nat_lit 35) .leaf) (nat_lit
  262432) (nat_lit 10) .leaf) (nat_lit 262433) (nat_lit 11) (.node .leaf (nat_lit 262434) (nat_lit
  3) .leaf))) (nat_lit 262449) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 262450)
  (nat_lit 3) .leaf) (nat_lit 262451) (nat_lit 3) .leaf) (nat_lit 262656) (nat_lit 18) (.node
  .leaf (nat_lit 262657) (nat_lit 19) .leaf)) (nat_lit 262672) (nat_lit 18) (.node (.node (.node
  .leaf (nat_lit 262673) (nat_lit 19) .leaf) (nat_lit 262674) (nat_lit 3) .leaf) (nat_lit 262689)
  (nat_lit 11) (.node .leaf (nat_lit 262690) (nat_lit 3) .leaf)))))) (nat_lit 262691) (nat_lit 3)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 262913) (nat_lit 19) .leaf)
  (nat_lit 262914) (nat_lit 3) .leaf) (nat_lit 262929) (nat_lit 19) (.node .leaf (nat_lit 262930)
  (nat_lit 3) .leaf)) (nat_lit 262931) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 266240)
  (nat_lit 34) .leaf) (nat_lit 266241) (nat_lit 35) .leaf) (nat_lit 266256) (nat_lit 34) (.node
  .leaf (nat_lit 266257) (nat_lit 35) .leaf))) (nat_lit 266272) (nat_lit 10) (.node (.node (.node
  (.node .leaf (nat_lit 266273) (nat_lit 11) .leaf) (nat_lit 266274) (nat_lit 3) .leaf) (nat_lit
  266289) (nat_lit 11) (.node .leaf (nat_lit 266290) (nat_lit 3) .leaf)) (nat_lit 266291) (nat_lit
  3) (.node (.node (.node .leaf (nat_lit 266496) (nat_lit 34) .leaf) (nat_lit 266497) (nat_lit 35)
  .leaf) (nat_lit 266512) (nat_lit 34) (.node .leaf (nat_lit 266513) (nat_lit 35) .leaf))))
  (nat_lit 266514) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 266529) (nat_lit
  11) .leaf) (nat_lit 266530) (nat_lit 3) .leaf) (nat_lit 266531) (nat_lit 3) (.node .leaf
  (nat_lit 266546) (nat_lit 3) .leaf)) (nat_lit 266547) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 266548) (nat_lit 3) .leaf) (nat_lit 266752) (nat_lit 18) .leaf) (nat_lit 266753)
  (nat_lit 19) (.node .leaf (nat_lit 266754) (nat_lit 3) .leaf))) (nat_lit 266769) (nat_lit 19)
  (.node (.node (.node (.node .leaf (nat_lit 266770) (nat_lit 3) .leaf) (nat_lit 266771) (nat_lit
  3) .leaf) (nat_lit 266786) (nat_lit 3) (.node .leaf (nat_lit 266787) (nat_lit 3) .leaf))
  (nat_lit 266788) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 267009) (nat_lit 19) .leaf)
  (nat_lit 267010) (nat_lit 3) .leaf) (nat_lit 267011) (nat_lit 3) (.node .leaf (nat_lit 267026)
  (nat_lit 3) .leaf))))) (nat_lit 267027) (nat_lit 3) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 267028) (nat_lit 3) .leaf) (nat_lit 270336) (nat_lit 26) .leaf) (nat_lit 270337)
  (nat_lit 27) (.node .leaf (nat_lit 270352) (nat_lit 26) .leaf)) (nat_lit 270353) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 270354) (nat_lit 3) .leaf) (nat_lit 270369) (nat_lit 11)
  .leaf) (nat_lit 270370) (nat_lit 3) (.node .leaf (nat_lit 270371) (nat_lit 3) .leaf))) (nat_lit
  270592) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 270593) (nat_lit 27) .leaf)
  (nat_lit 270594) (nat_lit 3) .leaf) (nat_lit 270609) (nat_lit 27) (.node .leaf (nat_lit 270610)
  (nat_lit 3) .leaf)) (nat_lit 270611) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 270626)
  (nat_lit 3) .leaf) (nat_lit 270627) (nat_lit 3) .leaf) (nat_lit 270628) (nat_lit 3) (.node .leaf
  (nat_lit 270849) (nat_lit 19) .leaf)))) (nat_lit 270850) (nat_lit 3) (.node (.node (.node (.node
  (.node .leaf (nat_lit 270851) (nat_lit 3) .leaf) (nat_lit 270866) (nat_lit 3) .leaf) (nat_lit
  270867) (nat_lit 3) (.node .leaf (nat_lit 270868) (nat_lit 3) .leaf)) (nat_lit 274433) (nat_lit
  27) (.node (.node (.node .leaf (nat_lit 274434) (nat_lit 3) .leaf) (nat_lit 274449) (nat_lit 27)
  .leaf) (nat_lit 274450) (nat_lit 3) (.node .leaf (nat_lit 274451) (nat_lit 3) .leaf))) (nat_lit
  274689) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 274690) (nat_lit 3) .leaf)
  (nat_lit 274691) (nat_lit 3) .leaf) (nat_lit 274706) (nat_lit 3) (.node .leaf (nat_lit 274707)
  (nat_lit 3) .leaf)) (nat_lit 274708) (nat_lit 3) (.node (.node .leaf (nat_lit 1048576) (nat_lit
  41) .leaf) (nat_lit 16777216) (nat_lit 49) (.node .leaf (nat_lit 268435456) (nat_lit 57)
  .leaf)))))))) (nat_lit 268435472) (nat_lit 10) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 268435488) (nat_lit 10) .leaf) (nat_lit 268435489) (nat_lit 10)
  .leaf) (nat_lit 268435490) (nat_lit 2) (.node .leaf (nat_lit 268435505) (nat_lit 10) .leaf))
  (nat_lit 268435506) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 268501024) (nat_lit 10)
  .leaf) (nat_lit 268501025) (nat_lit 11) .leaf) (nat_lit 268501026) (nat_lit 3) (.node .leaf
  (nat_lit 268501041) (nat_lit 11) .leaf))) (nat_lit 268501042) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 268501043) (nat_lit 3) .leaf) (nat_lit 268566576) (nat_lit 10) .leaf)
  (nat_lit 268566577) (nat_lit 11) (.node .leaf (nat_lit 268566578) (nat_lit 3) .leaf)) (nat_lit
  268566579) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 268566580) (nat_lit 3) .leaf)
  (nat_lit 269484032) (nat_lit 42) .leaf) (nat_lit 285212672) (nat_lit 50) (.node .leaf (nat_lit
  536870912) (nat_lit 57) .leaf)))) (nat_lit 536870928) (nat_lit 58) (.node (.node (.node (.node
  (.node .leaf (nat_lit 536870944) (nat_lit 10) .leaf) (nat_lit 536936496) (nat_lit 10) .leaf)
  (nat_lit 536936497) (nat_lit 11) (.node .leaf (nat_lit 537919488) (nat_lit 58) .leaf)) (nat_lit
  537919504) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 553648128) (nat_lit 58) .leaf)
  (nat_lit 553648144) (nat_lit 58) .leaf) (nat_lit 805306384) (nat_lit 58) (.node .leaf (nat_lit
  805306400) (nat_lit 10) .leaf))) (nat_lit 806354960) (nat_lit 58) (.node (.node (.node (.node
  .leaf (nat_lit 822083600) (nat_lit 58) .leaf) (nat_lit 4294967296) (nat_lit 65) .leaf) (nat_lit
  68719476736) (nat_lit 73) (.node .leaf (nat_lit 68719476992) (nat_lit 18) .leaf)) (nat_lit
  68719477248) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 68719477249) (nat_lit 18) .leaf)
  (nat_lit 68719477250) (nat_lit 2) .leaf) (nat_lit 68719477505) (nat_lit 18) (.node .leaf
  (nat_lit 68719477506) (nat_lit 2) .leaf))))) (nat_lit 68719542784) (nat_lit 18) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 68719542785) (nat_lit 19) .leaf) (nat_lit
  68719542786) (nat_lit 3) .leaf) (nat_lit 68719543041) (nat_lit 19) (.node .leaf (nat_lit
  68719543042) (nat_lit 3) .leaf)) (nat_lit 68719543043) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 68719608576) (nat_lit 18) .leaf) (nat_lit 68719608577) (nat_lit 19) .leaf) (nat_lit
  68719608578) (nat_lit 3) (.node .leaf (nat_lit 68719608579) (nat_lit 3) .leaf))) (nat_lit
  68719608580) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 68720525312) (nat_lit 42)
  .leaf) (nat_lit 73014444032) (nat_lit 66) .leaf) (nat_lit 137438953472) (nat_lit 73) (.node
  .leaf (nat_lit 137438953728) (nat_lit 74) .leaf)) (nat_lit 137438953984) (nat_lit 18) (.node
  (.node (.node .leaf (nat_lit 137439019777) (nat_lit 19) .leaf) (nat_lit 137440002048) (nat_lit
  74) .leaf) (nat_lit 137440002304) (nat_lit 74) (.node .leaf (nat_lit 141733920768) (nat_lit 74)
  .leaf)))) (nat_lit 141733921024) (nat_lit 74) (.node (.node (.node (.node (.node .leaf (nat_lit
  206158430464) (nat_lit 74) .leaf) (nat_lit 206158430720) (nat_lit 18) .leaf) (nat_lit
  206159479040) (nat_lit 74) (.node .leaf (nat_lit 210453397760) (nat_lit 74) .leaf)) (nat_lit
  1099511627776) (nat_lit 81) (.node (.node (.node .leaf (nat_lit 1099511631872) (nat_lit 26)
  .leaf) (nat_lit 1099511635968) (nat_lit 26) .leaf) (nat_lit 1099511635969) (nat_lit 26) (.node
  .leaf (nat_lit 1099511635970) (nat_lit 2) .leaf))) (nat_lit 1099511640065) (nat_lit 26) (.node
  (.node (.node (.node .leaf (nat_lit 1099511640066) (nat_lit 2) .leaf) (nat_lit 1099511701504)
  (nat_lit 26) .leaf) (nat_lit 1099511701505) (nat_lit 27) (.node .leaf (nat_lit 1099511701506)
  (nat_lit 3) .leaf)) (nat_lit 1099511705601) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  1099511705602) (nat_lit 3) .leaf) (nat_lit 1099511705603) (nat_lit 3) .leaf) (nat_lit
  1099511771136) (nat_lit 26) (.node .leaf (nat_lit 1099511771137) (nat_lit 27) .leaf))))))
  (nat_lit 1099511771138) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1099511771139) (nat_lit 3) .leaf) (nat_lit 1099511771140) (nat_lit 3) .leaf) (nat_lit
  1099528404992) (nat_lit 50) (.node .leaf (nat_lit 1103806595072) (nat_lit 66) .leaf)) (nat_lit
  2199023255552) (nat_lit 81) (.node (.node (.node .leaf (nat_lit 2199023259648) (nat_lit 82)
  .leaf) (nat_lit 2199023263744) (nat_lit 26) .leaf) (nat_lit 2199023333377) (nat_lit 27) (.node
  .leaf (nat_lit 2199040032768) (nat_lit 82) .leaf))) (nat_lit 2203318222848) (nat_lit 82) (.node
  (.node (.node (.node .leaf (nat_lit 3298534887424) (nat_lit 82) .leaf) (nat_lit 17592186044416)
  (nat_lit 89) .leaf) (nat_lit 17592186109952) (nat_lit 34) (.node .leaf (nat_lit 17592186175488)
  (nat_lit 34) .leaf)) (nat_lit 17592186175489) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  17592186175490) (nat_lit 2) .leaf) (nat_lit 17592186175504) (nat_lit 34) .leaf) (nat_lit
  17592186175505) (nat_lit 35) (.node .leaf (nat_lit 17592186175506) (nat_lit 3) .leaf))))
  (nat_lit 17592186175744) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit
  17592186175745) (nat_lit 35) .leaf) (nat_lit 17592186175746) (nat_lit 3) .leaf) (nat_lit
  17592186175760) (nat_lit 34) (.node .leaf (nat_lit 17592186175761) (nat_lit 35) .leaf)) (nat_lit
  17592186175762) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186179584) (nat_lit 34)
  .leaf) (nat_lit 17592186179585) (nat_lit 35) .leaf) (nat_lit 17592186179586) (nat_lit 3) (.node
  .leaf (nat_lit 17592186179600) (nat_lit 34) .leaf))) (nat_lit 17592186179601) (nat_lit 35)
  (.node (.node (.node (.node .leaf (nat_lit 17592186179602) (nat_lit 3) .leaf) (nat_lit
  17592186179840) (nat_lit 34) .leaf) (nat_lit 17592186179841) (nat_lit 35) (.node .leaf (nat_lit
  17592186179842) (nat_lit 3) .leaf)) (nat_lit 17592186179857) (nat_lit 35) (.node (.node (.node
  .leaf (nat_lit 17592186179858) (nat_lit 3) .leaf) (nat_lit 17592186241024) (nat_lit 34) .leaf)
  (nat_lit 17592186241025) (nat_lit 34) (.node .leaf (nat_lit 17592186241040) (nat_lit 34)
  .leaf))))) (nat_lit 17592186241041) (nat_lit 35) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 17592186241042) (nat_lit 3) .leaf) (nat_lit 17592186241056) (nat_lit 10) .leaf)
  (nat_lit 17592186241057) (nat_lit 11) (.node .leaf (nat_lit 17592186241058) (nat_lit 3) .leaf))
  (nat_lit 17592186241059) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186241280)
  (nat_lit 34) .leaf) (nat_lit 17592186241281) (nat_lit 35) .leaf) (nat_lit 17592186241282)
  (nat_lit 3) (.node .leaf (nat_lit 17592186241296) (nat_lit 34) .leaf))) (nat_lit 17592186241297)
  (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 17592186241298) (nat_lit 3) .leaf)
  (nat_lit 17592186241299) (nat_lit 3) .leaf) (nat_lit 17592186241312) (nat_lit 10) (.node .leaf
  (nat_lit 17592186241313) (nat_lit 11) .leaf)) (nat_lit 17592186241314) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 17592186241315) (nat_lit 3) .leaf) (nat_lit 17592186241316) (nat_lit 3)
  .leaf) (nat_lit 17592186241536) (nat_lit 18) (.node .leaf (nat_lit 17592186241537) (nat_lit 19)
  .leaf)))) (nat_lit 17592186241538) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  17592186241539) (nat_lit 3) .leaf) (nat_lit 17592186241552) (nat_lit 18) .leaf) (nat_lit
  17592186241553) (nat_lit 19) (.node .leaf (nat_lit 17592186241554) (nat_lit 3) .leaf)) (nat_lit
  17592186241555) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186241556) (nat_lit 3)
  .leaf) (nat_lit 17592186245120) (nat_lit 34) .leaf) (nat_lit 17592186245121) (nat_lit 35) (.node
  .leaf (nat_lit 17592186245122) (nat_lit 3) .leaf))) (nat_lit 17592186245136) (nat_lit 34) (.node
  (.node (.node (.node .leaf (nat_lit 17592186245137) (nat_lit 35) .leaf) (nat_lit 17592186245138)
  (nat_lit 3) .leaf) (nat_lit 17592186245139) (nat_lit 3) (.node .leaf (nat_lit 17592186245152)
  (nat_lit 10) .leaf)) (nat_lit 17592186245153) (nat_lit 11) (.node (.node .leaf (nat_lit
  17592186245154) (nat_lit 3) .leaf) (nat_lit 17592186245155) (nat_lit 3) (.node .leaf (nat_lit
  17592186245156) (nat_lit 3) .leaf))))))) (nat_lit 17592186245376) (nat_lit 34) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17592186245377) (nat_lit 35) .leaf)
  (nat_lit 17592186245378) (nat_lit 3) .leaf) (nat_lit 17592186245379) (nat_lit 3) (.node .leaf
  (nat_lit 17592186245392) (nat_lit 34) .leaf)) (nat_lit 17592186245393) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 17592186245394) (nat_lit 3) .leaf) (nat_lit 17592186245395)
  (nat_lit 3) .leaf) (nat_lit 17592186245396) (nat_lit 3) (.node .leaf (nat_lit 17592186245409)
  (nat_lit 11) .leaf))) (nat_lit 17592186245410) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 17592186245411) (nat_lit 3) .leaf) (nat_lit 17592186245412) (nat_lit 3) .leaf) (nat_lit
  17592186245632) (nat_lit 18) (.node .leaf (nat_lit 17592186245633) (nat_lit 19) .leaf)) (nat_lit
  17592186245634) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186245635) (nat_lit 3)
  .leaf) (nat_lit 17592186245636) (nat_lit 3) .leaf) (nat_lit 17592186245649) (nat_lit 19) (.node
  .leaf (nat_lit 17592186245650) (nat_lit 3) .leaf)))) (nat_lit 17592186245651) (nat_lit 3) (.node
  (.node (.node (.node (.node .leaf (nat_lit 17592186245652) (nat_lit 3) .leaf) (nat_lit
  17592186249216) (nat_lit 26) .leaf) (nat_lit 17592186249217) (nat_lit 27) (.node .leaf (nat_lit
  17592186249218) (nat_lit 3) .leaf)) (nat_lit 17592186249219) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 17592186249232) (nat_lit 26) .leaf) (nat_lit 17592186249233) (nat_lit 27) .leaf)
  (nat_lit 17592186249234) (nat_lit 3) (.node .leaf (nat_lit 17592186249235) (nat_lit 3) .leaf)))
  (nat_lit 17592186249236) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17592186249472)
  (nat_lit 26) .leaf) (nat_lit 17592186249473) (nat_lit 27) .leaf) (nat_lit 17592186249474)
  (nat_lit 3) (.node .leaf (nat_lit 17592186249475) (nat_lit 3) .leaf)) (nat_lit 17592186249476)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186249489) (nat_lit 27) .leaf) (nat_lit
  17592186249490) (nat_lit 3) .leaf) (nat_lit 17592186249491) (nat_lit 3) (.node .leaf (nat_lit
  17592186249492) (nat_lit 3) .leaf))))) (nat_lit 17592186306576) (nat_lit 34) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 17592186306577) (nat_lit 35) .leaf) (nat_lit
  17592186306592) (nat_lit 10) .leaf) (nat_lit 17592186306593) (nat_lit 11) (.node .leaf (nat_lit
  17592186306609) (nat_lit 11) .leaf)) (nat_lit 17592186306610) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 17592186306816) (nat_lit 34) .leaf) (nat_lit 17592186306817) (nat_lit 35) .leaf)
  (nat_lit 17592186306832) (nat_lit 34) (.node .leaf (nat_lit 17592186306833) (nat_lit 35)
  .leaf))) (nat_lit 17592186306848) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit
  17592186306849) (nat_lit 11) .leaf) (nat_lit 17592186306850) (nat_lit 3) .leaf) (nat_lit
  17592186306865) (nat_lit 11) (.node .leaf (nat_lit 17592186306866) (nat_lit 3) .leaf)) (nat_lit
  17592186306867) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186307072) (nat_lit 18)
  .leaf) (nat_lit 17592186307073) (nat_lit 19) .leaf) (nat_lit 17592186307088) (nat_lit 18) (.node
  .leaf (nat_lit 17592186307089) (nat_lit 19) .leaf)))) (nat_lit 17592186307090) (nat_lit 3)
  (.node (.node (.node (.node (.node .leaf (nat_lit 17592186307105) (nat_lit 11) .leaf) (nat_lit
  17592186307106) (nat_lit 3) .leaf) (nat_lit 17592186307107) (nat_lit 3) (.node .leaf (nat_lit
  17592186307329) (nat_lit 19) .leaf)) (nat_lit 17592186307330) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 17592186307345) (nat_lit 19) .leaf) (nat_lit 17592186307346) (nat_lit 3) .leaf)
  (nat_lit 17592186307347) (nat_lit 3) (.node .leaf (nat_lit 17592186310656) (nat_lit 34) .leaf)))
  (nat_lit 17592186310657) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 17592186310672)
  (nat_lit 34) .leaf) (nat_lit 17592186310673) (nat_lit 35) .leaf) (nat_lit 17592186310688)
  (nat_lit 10) (.node .leaf (nat_lit 17592186310689) (nat_lit 11) .leaf)) (nat_lit 17592186310690)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186310705) (nat_lit 11) .leaf) (nat_lit
  17592186310706) (nat_lit 3) .leaf) (nat_lit 17592186310707) (nat_lit 3) (.node .leaf (nat_lit
  17592186310912) (nat_lit 34) .leaf)))))) (nat_lit 17592186310913) (nat_lit 35) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 17592186310928) (nat_lit 34) .leaf) (nat_lit
  17592186310929) (nat_lit 35) .leaf) (nat_lit 17592186310930) (nat_lit 3) (.node .leaf (nat_lit
  17592186310944) (nat_lit 10) .leaf)) (nat_lit 17592186310945) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 17592186310946) (nat_lit 3) .leaf) (nat_lit 17592186310947) (nat_lit 3) .leaf)
  (nat_lit 17592186310961) (nat_lit 11) (.node .leaf (nat_lit 17592186310962) (nat_lit 3) .leaf)))
  (nat_lit 17592186310963) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17592186310964)
  (nat_lit 3) .leaf) (nat_lit 17592186311168) (nat_lit 18) .leaf) (nat_lit 17592186311169)
  (nat_lit 19) (.node .leaf (nat_lit 17592186311170) (nat_lit 3) .leaf)) (nat_lit 17592186311184)
  (nat_lit 18) (.node (.node (.node .leaf (nat_lit 17592186311185) (nat_lit 19) .leaf) (nat_lit
  17592186311186) (nat_lit 3) .leaf) (nat_lit 17592186311187) (nat_lit 3) (.node .leaf (nat_lit
  17592186311201) (nat_lit 11) .leaf)))) (nat_lit 17592186311202) (nat_lit 3) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17592186311203) (nat_lit 3) .leaf) (nat_lit 17592186311204)
  (nat_lit 3) .leaf) (nat_lit 17592186311425) (nat_lit 19) (.node .leaf (nat_lit 17592186311426)
  (nat_lit 3) .leaf)) (nat_lit 17592186311427) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  17592186311441) (nat_lit 19) .leaf) (nat_lit 17592186311442) (nat_lit 3) .leaf) (nat_lit
  17592186311443) (nat_lit 3) (.node .leaf (nat_lit 17592186311444) (nat_lit 3) .leaf))) (nat_lit
  17592186314752) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 17592186314753) (nat_lit
  27) .leaf) (nat_lit 17592186314768) (nat_lit 26) .leaf) (nat_lit 17592186314769) (nat_lit 27)
  (.node .leaf (nat_lit 17592186314770) (nat_lit 3) .leaf)) (nat_lit 17592186314785) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 17592186314786) (nat_lit 3) .leaf) (nat_lit 17592186314787)
  (nat_lit 3) .leaf) (nat_lit 17592186315008) (nat_lit 26) (.node .leaf (nat_lit 17592186315009)
  (nat_lit 27) .leaf))))) (nat_lit 17592186315010) (nat_lit 3) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 17592186315024) (nat_lit 26) .leaf) (nat_lit 17592186315025) (nat_lit 27)
  .leaf) (nat_lit 17592186315026) (nat_lit 3) (.node .leaf (nat_lit 17592186315027) (nat_lit 3)
  .leaf)) (nat_lit 17592186315041) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  17592186315042) (nat_lit 3) .leaf) (nat_lit 17592186315043) (nat_lit 3) .leaf) (nat_lit
  17592186315044) (nat_lit 3) (.node .leaf (nat_lit 17592186315265) (nat_lit 19) .leaf))) (nat_lit
  17592186315266) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17592186315267) (nat_lit
  3) .leaf) (nat_lit 17592186315281) (nat_lit 19) .leaf) (nat_lit 17592186315282) (nat_lit 3)
  (.node .leaf (nat_lit 17592186315283) (nat_lit 3) .leaf)) (nat_lit 17592186315284) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 17592186315298) (nat_lit 3) .leaf) (nat_lit 17592186315299)
  (nat_lit 3) .leaf) (nat_lit 17592186315300) (nat_lit 3) (.node .leaf (nat_lit 17592186318849)
  (nat_lit 27) .leaf)))) (nat_lit 17592186318850) (nat_lit 3) (.node (.node (.node (.node (.node
  .leaf (nat_lit 17592186318865) (nat_lit 27) .leaf) (nat_lit 17592186318866) (nat_lit 3) .leaf)
  (nat_lit 17592186318867) (nat_lit 3) (.node .leaf (nat_lit 17592186319105) (nat_lit 27) .leaf))
  (nat_lit 17592186319106) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186319107)
  (nat_lit 3) .leaf) (nat_lit 17592186319121) (nat_lit 27) .leaf) (nat_lit 17592186319122)
  (nat_lit 3) (.node .leaf (nat_lit 17592186319123) (nat_lit 3) .leaf))) (nat_lit 17592186319124)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17592454479872) (nat_lit 58) .leaf)
  (nat_lit 17592454545424) (nat_lit 11) .leaf) (nat_lit 17592454610976) (nat_lit 11) (.node .leaf
  (nat_lit 17592454610977) (nat_lit 11) .leaf)) (nat_lit 17592454610978) (nat_lit 3) (.node (.node
  .leaf (nat_lit 17592454676528) (nat_lit 11) .leaf) (nat_lit 17592454676529) (nat_lit 11) (.node
  .leaf (nat_lit 17592454676530) (nat_lit 3) .leaf))))))))) (nat_lit 17592454676531) (nat_lit 3)
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17592454676532) (nat_lit 3) .leaf) (nat_lit 17592722915328) (nat_lit 58) .leaf) (nat_lit
  17592722915344) (nat_lit 58) (.node .leaf (nat_lit 17592722980896) (nat_lit 11) .leaf)) (nat_lit
  17592723046448) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 17592723046449) (nat_lit 11)
  .leaf) (nat_lit 17592723046450) (nat_lit 3) .leaf) (nat_lit 17592723963904) (nat_lit 58) (.node
  .leaf (nat_lit 17592723963920) (nat_lit 58) .leaf))) (nat_lit 17592739692544) (nat_lit 58)
  (.node (.node (.node (.node .leaf (nat_lit 17592739692560) (nat_lit 58) .leaf) (nat_lit
  17592991350800) (nat_lit 58) .leaf) (nat_lit 17592991350816) (nat_lit 10) (.node .leaf (nat_lit
  17592991416368) (nat_lit 11) .leaf)) (nat_lit 17592992399376) (nat_lit 58) (.node (.node (.node
  .leaf (nat_lit 17592992399392) (nat_lit 10) .leaf) (nat_lit 17592993447952) (nat_lit 42) .leaf)
  (nat_lit 17593008128016) (nat_lit 58) (.node .leaf (nat_lit 17593008128032) (nat_lit 10)
  .leaf)))) (nat_lit 17593009176592) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 17593024905232) (nat_lit 50) .leaf) (nat_lit 17660905521152) (nat_lit 74) .leaf)
  (nat_lit 17660905586944) (nat_lit 19) (.node .leaf (nat_lit 17660905652736) (nat_lit 19) .leaf))
  (nat_lit 17660905652737) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 17660905652738)
  (nat_lit 3) .leaf) (nat_lit 17660905718528) (nat_lit 19) .leaf) (nat_lit 17660905718529)
  (nat_lit 19) (.node .leaf (nat_lit 17660905718530) (nat_lit 3) .leaf))) (nat_lit 17660905718531)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17660905718532) (nat_lit 3) .leaf)
  (nat_lit 17661175005184) (nat_lit 43) .leaf) (nat_lit 17661444489216) (nat_lit 43) (.node .leaf
  (nat_lit 17729624997888) (nat_lit 74) .leaf)) (nat_lit 17729624998144) (nat_lit 74) (.node
  (.node (.node .leaf (nat_lit 17729625063936) (nat_lit 19) .leaf) (nat_lit 17729625129728)
  (nat_lit 19) .leaf) (nat_lit 17729625129729) (nat_lit 19) (.node .leaf (nat_lit 17729625129730)
  (nat_lit 3) .leaf))))) (nat_lit 17729626046464) (nat_lit 74) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 17729626046720) (nat_lit 74) .leaf) (nat_lit 17729895530496) (nat_lit 43)
  .leaf) (nat_lit 17733919965184) (nat_lit 74) (.node .leaf (nat_lit 17733919965440) (nat_lit 74)
  .leaf)) (nat_lit 17798344474880) (nat_lit 74) (.node (.node (.node .leaf (nat_lit
  17798344475136) (nat_lit 18) .leaf) (nat_lit 17798344540928) (nat_lit 19) .leaf) (nat_lit
  17798345523456) (nat_lit 74) (.node .leaf (nat_lit 17798345523712) (nat_lit 18) .leaf)))
  (nat_lit 17798346572032) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 17802639442176)
  (nat_lit 74) .leaf) (nat_lit 17802639442432) (nat_lit 18) .leaf) (nat_lit 17802640490752)
  (nat_lit 74) (.node .leaf (nat_lit 17806934409472) (nat_lit 66) .leaf)) (nat_lit 18691697672192)
  (nat_lit 82) (.node (.node (.node .leaf (nat_lit 18691697741824) (nat_lit 27) .leaf) (nat_lit
  18691697811456) (nat_lit 27) .leaf) (nat_lit 18691697811457) (nat_lit 27) (.node .leaf (nat_lit
  18691697811458) (nat_lit 3) .leaf)))) (nat_lit 18691697881088) (nat_lit 27) (.node (.node (.node
  (.node (.node .leaf (nat_lit 18691697881089) (nat_lit 27) .leaf) (nat_lit 18691697881090)
  (nat_lit 3) .leaf) (nat_lit 18691697881091) (nat_lit 3) (.node .leaf (nat_lit 18691697881092)
  (nat_lit 3) .leaf)) (nat_lit 18691982884864) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  18692268097536) (nat_lit 51) .leaf) (nat_lit 18764712116224) (nat_lit 67) .leaf) (nat_lit
  18837726560256) (nat_lit 67) (.node .leaf (nat_lit 19791209299968) (nat_lit 82) .leaf)))
  (nat_lit 19791209304064) (nat_lit 82) (.node (.node (.node (.node .leaf (nat_lit 19791209373696)
  (nat_lit 27) .leaf) (nat_lit 19791209443328) (nat_lit 27) .leaf) (nat_lit 19791209443329)
  (nat_lit 27) (.node .leaf (nat_lit 19791209443330) (nat_lit 3) .leaf)) (nat_lit 19791226077184)
  (nat_lit 82) (.node (.node (.node .leaf (nat_lit 19791226081280) (nat_lit 82) .leaf) (nat_lit
  19791511289856) (nat_lit 51) .leaf) (nat_lit 19795504267264) (nat_lit 82) (.node .leaf (nat_lit
  19795504271360) (nat_lit 82) .leaf)))))) (nat_lit 19868518711296) (nat_lit 67) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 20890720931840) (nat_lit 82) .leaf) (nat_lit
  20890720935936) (nat_lit 26) .leaf) (nat_lit 20890737709056) (nat_lit 82) (.node .leaf (nat_lit
  20895015899136) (nat_lit 82) .leaf)) (nat_lit 35184372088832) (nat_lit 89) (.node (.node (.node
  .leaf (nat_lit 35184372154368) (nat_lit 90) .leaf) (nat_lit 35184372219904) (nat_lit 34) .leaf)
  (nat_lit 35184372285440) (nat_lit 34) (.node .leaf (nat_lit 35184372285441) (nat_lit 34)
  .leaf))) (nat_lit 35184372285456) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit
  35184372285457) (nat_lit 35) .leaf) (nat_lit 35184372285696) (nat_lit 34) .leaf) (nat_lit
  35184372285697) (nat_lit 35) (.node .leaf (nat_lit 35184372285712) (nat_lit 34) .leaf)) (nat_lit
  35184372285713) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 35184372285714) (nat_lit 3)
  .leaf) (nat_lit 35184372289536) (nat_lit 34) .leaf) (nat_lit 35184372289537) (nat_lit 35) (.node
  .leaf (nat_lit 35184372289552) (nat_lit 34) .leaf)))) (nat_lit 35184372289553) (nat_lit 35)
  (.node (.node (.node (.node (.node .leaf (nat_lit 35184372289554) (nat_lit 3) .leaf) (nat_lit
  35184372289792) (nat_lit 34) .leaf) (nat_lit 35184372289793) (nat_lit 35) (.node .leaf (nat_lit
  35184372289794) (nat_lit 3) .leaf)) (nat_lit 35184372289808) (nat_lit 34) (.node (.node (.node
  .leaf (nat_lit 35184372289809) (nat_lit 35) .leaf) (nat_lit 35184372289810) (nat_lit 3) .leaf)
  (nat_lit 35184372350992) (nat_lit 34) (.node .leaf (nat_lit 35184372350993) (nat_lit 35)
  .leaf))) (nat_lit 35184372351008) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit
  35184372351009) (nat_lit 11) .leaf) (nat_lit 35184372351232) (nat_lit 34) .leaf) (nat_lit
  35184372351233) (nat_lit 35) (.node .leaf (nat_lit 35184372351248) (nat_lit 34) .leaf)) (nat_lit
  35184372351249) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 35184372351264) (nat_lit 10)
  .leaf) (nat_lit 35184372351265) (nat_lit 11) .leaf) (nat_lit 35184372351266) (nat_lit 3) (.node
  .leaf (nat_lit 35184372351488) (nat_lit 18) .leaf))))) (nat_lit 35184372351489) (nat_lit 19)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 35184372351504) (nat_lit 18) .leaf)
  (nat_lit 35184372351505) (nat_lit 19) .leaf) (nat_lit 35184372351506) (nat_lit 3) (.node .leaf
  (nat_lit 35184372351521) (nat_lit 11) .leaf)) (nat_lit 35184372351522) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 35184372351523) (nat_lit 3) .leaf) (nat_lit 35184372355072) (nat_lit 34)
  .leaf) (nat_lit 35184372355073) (nat_lit 35) (.node .leaf (nat_lit 35184372355088) (nat_lit 34)
  .leaf))) (nat_lit 35184372355089) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  35184372355104) (nat_lit 10) .leaf) (nat_lit 35184372355105) (nat_lit 11) .leaf) (nat_lit
  35184372355106) (nat_lit 3) (.node .leaf (nat_lit 35184372355328) (nat_lit 34) .leaf)) (nat_lit
  35184372355329) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 35184372355344) (nat_lit 34)
  .leaf) (nat_lit 35184372355345) (nat_lit 35) .leaf) (nat_lit 35184372355346) (nat_lit 3) (.node
  .leaf (nat_lit 35184372355360) (nat_lit 10) .leaf)))) (nat_lit 35184372355361) (nat_lit 11)
  (.node (.node (.node (.node (.node .leaf (nat_lit 35184372355362) (nat_lit 3) .leaf) (nat_lit
  35184372355363) (nat_lit 3) .leaf) (nat_lit 35184372355584) (nat_lit 18) (.node .leaf (nat_lit
  35184372355585) (nat_lit 19) .leaf)) (nat_lit 35184372355586) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 35184372355600) (nat_lit 18) .leaf) (nat_lit 35184372355601) (nat_lit 19) .leaf)
  (nat_lit 35184372355602) (nat_lit 3) (.node .leaf (nat_lit 35184372355603) (nat_lit 3) .leaf)))
  (nat_lit 35184372355616) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 35184372355617)
  (nat_lit 11) .leaf) (nat_lit 35184372355618) (nat_lit 3) .leaf) (nat_lit 35184372355619)
  (nat_lit 3) (.node .leaf (nat_lit 35184372355620) (nat_lit 3) .leaf)) (nat_lit 35184372359168)
  (nat_lit 26) (.node (.node .leaf (nat_lit 35184372359169) (nat_lit 27) .leaf) (nat_lit
  35184372359184) (nat_lit 26) (.node .leaf (nat_lit 35184372359185) (nat_lit 27) .leaf)))))))
  (nat_lit 35184372359186) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 35184372359201) (nat_lit 11) .leaf) (nat_lit 35184372359202) (nat_lit 3) .leaf)
  (nat_lit 35184372359203) (nat_lit 3) (.node .leaf (nat_lit 35184372359424) (nat_lit 26) .leaf))
  (nat_lit 35184372359425) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 35184372359426)
  (nat_lit 3) .leaf) (nat_lit 35184372359440) (nat_lit 26) .leaf) (nat_lit 35184372359441)
  (nat_lit 27) (.node .leaf (nat_lit 35184372359442) (nat_lit 3) .leaf))) (nat_lit 35184372359443)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 35184372359456) (nat_lit 10) .leaf)
  (nat_lit 35184372359457) (nat_lit 11) .leaf) (nat_lit 35184372359458) (nat_lit 3) (.node .leaf
  (nat_lit 35184372359459) (nat_lit 3) .leaf)) (nat_lit 35184372359460) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 35184372359681) (nat_lit 19) .leaf) (nat_lit 35184372359682) (nat_lit 3)
  .leaf) (nat_lit 35184372359683) (nat_lit 3) (.node .leaf (nat_lit 35184372359696) (nat_lit 18)
  .leaf)))) (nat_lit 35184372359697) (nat_lit 19) (.node (.node (.node (.node (.node .leaf
  (nat_lit 35184372359698) (nat_lit 3) .leaf) (nat_lit 35184372359699) (nat_lit 3) .leaf) (nat_lit
  35184372359700) (nat_lit 3) (.node .leaf (nat_lit 35184372359713) (nat_lit 11) .leaf)) (nat_lit
  35184372359714) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 35184372359715) (nat_lit 3)
  .leaf) (nat_lit 35184372359716) (nat_lit 3) .leaf) (nat_lit 35184640524288) (nat_lit 90) (.node
  .leaf (nat_lit 35184640589824) (nat_lit 90) .leaf))) (nat_lit 35184640655376) (nat_lit 35)
  (.node (.node (.node (.node .leaf (nat_lit 35184640720928) (nat_lit 11) .leaf) (nat_lit
  35184640720929) (nat_lit 11) .leaf) (nat_lit 35184640720930) (nat_lit 3) (.node .leaf (nat_lit
  35184640721184) (nat_lit 11) .leaf)) (nat_lit 35184640721185) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 35184640721186) (nat_lit 3) .leaf) (nat_lit 35184640725024) (nat_lit 11) .leaf)
  (nat_lit 35184640725025) (nat_lit 11) (.node .leaf (nat_lit 35184640725026) (nat_lit 3)
  .leaf))))) (nat_lit 35184640725280) (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 35184640725281) (nat_lit 11) .leaf) (nat_lit 35184640725282) (nat_lit 3) .leaf)
  (nat_lit 35184640786481) (nat_lit 11) (.node .leaf (nat_lit 35184640786482) (nat_lit 3) .leaf))
  (nat_lit 35184640786737) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 35184640786738)
  (nat_lit 3) .leaf) (nat_lit 35184640786739) (nat_lit 3) .leaf) (nat_lit 35184640790577) (nat_lit
  11) (.node .leaf (nat_lit 35184640790578) (nat_lit 3) .leaf))) (nat_lit 35184640790579) (nat_lit
  3) (.node (.node (.node (.node .leaf (nat_lit 35184640790832) (nat_lit 11) .leaf) (nat_lit
  35184640790833) (nat_lit 11) .leaf) (nat_lit 35184640790834) (nat_lit 3) (.node .leaf (nat_lit
  35184640790835) (nat_lit 3) .leaf)) (nat_lit 35184640790836) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 35184908959744) (nat_lit 58) .leaf) (nat_lit 35184909025296) (nat_lit 59) .leaf)
  (nat_lit 35184909090848) (nat_lit 11) (.node .leaf (nat_lit 35184909156400) (nat_lit 11)
  .leaf)))) (nat_lit 35184909156401) (nat_lit 11) (.node (.node (.node (.node (.node .leaf
  (nat_lit 35184909156402) (nat_lit 3) .leaf) (nat_lit 35185177395216) (nat_lit 58) .leaf)
  (nat_lit 35185177460768) (nat_lit 11) (.node .leaf (nat_lit 35185177526320) (nat_lit 11) .leaf))
  (nat_lit 35185178443776) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 35185178443792)
  (nat_lit 58) .leaf) (nat_lit 35185178509344) (nat_lit 11) .leaf) (nat_lit 35185194172416)
  (nat_lit 58) (.node .leaf (nat_lit 35185194172432) (nat_lit 58) .leaf))) (nat_lit
  35185194237984) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 35185195221008) (nat_lit
  58) .leaf) (nat_lit 35185195286560) (nat_lit 11) .leaf) (nat_lit 35253091565568) (nat_lit 90)
  (.node .leaf (nat_lit 35253091631104) (nat_lit 90) .leaf)) (nat_lit 35253091696896) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 35253091762688) (nat_lit 19) .leaf) (nat_lit 35253091762689)
  (nat_lit 19) .leaf) (nat_lit 35253091762690) (nat_lit 3) (.node .leaf (nat_lit 35253091762704)
  (nat_lit 19) .leaf)))))) (nat_lit 35253091762705) (nat_lit 19) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 35253091762706) (nat_lit 3) .leaf) (nat_lit 35253091766784)
  (nat_lit 19) .leaf) (nat_lit 35253091766785) (nat_lit 19) (.node .leaf (nat_lit 35253091766786)
  (nat_lit 3) .leaf)) (nat_lit 35253091766800) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  35253091766801) (nat_lit 19) .leaf) (nat_lit 35253091766802) (nat_lit 3) .leaf) (nat_lit
  35253091828481) (nat_lit 19) (.node .leaf (nat_lit 35253091828482) (nat_lit 3) .leaf))) (nat_lit
  35253091828497) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 35253091828498) (nat_lit
  3) .leaf) (nat_lit 35253091828499) (nat_lit 3) .leaf) (nat_lit 35253091832577) (nat_lit 19)
  (.node .leaf (nat_lit 35253091832578) (nat_lit 3) .leaf)) (nat_lit 35253091832579) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 35253091832592) (nat_lit 19) .leaf) (nat_lit 35253091832593)
  (nat_lit 19) .leaf) (nat_lit 35253091832594) (nat_lit 3) (.node .leaf (nat_lit 35253091832595)
  (nat_lit 3) .leaf)))) (nat_lit 35253091832596) (nat_lit 3) (.node (.node (.node (.node (.node
  .leaf (nat_lit 35253360001024) (nat_lit 90) .leaf) (nat_lit 35253360066560) (nat_lit 90) .leaf)
  (nat_lit 35253360132368) (nat_lit 35) (.node .leaf (nat_lit 35253629485056) (nat_lit 59) .leaf))
  (nat_lit 35253629550608) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 35253898969104)
  (nat_lit 43) .leaf) (nat_lit 35321811042304) (nat_lit 74) .leaf) (nat_lit 35321811108096)
  (nat_lit 75) (.node .leaf (nat_lit 35321811173888) (nat_lit 19) .leaf))) (nat_lit
  35321811239680) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 35321811239681) (nat_lit
  19) .leaf) (nat_lit 35321811239682) (nat_lit 3) .leaf) (nat_lit 35322080526336) (nat_lit 75)
  (.node .leaf (nat_lit 35322080592128) (nat_lit 75) .leaf)) (nat_lit 35322350010368) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 35390530519296) (nat_lit 74) .leaf) (nat_lit 35390530585088)
  (nat_lit 19) .leaf) (nat_lit 35390530650880) (nat_lit 19) (.node .leaf (nat_lit 35390531567616)
  (nat_lit 74) .leaf))))) (nat_lit 35390531567872) (nat_lit 74) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 35390531633664) (nat_lit 19) .leaf) (nat_lit 35390801051904) (nat_lit 43)
  .leaf) (nat_lit 35394825486336) (nat_lit 74) (.node .leaf (nat_lit 35394825486592) (nat_lit 74)
  .leaf)) (nat_lit 35394825552384) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  35394826535168) (nat_lit 74) .leaf) (nat_lit 35394826600960) (nat_lit 19) .leaf) (nat_lit
  36283883716608) (nat_lit 90) (.node .leaf (nat_lit 36283883782144) (nat_lit 90) .leaf)))
  (nat_lit 36283883851776) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 36283883921408)
  (nat_lit 27) .leaf) (nat_lit 36283883921409) (nat_lit 27) .leaf) (nat_lit 36283883921410)
  (nat_lit 3) (.node .leaf (nat_lit 36283883921424) (nat_lit 27) .leaf)) (nat_lit 36283883921425)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 36283883921426) (nat_lit 3) .leaf) (nat_lit
  36283883921664) (nat_lit 27) .leaf) (nat_lit 36283883921665) (nat_lit 27) (.node .leaf (nat_lit
  36283883921666) (nat_lit 3) .leaf)))) (nat_lit 36283883921680) (nat_lit 27) (.node (.node (.node
  (.node (.node .leaf (nat_lit 36283883921681) (nat_lit 27) .leaf) (nat_lit 36283883921682)
  (nat_lit 3) .leaf) (nat_lit 36283883991041) (nat_lit 27) (.node .leaf (nat_lit 36283883991042)
  (nat_lit 3) .leaf)) (nat_lit 36283883991057) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  36283883991058) (nat_lit 3) .leaf) (nat_lit 36283883991059) (nat_lit 3) .leaf) (nat_lit
  36283883991297) (nat_lit 27) (.node .leaf (nat_lit 36283883991298) (nat_lit 3) .leaf))) (nat_lit
  36283883991299) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 36283883991312) (nat_lit
  27) .leaf) (nat_lit 36283883991313) (nat_lit 27) .leaf) (nat_lit 36283883991314) (nat_lit 3)
  (.node .leaf (nat_lit 36283883991315) (nat_lit 3) .leaf)) (nat_lit 36283883991316) (nat_lit 3)
  (.node (.node .leaf (nat_lit 36284152152064) (nat_lit 90) .leaf) (nat_lit 36284152217600)
  (nat_lit 90) (.node .leaf (nat_lit 36284152287248) (nat_lit 35) .leaf)))))))) (nat_lit
  36284437364736) (nat_lit 59) (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 36284437430288) (nat_lit 59) .leaf) (nat_lit 36284722577424) (nat_lit 51) .leaf)
  (nat_lit 36352603193344) (nat_lit 90) (.node .leaf (nat_lit 36352603258880) (nat_lit 90) .leaf))
  (nat_lit 36352603328768) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 36352871628800)
  (nat_lit 90) .leaf) (nat_lit 36352871694336) (nat_lit 90) .leaf) (nat_lit 36352871764240)
  (nat_lit 35) (.node .leaf (nat_lit 36425617637376) (nat_lit 75) .leaf))) (nat_lit
  36425617703168) (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit 36498632081664) (nat_lit
  67) .leaf) (nat_lit 37383395344384) (nat_lit 82) .leaf) (nat_lit 37383395414016) (nat_lit 83)
  (.node .leaf (nat_lit 37383395483648) (nat_lit 27) .leaf)) (nat_lit 37383395553280) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 37383395553281) (nat_lit 27) .leaf) (nat_lit 37383395553282)
  (nat_lit 3) .leaf) (nat_lit 37383680557056) (nat_lit 83) (.node .leaf (nat_lit 37383680626688)
  (nat_lit 83) .leaf)))) (nat_lit 37383965769728) (nat_lit 51) (.node (.node (.node (.node (.node
  .leaf (nat_lit 37456409788416) (nat_lit 83) .leaf) (nat_lit 37456409858048) (nat_lit 83) .leaf)
  (nat_lit 37529424232448) (nat_lit 67) (.node .leaf (nat_lit 38482906976256) (nat_lit 82) .leaf))
  (nat_lit 38482907045888) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 38482907115520)
  (nat_lit 27) .leaf) (nat_lit 38482923749376) (nat_lit 82) .leaf) (nat_lit 38482923753472)
  (nat_lit 82) (.node .leaf (nat_lit 38482923823104) (nat_lit 27) .leaf))) (nat_lit
  38483208966144) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 38487201939456) (nat_lit
  82) .leaf) (nat_lit 38487201943552) (nat_lit 82) .leaf) (nat_lit 38487202013184) (nat_lit 27)
  (.node .leaf (nat_lit 38487218720768) (nat_lit 82) .leaf)) (nat_lit 38560216387584) (nat_lit 67)
  (.node (.node (.node .leaf (nat_lit 52776558133248) (nat_lit 89) .leaf) (nat_lit 52776558198784)
  (nat_lit 90) .leaf) (nat_lit 52776558264320) (nat_lit 34) (.node .leaf (nat_lit 52776558329856)
  (nat_lit 34) .leaf))))) (nat_lit 52776558395664) (nat_lit 34) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 52776558395665) (nat_lit 35) .leaf) (nat_lit 52776558399504) (nat_lit 34)
  .leaf) (nat_lit 52776558399505) (nat_lit 35) (.node .leaf (nat_lit 52776558399744) (nat_lit 34)
  .leaf)) (nat_lit 52776558399745) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  52776558399760) (nat_lit 34) .leaf) (nat_lit 52776558399761) (nat_lit 35) .leaf) (nat_lit
  52776826568704) (nat_lit 90) (.node .leaf (nat_lit 52776826634240) (nat_lit 90) .leaf)))
  (nat_lit 52776826699776) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 52776826765328)
  (nat_lit 35) .leaf) (nat_lit 52776826831136) (nat_lit 11) .leaf) (nat_lit 52776826831137)
  (nat_lit 11) (.node .leaf (nat_lit 52776826834976) (nat_lit 11) .leaf)) (nat_lit 52776826834977)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 52776826835232) (nat_lit 11) .leaf) (nat_lit
  52776826835233) (nat_lit 11) .leaf) (nat_lit 52777095004160) (nat_lit 58) (.node .leaf (nat_lit
  52777095069696) (nat_lit 58) .leaf)))) (nat_lit 52777095135248) (nat_lit 35) (.node (.node
  (.node (.node (.node .leaf (nat_lit 52777095200800) (nat_lit 11) .leaf) (nat_lit 52777095266609)
  (nat_lit 11) .leaf) (nat_lit 52777095270449) (nat_lit 11) (.node .leaf (nat_lit 52777095270704)
  (nat_lit 11) .leaf)) (nat_lit 52777095270705) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  52777095270706) (nat_lit 3) .leaf) (nat_lit 52777363439616) (nat_lit 58) .leaf) (nat_lit
  52777363505168) (nat_lit 59) (.node .leaf (nat_lit 52777363570720) (nat_lit 11) .leaf)))
  (nat_lit 52777363636272) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 52845277609984)
  (nat_lit 90) .leaf) (nat_lit 52845277675520) (nat_lit 90) .leaf) (nat_lit 52845277741056)
  (nat_lit 34) (.node .leaf (nat_lit 52845277806848) (nat_lit 35) .leaf)) (nat_lit 52845277872656)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 52845277872657) (nat_lit 19) .leaf) (nat_lit
  52845277876736) (nat_lit 19) .leaf) (nat_lit 52845277876737) (nat_lit 19) (.node .leaf (nat_lit
  52845277876752) (nat_lit 19) .leaf)))))) (nat_lit 52845277876753) (nat_lit 19) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 52845546045440) (nat_lit 90) .leaf) (nat_lit
  52845546110976) (nat_lit 90) .leaf) (nat_lit 52845546176512) (nat_lit 34) (.node .leaf (nat_lit
  52845546242320) (nat_lit 35) .leaf)) (nat_lit 52845546308129) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 52845546312224) (nat_lit 11) .leaf) (nat_lit 52845546312225) (nat_lit 11) .leaf)
  (nat_lit 52845546312226) (nat_lit 3) (.node .leaf (nat_lit 52845814480896) (nat_lit 58) .leaf)))
  (nat_lit 52845814546432) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 52845814611984)
  (nat_lit 35) .leaf) (nat_lit 52845814677792) (nat_lit 11) .leaf) (nat_lit 52846083964928)
  (nat_lit 59) (.node .leaf (nat_lit 52846084030480) (nat_lit 59) .leaf)) (nat_lit 52846084096032)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 52913997086720) (nat_lit 74) .leaf) (nat_lit
  52913997152256) (nat_lit 74) .leaf) (nat_lit 52913997218048) (nat_lit 35) (.node .leaf (nat_lit
  52913997283840) (nat_lit 19) .leaf)))) (nat_lit 52913997349649) (nat_lit 19) (.node (.node
  (.node (.node (.node .leaf (nat_lit 52913997353729) (nat_lit 19) .leaf) (nat_lit 52913997353744)
  (nat_lit 19) .leaf) (nat_lit 52913997353745) (nat_lit 19) (.node .leaf (nat_lit 52913997353746)
  (nat_lit 3) .leaf)) (nat_lit 52914265522176) (nat_lit 74) (.node (.node (.node .leaf (nat_lit
  52914265587712) (nat_lit 74) .leaf) (nat_lit 52914265653504) (nat_lit 35) .leaf) (nat_lit
  52914265719312) (nat_lit 19) (.node .leaf (nat_lit 52914535006208) (nat_lit 59) .leaf)))
  (nat_lit 52914535071744) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 52914535137552)
  (nat_lit 35) .leaf) (nat_lit 52914804490240) (nat_lit 43) .leaf) (nat_lit 52914804555792)
  (nat_lit 43) (.node .leaf (nat_lit 52982716563456) (nat_lit 74) .leaf)) (nat_lit 52982716629248)
  (nat_lit 75) (.node (.node (.node .leaf (nat_lit 52982716695040) (nat_lit 19) .leaf) (nat_lit
  52982716760832) (nat_lit 19) .leaf) (nat_lit 52982986047488) (nat_lit 75) (.node .leaf (nat_lit
  52982986113280) (nat_lit 75) .leaf))))) (nat_lit 52982986179072) (nat_lit 19) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 52983255531520) (nat_lit 43) .leaf) (nat_lit
  52983255597312) (nat_lit 43) .leaf) (nat_lit 53876069761024) (nat_lit 90) (.node .leaf (nat_lit
  53876069826560) (nat_lit 90) .leaf)) (nat_lit 53876069892096) (nat_lit 34) (.node (.node (.node
  .leaf (nat_lit 53876069961728) (nat_lit 35) .leaf) (nat_lit 53876070031376) (nat_lit 27) .leaf)
  (nat_lit 53876070031377) (nat_lit 27) (.node .leaf (nat_lit 53876070031616) (nat_lit 27)
  .leaf))) (nat_lit 53876070031617) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  53876070031632) (nat_lit 27) .leaf) (nat_lit 53876070031633) (nat_lit 27) .leaf) (nat_lit
  53876338196480) (nat_lit 90) (.node .leaf (nat_lit 53876338262016) (nat_lit 90) .leaf)) (nat_lit
  53876338327552) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 53876338397200) (nat_lit 35)
  .leaf) (nat_lit 53876338466849) (nat_lit 11) .leaf) (nat_lit 53876338467104) (nat_lit 11) (.node
  .leaf (nat_lit 53876338467105) (nat_lit 11) .leaf)))) (nat_lit 53876338467106) (nat_lit 3)
  (.node (.node (.node (.node (.node .leaf (nat_lit 53876606631936) (nat_lit 58) .leaf) (nat_lit
  53876606697472) (nat_lit 58) .leaf) (nat_lit 53876606763024) (nat_lit 35) (.node .leaf (nat_lit
  53876606832672) (nat_lit 11) .leaf)) (nat_lit 53876891844608) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 53876891910160) (nat_lit 59) .leaf) (nat_lit 53876891975712) (nat_lit 11) .leaf)
  (nat_lit 53944789237760) (nat_lit 90) (.node .leaf (nat_lit 53944789303296) (nat_lit 90)
  .leaf))) (nat_lit 53944789368832) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit
  53944789438720) (nat_lit 35) .leaf) (nat_lit 53944789508609) (nat_lit 19) .leaf) (nat_lit
  53944789508624) (nat_lit 19) (.node .leaf (nat_lit 53944789508625) (nat_lit 19) .leaf)) (nat_lit
  53944789508626) (nat_lit 3) (.node (.node .leaf (nat_lit 53945057673216) (nat_lit 90) .leaf)
  (nat_lit 53945057738752) (nat_lit 90) (.node .leaf (nat_lit 53945057804288) (nat_lit 34)
  .leaf))))))) (nat_lit 53945057874192) (nat_lit 35) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 53945057944096) (nat_lit 11) .leaf) (nat_lit 53945057944097)
  (nat_lit 11) .leaf) (nat_lit 53945057944098) (nat_lit 3) (.node .leaf (nat_lit 53945326108672)
  (nat_lit 58) .leaf)) (nat_lit 53945326174208) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  53945326239760) (nat_lit 35) .leaf) (nat_lit 53945326309664) (nat_lit 11) .leaf) (nat_lit
  53945612369920) (nat_lit 59) (.node .leaf (nat_lit 53945612435472) (nat_lit 59) .leaf)))
  (nat_lit 53945612501024) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 54013508714496)
  (nat_lit 74) .leaf) (nat_lit 54013508780032) (nat_lit 74) .leaf) (nat_lit 54013508845824)
  (nat_lit 35) (.node .leaf (nat_lit 54013508915712) (nat_lit 19) .leaf)) (nat_lit 54013777149952)
  (nat_lit 74) (.node (.node (.node .leaf (nat_lit 54013777215488) (nat_lit 74) .leaf) (nat_lit
  54013777281280) (nat_lit 35) .leaf) (nat_lit 54013777351184) (nat_lit 19) (.node .leaf (nat_lit
  54014046633984) (nat_lit 59) .leaf)))) (nat_lit 54014046699520) (nat_lit 59) (.node (.node
  (.node (.node (.node .leaf (nat_lit 54014046765328) (nat_lit 35) .leaf) (nat_lit 54086523158528)
  (nat_lit 75) .leaf) (nat_lit 54086523224320) (nat_lit 75) (.node .leaf (nat_lit 54086523290112)
  (nat_lit 19) .leaf)) (nat_lit 54086792642560) (nat_lit 75) (.node (.node (.node .leaf (nat_lit
  54086792708352) (nat_lit 75) .leaf) (nat_lit 54086792774144) (nat_lit 19) .leaf) (nat_lit
  54975581388800) (nat_lit 82) (.node .leaf (nat_lit 54975581454336) (nat_lit 82) .leaf)))
  (nat_lit 54975581523968) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 54975581593600)
  (nat_lit 27) .leaf) (nat_lit 54975581663249) (nat_lit 27) .leaf) (nat_lit 54975581663489)
  (nat_lit 27) (.node .leaf (nat_lit 54975581663504) (nat_lit 27) .leaf)) (nat_lit 54975581663505)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 54975581663506) (nat_lit 3) .leaf) (nat_lit
  54975849824256) (nat_lit 82) .leaf) (nat_lit 54975849889792) (nat_lit 82) (.node .leaf (nat_lit
  54975849959424) (nat_lit 35) .leaf))))) (nat_lit 54975850029072) (nat_lit 27) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 54976135036928) (nat_lit 59) .leaf) (nat_lit
  54976135102464) (nat_lit 59) .leaf) (nat_lit 54976135172112) (nat_lit 35) (.node .leaf (nat_lit
  54976420249600) (nat_lit 51) .leaf)) (nat_lit 54976420315152) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 55044300865536) (nat_lit 82) .leaf) (nat_lit 55044300931072) (nat_lit 82) .leaf)
  (nat_lit 55044301000704) (nat_lit 35) (.node .leaf (nat_lit 55044301070592) (nat_lit 27)
  .leaf))) (nat_lit 55044569300992) (nat_lit 82) (.node (.node (.node (.node .leaf (nat_lit
  55044569366528) (nat_lit 82) .leaf) (nat_lit 55044569436160) (nat_lit 35) .leaf) (nat_lit
  55044569506064) (nat_lit 27) (.node .leaf (nat_lit 55044854513664) (nat_lit 59) .leaf)) (nat_lit
  55044854579200) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 55044854648848) (nat_lit 35)
  .leaf) (nat_lit 55117315309568) (nat_lit 75) .leaf) (nat_lit 55117315375104) (nat_lit 75) (.node
  .leaf (nat_lit 55117315444992) (nat_lit 35) .leaf)))) (nat_lit 55117583745024) (nat_lit 75)
  (.node (.node (.node (.node (.node .leaf (nat_lit 55117583810560) (nat_lit 75) .leaf) (nat_lit
  55117583880448) (nat_lit 35) .leaf) (nat_lit 55190329753600) (nat_lit 67) (.node .leaf (nat_lit
  55190329819392) (nat_lit 67) .leaf)) (nat_lit 56075093016576) (nat_lit 82) (.node (.node (.node
  .leaf (nat_lit 56075093086208) (nat_lit 83) .leaf) (nat_lit 56075093155840) (nat_lit 27) .leaf)
  (nat_lit 56075093225472) (nat_lit 27) (.node .leaf (nat_lit 56075378229248) (nat_lit 83)
  .leaf))) (nat_lit 56075378298880) (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit
  56075378368512) (nat_lit 27) .leaf) (nat_lit 56075663441920) (nat_lit 51) .leaf) (nat_lit
  56075663511552) (nat_lit 51) (.node .leaf (nat_lit 56148107460608) (nat_lit 83) .leaf)) (nat_lit
  56148107530240) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 56148107599872) (nat_lit 27)
  .leaf) (nat_lit 56148392673280) (nat_lit 83) .leaf) (nat_lit 56148392742912) (nat_lit 83) (.node
  .leaf (nat_lit 56148392812544) (nat_lit 27) .leaf)))))) (nat_lit 56221121904640) (nat_lit 67)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 56221121974272) (nat_lit 67)
  .leaf) (nat_lit 71537243783168) (nat_lit 90) .leaf) (nat_lit 71537243848704) (nat_lit 34) (.node
  .leaf (nat_lit 71537243914240) (nat_lit 34) .leaf)) (nat_lit 71537243984144) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 71537512218624) (nat_lit 58) .leaf) (nat_lit 71537512284160)
  (nat_lit 34) .leaf) (nat_lit 71537512349712) (nat_lit 35) (.node .leaf (nat_lit 71537512419616)
  (nat_lit 11) .leaf))) (nat_lit 71537780654080) (nat_lit 58) (.node (.node (.node (.node .leaf
  (nat_lit 71537780719632) (nat_lit 35) .leaf) (nat_lit 71537780785184) (nat_lit 11) .leaf)
  (nat_lit 71537780855088) (nat_lit 11) (.node .leaf (nat_lit 71605963259904) (nat_lit 74) .leaf))
  (nat_lit 71605963325440) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 71605963391232)
  (nat_lit 35) .leaf) (nat_lit 71605963461136) (nat_lit 19) .leaf) (nat_lit 71606231695360)
  (nat_lit 58) (.node .leaf (nat_lit 71606231760896) (nat_lit 34) .leaf)))) (nat_lit
  71606231826704) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit 71606231896608)
  (nat_lit 11) .leaf) (nat_lit 71606501179392) (nat_lit 59) .leaf) (nat_lit 71606501244944)
  (nat_lit 35) (.node .leaf (nat_lit 71606501310752) (nat_lit 11) .leaf)) (nat_lit 71674682736640)
  (nat_lit 74) (.node (.node (.node .leaf (nat_lit 71674682802432) (nat_lit 35) .leaf) (nat_lit
  71674682868224) (nat_lit 19) .leaf) (nat_lit 71674682938128) (nat_lit 19) (.node .leaf (nat_lit
  71674952220672) (nat_lit 59) .leaf))) (nat_lit 71674952286464) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 71674952352272) (nat_lit 19) .leaf) (nat_lit 71675221704704) (nat_lit 43)
  .leaf) (nat_lit 71675221770512) (nat_lit 35) (.node .leaf (nat_lit 72636755410944) (nat_lit 82)
  .leaf)) (nat_lit 72636755476480) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  72636755546112) (nat_lit 35) .leaf) (nat_lit 72636755616016) (nat_lit 27) .leaf) (nat_lit
  72637023846400) (nat_lit 58) (.node .leaf (nat_lit 72637023911936) (nat_lit 34) .leaf)))))
  (nat_lit 72637023981584) (nat_lit 35) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  72637024051488) (nat_lit 11) .leaf) (nat_lit 72637309059072) (nat_lit 59) .leaf) (nat_lit
  72637309124624) (nat_lit 35) (.node .leaf (nat_lit 72637309194272) (nat_lit 11) .leaf)) (nat_lit
  72705474887680) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 72705474953216) (nat_lit 34)
  .leaf) (nat_lit 72705475023104) (nat_lit 35) .leaf) (nat_lit 72705475093008) (nat_lit 19) (.node
  .leaf (nat_lit 72705743323136) (nat_lit 58) .leaf))) (nat_lit 72705743388672) (nat_lit 34)
  (.node (.node (.node (.node .leaf (nat_lit 72705743458576) (nat_lit 35) .leaf) (nat_lit
  72705743528480) (nat_lit 11) .leaf) (nat_lit 72706029584384) (nat_lit 59) (.node .leaf (nat_lit
  72706029649936) (nat_lit 35) .leaf)) (nat_lit 72706029719840) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 72778489331712) (nat_lit 75) .leaf) (nat_lit 72778489397504) (nat_lit 35) .leaf)
  (nat_lit 72778489467392) (nat_lit 19) (.node .leaf (nat_lit 72778758815744) (nat_lit 59)
  .leaf)))) (nat_lit 72778758881536) (nat_lit 35) (.node (.node (.node (.node (.node .leaf
  (nat_lit 72778758951440) (nat_lit 19) .leaf) (nat_lit 73736267038720) (nat_lit 82) .leaf)
  (nat_lit 73736267108352) (nat_lit 35) (.node .leaf (nat_lit 73736267177984) (nat_lit 27) .leaf))
  (nat_lit 73736267247888) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 73736552251392)
  (nat_lit 59) .leaf) (nat_lit 73736552321024) (nat_lit 35) .leaf) (nat_lit 73736552390672)
  (nat_lit 27) (.node .leaf (nat_lit 73736837464064) (nat_lit 51) .leaf))) (nat_lit
  73736837533712) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 73809281482752) (nat_lit
  75) .leaf) (nat_lit 73809281552384) (nat_lit 35) .leaf) (nat_lit 73809281622272) (nat_lit 27)
  (.node .leaf (nat_lit 73809566695424) (nat_lit 59) .leaf)) (nat_lit 73809566765056) (nat_lit 35)
  (.node (.node .leaf (nat_lit 73809566834960) (nat_lit 27) .leaf) (nat_lit 73882295926784)
  (nat_lit 67) (.node .leaf (nat_lit 73882295996672) (nat_lit 35) .leaf))))))))))
/-- The orders for the states with numerators. -/
def tQ23 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  4951760157141521099596496896) (nat_lit 40) .leaf) (nat_lit 4951760157141521099596562448)
  (nat_lit 42) (.node .leaf (nat_lit 4951760157141521099596562449) (nat_lit 43) .leaf)) (nat_lit
  4951760157141521099596562688) (nat_lit 42) (.node (.node .leaf (nat_lit
  4951760157141521099596562689) (nat_lit 43) .leaf) (nat_lit 4951760157141521099596562704)
  (nat_lit 42) .leaf)) (nat_lit 4951760157141521099596562705) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141521099596566528) (nat_lit 42) .leaf) (nat_lit
  4951760157141521099596566529) (nat_lit 43) .leaf) (nat_lit 4951760157141521099596566544)
  (nat_lit 42) (.node (.node .leaf (nat_lit 4951760157141521099596566545) (nat_lit 43) .leaf)
  (nat_lit 4951760157141521099596566784) (nat_lit 42) .leaf))) (nat_lit
  4951760157141521099596566785) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521099596628257) (nat_lit 43) .leaf) (nat_lit 4951760157141521099596628497)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141521099596632097) (nat_lit 43) .leaf)) (nat_lit
  4951760157141521099596632337) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141521099596632577) (nat_lit 43) .leaf) (nat_lit 4951760157141521099596636177)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141521099596636417) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141521099864932368) (nat_lit 42) .leaf) (nat_lit
  4951760157141521099864997920) (nat_lit 42) .leaf) (nat_lit 4951760157141521099864997921)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141521099865980944) (nat_lit 42) .leaf)
  (nat_lit 4951760157141521099881709584) (nat_lit 42) .leaf)))) (nat_lit
  4951760157141521168315973888) (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521168316039680) (nat_lit 42) .leaf) (nat_lit 4951760157141521168316039681)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141521168317022464) (nat_lit 42) .leaf)) (nat_lit
  4951760157141521172610941184) (nat_lit 42) (.node (.node .leaf (nat_lit
  4951760157141522199108128768) (nat_lit 42) .leaf) (nat_lit 4951760157141522199108198400)
  (nat_lit 42) .leaf)) (nat_lit 4951760157141522199108198401) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141522199124905984) (nat_lit 42) .leaf) (nat_lit
  4951760157141522203403096064) (nat_lit 42) .leaf) (nat_lit 4951760157141538691782676752)
  (nat_lit 42) (.node (.node .leaf (nat_lit 4951760157141538691782676753) (nat_lit 43) .leaf)
  (nat_lit 4951760157141538691782676754) (nat_lit 43) .leaf))) (nat_lit
  4951760157141538691782742561) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141538691782742562) (nat_lit 43) .leaf) (nat_lit 4951760157141538691782742563)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141538691782742564) (nat_lit 43) .leaf)) (nat_lit
  4951760157141538691782746401) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141538691782746402) (nat_lit 43) .leaf) (nat_lit 4951760157141538691782746403)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141538691782746404) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141538691782746641) (nat_lit 43) .leaf) (nat_lit
  4951760157141538691782746642) (nat_lit 43) .leaf) (nat_lit 4951760157141538691782746643)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141538691782746644) (nat_lit 43) .leaf)
  (nat_lit 4951760157141538691782746658) (nat_lit 43) .leaf))))) (nat_lit
  4951760157141538691782746659) (nat_lit 43) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4951760157141538691782746660) (nat_lit 43) .leaf) (nat_lit
  4951760157141538691782812210) (nat_lit 43) (.node .leaf (nat_lit 4951760157141538691782812211)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141538691782812212) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141538691782812450) (nat_lit 43) .leaf) (nat_lit
  4951760157141538691782812451) (nat_lit 43) .leaf)) (nat_lit 4951760157141538691782812452)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141538691782816290) (nat_lit 43)
  .leaf) (nat_lit 4951760157141538691782816291) (nat_lit 43) .leaf) (nat_lit
  4951760157141538691782816292) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141538692051042320) (nat_lit 43) .leaf) (nat_lit 4951760157141538692051108128)
  (nat_lit 43) .leaf))) (nat_lit 4951760157141538692051108129) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141538692051108130) (nat_lit 43) .leaf) (nat_lit
  4951760157141538692051111968) (nat_lit 43) (.node .leaf (nat_lit 4951760157141538692051111969)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141538692051111970) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141538692051112225) (nat_lit 43) .leaf) (nat_lit
  4951760157141538692051112226) (nat_lit 43) .leaf)) (nat_lit 4951760157141538692051177777)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141538692051177778) (nat_lit 43)
  .leaf) (nat_lit 4951760157141538692051177779) (nat_lit 43) .leaf) (nat_lit
  4951760157141538692051177780) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141538692319543344) (nat_lit 43) .leaf) (nat_lit 4951760157141538692319543345)
  (nat_lit 43) .leaf)))) (nat_lit 4951760157141538692320526368) (nat_lit 43) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4951760157141538692336255008) (nat_lit 43) .leaf) (nat_lit
  4951760157141538692337303584) (nat_lit 43) (.node .leaf (nat_lit 4951760157141538760502083840)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141538760502149648) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141538760502149649) (nat_lit 43) .leaf) (nat_lit
  4951760157141538760502149650) (nat_lit 43) .leaf)) (nat_lit 4951760157141538760502153728)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141538760502153729) (nat_lit 43)
  .leaf) (nat_lit 4951760157141538760502153730) (nat_lit 43) .leaf) (nat_lit
  4951760157141538760502153745) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141538760502153746) (nat_lit 43) .leaf) (nat_lit 4951760157141538760502219537)
  (nat_lit 43) .leaf))) (nat_lit 4951760157141538760502219538) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141538760502219539) (nat_lit 43) .leaf) (nat_lit
  4951760157141538760502219540) (nat_lit 43) .leaf) (nat_lit 4951760157141538760771567888)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141538833517576704) (nat_lit 43) .leaf)
  (nat_lit 4951760157141539791294238720) (nat_lit 43) .leaf)) (nat_lit
  4951760157141539791294308368) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  4951760157141539791294308369) (nat_lit 43) .leaf) (nat_lit 4951760157141539791294308370)
  (nat_lit 43) .leaf) (nat_lit 4951760157141539791294308608) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141539791294308609) (nat_lit 43) .leaf) (nat_lit
  4951760157141539791294308610) (nat_lit 43) .leaf)))))) (nat_lit 4951760157141539791294308625)
  (nat_lit 43) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141539791294378257) (nat_lit 43) .leaf) (nat_lit 4951760157141539791294378258)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141539791294378259) (nat_lit 43) .leaf)) (nat_lit
  4951760157141539791294378260) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141539791579451408) (nat_lit 43) .leaf) (nat_lit 4951760157141539864308683008)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141556284237292081) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141556284237292082) (nat_lit 43) .leaf) (nat_lit
  4951760157141556284237292083) (nat_lit 43) .leaf) (nat_lit 4951760157141556284237292084)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141556284505657648) (nat_lit 43) .leaf)
  (nat_lit 4951760157141556284505657649) (nat_lit 43) .leaf))) (nat_lit
  4951760157141556284505657650) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141556284791849008) (nat_lit 43) .leaf) (nat_lit 4951760157141556352688333601)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141556352688333602) (nat_lit 43) .leaf)) (nat_lit
  4951760157141556352688333603) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141556352688333604) (nat_lit 43) .leaf) (nat_lit 4951760157141556352956699168)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141556352956699169) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141556352956699170) (nat_lit 43) .leaf) (nat_lit
  4951760157141556353226113312) (nat_lit 43) .leaf) (nat_lit 4951760157141556353512308768)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141556421407740688) (nat_lit 43) .leaf)
  (nat_lit 4951760157141556421407740689) (nat_lit 43) .leaf)))) (nat_lit
  4951760157141556421407740690) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141556421677154832) (nat_lit 43) .leaf) (nat_lit 4951760157141556421946573072)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141556494423163648) (nat_lit 43) .leaf)) (nat_lit
  4951760157141556494692581888) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141557383480488481) (nat_lit 43) .leaf) (nat_lit 4951760157141557383480488482)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141557383480488483) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141557383480488484) (nat_lit 43) .leaf) (nat_lit
  4951760157141557383748854048) (nat_lit 43) .leaf) (nat_lit 4951760157141557383748854049)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141557383748854050) (nat_lit 43) .leaf)
  (nat_lit 4951760157141557384033996832) (nat_lit 43) .leaf))) (nat_lit
  4951760157141557384320188448) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141557452199895568) (nat_lit 43) .leaf) (nat_lit 4951760157141557452199895569)
  (nat_lit 43) .leaf) (nat_lit 4951760157141557452199895570) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141557452468261136) (nat_lit 43) .leaf) (nat_lit
  4951760157141557452468331041) (nat_lit 43) .leaf)) (nat_lit 4951760157141557452468331042)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141557452754452496) (nat_lit 43)
  .leaf) (nat_lit 4951760157141557452754522400) (nat_lit 43) .leaf) (nat_lit
  4951760157141557525214269952) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141557525483684096) (nat_lit 43) .leaf) (nat_lit 4951760157141557525483754000)
  (nat_lit 43) .leaf))))) (nat_lit 4951760157141557598229692928) (nat_lit 43) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 4951760157141558482992050448) (nat_lit 43) .leaf) (nat_lit
  4951760157141558482992050449) (nat_lit 43) (.node .leaf (nat_lit 4951760157141558482992050450)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141558483277193232) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141558483562336272) (nat_lit 43) .leaf) (nat_lit
  4951760157141558556006424832) (nat_lit 43) .leaf)) (nat_lit 4951760157141558556291567616)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141558556291637520) (nat_lit 43)
  .leaf) (nat_lit 4951760157141558629020799232) (nat_lit 43) .leaf) (nat_lit
  4951760157141575044922876464) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141575044922876465) (nat_lit 43) .leaf) (nat_lit 4951760157141575044922876466)
  (nat_lit 43) .leaf))) (nat_lit 4951760157141575045209067824) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141575113373917984) (nat_lit 43) .leaf) (nat_lit
  4951760157141575113373917985) (nat_lit 43) (.node .leaf (nat_lit 4951760157141575113373917986)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141575113643332128) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141575113929523488) (nat_lit 43) .leaf) (nat_lit
  4951760157141575186389340944) (nat_lit 43) .leaf)) (nat_lit 4951760157141575186658755088)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141576144166072864) (nat_lit 43)
  .leaf) (nat_lit 4951760157141576144166072865) (nat_lit 43) .leaf) (nat_lit
  4951760157141576144166072866) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141576144451215648) (nat_lit 43) .leaf) (nat_lit 4951760157141576144737407008)
  (nat_lit 43) .leaf)))) (nat_lit 4951760157141576217180447248) (nat_lit 43) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4951760157141576217466638608) (nat_lit 43) .leaf) (nat_lit
  4951760157141576217466708512) (nat_lit 43) (.node .leaf (nat_lit 4951760157141576290195870208)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141577247989379344) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141577248274522128) (nat_lit 43) .leaf) (nat_lit
  4951760157141577321003753728) (nat_lit 43) .leaf)) (nat_lit 4951760157141593805626286640)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141593878355518240) (nat_lit 43)
  .leaf) (nat_lit 4951760157141593878641709600) (nat_lit 43) .leaf) (nat_lit
  4951760157141594909163401760) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141594909449593120) (nat_lit 43) .leaf) (nat_lit 4951760157141594982178824720)
  (nat_lit 43) .leaf))) (nat_lit 9903520314283059860368134689) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 9903520314283060891176018209) (nat_lit 43) .leaf) (nat_lit
  9903520314283060963905249809) (nat_lit 43) .leaf) (nat_lit 9903520314283078552064897842)
  (nat_lit 43) (.node (.node .leaf (nat_lit 9903520314283078552064897843) (nat_lit 43) .leaf)
  (nat_lit 9903520314283078552064897844) (nat_lit 43) .leaf)) (nat_lit
  9903520314283078552351089201) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  9903520314283097317063275313) (nat_lit 43) .leaf) (nat_lit 9903520314283097317063275314)
  (nat_lit 43) .leaf) (nat_lit 9903520314283097317349466672) (nat_lit 43) (.node (.node .leaf
  (nat_lit 9903520314283097390078698272) (nat_lit 43) .leaf) (nat_lit
  9903520314283116082061652784) (nat_lit 43) .leaf)))))))
theorem hP23 : tP23.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 8191) As23 tP23) = true
  :=
  by decide +kernel
theorem hQ23 : tQ23.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 8947848) (nat_lit 72)
  Et23 tP23 tQ23) = true :=
  by decide +kernel
theorem class23 : PoleClass 3 5 A23 E23 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V23 (nat_lit 72) tP23 tQ23 p l :=
  poleClass_of_checks F23 (As := As23) (nz := (nat_lit 8191)) (Es := Es23)
    (Et := Et23) (C := C23) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP23 hQ23 (by decide +kernel)
theorem codes23 : codesOk 3 5 (nat_lit 27) A23 E23 tE23 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 23. -/
def tL23 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node .leaf (nat_lit 69921)
  (nat_lit 3) .leaf)) (nat_lit 69922) (nat_lit 3) (.node (.node .leaf (nat_lit 69937) (nat_lit 3)
  .leaf) (nat_lit 69938) (nat_lit 3) (.node .leaf (nat_lit 70161) (nat_lit 3) .leaf))) (nat_lit
  70162) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 70163) (nat_lit 3) .leaf) (nat_lit
  70177) (nat_lit 3) .leaf) (nat_lit 70178) (nat_lit 3) (.node .leaf (nat_lit 70417) (nat_lit 2)
  .leaf)) (nat_lit 70418) (nat_lit 2) (.node (.node .leaf (nat_lit 74001) (nat_lit 3) .leaf)
  (nat_lit 74002) (nat_lit 3) (.node .leaf (nat_lit 74003) (nat_lit 3) .leaf)))) (nat_lit 74017)
  (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 74018) (nat_lit 3) .leaf) (nat_lit
  74257) (nat_lit 0) .leaf) (nat_lit 74258) (nat_lit 1) (.node .leaf (nat_lit 74273) (nat_lit 1)
  .leaf)) (nat_lit 78097) (nat_lit 2) (.node (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf)
  (nat_lit 135442) (nat_lit 3) (.node .leaf (nat_lit 135443) (nat_lit 3) .leaf))) (nat_lit 135457)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 135458) (nat_lit 3) .leaf) (nat_lit 135697)
  (nat_lit 0) (.node .leaf (nat_lit 135698) (nat_lit 1) .leaf)) (nat_lit 135713) (nat_lit 1)
  (.node (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf) (nat_lit 139538) (nat_lit 1) (.node
  .leaf (nat_lit 139553) (nat_lit 1) .leaf))))) (nat_lit 1118481) (nat_lit 3) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3)
  .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit 1118498) (nat_lit 3) .leaf)) (nat_lit
  1118513) (nat_lit 3) (.node (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118738)
  (nat_lit 3) (.node .leaf (nat_lit 1118753) (nat_lit 3) .leaf))) (nat_lit 1118993) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit 1122578) (nat_lit 3)
  (.node .leaf (nat_lit 1122593) (nat_lit 3) .leaf)) (nat_lit 1122833) (nat_lit 3) (.node (.node
  .leaf (nat_lit 1122849) (nat_lit 3) .leaf) (nat_lit 1126673) (nat_lit 3) (.node .leaf (nat_lit
  1184017) (nat_lit 3) .leaf)))) (nat_lit 1184033) (nat_lit 3) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1184273) (nat_lit 3) .leaf) (nat_lit 1184289) (nat_lit 3) .leaf) (nat_lit
  1188113) (nat_lit 3) (.node .leaf (nat_lit 1188129) (nat_lit 3) .leaf)) (nat_lit 2167057)
  (nat_lit 3) (.node (.node .leaf (nat_lit 2167058) (nat_lit 3) .leaf) (nat_lit 2167059) (nat_lit
  3) (.node .leaf (nat_lit 2167073) (nat_lit 3) .leaf))) (nat_lit 2167074) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 2167089) (nat_lit 3) .leaf) (nat_lit 2167313) (nat_lit 3) (.node
  .leaf (nat_lit 2167329) (nat_lit 3) .leaf)) (nat_lit 2171153) (nat_lit 3) (.node (.node .leaf
  (nat_lit 2171425) (nat_lit 3) .leaf) (nat_lit 2232865) (nat_lit 3) (.node .leaf (nat_lit
  2236705) (nat_lit 3) .leaf))))))
theorem labs23 : tL23.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V23
  (nat_lit 72) tP23 tQ23 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 23 with their checks. -/
noncomputable def cert23 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 27), A23, E23, tE23, tL23, _, class23, codes23, labs23⟩

end QED.FourLoop.SetThree.Num.PoleAll
