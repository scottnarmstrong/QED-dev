/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone4
public import QED.FourLoop.SetThree.Num.PoleAll.Cone5

/-!
# Classes of faces: tables of the pole orders

For the classes 16 to 18 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP16 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3)
  (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf)
  (nat_lit 18) (nat_lit 2) (.node .leaf (nat_lit 32) (nat_lit 9) .leaf))) (nat_lit 256) (nat_lit
  17) (.node (.node (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) (.node
  .leaf (nat_lit 259) (nat_lit 2) .leaf)) (nat_lit 513) (nat_lit 18) (.node (.node .leaf (nat_lit
  514) (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) (.node .leaf (nat_lit 4097) (nat_lit 2)
  .leaf)))) (nat_lit 4098) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 4099) (nat_lit
  2) .leaf) (nat_lit 8193) (nat_lit 26) (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf)) (nat_lit
  65536) (nat_lit 33) (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 65538)
  (nat_lit 2) (.node .leaf (nat_lit 65539) (nat_lit 2) .leaf))) (nat_lit 65552) (nat_lit 10)
  (.node (.node (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf) (nat_lit 65554) (nat_lit 3) (.node
  .leaf (nat_lit 65555) (nat_lit 3) .leaf)) (nat_lit 65568) (nat_lit 10) (.node (.node .leaf
  (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 65793) (nat_lit 3) (.node .leaf (nat_lit 65794)
  (nat_lit 3) .leaf))))) (nat_lit 65795) (nat_lit 3) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 65796) (nat_lit 3) .leaf) (nat_lit 66048) (nat_lit 18) .leaf) (nat_lit 66049)
  (nat_lit 19) (.node .leaf (nat_lit 66050) (nat_lit 3) .leaf)) (nat_lit 66051) (nat_lit 3) (.node
  (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 69633) (nat_lit 3) (.node .leaf
  (nat_lit 69634) (nat_lit 3) .leaf))) (nat_lit 69635) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 69636) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit 26) (.node .leaf (nat_lit 73729)
  (nat_lit 27) .leaf)) (nat_lit 73730) (nat_lit 3) (.node (.node .leaf (nat_lit 73731) (nat_lit 3)
  .leaf) (nat_lit 131072) (nat_lit 33) (.node .leaf (nat_lit 131073) (nat_lit 34) .leaf))))
  (nat_lit 131074) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 131075) (nat_lit 2)
  .leaf) (nat_lit 131088) (nat_lit 34) (.node .leaf (nat_lit 131089) (nat_lit 35) .leaf)) (nat_lit
  131090) (nat_lit 3) (.node (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf) (nat_lit 131329)
  (nat_lit 35) (.node .leaf (nat_lit 131330) (nat_lit 3) .leaf))) (nat_lit 131331) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 131332) (nat_lit 3) .leaf) (nat_lit 131584) (nat_lit 18)
  (.node .leaf (nat_lit 131585) (nat_lit 19) .leaf)) (nat_lit 131586) (nat_lit 3) (.node (.node
  .leaf (nat_lit 131587) (nat_lit 3) .leaf) (nat_lit 131588) (nat_lit 3) (.node .leaf (nat_lit
  135168) (nat_lit 34) .leaf)))))) (nat_lit 135169) (nat_lit 35) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 135170) (nat_lit 3) .leaf) (nat_lit 135171) (nat_lit 3)
  .leaf) (nat_lit 135172) (nat_lit 3) (.node .leaf (nat_lit 135424) (nat_lit 34) .leaf)) (nat_lit
  135425) (nat_lit 35) (.node (.node .leaf (nat_lit 135426) (nat_lit 3) .leaf) (nat_lit 135427)
  (nat_lit 3) (.node .leaf (nat_lit 135428) (nat_lit 3) .leaf))) (nat_lit 139264) (nat_lit 26)
  (.node (.node (.node .leaf (nat_lit 139265) (nat_lit 27) .leaf) (nat_lit 139266) (nat_lit 3)
  (.node .leaf (nat_lit 139267) (nat_lit 3) .leaf)) (nat_lit 139268) (nat_lit 3) (.node (.node
  .leaf (nat_lit 196608) (nat_lit 33) .leaf) (nat_lit 196609) (nat_lit 34) (.node .leaf (nat_lit
  196610) (nat_lit 2) .leaf)))) (nat_lit 196864) (nat_lit 34) (.node (.node (.node (.node .leaf
  (nat_lit 196865) (nat_lit 35) .leaf) (nat_lit 196866) (nat_lit 3) (.node .leaf (nat_lit 196867)
  (nat_lit 3) .leaf)) (nat_lit 197120) (nat_lit 18) (.node (.node .leaf (nat_lit 197121) (nat_lit
  19) .leaf) (nat_lit 197122) (nat_lit 3) (.node .leaf (nat_lit 197123) (nat_lit 3) .leaf)))
  (nat_lit 197377) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 200704) (nat_lit 34) .leaf)
  (nat_lit 200705) (nat_lit 35) (.node .leaf (nat_lit 200706) (nat_lit 3) .leaf)) (nat_lit 200707)
  (nat_lit 3) (.node (.node .leaf (nat_lit 200960) (nat_lit 34) .leaf) (nat_lit 200961) (nat_lit
  35) (.node .leaf (nat_lit 200962) (nat_lit 3) .leaf))))) (nat_lit 200963) (nat_lit 3) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 200964) (nat_lit 3) .leaf) (nat_lit 201216)
  (nat_lit 18) .leaf) (nat_lit 201217) (nat_lit 19) (.node .leaf (nat_lit 201218) (nat_lit 3)
  .leaf)) (nat_lit 201219) (nat_lit 3) (.node (.node .leaf (nat_lit 201220) (nat_lit 3) .leaf)
  (nat_lit 204800) (nat_lit 26) (.node .leaf (nat_lit 204801) (nat_lit 27) .leaf))) (nat_lit
  204802) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 204803) (nat_lit 3) .leaf) (nat_lit
  205056) (nat_lit 26) (.node .leaf (nat_lit 205057) (nat_lit 27) .leaf)) (nat_lit 205058)
  (nat_lit 3) (.node (.node .leaf (nat_lit 205059) (nat_lit 3) .leaf) (nat_lit 205060) (nat_lit 3)
  (.node .leaf (nat_lit 208897) (nat_lit 27) .leaf)))) (nat_lit 262400) (nat_lit 34) (.node (.node
  (.node (.node .leaf (nat_lit 262401) (nat_lit 35) .leaf) (nat_lit 262657) (nat_lit 19) (.node
  .leaf (nat_lit 266240) (nat_lit 34) .leaf)) (nat_lit 266241) (nat_lit 35) (.node (.node .leaf
  (nat_lit 266496) (nat_lit 34) .leaf) (nat_lit 266497) (nat_lit 35) (.node .leaf (nat_lit 266753)
  (nat_lit 19) .leaf))) (nat_lit 270337) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 270593)
  (nat_lit 27) .leaf) (nat_lit 1048576) (nat_lit 41) (.node .leaf (nat_lit 16777216) (nat_lit 49)
  .leaf)) (nat_lit 16777232) (nat_lit 10) (.node (.node .leaf (nat_lit 16777472) (nat_lit 18)
  .leaf) (nat_lit 16777728) (nat_lit 18) (.node .leaf (nat_lit 16777729) (nat_lit 18) .leaf)))))))
  (nat_lit 16843264) (nat_lit 18) (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 16843265) (nat_lit 19) .leaf) (nat_lit 16843266) (nat_lit 3) .leaf) (nat_lit 16909056)
  (nat_lit 18) (.node .leaf (nat_lit 16909057) (nat_lit 19) .leaf)) (nat_lit 17825792) (nat_lit
  42) (.node (.node .leaf (nat_lit 33554432) (nat_lit 49) .leaf) (nat_lit 33554688) (nat_lit 50)
  (.node .leaf (nat_lit 33554944) (nat_lit 18) .leaf))) (nat_lit 33620736) (nat_lit 18) (.node
  (.node (.node .leaf (nat_lit 33620737) (nat_lit 19) .leaf) (nat_lit 34603008) (nat_lit 50)
  (.node .leaf (nat_lit 34603264) (nat_lit 50) .leaf)) (nat_lit 35651584) (nat_lit 42) (.node
  (.node .leaf (nat_lit 50331904) (nat_lit 50) .leaf) (nat_lit 50332160) (nat_lit 18) (.node .leaf
  (nat_lit 50332416) (nat_lit 18) .leaf)))) (nat_lit 51380480) (nat_lit 50) (.node (.node (.node
  (.node .leaf (nat_lit 51380736) (nat_lit 18) .leaf) (nat_lit 52429056) (nat_lit 42) (.node .leaf
  (nat_lit 268435456) (nat_lit 57) .leaf)) (nat_lit 268435472) (nat_lit 10) (.node (.node .leaf
  (nat_lit 268439552) (nat_lit 26) .leaf) (nat_lit 268443648) (nat_lit 26) (.node .leaf (nat_lit
  268443649) (nat_lit 26) .leaf))) (nat_lit 268509184) (nat_lit 26) (.node (.node (.node .leaf
  (nat_lit 268509185) (nat_lit 27) .leaf) (nat_lit 268509186) (nat_lit 3) (.node .leaf (nat_lit
  268578817) (nat_lit 27) .leaf)) (nat_lit 269484032) (nat_lit 42) (.node (.node .leaf (nat_lit
  287309824) (nat_lit 42) .leaf) (nat_lit 536870912) (nat_lit 57) (.node .leaf (nat_lit 536875008)
  (nat_lit 58) .leaf))))) (nat_lit 536879104) (nat_lit 26) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 536948737) (nat_lit 27) .leaf) (nat_lit 537919488) (nat_lit 58) .leaf)
  (nat_lit 805310464) (nat_lit 58) (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf)) (nat_lit
  4294967312) (nat_lit 10) (.node (.node .leaf (nat_lit 4294967328) (nat_lit 10) .leaf) (nat_lit
  4295032832) (nat_lit 34) (.node .leaf (nat_lit 4295032848) (nat_lit 11) .leaf))) (nat_lit
  4295032864) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 4295098368) (nat_lit 34) .leaf)
  (nat_lit 4295098369) (nat_lit 34) (.node .leaf (nat_lit 4295098370) (nat_lit 2) .leaf)) (nat_lit
  4295098384) (nat_lit 35) (.node (.node .leaf (nat_lit 4295098385) (nat_lit 35) .leaf) (nat_lit
  4295098386) (nat_lit 3) (.node .leaf (nat_lit 4295098624) (nat_lit 34) .leaf)))) (nat_lit
  4295098625) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 4295098626) (nat_lit 3)
  .leaf) (nat_lit 4295102464) (nat_lit 34) (.node .leaf (nat_lit 4295102465) (nat_lit 35) .leaf))
  (nat_lit 4295102466) (nat_lit 3) (.node (.node .leaf (nat_lit 4295102720) (nat_lit 34) .leaf)
  (nat_lit 4295102721) (nat_lit 35) (.node .leaf (nat_lit 4295102722) (nat_lit 3) .leaf)))
  (nat_lit 4295163904) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 4295163905) (nat_lit 34)
  .leaf) (nat_lit 4295163906) (nat_lit 2) (.node .leaf (nat_lit 4295163920) (nat_lit 35) .leaf))
  (nat_lit 4295164160) (nat_lit 34) (.node (.node .leaf (nat_lit 4295164161) (nat_lit 35) .leaf)
  (nat_lit 4295164162) (nat_lit 3) (.node .leaf (nat_lit 4295164163) (nat_lit 3) .leaf))))))
  (nat_lit 4295164416) (nat_lit 18) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4295164417) (nat_lit 19) .leaf) (nat_lit 4295164418) (nat_lit 3) .leaf) (nat_lit
  4295164419) (nat_lit 3) (.node .leaf (nat_lit 4295168000) (nat_lit 34) .leaf)) (nat_lit
  4295168001) (nat_lit 35) (.node (.node .leaf (nat_lit 4295168002) (nat_lit 3) .leaf) (nat_lit
  4295168003) (nat_lit 3) (.node .leaf (nat_lit 4295168256) (nat_lit 34) .leaf))) (nat_lit
  4295168257) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 4295168258) (nat_lit 3) .leaf)
  (nat_lit 4295168259) (nat_lit 3) (.node .leaf (nat_lit 4295168260) (nat_lit 3) .leaf)) (nat_lit
  4295168512) (nat_lit 18) (.node (.node .leaf (nat_lit 4295168513) (nat_lit 19) .leaf) (nat_lit
  4295168514) (nat_lit 3) (.node .leaf (nat_lit 4295168515) (nat_lit 3) .leaf)))) (nat_lit
  4295168516) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 4295172096) (nat_lit 26)
  .leaf) (nat_lit 4295172097) (nat_lit 27) (.node .leaf (nat_lit 4295172098) (nat_lit 3) .leaf))
  (nat_lit 4295172099) (nat_lit 3) (.node (.node .leaf (nat_lit 4295172352) (nat_lit 26) .leaf)
  (nat_lit 4295172353) (nat_lit 27) (.node .leaf (nat_lit 4295172354) (nat_lit 3) .leaf)))
  (nat_lit 4295172355) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4295172356) (nat_lit 3)
  .leaf) (nat_lit 4295229696) (nat_lit 34) (.node .leaf (nat_lit 4295229697) (nat_lit 35) .leaf))
  (nat_lit 4295229952) (nat_lit 18) (.node (.node .leaf (nat_lit 4295229953) (nat_lit 19) .leaf)
  (nat_lit 4295230209) (nat_lit 19) (.node .leaf (nat_lit 4295233536) (nat_lit 34) .leaf)))))
  (nat_lit 4295233537) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit 4295233792)
  (nat_lit 34) .leaf) (nat_lit 4295233793) (nat_lit 35) (.node .leaf (nat_lit 4295233794) (nat_lit
  3) .leaf)) (nat_lit 4295234048) (nat_lit 18) (.node (.node .leaf (nat_lit 4295234049) (nat_lit
  19) .leaf) (nat_lit 4295234050) (nat_lit 3) (.node .leaf (nat_lit 4295234305) (nat_lit 19)
  .leaf))) (nat_lit 4295234306) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4295237632)
  (nat_lit 26) .leaf) (nat_lit 4295237633) (nat_lit 27) (.node .leaf (nat_lit 4295237888) (nat_lit
  26) .leaf)) (nat_lit 4295237889) (nat_lit 27) (.node (.node .leaf (nat_lit 4295237890) (nat_lit
  3) .leaf) (nat_lit 4295238145) (nat_lit 19) (.node .leaf (nat_lit 4295238146) (nat_lit 3)
  .leaf)))) (nat_lit 4295241729) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  4295241985) (nat_lit 27) .leaf) (nat_lit 4295241986) (nat_lit 3) (.node .leaf (nat_lit
  4311744512) (nat_lit 50) .leaf)) (nat_lit 4311744528) (nat_lit 11) (.node (.node .leaf (nat_lit
  4311810304) (nat_lit 19) .leaf) (nat_lit 4311876096) (nat_lit 19) (.node .leaf (nat_lit
  4311876097) (nat_lit 19) .leaf))) (nat_lit 4311876098) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 4311941888) (nat_lit 19) .leaf) (nat_lit 4311941889) (nat_lit 19) (.node .leaf (nat_lit
  4311941890) (nat_lit 3) .leaf)) (nat_lit 4328521728) (nat_lit 50) (.node (.node .leaf (nat_lit
  4328521744) (nat_lit 51) .leaf) (nat_lit 4328521984) (nat_lit 50) (.node .leaf (nat_lit
  4328587776) (nat_lit 19) .leaf)))))))) (nat_lit 4328653568) (nat_lit 19) (.node (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4328653569) (nat_lit 19) .leaf)
  (nat_lit 4328653570) (nat_lit 3) .leaf) (nat_lit 4329570304) (nat_lit 50) (.node .leaf (nat_lit
  4329570560) (nat_lit 50) .leaf)) (nat_lit 4345299200) (nat_lit 50) (.node (.node .leaf (nat_lit
  4345299456) (nat_lit 18) .leaf) (nat_lit 4345365248) (nat_lit 19) (.node .leaf (nat_lit
  4346347776) (nat_lit 50) .leaf))) (nat_lit 4346348032) (nat_lit 18) (.node (.node (.node .leaf
  (nat_lit 4347396352) (nat_lit 42) .leaf) (nat_lit 4563402752) (nat_lit 58) (.node .leaf (nat_lit
  4563402768) (nat_lit 11) .leaf)) (nat_lit 4563472384) (nat_lit 27) (.node (.node .leaf (nat_lit
  4563542016) (nat_lit 27) .leaf) (nat_lit 4563542017) (nat_lit 27) (.node .leaf (nat_lit
  4563542018) (nat_lit 3) .leaf)))) (nat_lit 4563611648) (nat_lit 27) (.node (.node (.node (.node
  .leaf (nat_lit 4563611649) (nat_lit 27) .leaf) (nat_lit 4563611650) (nat_lit 3) (.node .leaf
  (nat_lit 4581228544) (nat_lit 43) .leaf)) (nat_lit 4599054336) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4831838208) (nat_lit 58) .leaf) (nat_lit 4831838224) (nat_lit 59) (.node .leaf (nat_lit
  4831842304) (nat_lit 58) .leaf))) (nat_lit 4831911936) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 4831981568) (nat_lit 27) .leaf) (nat_lit 4831981569) (nat_lit 27) (.node .leaf (nat_lit
  4831981570) (nat_lit 3) .leaf)) (nat_lit 4832886784) (nat_lit 58) (.node (.node .leaf (nat_lit
  4832890880) (nat_lit 58) .leaf) (nat_lit 4850712576) (nat_lit 43) (.node .leaf (nat_lit
  5100277760) (nat_lit 58) .leaf))))) (nat_lit 5100281856) (nat_lit 26) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 5101326336) (nat_lit 58) .leaf) (nat_lit 8589934592)
  (nat_lit 65) .leaf) (nat_lit 8589934608) (nat_lit 66) (.node .leaf (nat_lit 8590000128) (nat_lit
  66) .leaf)) (nat_lit 8590000144) (nat_lit 67) (.node (.node .leaf (nat_lit 8590065664) (nat_lit
  34) .leaf) (nat_lit 8590065680) (nat_lit 35) (.node .leaf (nat_lit 8590131200) (nat_lit 34)
  .leaf))) (nat_lit 8590131201) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 8590131216)
  (nat_lit 35) .leaf) (nat_lit 8590131456) (nat_lit 34) (.node .leaf (nat_lit 8590131457) (nat_lit
  35) .leaf)) (nat_lit 8590131458) (nat_lit 3) (.node (.node .leaf (nat_lit 8590135296) (nat_lit
  34) .leaf) (nat_lit 8590135297) (nat_lit 35) (.node .leaf (nat_lit 8590135298) (nat_lit 3)
  .leaf)))) (nat_lit 8590135552) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit
  8590135553) (nat_lit 35) .leaf) (nat_lit 8590135554) (nat_lit 3) (.node .leaf (nat_lit
  8590196992) (nat_lit 34) .leaf)) (nat_lit 8590196993) (nat_lit 35) (.node (.node .leaf (nat_lit
  8590197248) (nat_lit 18) .leaf) (nat_lit 8590197249) (nat_lit 19) (.node .leaf (nat_lit
  8590200832) (nat_lit 34) .leaf))) (nat_lit 8590200833) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 8590201088) (nat_lit 34) .leaf) (nat_lit 8590201089) (nat_lit 35) (.node .leaf (nat_lit
  8590201090) (nat_lit 3) .leaf)) (nat_lit 8590201344) (nat_lit 18) (.node (.node .leaf (nat_lit
  8590201345) (nat_lit 19) .leaf) (nat_lit 8590201346) (nat_lit 3) (.node .leaf (nat_lit
  8590204928) (nat_lit 26) .leaf)))))) (nat_lit 8590204929) (nat_lit 27) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 8590205184) (nat_lit 26) .leaf) (nat_lit 8590205185)
  (nat_lit 27) .leaf) (nat_lit 8590205186) (nat_lit 3) (.node .leaf (nat_lit 8590205440) (nat_lit
  18) .leaf)) (nat_lit 8590205441) (nat_lit 19) (.node (.node .leaf (nat_lit 8590205442) (nat_lit
  3) .leaf) (nat_lit 8606711808) (nat_lit 66) (.node .leaf (nat_lit 8606711824) (nat_lit 67)
  .leaf))) (nat_lit 8606777344) (nat_lit 66) (.node (.node (.node .leaf (nat_lit 8606777360)
  (nat_lit 67) .leaf) (nat_lit 8606843136) (nat_lit 35) (.node .leaf (nat_lit 8606908928) (nat_lit
  19) .leaf)) (nat_lit 8606908929) (nat_lit 19) (.node (.node .leaf (nat_lit 8606908930) (nat_lit
  3) .leaf) (nat_lit 8606913024) (nat_lit 19) (.node .leaf (nat_lit 8606913025) (nat_lit 19)
  .leaf)))) (nat_lit 8606913026) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  8606974721) (nat_lit 19) .leaf) (nat_lit 8606978816) (nat_lit 19) (.node .leaf (nat_lit
  8606978817) (nat_lit 19) .leaf)) (nat_lit 8606978818) (nat_lit 3) (.node (.node .leaf (nat_lit
  8623489024) (nat_lit 50) .leaf) (nat_lit 8623489040) (nat_lit 51) (.node .leaf (nat_lit
  8623554816) (nat_lit 51) .leaf))) (nat_lit 8623620608) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 8623686400) (nat_lit 19) .leaf) (nat_lit 8623686401) (nat_lit 19) (.node .leaf (nat_lit
  8623686402) (nat_lit 3) .leaf)) (nat_lit 8640266496) (nat_lit 50) (.node (.node .leaf (nat_lit
  8640332288) (nat_lit 19) .leaf) (nat_lit 8640398080) (nat_lit 19) (.node .leaf (nat_lit
  8641314816) (nat_lit 50) .leaf))))) (nat_lit 8641315072) (nat_lit 50) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 8641380864) (nat_lit 19) .leaf) (nat_lit 8858370048)
  (nat_lit 66) .leaf) (nat_lit 8858370064) (nat_lit 67) (.node .leaf (nat_lit 8858435584) (nat_lit
  66) .leaf)) (nat_lit 8858435600) (nat_lit 67) (.node (.node .leaf (nat_lit 8858505216) (nat_lit
  35) .leaf) (nat_lit 8858574848) (nat_lit 27) (.node .leaf (nat_lit 8858574849) (nat_lit 27)
  .leaf))) (nat_lit 8858574850) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 8858575104)
  (nat_lit 27) .leaf) (nat_lit 8858575105) (nat_lit 27) (.node .leaf (nat_lit 8858575106) (nat_lit
  3) .leaf)) (nat_lit 8858644481) (nat_lit 27) (.node (.node .leaf (nat_lit 8858644736) (nat_lit
  27) .leaf) (nat_lit 8858644737) (nat_lit 27) (.node .leaf (nat_lit 8858644738) (nat_lit 3)
  .leaf)))) (nat_lit 8875147264) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  8875212800) (nat_lit 66) .leaf) (nat_lit 8875282688) (nat_lit 35) (.node .leaf (nat_lit
  8892973056) (nat_lit 51) .leaf)) (nat_lit 8893038848) (nat_lit 51) (.node (.node .leaf (nat_lit
  8910799104) (nat_lit 43) .leaf) (nat_lit 9126805504) (nat_lit 58) (.node .leaf (nat_lit
  9126805520) (nat_lit 59) .leaf))) (nat_lit 9126875136) (nat_lit 59) (.node (.node (.node .leaf
  (nat_lit 9126944768) (nat_lit 27) .leaf) (nat_lit 9127014400) (nat_lit 27) (.node .leaf (nat_lit
  9127014401) (nat_lit 27) .leaf)) (nat_lit 9127014402) (nat_lit 3) (.node (.node .leaf (nat_lit
  9144631296) (nat_lit 59) .leaf) (nat_lit 9144700928) (nat_lit 59) (.node .leaf (nat_lit
  9162457088) (nat_lit 43) .leaf))))))) (nat_lit 9395245056) (nat_lit 58) (.node (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 9395314688) (nat_lit 27) .leaf) (nat_lit
  9395384320) (nat_lit 27) .leaf) (nat_lit 9396289536) (nat_lit 58) (.node .leaf (nat_lit
  9396293632) (nat_lit 58) .leaf)) (nat_lit 9396363264) (nat_lit 27) (.node (.node .leaf (nat_lit
  9414119424) (nat_lit 43) .leaf) (nat_lit 12884901888) (nat_lit 65) (.node .leaf (nat_lit
  12884967424) (nat_lit 66) .leaf))) (nat_lit 12884967440) (nat_lit 67) (.node (.node (.node .leaf
  (nat_lit 12885032960) (nat_lit 34) .leaf) (nat_lit 12885032976) (nat_lit 35) (.node .leaf
  (nat_lit 12885098496) (nat_lit 34) .leaf)) (nat_lit 12885098512) (nat_lit 35) (.node (.node
  .leaf (nat_lit 12885164288) (nat_lit 34) .leaf) (nat_lit 12885164289) (nat_lit 35) (.node .leaf
  (nat_lit 12885168128) (nat_lit 34) .leaf)))) (nat_lit 12885168129) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 12885168384) (nat_lit 34) .leaf) (nat_lit 12885168385) (nat_lit 35)
  (.node .leaf (nat_lit 12885168386) (nat_lit 3) .leaf)) (nat_lit 12901679104) (nat_lit 66) (.node
  (.node .leaf (nat_lit 12901744640) (nat_lit 66) .leaf) (nat_lit 12901744656) (nat_lit 67) (.node
  .leaf (nat_lit 12901810176) (nat_lit 34) .leaf))) (nat_lit 12901810192) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 12901875968) (nat_lit 35) .leaf) (nat_lit 12901941760) (nat_lit 19)
  (.node .leaf (nat_lit 12901941761) (nat_lit 19) .leaf)) (nat_lit 12901945856) (nat_lit 19)
  (.node (.node .leaf (nat_lit 12901945857) (nat_lit 19) .leaf) (nat_lit 12901945858) (nat_lit 3)
  (.node .leaf (nat_lit 12918456320) (nat_lit 50) .leaf))))) (nat_lit 12918521856) (nat_lit 50)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 12918521872) (nat_lit 51) .leaf)
  (nat_lit 12918587648) (nat_lit 35) .leaf) (nat_lit 12918653440) (nat_lit 19) (.node .leaf
  (nat_lit 12918719233) (nat_lit 19) .leaf)) (nat_lit 12918723328) (nat_lit 19) (.node (.node
  .leaf (nat_lit 12918723329) (nat_lit 19) .leaf) (nat_lit 12918723330) (nat_lit 3) (.node .leaf
  (nat_lit 12935233536) (nat_lit 50) .leaf))) (nat_lit 12935299328) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 12935365120) (nat_lit 19) .leaf) (nat_lit 12935430912) (nat_lit 19) (.node
  .leaf (nat_lit 13153337344) (nat_lit 66) .leaf)) (nat_lit 13153402880) (nat_lit 66) (.node
  (.node .leaf (nat_lit 13153402896) (nat_lit 67) .leaf) (nat_lit 13153468416) (nat_lit 34) (.node
  .leaf (nat_lit 13153468432) (nat_lit 35) .leaf)))) (nat_lit 13153538048) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 13153607680) (nat_lit 27) .leaf) (nat_lit 13153607681)
  (nat_lit 27) (.node .leaf (nat_lit 13153607936) (nat_lit 27) .leaf)) (nat_lit 13153607937)
  (nat_lit 27) (.node (.node .leaf (nat_lit 13153607938) (nat_lit 3) .leaf) (nat_lit 13170114560)
  (nat_lit 66) (.node .leaf (nat_lit 13170180096) (nat_lit 66) .leaf))) (nat_lit 13170180112)
  (nat_lit 67) (.node (.node (.node .leaf (nat_lit 13170245632) (nat_lit 34) .leaf) (nat_lit
  13170245648) (nat_lit 35) (.node .leaf (nat_lit 13170315520) (nat_lit 35) .leaf)) (nat_lit
  13170385408) (nat_lit 19) (.node (.node .leaf (nat_lit 13170385409) (nat_lit 19) .leaf) (nat_lit
  13170385410) (nat_lit 3) (.node .leaf (nat_lit 13186891776) (nat_lit 50) .leaf)))))) (nat_lit
  13186957312) (nat_lit 50) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  13187023104) (nat_lit 35) .leaf) (nat_lit 13187092992) (nat_lit 19) .leaf) (nat_lit 13204717568)
  (nat_lit 51) (.node .leaf (nat_lit 13204783360) (nat_lit 51) .leaf)) (nat_lit 13204849152)
  (nat_lit 19) (.node (.node .leaf (nat_lit 13421772800) (nat_lit 58) .leaf) (nat_lit 13421838336)
  (nat_lit 58) (.node .leaf (nat_lit 13421838352) (nat_lit 59) .leaf))) (nat_lit 13421907968)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 13421977600) (nat_lit 27) .leaf) (nat_lit
  13422047233) (nat_lit 27) (.node .leaf (nat_lit 13422047488) (nat_lit 27) .leaf)) (nat_lit
  13422047489) (nat_lit 27) (.node (.node .leaf (nat_lit 13422047490) (nat_lit 3) .leaf) (nat_lit
  13438550016) (nat_lit 58) (.node .leaf (nat_lit 13438615552) (nat_lit 58) .leaf)))) (nat_lit
  13438685184) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 13438755072) (nat_lit 27)
  .leaf) (nat_lit 13456375808) (nat_lit 51) (.node .leaf (nat_lit 13456441344) (nat_lit 51)
  .leaf)) (nat_lit 13456511232) (nat_lit 35) (.node (.node .leaf (nat_lit 13474201600) (nat_lit
  43) .leaf) (nat_lit 13474267392) (nat_lit 43) (.node .leaf (nat_lit 13690208256) (nat_lit 58)
  .leaf))) (nat_lit 13690277888) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 13690347520)
  (nat_lit 27) .leaf) (nat_lit 13690417152) (nat_lit 27) (.node .leaf (nat_lit 13708034048)
  (nat_lit 59) .leaf)) (nat_lit 13708103680) (nat_lit 59) (.node (.node .leaf (nat_lit
  13708173312) (nat_lit 27) .leaf) (nat_lit 13725859840) (nat_lit 43) (.node .leaf (nat_lit
  13725929472) (nat_lit 43) .leaf))))) (nat_lit 17465147392) (nat_lit 66) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17465212928) (nat_lit 34) .leaf) (nat_lit 17465278464) (nat_lit 34)
  (.node .leaf (nat_lit 17465348352) (nat_lit 35) .leaf)) (nat_lit 17481924608) (nat_lit 50)
  (.node (.node .leaf (nat_lit 17481990144) (nat_lit 34) .leaf) (nat_lit 17482055936) (nat_lit 35)
  (.node .leaf (nat_lit 17482125824) (nat_lit 19) .leaf))) (nat_lit 17498701824) (nat_lit 50)
  (.node (.node (.node .leaf (nat_lit 17498767616) (nat_lit 35) .leaf) (nat_lit 17498833408)
  (nat_lit 19) (.node .leaf (nat_lit 17498903296) (nat_lit 19) .leaf)) (nat_lit 17733582848)
  (nat_lit 58) (.node (.node .leaf (nat_lit 17733648384) (nat_lit 34) .leaf) (nat_lit 17733718016)
  (nat_lit 35) (.node .leaf (nat_lit 17733787904) (nat_lit 27) .leaf)))) (nat_lit 17750360064)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 17750425600) (nat_lit 34) .leaf)
  (nat_lit 17750495488) (nat_lit 35) (.node .leaf (nat_lit 17750565376) (nat_lit 19) .leaf))
  (nat_lit 17768185856) (nat_lit 51) (.node (.node .leaf (nat_lit 17768251648) (nat_lit 35) .leaf)
  (nat_lit 17768321536) (nat_lit 19) (.node .leaf (nat_lit 18002018304) (nat_lit 58) .leaf)))
  (nat_lit 18002087936) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 18002157568) (nat_lit 27)
  .leaf) (nat_lit 18002227456) (nat_lit 27) (.node .leaf (nat_lit 18019844096) (nat_lit 51)
  .leaf)) (nat_lit 18019913728) (nat_lit 35) (.node (.node .leaf (nat_lit 18019983616) (nat_lit
  27) .leaf) (nat_lit 18037669888) (nat_lit 43) (.node .leaf (nat_lit 18037739776) (nat_lit 35)
  .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ16 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1208925819614633469739040)
  (nat_lit 43) .leaf) (nat_lit 1208925819614633469808913) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614633469808914) (nat_lit 43) .leaf)) (nat_lit 1208925819614633469878786) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614633469878787) (nat_lit 43) .leaf) (nat_lit
  1208925819614633469878788) (nat_lit 43) .leaf)) (nat_lit 1208925819614633486516480) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614633486516496) (nat_lit 43) .leaf) (nat_lit
  1208925819614633486582272) (nat_lit 43) .leaf) (nat_lit 1208925819614633486586368) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614633486586369) (nat_lit 43) .leaf) (nat_lit
  1208925819614633486586370) (nat_lit 43) .leaf))) (nat_lit 1208925819614633503293952) (nat_lit
  43) (.node (.node (.node (.node .leaf (nat_lit 1208925819614633503359744) (nat_lit 43) .leaf)
  (nat_lit 1208925819614633504276736) (nat_lit 42) .leaf) (nat_lit 1208925819614633504342528)
  (nat_lit 43) (.node (.node .leaf (nat_lit 1208925819614633521054208) (nat_lit 42) .leaf)
  (nat_lit 1208925819614633521120000) (nat_lit 43) .leaf)) (nat_lit 1208925819614633522102784)
  (nat_lit 42) (.node (.node (.node .leaf (nat_lit 1208925819614633738178576) (nat_lit 43) .leaf)
  (nat_lit 1208925819614633738248449) (nat_lit 43) .leaf) (nat_lit 1208925819614633738248450)
  (nat_lit 43) (.node (.node .leaf (nat_lit 1208925819614633755934720) (nat_lit 43) .leaf)
  (nat_lit 1208925819614633756004608) (nat_lit 43) .leaf)))) (nat_lit 1208925819614633773760768)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614637764841744)
  (nat_lit 43) .leaf) (nat_lit 1208925819614637764911617) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614637764911618) (nat_lit 43) .leaf)) (nat_lit 1208925819614637781549328) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614637781619200) (nat_lit 43) .leaf) (nat_lit
  1208925819614637781619201) (nat_lit 43) .leaf)) (nat_lit 1208925819614637781619202) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614637781689089) (nat_lit 43) .leaf) (nat_lit
  1208925819614637781689090) (nat_lit 43) .leaf) (nat_lit 1208925819614637798261008) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614637798326784) (nat_lit 43) .leaf) (nat_lit
  1208925819614637798396672) (nat_lit 43) .leaf))) (nat_lit 1208925819614637798396673) (nat_lit
  43) (.node (.node (.node (.node .leaf (nat_lit 1208925819614637798396674) (nat_lit 43) .leaf)
  (nat_lit 1208925819614637816087040) (nat_lit 43) .leaf) (nat_lit 1208925819614637816152832)
  (nat_lit 43) (.node (.node .leaf (nat_lit 1208925819614638033211408) (nat_lit 43) .leaf)
  (nat_lit 1208925819614638033281280) (nat_lit 43) .leaf)) (nat_lit 1208925819614638033281281)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 1208925819614638033281282) (nat_lit 43) .leaf)
  (nat_lit 1208925819614638033351169) (nat_lit 43) .leaf) (nat_lit 1208925819614638033351170)
  (nat_lit 43) (.node (.node .leaf (nat_lit 1208925819614638049918992) (nat_lit 43) .leaf)
  (nat_lit 1208925819614638049988864) (nat_lit 43) .leaf))))) (nat_lit 1208925819614638049988880)
  (nat_lit 43) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614638050058752)
  (nat_lit 43) .leaf) (nat_lit 1208925819614638050058753) (nat_lit 43) (.node .leaf (nat_lit
  1208925819614638050058754) (nat_lit 43) .leaf)) (nat_lit 1208925819614638067745024) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614638067814912) (nat_lit 43) .leaf) (nat_lit
  1208925819614638085571072) (nat_lit 43) .leaf)) (nat_lit 1208925819614638301581328) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1208925819614638301650944) (nat_lit 43) .leaf) (nat_lit
  1208925819614638301720832) (nat_lit 43) .leaf) (nat_lit 1208925819614638301720833) (nat_lit 43)
  (.node (.node .leaf (nat_lit 1208925819614638301720834) (nat_lit 43) .leaf) (nat_lit
  1208925819614638319407104) (nat_lit 43) .leaf))) (nat_lit 1208925819614638319476992) (nat_lit
  43) (.node (.node (.node (.node .leaf (nat_lit 1208925819614638337233152) (nat_lit 43) .leaf)
  (nat_lit 1208925819614642345021712) (nat_lit 43) .leaf) (nat_lit 1208925819614642345091584)
  (nat_lit 43) (.node (.node .leaf (nat_lit 1208925819614642345091585) (nat_lit 43) .leaf)
  (nat_lit 1208925819614642345091586) (nat_lit 43) .leaf)) (nat_lit 1208925819614642361729296)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 1208925819614642361799168) (nat_lit 43) .leaf)
  (nat_lit 1208925819614642361869056) (nat_lit 43) .leaf) (nat_lit 1208925819614642361869057)
  (nat_lit 43) (.node (.node .leaf (nat_lit 1208925819614642361869058) (nat_lit 43) .leaf)
  (nat_lit 1208925819614642379555328) (nat_lit 43) .leaf)))) (nat_lit 1208925819614642379625216)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614642613391376)
  (nat_lit 43) .leaf) (nat_lit 1208925819614642613461248) (nat_lit 43) .leaf) (nat_lit
  1208925819614642613531136) (nat_lit 43) (.node (.node .leaf (nat_lit 1208925819614642613531137)
  (nat_lit 43) .leaf) (nat_lit 1208925819614642613531138) (nat_lit 43) .leaf)) (nat_lit
  1208925819614642631217408) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  1208925819614642631287296) (nat_lit 43) .leaf) (nat_lit 1208925819614642649043456) (nat_lit 43)
  .leaf) (nat_lit 1208925819614642882879488) (nat_lit 43) (.node (.node .leaf (nat_lit
  1208925819614642882949376) (nat_lit 43) .leaf) (nat_lit 1208925819614642900705536) (nat_lit 43)
  .leaf))) (nat_lit 1208925819614646925271552) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 1208925819614646943027712) (nat_lit 43) .leaf) (nat_lit 1208925819614646943097600)
  (nat_lit 43) .leaf) (nat_lit 1208925819614647194689792) (nat_lit 43) (.node (.node .leaf
  (nat_lit 1208925819614647194759680) (nat_lit 43) .leaf) (nat_lit 1208925819614647212515840)
  (nat_lit 43) .leaf)) (nat_lit 2417851639229267260347136) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 2417851639229271805993488) (nat_lit 43) .leaf) (nat_lit 2417851639229271806063361)
  (nat_lit 43) .leaf) (nat_lit 2417851639229271806063362) (nat_lit 43) (.node (.node .leaf
  (nat_lit 2417851639229271823819520) (nat_lit 43) .leaf) (nat_lit 2417851639229276387291904)
  (nat_lit 43) .leaf))))))
theorem hP16 : tP16.all (stepPk (nat_lit 614891469123651720) (nat_lit 1023) As16 tP16) = true :=
  by decide +kernel
theorem hQ16 : tQ16.all (stepQk (nat_lit 614891469123651720) (nat_lit 8947848) (nat_lit 60) Et16
  tP16 tQ16) = true :=
  by decide +kernel
theorem class16 : PoleClass 3 5 A16 E16 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V16 (nat_lit 60) tP16 tQ16 p l :=
  poleClass_of_checks F16 (As := As16) (nz := (nat_lit 1023)) (Es := Es16)
    (Et := Et16) (C := C16) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP16 hQ16 (by decide +kernel)
theorem codes16 : codesOk 3 5 (nat_lit 22) A16 E16 tE16 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 16. -/
def tL16 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) (.node .leaf (nat_lit 69907) (nat_lit 3) .leaf)) (nat_lit 69921) (nat_lit 3)
  (.node (.node .leaf (nat_lit 69922) (nat_lit 3) .leaf) (nat_lit 69937) (nat_lit 3) .leaf))
  (nat_lit 70161) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 70162) (nat_lit 3) .leaf)
  (nat_lit 70177) (nat_lit 3) (.node .leaf (nat_lit 70178) (nat_lit 3) .leaf)) (nat_lit 70417)
  (nat_lit 1) (.node (.node .leaf (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit 74002) (nat_lit 3)
  .leaf))) (nat_lit 74003) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 74017) (nat_lit
  3) .leaf) (nat_lit 74018) (nat_lit 3) (.node .leaf (nat_lit 74257) (nat_lit 1) .leaf)) (nat_lit
  74258) (nat_lit 2) (.node (.node .leaf (nat_lit 78097) (nat_lit 2) .leaf) (nat_lit 78098)
  (nat_lit 2) .leaf)) (nat_lit 135441) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 135442)
  (nat_lit 3) .leaf) (nat_lit 135443) (nat_lit 3) (.node .leaf (nat_lit 135457) (nat_lit 3)
  .leaf)) (nat_lit 135458) (nat_lit 3) (.node (.node .leaf (nat_lit 135697) (nat_lit 1) .leaf)
  (nat_lit 135698) (nat_lit 2) .leaf)))) (nat_lit 139537) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 200977) (nat_lit 2) .leaf) (nat_lit 1118481) (nat_lit 3) (.node .leaf
  (nat_lit 1118482) (nat_lit 3) .leaf)) (nat_lit 1118483) (nat_lit 3) (.node (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf) (nat_lit 1118498) (nat_lit 3) .leaf)) (nat_lit 1118513) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3)
  (.node .leaf (nat_lit 1118753) (nat_lit 3) .leaf)) (nat_lit 1118993) (nat_lit 3) (.node (.node
  .leaf (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit 1122578) (nat_lit 3) .leaf))) (nat_lit
  1122593) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1122833) (nat_lit 3) .leaf)
  (nat_lit 1126673) (nat_lit 3) (.node .leaf (nat_lit 1184017) (nat_lit 3) .leaf)) (nat_lit
  1184018) (nat_lit 3) (.node (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf) (nat_lit 1184273)
  (nat_lit 3) .leaf)) (nat_lit 1188113) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2167057)
  (nat_lit 3) .leaf) (nat_lit 2167058) (nat_lit 3) (.node .leaf (nat_lit 2167073) (nat_lit 3)
  .leaf)) (nat_lit 2167313) (nat_lit 3) (.node (.node .leaf (nat_lit 2171153) (nat_lit 3) .leaf)
  (nat_lit 2175249) (nat_lit 3) .leaf)))))
theorem labs16 : tL16.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V16
  (nat_lit 60) tP16 tQ16 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 16 with their checks. -/
noncomputable def cert16 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 22), A16, E16, tE16, tL16, _, class16, codes16, labs16⟩

/-- The orders for the states without numerators. -/
def tP17 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9)
  (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit
  33) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 256)
  (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node (.node .leaf (nat_lit 258) (nat_lit 2)
  .leaf) (nat_lit 512) (nat_lit 17) .leaf))) (nat_lit 513) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 514) (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097)
  (nat_lit 2) (.node (.node .leaf (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 8192) (nat_lit 25)
  .leaf)) (nat_lit 8193) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf)
  (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) (.node (.node .leaf (nat_lit
  65538) (nat_lit 2) .leaf) (nat_lit 65539) (nat_lit 2) .leaf)))) (nat_lit 65552) (nat_lit 10)
  (.node (.node (.node (.node (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf) (nat_lit 65554)
  (nat_lit 3) .leaf) (nat_lit 65555) (nat_lit 3) (.node (.node .leaf (nat_lit 65568) (nat_lit 10)
  .leaf) (nat_lit 65569) (nat_lit 11) .leaf)) (nat_lit 65570) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 65571) (nat_lit 3) .leaf) (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 65793)
  (nat_lit 3) (.node (.node .leaf (nat_lit 65794) (nat_lit 3) .leaf) (nat_lit 65795) (nat_lit 3)
  .leaf))) (nat_lit 66048) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 66049) (nat_lit
  19) .leaf) (nat_lit 66050) (nat_lit 3) .leaf) (nat_lit 66051) (nat_lit 3) (.node (.node .leaf
  (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 69633) (nat_lit 3) .leaf)) (nat_lit 69634) (nat_lit
  3) (.node (.node (.node .leaf (nat_lit 69635) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit 26)
  .leaf) (nat_lit 73729) (nat_lit 27) (.node (.node .leaf (nat_lit 73730) (nat_lit 3) .leaf)
  (nat_lit 73731) (nat_lit 3) .leaf))))) (nat_lit 131072) (nat_lit 33) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 131073) (nat_lit 34) .leaf) (nat_lit 131074) (nat_lit 2) (.node
  .leaf (nat_lit 131088) (nat_lit 34) .leaf)) (nat_lit 131089) (nat_lit 35) (.node (.node .leaf
  (nat_lit 131090) (nat_lit 3) .leaf) (nat_lit 131091) (nat_lit 3) .leaf)) (nat_lit 131104)
  (nat_lit 10) (.node (.node (.node .leaf (nat_lit 131105) (nat_lit 11) .leaf) (nat_lit 131106)
  (nat_lit 3) .leaf) (nat_lit 131107) (nat_lit 3) (.node (.node .leaf (nat_lit 131108) (nat_lit 3)
  .leaf) (nat_lit 131328) (nat_lit 34) .leaf))) (nat_lit 131329) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 131330) (nat_lit 3) .leaf) (nat_lit 131331) (nat_lit 3) .leaf) (nat_lit
  131344) (nat_lit 34) (.node (.node .leaf (nat_lit 131345) (nat_lit 35) .leaf) (nat_lit 131346)
  (nat_lit 3) .leaf)) (nat_lit 131347) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 131348)
  (nat_lit 3) .leaf) (nat_lit 131584) (nat_lit 18) .leaf) (nat_lit 131585) (nat_lit 19) (.node
  (.node .leaf (nat_lit 131586) (nat_lit 3) .leaf) (nat_lit 131587) (nat_lit 3) .leaf)))) (nat_lit
  131588) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 135168) (nat_lit 34)
  .leaf) (nat_lit 135169) (nat_lit 35) .leaf) (nat_lit 135170) (nat_lit 3) (.node (.node .leaf
  (nat_lit 135171) (nat_lit 3) .leaf) (nat_lit 135184) (nat_lit 34) .leaf)) (nat_lit 135185)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 135186) (nat_lit 3) .leaf) (nat_lit 135187)
  (nat_lit 3) .leaf) (nat_lit 135188) (nat_lit 3) (.node (.node .leaf (nat_lit 135424) (nat_lit
  34) .leaf) (nat_lit 135425) (nat_lit 35) .leaf))) (nat_lit 135426) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 135427) (nat_lit 3) .leaf) (nat_lit 135428) (nat_lit 3) .leaf)
  (nat_lit 135441) (nat_lit 35) (.node (.node .leaf (nat_lit 135442) (nat_lit 3) .leaf) (nat_lit
  135443) (nat_lit 3) .leaf)) (nat_lit 135444) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  139264) (nat_lit 26) .leaf) (nat_lit 139265) (nat_lit 27) .leaf) (nat_lit 139266) (nat_lit 3)
  (.node (.node .leaf (nat_lit 139267) (nat_lit 3) .leaf) (nat_lit 139268) (nat_lit 3) .leaf))))))
  (nat_lit 196624) (nat_lit 34) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  196625) (nat_lit 35) .leaf) (nat_lit 196641) (nat_lit 11) (.node .leaf (nat_lit 196642) (nat_lit
  3) .leaf)) (nat_lit 196864) (nat_lit 34) (.node (.node .leaf (nat_lit 196865) (nat_lit 35)
  .leaf) (nat_lit 196880) (nat_lit 34) .leaf)) (nat_lit 196881) (nat_lit 35) (.node (.node (.node
  .leaf (nat_lit 196882) (nat_lit 3) .leaf) (nat_lit 196897) (nat_lit 11) .leaf) (nat_lit 196898)
  (nat_lit 3) (.node (.node .leaf (nat_lit 196899) (nat_lit 3) .leaf) (nat_lit 197121) (nat_lit
  19) .leaf))) (nat_lit 197122) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 197137)
  (nat_lit 19) .leaf) (nat_lit 197138) (nat_lit 3) .leaf) (nat_lit 197139) (nat_lit 3) (.node
  (.node .leaf (nat_lit 200704) (nat_lit 34) .leaf) (nat_lit 200705) (nat_lit 35) .leaf)) (nat_lit
  200720) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 200721) (nat_lit 35) .leaf) (nat_lit
  200722) (nat_lit 3) .leaf) (nat_lit 200737) (nat_lit 11) (.node (.node .leaf (nat_lit 200738)
  (nat_lit 3) .leaf) (nat_lit 200739) (nat_lit 3) .leaf)))) (nat_lit 200960) (nat_lit 34) (.node
  (.node (.node (.node (.node .leaf (nat_lit 200961) (nat_lit 35) .leaf) (nat_lit 200962) (nat_lit
  3) .leaf) (nat_lit 200976) (nat_lit 34) (.node (.node .leaf (nat_lit 200977) (nat_lit 35) .leaf)
  (nat_lit 200978) (nat_lit 3) .leaf)) (nat_lit 200979) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 200992) (nat_lit 10) .leaf) (nat_lit 200993) (nat_lit 11) .leaf) (nat_lit 200994)
  (nat_lit 3) (.node (.node .leaf (nat_lit 200995) (nat_lit 3) .leaf) (nat_lit 200996) (nat_lit 3)
  .leaf))) (nat_lit 201217) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 201218)
  (nat_lit 3) .leaf) (nat_lit 201219) (nat_lit 3) .leaf) (nat_lit 201232) (nat_lit 18) (.node
  (.node .leaf (nat_lit 201233) (nat_lit 19) .leaf) (nat_lit 201234) (nat_lit 3) .leaf)) (nat_lit
  201235) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 201236) (nat_lit 3) .leaf) (nat_lit
  204801) (nat_lit 27) .leaf) (nat_lit 204802) (nat_lit 3) (.node (.node .leaf (nat_lit 204817)
  (nat_lit 27) .leaf) (nat_lit 204818) (nat_lit 3) .leaf))))) (nat_lit 204819) (nat_lit 3) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 205057) (nat_lit 27) .leaf) (nat_lit 205058)
  (nat_lit 3) .leaf) (nat_lit 205059) (nat_lit 3) (.node (.node .leaf (nat_lit 205072) (nat_lit
  26) .leaf) (nat_lit 205073) (nat_lit 27) .leaf)) (nat_lit 205074) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 205075) (nat_lit 3) .leaf) (nat_lit 205076) (nat_lit 3) .leaf) (nat_lit
  1048576) (nat_lit 41) (.node (.node .leaf (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit
  1048608) (nat_lit 10) .leaf))) (nat_lit 1048832) (nat_lit 18) (.node (.node (.node (.node .leaf
  (nat_lit 1049088) (nat_lit 18) .leaf) (nat_lit 1052672) (nat_lit 26) .leaf) (nat_lit 1114112)
  (nat_lit 34) (.node (.node .leaf (nat_lit 1114128) (nat_lit 11) .leaf) (nat_lit 1114144)
  (nat_lit 11) .leaf)) (nat_lit 1114368) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 1114624)
  (nat_lit 19) .leaf) (nat_lit 1118208) (nat_lit 27) .leaf) (nat_lit 1122304) (nat_lit 27) (.node
  (.node .leaf (nat_lit 1179648) (nat_lit 34) .leaf) (nat_lit 1179664) (nat_lit 35) .leaf))))
  (nat_lit 1179680) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 1179904)
  (nat_lit 35) .leaf) (nat_lit 1179920) (nat_lit 35) .leaf) (nat_lit 1180160) (nat_lit 19) (.node
  (.node .leaf (nat_lit 1183744) (nat_lit 35) .leaf) (nat_lit 1183760) (nat_lit 35) .leaf))
  (nat_lit 1184000) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 1184016) (nat_lit 35) .leaf)
  (nat_lit 1187840) (nat_lit 27) .leaf) (nat_lit 1249552) (nat_lit 35) (.node (.node .leaf
  (nat_lit 1249568) (nat_lit 11) .leaf) (nat_lit 1249808) (nat_lit 19) .leaf))) (nat_lit 1253648)
  (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit
  2097168) (nat_lit 42) .leaf) (nat_lit 2097408) (nat_lit 42) (.node (.node .leaf (nat_lit
  2101248) (nat_lit 42) .leaf) (nat_lit 2162688) (nat_lit 42) .leaf)) (nat_lit 2162704) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 2162944) (nat_lit 43) .leaf) (nat_lit 2166784) (nat_lit
  43) .leaf) (nat_lit 2228496) (nat_lit 35) (.node (.node .leaf (nat_lit 2232336) (nat_lit 35)
  .leaf) (nat_lit 2232576) (nat_lit 35) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ17 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  295147905179352961297) (nat_lit 43)
  .leaf) (nat_lit 295147905179352961537) (nat_lit 43) .leaf) (nat_lit 295147905179352965377)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179353031202) (nat_lit 43) .leaf) (nat_lit
  295147905179353031203) (nat_lit 43) .leaf)) (nat_lit 295147905179353031204) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179353939984) (nat_lit 42) .leaf) (nat_lit
  295147905179353939985) (nat_lit 43) .leaf) (nat_lit 295147905179353940224) (nat_lit 42) (.node
  (.node .leaf (nat_lit 295147905179353940225) (nat_lit 43) .leaf) (nat_lit 295147905179353940480)
  (nat_lit 42) .leaf))) (nat_lit 295147905179353940481) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 295147905179353944064) (nat_lit 42) .leaf) (nat_lit 295147905179353944065)
  (nat_lit 43) .leaf) (nat_lit 295147905179353944320) (nat_lit 42) (.node (.node .leaf (nat_lit
  295147905179353944321) (nat_lit 43) .leaf) (nat_lit 295147905179353948160) (nat_lit 42) .leaf))
  (nat_lit 295147905179353948161) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  295147905179354009872) (nat_lit 42) .leaf) (nat_lit 295147905179354009873) (nat_lit 43) .leaf)
  (nat_lit 295147905179354009889) (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179354009890)
  (nat_lit 43) .leaf) (nat_lit 295147905179354010112) (nat_lit 43) .leaf)))) (nat_lit
  295147905179354010113) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  295147905179354010129) (nat_lit 43) .leaf) (nat_lit 295147905179354010130) (nat_lit 43) .leaf)
  (nat_lit 295147905179354013952) (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179354013953)
  (nat_lit 43) .leaf) (nat_lit 295147905179354013969) (nat_lit 43) .leaf)) (nat_lit
  295147905179354079777) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 295147905179354079778)
  (nat_lit 43) .leaf) (nat_lit 295147905179354923008) (nat_lit 41) .leaf) (nat_lit
  295147905179354923264) (nat_lit 42) (.node (.node .leaf (nat_lit 295147905179354927104) (nat_lit
  42) .leaf) (nat_lit 295147905179354988576) (nat_lit 43) .leaf))) (nat_lit 295147905179354988800)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 295147905179354988816) (nat_lit 43)
  .leaf) (nat_lit 295147905179354989056) (nat_lit 43) .leaf) (nat_lit 295147905179354992640)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179354992656) (nat_lit 43) .leaf) (nat_lit
  295147905179354992896) (nat_lit 43) .leaf)) (nat_lit 295147905179355058464) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179355058704) (nat_lit 43) .leaf) (nat_lit
  295147905179355062544) (nat_lit 43) .leaf) (nat_lit 295147905179355128352) (nat_lit 43) (.node
  .leaf (nat_lit 590295810358707888657) (nat_lit 43) .leaf)))))
theorem hP17 : tP17.all (stepPk (nat_lit 150119987579016) (nat_lit 127) As17 tP17) = true :=
  by decide +kernel
theorem hQ17 : tQ17.all (stepQk (nat_lit 150119987579016) (nat_lit 8947848) (nat_lit 48) Et17 tP17
  tQ17) = true :=
  by decide +kernel
theorem class17 : PoleClass 3 5 A17 E17 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V17 (nat_lit 48) tP17 tQ17 p l :=
  poleClass_of_checks F17 (As := As17) (nz := (nat_lit 127)) (Es := Es17)
    (Et := Et17) (C := C17) (mk := (nat_lit 1320132594054227298993419328685073400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP17 hQ17 (by decide +kernel)
theorem codes17 : codesOk 3 5 (nat_lit 23) A17 E17 tE17 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 17. -/
def tL17 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node (.node .leaf (nat_lit 69921)
  (nat_lit 3) .leaf) (nat_lit 69922) (nat_lit 3) .leaf)) (nat_lit 69937) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit 70162) (nat_lit 3) .leaf) (nat_lit
  70177) (nat_lit 3) (.node (.node .leaf (nat_lit 70417) (nat_lit 2) .leaf) (nat_lit 74001)
  (nat_lit 3) .leaf))) (nat_lit 74002) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  74017) (nat_lit 3) .leaf) (nat_lit 74257) (nat_lit 1) .leaf) (nat_lit 78097) (nat_lit 2) (.node
  (.node .leaf (nat_lit 78113) (nat_lit 2) .leaf) (nat_lit 135441) (nat_lit 3) .leaf)) (nat_lit
  135442) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 135457) (nat_lit 3) .leaf) (nat_lit
  135697) (nat_lit 1) .leaf) (nat_lit 139537) (nat_lit 1) (.node .leaf (nat_lit 139553) (nat_lit
  1) .leaf)))) (nat_lit 1118481) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3)
  (.node (.node .leaf (nat_lit 1118498) (nat_lit 3) .leaf) (nat_lit 1118513) (nat_lit 3) .leaf))
  (nat_lit 1118737) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1118738) (nat_lit 3) .leaf)
  (nat_lit 1118753) (nat_lit 3) .leaf) (nat_lit 1118993) (nat_lit 3) (.node .leaf (nat_lit
  1122577) (nat_lit 3) .leaf))) (nat_lit 1122578) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 1122593) (nat_lit 3) .leaf) (nat_lit 1122833) (nat_lit 3) .leaf) (nat_lit 1126673)
  (nat_lit 3) (.node (.node .leaf (nat_lit 1126689) (nat_lit 3) .leaf) (nat_lit 1184017) (nat_lit
  3) .leaf)) (nat_lit 1184033) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1184273) (nat_lit
  3) .leaf) (nat_lit 1188113) (nat_lit 3) .leaf) (nat_lit 1188129) (nat_lit 3) (.node .leaf
  (nat_lit 2236705) (nat_lit 3) .leaf)))))
theorem labs17 : tL17.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V17
  (nat_lit 48) tP17 tQ17 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 17 with their checks. -/
noncomputable def cert17 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 23), A17, E17, tE17, tL17, _, class17, codes17, labs17⟩

/-- The orders for the states without numerators. -/
def tP18 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3) (nat_lit 1)
  .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf)
  (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) (.node .leaf (nat_lit 256) (nat_lit 17)
  .leaf))) (nat_lit 4096) (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 4097) (nat_lit
  2) .leaf) (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 4112) (nat_lit 10) (.node .leaf (nat_lit
  4128) (nat_lit 10) .leaf)) (nat_lit 4352) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 8192)
  (nat_lit 25) .leaf) (nat_lit 8193) (nat_lit 26) .leaf) (nat_lit 8194) (nat_lit 2) (.node .leaf
  (nat_lit 8208) (nat_lit 26) .leaf)))) (nat_lit 8448) (nat_lit 26) (.node (.node (.node (.node
  (.node .leaf (nat_lit 8704) (nat_lit 18) .leaf) (nat_lit 12288) (nat_lit 25) .leaf) (nat_lit
  12544) (nat_lit 26) (.node .leaf (nat_lit 12800) (nat_lit 18) .leaf)) (nat_lit 16640) (nat_lit
  26) (.node (.node (.node .leaf (nat_lit 16896) (nat_lit 18) .leaf) (nat_lit 65536) (nat_lit 33)
  .leaf) (nat_lit 65537) (nat_lit 2) (.node .leaf (nat_lit 65538) (nat_lit 2) .leaf))) (nat_lit
  65552) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf)
  (nat_lit 70144) (nat_lit 18) .leaf) (nat_lit 131072) (nat_lit 33) (.node .leaf (nat_lit 131328)
  (nat_lit 34) .leaf)) (nat_lit 131584) (nat_lit 18) (.node (.node .leaf (nat_lit 196864) (nat_lit
  34) .leaf) (nat_lit 1048576) (nat_lit 41) (.node .leaf (nat_lit 1048577) (nat_lit 2) .leaf)))))
  (nat_lit 1048578) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1048592)
  (nat_lit 10) .leaf) (nat_lit 1048593) (nat_lit 3) .leaf) (nat_lit 1048608) (nat_lit 10) (.node
  .leaf (nat_lit 1052672) (nat_lit 26) .leaf)) (nat_lit 1052673) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 1052674) (nat_lit 3) .leaf) (nat_lit 1052688) (nat_lit 11) .leaf) (nat_lit
  1052704) (nat_lit 11) (.node .leaf (nat_lit 1056768) (nat_lit 26) .leaf))) (nat_lit 1056769)
  (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 1056770) (nat_lit 3) .leaf) (nat_lit
  1056784) (nat_lit 27) .leaf) (nat_lit 1057024) (nat_lit 26) (.node .leaf (nat_lit 1060864)
  (nat_lit 26) .leaf)) (nat_lit 1060865) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1060880)
  (nat_lit 27) .leaf) (nat_lit 1061120) (nat_lit 26) .leaf) (nat_lit 1061376) (nat_lit 18) (.node
  .leaf (nat_lit 1065216) (nat_lit 26) .leaf)))) (nat_lit 1065472) (nat_lit 18) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1065728) (nat_lit 18) .leaf) (nat_lit 1114112) (nat_lit 34)
  .leaf) (nat_lit 1114113) (nat_lit 3) (.node .leaf (nat_lit 1114114) (nat_lit 3) .leaf)) (nat_lit
  1114128) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 1118464) (nat_lit 19) .leaf) (nat_lit
  1122816) (nat_lit 19) .leaf) (nat_lit 1127168) (nat_lit 19) (.node .leaf (nat_lit 1179648)
  (nat_lit 34) .leaf))) (nat_lit 1179649) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  1179664) (nat_lit 35) .leaf) (nat_lit 1179904) (nat_lit 34) .leaf) (nat_lit 1184256) (nat_lit
  19) (.node .leaf (nat_lit 1188608) (nat_lit 19) .leaf)) (nat_lit 1245440) (nat_lit 34) (.node
  (.node .leaf (nat_lit 1245696) (nat_lit 18) .leaf) (nat_lit 2097152) (nat_lit 41) (.node .leaf
  (nat_lit 2097153) (nat_lit 42) .leaf)))))) (nat_lit 2097154) (nat_lit 2) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 2097168) (nat_lit 42) .leaf) (nat_lit 2101248)
  (nat_lit 42) .leaf) (nat_lit 2101249) (nat_lit 43) (.node .leaf (nat_lit 2101250) (nat_lit 3)
  .leaf)) (nat_lit 2101264) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 2105344) (nat_lit 26)
  .leaf) (nat_lit 2105345) (nat_lit 27) .leaf) (nat_lit 2105346) (nat_lit 3) (.node .leaf (nat_lit
  2105360) (nat_lit 27) .leaf))) (nat_lit 2109440) (nat_lit 26) (.node (.node (.node (.node .leaf
  (nat_lit 2109441) (nat_lit 27) .leaf) (nat_lit 2109456) (nat_lit 27) .leaf) (nat_lit 2109696)
  (nat_lit 26) (.node .leaf (nat_lit 2113792) (nat_lit 26) .leaf)) (nat_lit 2114048) (nat_lit 18)
  (.node (.node (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf) (nat_lit 2162689) (nat_lit 43)
  .leaf) (nat_lit 2162690) (nat_lit 3) (.node .leaf (nat_lit 2162704) (nat_lit 43) .leaf))))
  (nat_lit 2166784) (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit 2166785)
  (nat_lit 43) .leaf) (nat_lit 2166800) (nat_lit 43) .leaf) (nat_lit 2171136) (nat_lit 27) (.node
  .leaf (nat_lit 2175488) (nat_lit 19) .leaf)) (nat_lit 2179840) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 2228224) (nat_lit 34) .leaf) (nat_lit 2228225) (nat_lit 35) .leaf) (nat_lit
  2228240) (nat_lit 35) (.node .leaf (nat_lit 2232576) (nat_lit 35) .leaf))) (nat_lit 2236928)
  (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 2241280) (nat_lit 19) .leaf) (nat_lit
  2294016) (nat_lit 34) .leaf) (nat_lit 2298368) (nat_lit 19) (.node .leaf (nat_lit 2302720)
  (nat_lit 19) .leaf)) (nat_lit 3145728) (nat_lit 41) (.node (.node .leaf (nat_lit 3149824)
  (nat_lit 42) .leaf) (nat_lit 3149825) (nat_lit 43) (.node .leaf (nat_lit 3149840) (nat_lit 43)
  .leaf))))) (nat_lit 3153920) (nat_lit 26) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 3153921) (nat_lit 27) .leaf) (nat_lit 3153936) (nat_lit 27) .leaf) (nat_lit 3158016)
  (nat_lit 26) (.node .leaf (nat_lit 3158017) (nat_lit 27) .leaf)) (nat_lit 3158032) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 3162368) (nat_lit 26) .leaf) (nat_lit 3211264) (nat_lit 42)
  .leaf) (nat_lit 3215360) (nat_lit 42) (.node .leaf (nat_lit 3215361) (nat_lit 43) .leaf)))
  (nat_lit 3215376) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 3219456) (nat_lit 26)
  .leaf) (nat_lit 3219457) (nat_lit 27) .leaf) (nat_lit 3219472) (nat_lit 27) (.node .leaf
  (nat_lit 3223808) (nat_lit 27) .leaf)) (nat_lit 3228160) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 3276800) (nat_lit 34) .leaf) (nat_lit 3280896) (nat_lit 34) .leaf) (nat_lit 3280897)
  (nat_lit 35) (.node .leaf (nat_lit 3280912) (nat_lit 35) .leaf)))) (nat_lit 3285248) (nat_lit
  27) (.node (.node (.node (.node (.node .leaf (nat_lit 3289600) (nat_lit 19) .leaf) (nat_lit
  3293952) (nat_lit 19) .leaf) (nat_lit 3342336) (nat_lit 34) (.node .leaf (nat_lit 3346688)
  (nat_lit 35) .leaf)) (nat_lit 3351040) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 3355392)
  (nat_lit 19) .leaf) (nat_lit 4263936) (nat_lit 42) .leaf) (nat_lit 4268032) (nat_lit 26) (.node
  .leaf (nat_lit 4272128) (nat_lit 26) .leaf))) (nat_lit 4276480) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 4329472) (nat_lit 34) .leaf) (nat_lit 4333568) (nat_lit 26) .leaf)
  (nat_lit 4337920) (nat_lit 27) (.node .leaf (nat_lit 4342272) (nat_lit 19) .leaf)) (nat_lit
  4395008) (nat_lit 34) (.node (.node .leaf (nat_lit 4399360) (nat_lit 27) .leaf) (nat_lit
  4403712) (nat_lit 19) (.node .leaf (nat_lit 4408064) (nat_lit 19) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ18 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  295147905179353874434) (nat_lit 42)
  .leaf) (nat_lit 295147905179353878529) (nat_lit 43) (.node .leaf (nat_lit 295147905179353878530)
  (nat_lit 43) .leaf)) (nat_lit 295147905179353878545) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179353878560) (nat_lit 43) .leaf) (nat_lit 295147905179353882625) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179353882626) (nat_lit 43) .leaf))) (nat_lit 295147905179353882881)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 295147905179353882896) (nat_lit 43) .leaf)
  (nat_lit 295147905179353887232) (nat_lit 42) (.node .leaf (nat_lit 295147905179353939969)
  (nat_lit 43) .leaf)) (nat_lit 295147905179353939970) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179353944321) (nat_lit 43) .leaf) (nat_lit 295147905179353948672) (nat_lit 43) .leaf)))
  (nat_lit 295147905179354927106) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  295147905179354931201) (nat_lit 43) .leaf) (nat_lit 295147905179354931202) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179354931216) (nat_lit 43) .leaf)) (nat_lit 295147905179354935552)
  (nat_lit 42) (.node (.node .leaf (nat_lit 295147905179354935553) (nat_lit 43) .leaf) (nat_lit
  295147905179354935568) (nat_lit 43) .leaf)) (nat_lit 295147905179354939904) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 295147905179354992641) (nat_lit 43) .leaf) (nat_lit
  295147905179354992642) (nat_lit 43) (.node .leaf (nat_lit 295147905179354992656) (nat_lit 43)
  .leaf)) (nat_lit 295147905179354996992) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179354996993) (nat_lit 43) .leaf) (nat_lit 295147905179354997008) (nat_lit 43)
  .leaf)))) (nat_lit 295147905179355001344) (nat_lit 43) (.node (.node (.node (.node (.node .leaf
  (nat_lit 295147905179355005696) (nat_lit 43) .leaf) (nat_lit 295147905179355058432) (nat_lit 43)
  (.node .leaf (nat_lit 295147905179355058433) (nat_lit 43) .leaf)) (nat_lit
  295147905179355058448) (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179355062784) (nat_lit
  43) .leaf) (nat_lit 295147905179355067136) (nat_lit 43) (.node .leaf (nat_lit
  295147905179356045313) (nat_lit 43) .leaf))) (nat_lit 295147905179356045328) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179356049664) (nat_lit 43) .leaf) (nat_lit
  295147905179356049665) (nat_lit 43) (.node .leaf (nat_lit 295147905179356049680) (nat_lit 43)
  .leaf)) (nat_lit 295147905179356054016) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179356111104) (nat_lit 43) .leaf) (nat_lit 295147905179356111105) (nat_lit 43) .leaf)))
  (nat_lit 295147905179356111120) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  295147905179356115456) (nat_lit 43) .leaf) (nat_lit 295147905179356119808) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179356176896) (nat_lit 43) .leaf)) (nat_lit 295147905179356181248)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179357163776) (nat_lit 43) .leaf) (nat_lit
  295147905179357168128) (nat_lit 43) .leaf)) (nat_lit 295147905179357229568) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179357233920) (nat_lit 43) .leaf) (nat_lit
  590295810358707822850) (nat_lit 43) (.node .leaf (nat_lit 590295810358708941313) (nat_lit 43)
  .leaf)) (nat_lit 590295810358708941328) (nat_lit 43) (.node (.node .leaf (nat_lit
  590295810358708945664) (nat_lit 43) .leaf) (nat_lit 590295810358710059776) (nat_lit 43)
  .leaf)))))
theorem hP18 : tP18.all (stepPk (nat_lit 150119987579016) (nat_lit 127) As18 tP18) = true :=
  by decide +kernel
theorem hQ18 : tQ18.all (stepQk (nat_lit 150119987579016) (nat_lit 8947848) (nat_lit 48) Et18 tP18
  tQ18) = true :=
  by decide +kernel
theorem class18 : PoleClass 3 5 A18 E18 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V18 (nat_lit 48) tP18 tQ18 p l :=
  poleClass_of_checks F18 (As := As18) (nz := (nat_lit 127)) (Es := Es18)
    (Et := Et18) (C := C18) (mk := (nat_lit 1320132594054227298993419328685073400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP18 hQ18 (by decide +kernel)
theorem codes18 : codesOk 3 5 (nat_lit 23) A18 E18 tE18 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 18. -/
def tL18 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 2) (.node .leaf (nat_lit 69907) (nat_lit 2) .leaf)) (nat_lit 69921) (nat_lit 2)
  (.node (.node .leaf (nat_lit 69922) (nat_lit 2) .leaf) (nat_lit 69937) (nat_lit 2) (.node .leaf
  (nat_lit 70161) (nat_lit 3) .leaf))) (nat_lit 70162) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 70163) (nat_lit 2) .leaf) (nat_lit 70177) (nat_lit 2) (.node .leaf (nat_lit 70178)
  (nat_lit 2) .leaf)) (nat_lit 70417) (nat_lit 1) (.node (.node .leaf (nat_lit 70418) (nat_lit 1)
  .leaf) (nat_lit 70433) (nat_lit 1) .leaf))) (nat_lit 70673) (nat_lit 1) (.node (.node (.node
  (.node .leaf (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit 74002) (nat_lit 2) (.node .leaf
  (nat_lit 74003) (nat_lit 2) .leaf)) (nat_lit 74017) (nat_lit 2) (.node (.node .leaf (nat_lit
  74018) (nat_lit 2) .leaf) (nat_lit 74257) (nat_lit 2) .leaf)) (nat_lit 74258) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 74513) (nat_lit 2) .leaf) (nat_lit 78097) (nat_lit 1) (.node .leaf
  (nat_lit 135441) (nat_lit 3) .leaf)) (nat_lit 135442) (nat_lit 2) (.node (.node .leaf (nat_lit
  135457) (nat_lit 2) .leaf) (nat_lit 135697) (nat_lit 1) .leaf)))) (nat_lit 135698) (nat_lit 1)
  (.node (.node (.node (.node (.node .leaf (nat_lit 135953) (nat_lit 1) .leaf) (nat_lit 139537)
  (nat_lit 1) (.node .leaf (nat_lit 139538) (nat_lit 1) .leaf)) (nat_lit 200977) (nat_lit 2)
  (.node (.node .leaf (nat_lit 1118481) (nat_lit 3) .leaf) (nat_lit 1118482) (nat_lit 3) (.node
  .leaf (nat_lit 1118483) (nat_lit 2) .leaf))) (nat_lit 1118497) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 1118498) (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit 2) (.node .leaf (nat_lit
  1118737) (nat_lit 3) .leaf)) (nat_lit 1118738) (nat_lit 3) (.node (.node .leaf (nat_lit 1118753)
  (nat_lit 3) .leaf) (nat_lit 1118993) (nat_lit 3) .leaf))) (nat_lit 1122577) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 1122593) (nat_lit 3) .leaf) (nat_lit 1122833) (nat_lit 3)
  (.node .leaf (nat_lit 1126673) (nat_lit 3) .leaf)) (nat_lit 1184017) (nat_lit 3) (.node (.node
  .leaf (nat_lit 1184018) (nat_lit 3) .leaf) (nat_lit 1184033) (nat_lit 3) .leaf)) (nat_lit
  1184273) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2167057) (nat_lit 3) .leaf) (nat_lit
  2167058) (nat_lit 3) (.node .leaf (nat_lit 2167073) (nat_lit 3) .leaf)) (nat_lit 2167313)
  (nat_lit 3) (.node (.node .leaf (nat_lit 2167569) (nat_lit 3) .leaf) (nat_lit 2171153) (nat_lit
  3) .leaf)))))
theorem labs18 : tL18.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V18
  (nat_lit 48) tP18 tQ18 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 18 with their checks. -/
noncomputable def cert18 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 23), A18, E18, tE18, tL18, _, class18, codes18, labs18⟩

end QED.FourLoop.SetThree.Num.PoleAll
