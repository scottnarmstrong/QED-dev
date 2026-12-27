/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone7

/-!
# Classes of faces: tables of the pole orders

For the classes 24 to 25 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP24 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit 3)
  (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 19) (nat_lit 2) .leaf) (nat_lit 33)
  (nat_lit 10) (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17)
  .leaf))) (nat_lit 257) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 258) (nat_lit 2)
  .leaf) (nat_lit 259) (nat_lit 2) .leaf) (nat_lit 513) (nat_lit 18) (.node (.node .leaf (nat_lit
  514) (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) .leaf)) (nat_lit 4097) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 4099) (nat_lit 2) .leaf) (nat_lit
  8193) (nat_lit 26) (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf)))) (nat_lit 65536) (nat_lit
  33) (.node (.node (.node (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 65538)
  (nat_lit 2) .leaf) (nat_lit 65539) (nat_lit 2) (.node (.node .leaf (nat_lit 65552) (nat_lit 10)
  .leaf) (nat_lit 65553) (nat_lit 3) .leaf)) (nat_lit 65554) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 65555) (nat_lit 3) .leaf) (nat_lit 65556) (nat_lit 3) .leaf) (nat_lit 65569)
  (nat_lit 11) (.node (.node .leaf (nat_lit 65570) (nat_lit 3) .leaf) (nat_lit 65571) (nat_lit 3)
  .leaf))) (nat_lit 65792) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 65793) (nat_lit
  3) .leaf) (nat_lit 65794) (nat_lit 3) .leaf) (nat_lit 65795) (nat_lit 3) (.node (.node .leaf
  (nat_lit 65796) (nat_lit 3) .leaf) (nat_lit 66049) (nat_lit 19) .leaf)) (nat_lit 66050) (nat_lit
  3) (.node (.node (.node .leaf (nat_lit 66051) (nat_lit 3) .leaf) (nat_lit 69632) (nat_lit 26)
  .leaf) (nat_lit 69633) (nat_lit 3) (.node .leaf (nat_lit 69634) (nat_lit 3) .leaf))))) (nat_lit
  69635) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69636) (nat_lit 3)
  .leaf) (nat_lit 73729) (nat_lit 27) .leaf) (nat_lit 73730) (nat_lit 3) (.node (.node .leaf
  (nat_lit 73731) (nat_lit 3) .leaf) (nat_lit 131072) (nat_lit 33) .leaf)) (nat_lit 131073)
  (nat_lit 34) (.node (.node (.node .leaf (nat_lit 131074) (nat_lit 2) .leaf) (nat_lit 131088)
  (nat_lit 34) .leaf) (nat_lit 131089) (nat_lit 35) (.node (.node .leaf (nat_lit 131090) (nat_lit
  3) .leaf) (nat_lit 131091) (nat_lit 3) .leaf))) (nat_lit 131104) (nat_lit 10) (.node (.node
  (.node (.node .leaf (nat_lit 131105) (nat_lit 11) .leaf) (nat_lit 131106) (nat_lit 3) .leaf)
  (nat_lit 131107) (nat_lit 3) (.node (.node .leaf (nat_lit 131108) (nat_lit 3) .leaf) (nat_lit
  131328) (nat_lit 34) .leaf)) (nat_lit 131329) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  131330) (nat_lit 3) .leaf) (nat_lit 131331) (nat_lit 3) .leaf) (nat_lit 131344) (nat_lit 34)
  (.node .leaf (nat_lit 131345) (nat_lit 35) .leaf)))) (nat_lit 131346) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 131347) (nat_lit 3) .leaf) (nat_lit 131348) (nat_lit 3)
  .leaf) (nat_lit 131584) (nat_lit 18) (.node (.node .leaf (nat_lit 131585) (nat_lit 19) .leaf)
  (nat_lit 131586) (nat_lit 3) .leaf)) (nat_lit 131587) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 131588) (nat_lit 3) .leaf) (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit 135169)
  (nat_lit 35) (.node (.node .leaf (nat_lit 135170) (nat_lit 3) .leaf) (nat_lit 135171) (nat_lit
  3) .leaf))) (nat_lit 135184) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 135185)
  (nat_lit 35) .leaf) (nat_lit 135186) (nat_lit 3) .leaf) (nat_lit 135187) (nat_lit 3) (.node
  (.node .leaf (nat_lit 135188) (nat_lit 3) .leaf) (nat_lit 135424) (nat_lit 34) .leaf)) (nat_lit
  135425) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 135426) (nat_lit 3) .leaf) (nat_lit
  135427) (nat_lit 3) .leaf) (nat_lit 135428) (nat_lit 3) (.node .leaf (nat_lit 135442) (nat_lit
  3) .leaf)))))) (nat_lit 135443) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 135444) (nat_lit 3) .leaf) (nat_lit 139265) (nat_lit 27) .leaf) (nat_lit 139266)
  (nat_lit 3) (.node (.node .leaf (nat_lit 139267) (nat_lit 3) .leaf) (nat_lit 139268) (nat_lit 3)
  .leaf)) (nat_lit 196608) (nat_lit 33) (.node (.node (.node .leaf (nat_lit 196624) (nat_lit 34)
  .leaf) (nat_lit 196625) (nat_lit 35) .leaf) (nat_lit 196640) (nat_lit 10) (.node (.node .leaf
  (nat_lit 196641) (nat_lit 11) .leaf) (nat_lit 196642) (nat_lit 3) .leaf))) (nat_lit 196864)
  (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 196865) (nat_lit 35) .leaf) (nat_lit
  196880) (nat_lit 34) .leaf) (nat_lit 196881) (nat_lit 35) (.node (.node .leaf (nat_lit 196882)
  (nat_lit 3) .leaf) (nat_lit 196897) (nat_lit 11) .leaf)) (nat_lit 196898) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 196899) (nat_lit 3) .leaf) (nat_lit 197120) (nat_lit 18) .leaf)
  (nat_lit 197121) (nat_lit 19) (.node .leaf (nat_lit 197122) (nat_lit 3) .leaf)))) (nat_lit
  197137) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 197138) (nat_lit 3)
  .leaf) (nat_lit 197139) (nat_lit 3) .leaf) (nat_lit 200704) (nat_lit 34) (.node (.node .leaf
  (nat_lit 200705) (nat_lit 35) .leaf) (nat_lit 200720) (nat_lit 34) .leaf)) (nat_lit 200721)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 200722) (nat_lit 3) .leaf) (nat_lit 200737)
  (nat_lit 11) .leaf) (nat_lit 200738) (nat_lit 3) (.node (.node .leaf (nat_lit 200739) (nat_lit
  3) .leaf) (nat_lit 200960) (nat_lit 34) .leaf))) (nat_lit 200961) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 200962) (nat_lit 3) .leaf) (nat_lit 200977) (nat_lit 35) .leaf)
  (nat_lit 200979) (nat_lit 3) (.node (.node .leaf (nat_lit 200996) (nat_lit 3) .leaf) (nat_lit
  201217) (nat_lit 19) .leaf)) (nat_lit 201218) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  201219) (nat_lit 3) .leaf) (nat_lit 201236) (nat_lit 3) .leaf) (nat_lit 204801) (nat_lit 27)
  (.node .leaf (nat_lit 204802) (nat_lit 3) .leaf))))) (nat_lit 204817) (nat_lit 27) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 204818) (nat_lit 3) .leaf) (nat_lit 204819) (nat_lit
  3) .leaf) (nat_lit 205057) (nat_lit 27) (.node (.node .leaf (nat_lit 205058) (nat_lit 3) .leaf)
  (nat_lit 205059) (nat_lit 3) .leaf)) (nat_lit 205076) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 266512) (nat_lit 34) .leaf) (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit 268435472)
  (nat_lit 10) (.node (.node .leaf (nat_lit 268501024) (nat_lit 10) .leaf) (nat_lit 268501025)
  (nat_lit 11) .leaf))) (nat_lit 269484032) (nat_lit 42) (.node (.node (.node (.node .leaf
  (nat_lit 285212672) (nat_lit 50) .leaf) (nat_lit 536870912) (nat_lit 57) .leaf) (nat_lit
  536870928) (nat_lit 58) (.node (.node .leaf (nat_lit 536870944) (nat_lit 10) .leaf) (nat_lit
  537919488) (nat_lit 58) .leaf)) (nat_lit 537919504) (nat_lit 58) (.node (.node (.node .leaf
  (nat_lit 553648128) (nat_lit 58) .leaf) (nat_lit 553648144) (nat_lit 58) .leaf) (nat_lit
  805306384) (nat_lit 58) (.node .leaf (nat_lit 805306400) (nat_lit 10) .leaf)))) (nat_lit
  806354960) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit 822083600) (nat_lit
  58) .leaf) (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit 68719476992) (nat_lit 18) (.node
  (.node .leaf (nat_lit 68719542784) (nat_lit 18) .leaf) (nat_lit 68719542785) (nat_lit 19)
  .leaf)) (nat_lit 68720525312) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 73014444032)
  (nat_lit 66) .leaf) (nat_lit 137438953472) (nat_lit 73) .leaf) (nat_lit 137438953728) (nat_lit
  74) (.node .leaf (nat_lit 137438953984) (nat_lit 18) .leaf))) (nat_lit 137440002048) (nat_lit
  74) (.node (.node (.node (.node .leaf (nat_lit 137440002304) (nat_lit 74) .leaf) (nat_lit
  141733920768) (nat_lit 74) .leaf) (nat_lit 141733921024) (nat_lit 74) (.node (.node .leaf
  (nat_lit 206158430464) (nat_lit 74) .leaf) (nat_lit 206158430720) (nat_lit 18) .leaf)) (nat_lit
  206159479040) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 210453397760) (nat_lit 74) .leaf)
  (nat_lit 1099511627776) (nat_lit 81) .leaf) (nat_lit 1099511631872) (nat_lit 26) (.node .leaf
  (nat_lit 1099511701504) (nat_lit 26) .leaf))))))) (nat_lit 1099511701505) (nat_lit 27) (.node
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1099528404992) (nat_lit 50)
  .leaf) (nat_lit 1103806595072) (nat_lit 66) .leaf) (nat_lit 2199023255552) (nat_lit 81) (.node
  (.node .leaf (nat_lit 2199023259648) (nat_lit 82) .leaf) (nat_lit 2199040032768) (nat_lit 82)
  .leaf)) (nat_lit 2203318222848) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 3298534887424)
  (nat_lit 82) .leaf) (nat_lit 17592186044416) (nat_lit 89) .leaf) (nat_lit 17592186109952)
  (nat_lit 34) (.node (.node .leaf (nat_lit 17592186175488) (nat_lit 34) .leaf) (nat_lit
  17592186175489) (nat_lit 34) .leaf))) (nat_lit 17592186175504) (nat_lit 34) (.node (.node (.node
  (.node .leaf (nat_lit 17592186175505) (nat_lit 35) .leaf) (nat_lit 17592186175506) (nat_lit 3)
  .leaf) (nat_lit 17592186175744) (nat_lit 34) (.node (.node .leaf (nat_lit 17592186175745)
  (nat_lit 35) .leaf) (nat_lit 17592186175746) (nat_lit 3) .leaf)) (nat_lit 17592186175760)
  (nat_lit 34) (.node (.node (.node .leaf (nat_lit 17592186175761) (nat_lit 35) .leaf) (nat_lit
  17592186175762) (nat_lit 3) .leaf) (nat_lit 17592186179584) (nat_lit 34) (.node .leaf (nat_lit
  17592186179585) (nat_lit 35) .leaf)))) (nat_lit 17592186179586) (nat_lit 3) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17592186179600) (nat_lit 34) .leaf) (nat_lit 17592186179601)
  (nat_lit 35) .leaf) (nat_lit 17592186179602) (nat_lit 3) (.node (.node .leaf (nat_lit
  17592186179840) (nat_lit 34) .leaf) (nat_lit 17592186179841) (nat_lit 35) .leaf)) (nat_lit
  17592186179842) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186179857) (nat_lit 35)
  .leaf) (nat_lit 17592186179858) (nat_lit 3) .leaf) (nat_lit 17592186241024) (nat_lit 34) (.node
  (.node .leaf (nat_lit 17592186241040) (nat_lit 34) .leaf) (nat_lit 17592186241041) (nat_lit 35)
  .leaf))) (nat_lit 17592186241056) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit
  17592186241057) (nat_lit 11) .leaf) (nat_lit 17592186241058) (nat_lit 3) .leaf) (nat_lit
  17592186241280) (nat_lit 34) (.node (.node .leaf (nat_lit 17592186241281) (nat_lit 35) .leaf)
  (nat_lit 17592186241296) (nat_lit 34) .leaf)) (nat_lit 17592186241297) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 17592186241298) (nat_lit 3) .leaf) (nat_lit 17592186241312)
  (nat_lit 10) .leaf) (nat_lit 17592186241313) (nat_lit 11) (.node .leaf (nat_lit 17592186241314)
  (nat_lit 3) .leaf))))) (nat_lit 17592186241315) (nat_lit 3) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 17592186241536) (nat_lit 18) .leaf) (nat_lit 17592186241537) (nat_lit 19)
  .leaf) (nat_lit 17592186241538) (nat_lit 3) (.node (.node .leaf (nat_lit 17592186241552)
  (nat_lit 18) .leaf) (nat_lit 17592186241553) (nat_lit 19) .leaf)) (nat_lit 17592186241554)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186241555) (nat_lit 3) .leaf) (nat_lit
  17592186245120) (nat_lit 34) .leaf) (nat_lit 17592186245121) (nat_lit 35) (.node (.node .leaf
  (nat_lit 17592186245136) (nat_lit 34) .leaf) (nat_lit 17592186245137) (nat_lit 35) .leaf)))
  (nat_lit 17592186245138) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17592186245152)
  (nat_lit 10) .leaf) (nat_lit 17592186245153) (nat_lit 11) .leaf) (nat_lit 17592186245154)
  (nat_lit 3) (.node (.node .leaf (nat_lit 17592186245155) (nat_lit 3) .leaf) (nat_lit
  17592186245376) (nat_lit 34) .leaf)) (nat_lit 17592186245377) (nat_lit 35) (.node (.node (.node
  .leaf (nat_lit 17592186245378) (nat_lit 3) .leaf) (nat_lit 17592186245392) (nat_lit 34) .leaf)
  (nat_lit 17592186245393) (nat_lit 35) (.node .leaf (nat_lit 17592186245394) (nat_lit 3)
  .leaf)))) (nat_lit 17592186245395) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  17592186245409) (nat_lit 11) .leaf) (nat_lit 17592186245410) (nat_lit 3) .leaf) (nat_lit
  17592186245411) (nat_lit 3) (.node (.node .leaf (nat_lit 17592186245412) (nat_lit 3) .leaf)
  (nat_lit 17592186245632) (nat_lit 18) .leaf)) (nat_lit 17592186245633) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 17592186245634) (nat_lit 3) .leaf) (nat_lit 17592186245635)
  (nat_lit 3) .leaf) (nat_lit 17592186245649) (nat_lit 19) (.node .leaf (nat_lit 17592186245650)
  (nat_lit 3) .leaf))) (nat_lit 17592186245651) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 17592186245652) (nat_lit 3) .leaf) (nat_lit 17592186249216) (nat_lit 26) .leaf)
  (nat_lit 17592186249217) (nat_lit 27) (.node (.node .leaf (nat_lit 17592186249218) (nat_lit 3)
  .leaf) (nat_lit 17592186249232) (nat_lit 26) .leaf)) (nat_lit 17592186249233) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 17592186249234) (nat_lit 3) .leaf) (nat_lit 17592186249235)
  (nat_lit 3) .leaf) (nat_lit 17592186249472) (nat_lit 26) (.node .leaf (nat_lit 17592186249473)
  (nat_lit 27) .leaf)))))) (nat_lit 17592186249474) (nat_lit 3) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 17592186249475) (nat_lit 3) .leaf) (nat_lit 17592186249489)
  (nat_lit 27) .leaf) (nat_lit 17592186249490) (nat_lit 3) (.node (.node .leaf (nat_lit
  17592186249491) (nat_lit 3) .leaf) (nat_lit 17592186249492) (nat_lit 3) .leaf)) (nat_lit
  17592186310928) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 17592186310944) (nat_lit 10)
  .leaf) (nat_lit 17592186311184) (nat_lit 18) .leaf) (nat_lit 17592186315024) (nat_lit 26) (.node
  (.node .leaf (nat_lit 17592454479872) (nat_lit 58) .leaf) (nat_lit 17592454545424) (nat_lit 11)
  .leaf))) (nat_lit 17592454610976) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  17592454610977) (nat_lit 11) .leaf) (nat_lit 17592454610978) (nat_lit 3) .leaf) (nat_lit
  17592454676528) (nat_lit 11) (.node (.node .leaf (nat_lit 17592722915328) (nat_lit 58) .leaf)
  (nat_lit 17592722915344) (nat_lit 58) .leaf)) (nat_lit 17592722980896) (nat_lit 11) (.node
  (.node (.node .leaf (nat_lit 17592723046448) (nat_lit 11) .leaf) (nat_lit 17592723963904)
  (nat_lit 58) .leaf) (nat_lit 17592723963920) (nat_lit 58) (.node .leaf (nat_lit 17592739692544)
  (nat_lit 58) .leaf)))) (nat_lit 17592739692560) (nat_lit 58) (.node (.node (.node (.node (.node
  .leaf (nat_lit 17592991350800) (nat_lit 58) .leaf) (nat_lit 17592991350816) (nat_lit 10) .leaf)
  (nat_lit 17592991416368) (nat_lit 11) (.node (.node .leaf (nat_lit 17592992399376) (nat_lit 58)
  .leaf) (nat_lit 17592992399392) (nat_lit 10) .leaf)) (nat_lit 17592993447952) (nat_lit 42)
  (.node (.node (.node .leaf (nat_lit 17593008128016) (nat_lit 58) .leaf) (nat_lit 17593008128032)
  (nat_lit 10) .leaf) (nat_lit 17593009176592) (nat_lit 58) (.node (.node .leaf (nat_lit
  17593024905232) (nat_lit 50) .leaf) (nat_lit 17660905521152) (nat_lit 74) .leaf))) (nat_lit
  17660905586944) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 17660905652736) (nat_lit
  19) .leaf) (nat_lit 17660905652737) (nat_lit 19) .leaf) (nat_lit 17660905652738) (nat_lit 3)
  (.node (.node .leaf (nat_lit 17660905718528) (nat_lit 19) .leaf) (nat_lit 17661175005184)
  (nat_lit 43) .leaf)) (nat_lit 17661444489216) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  17729624997888) (nat_lit 74) .leaf) (nat_lit 17729624998144) (nat_lit 74) .leaf) (nat_lit
  17729625063936) (nat_lit 19) (.node .leaf (nat_lit 17729625129728) (nat_lit 19) .leaf)))))
  (nat_lit 17729626046464) (nat_lit 74) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17729626046720) (nat_lit 74) .leaf) (nat_lit 17729895530496) (nat_lit 43) .leaf) (nat_lit
  17733919965184) (nat_lit 74) (.node (.node .leaf (nat_lit 17733919965440) (nat_lit 74) .leaf)
  (nat_lit 17798344474880) (nat_lit 74) .leaf)) (nat_lit 17798344475136) (nat_lit 18) (.node
  (.node (.node .leaf (nat_lit 17798344540928) (nat_lit 19) .leaf) (nat_lit 17798345523456)
  (nat_lit 74) .leaf) (nat_lit 17798345523712) (nat_lit 18) (.node (.node .leaf (nat_lit
  17798346572032) (nat_lit 42) .leaf) (nat_lit 17802639442176) (nat_lit 74) .leaf))) (nat_lit
  17802639442432) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 17802640490752) (nat_lit
  74) .leaf) (nat_lit 17806934409472) (nat_lit 66) .leaf) (nat_lit 18691697672192) (nat_lit 82)
  (.node (.node .leaf (nat_lit 18691697741824) (nat_lit 27) .leaf) (nat_lit 18691697811456)
  (nat_lit 27) .leaf)) (nat_lit 18691697811457) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  18691697811458) (nat_lit 3) .leaf) (nat_lit 18691982884864) (nat_lit 51) .leaf) (nat_lit
  18692268097536) (nat_lit 51) (.node .leaf (nat_lit 18764712116224) (nat_lit 67) .leaf))))
  (nat_lit 18837726560256) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit
  19791209299968) (nat_lit 82) .leaf) (nat_lit 19791209304064) (nat_lit 82) .leaf) (nat_lit
  19791209373696) (nat_lit 27) (.node (.node .leaf (nat_lit 19791226077184) (nat_lit 82) .leaf)
  (nat_lit 19791226081280) (nat_lit 82) .leaf)) (nat_lit 19791511289856) (nat_lit 51) (.node
  (.node (.node .leaf (nat_lit 19795504267264) (nat_lit 82) .leaf) (nat_lit 19795504271360)
  (nat_lit 82) .leaf) (nat_lit 19868518711296) (nat_lit 67) (.node .leaf (nat_lit 20890720931840)
  (nat_lit 82) .leaf))) (nat_lit 20890720935936) (nat_lit 26) (.node (.node (.node (.node .leaf
  (nat_lit 20890737709056) (nat_lit 82) .leaf) (nat_lit 20895015899136) (nat_lit 82) .leaf)
  (nat_lit 35184372088832) (nat_lit 89) (.node (.node .leaf (nat_lit 35184372154368) (nat_lit 90)
  .leaf) (nat_lit 35184372219904) (nat_lit 34) .leaf)) (nat_lit 35184372285440) (nat_lit 34)
  (.node (.node (.node .leaf (nat_lit 35184372285456) (nat_lit 34) .leaf) (nat_lit 35184372285696)
  (nat_lit 34) .leaf) (nat_lit 35184372285712) (nat_lit 34) (.node .leaf (nat_lit 35184372285713)
  (nat_lit 35) .leaf)))))))) (nat_lit 35184372289536) (nat_lit 34) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 35184372289552) (nat_lit 34) .leaf) (nat_lit
  35184372289553) (nat_lit 35) .leaf) (nat_lit 35184372289792) (nat_lit 34) (.node (.node .leaf
  (nat_lit 35184372289793) (nat_lit 35) .leaf) (nat_lit 35184372289808) (nat_lit 34) .leaf))
  (nat_lit 35184372289809) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 35184372355344)
  (nat_lit 34) .leaf) (nat_lit 35184372355360) (nat_lit 10) .leaf) (nat_lit 35184372355600)
  (nat_lit 18) (.node (.node .leaf (nat_lit 35184372355616) (nat_lit 10) .leaf) (nat_lit
  35184372359440) (nat_lit 26) .leaf))) (nat_lit 35184372359456) (nat_lit 10) (.node (.node (.node
  (.node .leaf (nat_lit 35184372359696) (nat_lit 18) .leaf) (nat_lit 35184640524288) (nat_lit 90)
  .leaf) (nat_lit 35184640589824) (nat_lit 90) (.node (.node .leaf (nat_lit 35184640655376)
  (nat_lit 35) .leaf) (nat_lit 35184640720928) (nat_lit 11) .leaf)) (nat_lit 35184640721184)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 35184640721185) (nat_lit 11) .leaf) (nat_lit
  35184640725024) (nat_lit 11) .leaf) (nat_lit 35184640725025) (nat_lit 11) (.node .leaf (nat_lit
  35184640725280) (nat_lit 11) .leaf)))) (nat_lit 35184640725281) (nat_lit 11) (.node (.node
  (.node (.node (.node .leaf (nat_lit 35184640725282) (nat_lit 3) .leaf) (nat_lit 35184640790832)
  (nat_lit 11) .leaf) (nat_lit 35184908959744) (nat_lit 58) (.node (.node .leaf (nat_lit
  35184909025296) (nat_lit 59) .leaf) (nat_lit 35184909090848) (nat_lit 11) .leaf)) (nat_lit
  35184909156400) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 35185177395216) (nat_lit 58)
  .leaf) (nat_lit 35185177460768) (nat_lit 11) .leaf) (nat_lit 35185177526320) (nat_lit 11) (.node
  (.node .leaf (nat_lit 35185178443776) (nat_lit 58) .leaf) (nat_lit 35185178443792) (nat_lit 58)
  .leaf))) (nat_lit 35185178509344) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  35185194172416) (nat_lit 58) .leaf) (nat_lit 35185194172432) (nat_lit 58) .leaf) (nat_lit
  35185194237984) (nat_lit 11) (.node (.node .leaf (nat_lit 35185195221008) (nat_lit 58) .leaf)
  (nat_lit 35185195286560) (nat_lit 11) .leaf)) (nat_lit 35253091565568) (nat_lit 90) (.node
  (.node (.node .leaf (nat_lit 35253091631104) (nat_lit 90) .leaf) (nat_lit 35253091696896)
  (nat_lit 35) .leaf) (nat_lit 35253091762688) (nat_lit 19) (.node .leaf (nat_lit 35253091762704)
  (nat_lit 19) .leaf))))) (nat_lit 35253091762705) (nat_lit 19) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 35253091766784) (nat_lit 19) .leaf) (nat_lit 35253091766785) (nat_lit 19)
  .leaf) (nat_lit 35253091766800) (nat_lit 19) (.node (.node .leaf (nat_lit 35253091766801)
  (nat_lit 19) .leaf) (nat_lit 35253091766802) (nat_lit 3) .leaf)) (nat_lit 35253091832592)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 35253360001024) (nat_lit 90) .leaf) (nat_lit
  35253360066560) (nat_lit 90) .leaf) (nat_lit 35253360132368) (nat_lit 35) (.node (.node .leaf
  (nat_lit 35253629485056) (nat_lit 59) .leaf) (nat_lit 35253629550608) (nat_lit 59) .leaf)))
  (nat_lit 35253898969104) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 35321811042304)
  (nat_lit 74) .leaf) (nat_lit 35321811108096) (nat_lit 75) .leaf) (nat_lit 35321811173888)
  (nat_lit 19) (.node (.node .leaf (nat_lit 35321811239680) (nat_lit 19) .leaf) (nat_lit
  35322080526336) (nat_lit 75) .leaf)) (nat_lit 35322080592128) (nat_lit 75) (.node (.node (.node
  .leaf (nat_lit 35322350010368) (nat_lit 43) .leaf) (nat_lit 35390530519296) (nat_lit 74) .leaf)
  (nat_lit 35390530585088) (nat_lit 19) (.node .leaf (nat_lit 35390530650880) (nat_lit 19)
  .leaf)))) (nat_lit 35390531567616) (nat_lit 74) (.node (.node (.node (.node (.node .leaf
  (nat_lit 35390531567872) (nat_lit 74) .leaf) (nat_lit 35390531633664) (nat_lit 19) .leaf)
  (nat_lit 35390801051904) (nat_lit 43) (.node (.node .leaf (nat_lit 35394825486336) (nat_lit 74)
  .leaf) (nat_lit 35394825486592) (nat_lit 74) .leaf)) (nat_lit 35394825552384) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 35394826535168) (nat_lit 74) .leaf) (nat_lit 35394826600960)
  (nat_lit 19) .leaf) (nat_lit 36283883716608) (nat_lit 90) (.node .leaf (nat_lit 36283883782144)
  (nat_lit 90) .leaf))) (nat_lit 36283883851776) (nat_lit 35) (.node (.node (.node (.node .leaf
  (nat_lit 36283883921408) (nat_lit 27) .leaf) (nat_lit 36283883921424) (nat_lit 27) .leaf)
  (nat_lit 36283883921425) (nat_lit 27) (.node (.node .leaf (nat_lit 36283883921664) (nat_lit 27)
  .leaf) (nat_lit 36283883921665) (nat_lit 27) .leaf)) (nat_lit 36283883921680) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 36283883921681) (nat_lit 27) .leaf) (nat_lit 36283883921682)
  (nat_lit 3) .leaf) (nat_lit 36283883991312) (nat_lit 27) (.node .leaf (nat_lit 36284152152064)
  (nat_lit 90) .leaf)))))) (nat_lit 36284152217600) (nat_lit 90) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 36284152287248) (nat_lit 35) .leaf) (nat_lit 36284437364736)
  (nat_lit 59) .leaf) (nat_lit 36284437430288) (nat_lit 59) (.node (.node .leaf (nat_lit
  36284722577424) (nat_lit 51) .leaf) (nat_lit 36352603193344) (nat_lit 90) .leaf)) (nat_lit
  36352603258880) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 36352603328768) (nat_lit 35)
  .leaf) (nat_lit 36352871628800) (nat_lit 90) .leaf) (nat_lit 36352871694336) (nat_lit 90) (.node
  (.node .leaf (nat_lit 36352871764240) (nat_lit 35) .leaf) (nat_lit 36425617637376) (nat_lit 75)
  .leaf))) (nat_lit 36425617703168) (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit
  36498632081664) (nat_lit 67) .leaf) (nat_lit 37383395344384) (nat_lit 82) .leaf) (nat_lit
  37383395414016) (nat_lit 83) (.node (.node .leaf (nat_lit 37383395483648) (nat_lit 27) .leaf)
  (nat_lit 37383395553280) (nat_lit 27) .leaf)) (nat_lit 37383680557056) (nat_lit 83) (.node
  (.node (.node .leaf (nat_lit 37383680626688) (nat_lit 83) .leaf) (nat_lit 37383965769728)
  (nat_lit 51) .leaf) (nat_lit 37456409788416) (nat_lit 83) (.node .leaf (nat_lit 37456409858048)
  (nat_lit 83) .leaf)))) (nat_lit 37529424232448) (nat_lit 67) (.node (.node (.node (.node (.node
  .leaf (nat_lit 38482906976256) (nat_lit 82) .leaf) (nat_lit 38482907045888) (nat_lit 27) .leaf)
  (nat_lit 38482907115520) (nat_lit 27) (.node (.node .leaf (nat_lit 38482923749376) (nat_lit 82)
  .leaf) (nat_lit 38482923753472) (nat_lit 82) .leaf)) (nat_lit 38482923823104) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 38483208966144) (nat_lit 51) .leaf) (nat_lit 38487201939456)
  (nat_lit 82) .leaf) (nat_lit 38487201943552) (nat_lit 82) (.node (.node .leaf (nat_lit
  38487202013184) (nat_lit 27) .leaf) (nat_lit 38487218720768) (nat_lit 82) .leaf))) (nat_lit
  38560216387584) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 52776558133248) (nat_lit
  89) .leaf) (nat_lit 52776558198784) (nat_lit 90) .leaf) (nat_lit 52776558264320) (nat_lit 34)
  (.node (.node .leaf (nat_lit 52776558329856) (nat_lit 34) .leaf) (nat_lit 52776558399760)
  (nat_lit 34) .leaf)) (nat_lit 52776826568704) (nat_lit 90) (.node (.node (.node .leaf (nat_lit
  52776826634240) (nat_lit 90) .leaf) (nat_lit 52776826699776) (nat_lit 34) .leaf) (nat_lit
  52776826765328) (nat_lit 35) (.node .leaf (nat_lit 52776826835232) (nat_lit 11) .leaf)))))
  (nat_lit 52777095004160) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  52777095069696) (nat_lit 58) .leaf) (nat_lit 52777095135248) (nat_lit 35) .leaf) (nat_lit
  52777095200800) (nat_lit 11) (.node (.node .leaf (nat_lit 52777095270704) (nat_lit 11) .leaf)
  (nat_lit 52777363439616) (nat_lit 58) .leaf)) (nat_lit 52777363505168) (nat_lit 59) (.node
  (.node (.node .leaf (nat_lit 52777363570720) (nat_lit 11) .leaf) (nat_lit 52777363636272)
  (nat_lit 11) .leaf) (nat_lit 52845277609984) (nat_lit 90) (.node (.node .leaf (nat_lit
  52845277675520) (nat_lit 90) .leaf) (nat_lit 52845277741056) (nat_lit 34) .leaf))) (nat_lit
  52845277806848) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 52845277876752) (nat_lit
  19) .leaf) (nat_lit 52845546045440) (nat_lit 90) .leaf) (nat_lit 52845546110976) (nat_lit 90)
  (.node (.node .leaf (nat_lit 52845546176512) (nat_lit 34) .leaf) (nat_lit 52845546242320)
  (nat_lit 35) .leaf)) (nat_lit 52845546312224) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  52845814480896) (nat_lit 58) .leaf) (nat_lit 52845814546432) (nat_lit 58) .leaf) (nat_lit
  52845814611984) (nat_lit 35) (.node .leaf (nat_lit 52845814677792) (nat_lit 11) .leaf))))
  (nat_lit 52846083964928) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  52846084030480) (nat_lit 59) .leaf) (nat_lit 52846084096032) (nat_lit 11) .leaf) (nat_lit
  52913997086720) (nat_lit 74) (.node (.node .leaf (nat_lit 52913997152256) (nat_lit 74) .leaf)
  (nat_lit 52913997218048) (nat_lit 35) .leaf)) (nat_lit 52913997283840) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 52913997353744) (nat_lit 19) .leaf) (nat_lit 52914265522176)
  (nat_lit 74) .leaf) (nat_lit 52914265587712) (nat_lit 74) (.node .leaf (nat_lit 52914265653504)
  (nat_lit 35) .leaf))) (nat_lit 52914265719312) (nat_lit 19) (.node (.node (.node (.node .leaf
  (nat_lit 52914535006208) (nat_lit 59) .leaf) (nat_lit 52914535071744) (nat_lit 59) .leaf)
  (nat_lit 52914535137552) (nat_lit 35) (.node (.node .leaf (nat_lit 52914804490240) (nat_lit 43)
  .leaf) (nat_lit 52914804555792) (nat_lit 43) .leaf)) (nat_lit 52982716563456) (nat_lit 74)
  (.node (.node (.node .leaf (nat_lit 52982716629248) (nat_lit 75) .leaf) (nat_lit 52982716695040)
  (nat_lit 19) .leaf) (nat_lit 52982716760832) (nat_lit 19) (.node .leaf (nat_lit 52982986047488)
  (nat_lit 75) .leaf))))))) (nat_lit 52982986113280) (nat_lit 75) (.node (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 52982986179072) (nat_lit 19) .leaf) (nat_lit
  52983255531520) (nat_lit 43) .leaf) (nat_lit 52983255597312) (nat_lit 43) (.node (.node .leaf
  (nat_lit 53876069761024) (nat_lit 90) .leaf) (nat_lit 53876069826560) (nat_lit 90) .leaf))
  (nat_lit 53876069892096) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 53876069961728)
  (nat_lit 35) .leaf) (nat_lit 53876070031632) (nat_lit 27) .leaf) (nat_lit 53876338196480)
  (nat_lit 90) (.node (.node .leaf (nat_lit 53876338262016) (nat_lit 90) .leaf) (nat_lit
  53876338327552) (nat_lit 34) .leaf))) (nat_lit 53876338397200) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 53876338467104) (nat_lit 11) .leaf) (nat_lit 53876606631936) (nat_lit 58)
  .leaf) (nat_lit 53876606697472) (nat_lit 58) (.node (.node .leaf (nat_lit 53876606763024)
  (nat_lit 35) .leaf) (nat_lit 53876606832672) (nat_lit 11) .leaf)) (nat_lit 53876891844608)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 53876891910160) (nat_lit 59) .leaf) (nat_lit
  53876891975712) (nat_lit 11) .leaf) (nat_lit 53944789237760) (nat_lit 90) (.node .leaf (nat_lit
  53944789303296) (nat_lit 90) .leaf)))) (nat_lit 53944789368832) (nat_lit 34) (.node (.node
  (.node (.node (.node .leaf (nat_lit 53944789438720) (nat_lit 35) .leaf) (nat_lit 53944789508624)
  (nat_lit 19) .leaf) (nat_lit 53945057673216) (nat_lit 90) (.node (.node .leaf (nat_lit
  53945057738752) (nat_lit 90) .leaf) (nat_lit 53945057804288) (nat_lit 34) .leaf)) (nat_lit
  53945057874192) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 53945057944096) (nat_lit 11)
  .leaf) (nat_lit 53945326108672) (nat_lit 58) .leaf) (nat_lit 53945326174208) (nat_lit 58) (.node
  (.node .leaf (nat_lit 53945326239760) (nat_lit 35) .leaf) (nat_lit 53945326309664) (nat_lit 11)
  .leaf))) (nat_lit 53945612369920) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  53945612435472) (nat_lit 59) .leaf) (nat_lit 53945612501024) (nat_lit 11) .leaf) (nat_lit
  54013508714496) (nat_lit 74) (.node (.node .leaf (nat_lit 54013508780032) (nat_lit 74) .leaf)
  (nat_lit 54013508845824) (nat_lit 35) .leaf)) (nat_lit 54013508915712) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 54013777149952) (nat_lit 74) .leaf) (nat_lit 54013777215488)
  (nat_lit 74) .leaf) (nat_lit 54013777281280) (nat_lit 35) (.node .leaf (nat_lit 54013777351184)
  (nat_lit 19) .leaf))))) (nat_lit 54014046633984) (nat_lit 59) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 54014046699520) (nat_lit 59) .leaf) (nat_lit 54014046765328) (nat_lit 35)
  .leaf) (nat_lit 54086523158528) (nat_lit 75) (.node (.node .leaf (nat_lit 54086523224320)
  (nat_lit 75) .leaf) (nat_lit 54086523290112) (nat_lit 19) .leaf)) (nat_lit 54086792642560)
  (nat_lit 75) (.node (.node (.node .leaf (nat_lit 54086792708352) (nat_lit 75) .leaf) (nat_lit
  54086792774144) (nat_lit 19) .leaf) (nat_lit 54975581388800) (nat_lit 82) (.node (.node .leaf
  (nat_lit 54975581454336) (nat_lit 82) .leaf) (nat_lit 54975581523968) (nat_lit 35) .leaf)))
  (nat_lit 54975581593600) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 54975581663504)
  (nat_lit 27) .leaf) (nat_lit 54975849824256) (nat_lit 82) .leaf) (nat_lit 54975849889792)
  (nat_lit 82) (.node (.node .leaf (nat_lit 54975849959424) (nat_lit 35) .leaf) (nat_lit
  54975850029072) (nat_lit 27) .leaf)) (nat_lit 54976135036928) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 54976135102464) (nat_lit 59) .leaf) (nat_lit 54976135172112) (nat_lit 35) .leaf)
  (nat_lit 54976420249600) (nat_lit 51) (.node .leaf (nat_lit 54976420315152) (nat_lit 51)
  .leaf)))) (nat_lit 55044300865536) (nat_lit 82) (.node (.node (.node (.node (.node .leaf
  (nat_lit 55044300931072) (nat_lit 82) .leaf) (nat_lit 55044301000704) (nat_lit 35) .leaf)
  (nat_lit 55044301070592) (nat_lit 27) (.node (.node .leaf (nat_lit 55044569300992) (nat_lit 82)
  .leaf) (nat_lit 55044569366528) (nat_lit 82) .leaf)) (nat_lit 55044569436160) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 55044569506064) (nat_lit 27) .leaf) (nat_lit 55044854513664)
  (nat_lit 59) .leaf) (nat_lit 55044854579200) (nat_lit 59) (.node .leaf (nat_lit 55044854648848)
  (nat_lit 35) .leaf))) (nat_lit 55117315309568) (nat_lit 75) (.node (.node (.node (.node .leaf
  (nat_lit 55117315375104) (nat_lit 75) .leaf) (nat_lit 55117315444992) (nat_lit 35) .leaf)
  (nat_lit 55117583745024) (nat_lit 75) (.node (.node .leaf (nat_lit 55117583810560) (nat_lit 75)
  .leaf) (nat_lit 55117583880448) (nat_lit 35) .leaf)) (nat_lit 55190329753600) (nat_lit 67)
  (.node (.node (.node .leaf (nat_lit 55190329819392) (nat_lit 67) .leaf) (nat_lit 56075093016576)
  (nat_lit 82) .leaf) (nat_lit 56075093086208) (nat_lit 83) (.node .leaf (nat_lit 56075093155840)
  (nat_lit 27) .leaf)))))) (nat_lit 56075093225472) (nat_lit 27) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 56075378229248) (nat_lit 83) .leaf) (nat_lit 56075378298880)
  (nat_lit 83) .leaf) (nat_lit 56075378368512) (nat_lit 27) (.node (.node .leaf (nat_lit
  56075663441920) (nat_lit 51) .leaf) (nat_lit 56075663511552) (nat_lit 51) .leaf)) (nat_lit
  56148107460608) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 56148107530240) (nat_lit 83)
  .leaf) (nat_lit 56148107599872) (nat_lit 27) .leaf) (nat_lit 56148392673280) (nat_lit 83) (.node
  (.node .leaf (nat_lit 56148392742912) (nat_lit 83) .leaf) (nat_lit 56148392812544) (nat_lit 27)
  .leaf))) (nat_lit 56221121904640) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  56221121974272) (nat_lit 67) .leaf) (nat_lit 71537243783168) (nat_lit 90) .leaf) (nat_lit
  71537243848704) (nat_lit 34) (.node (.node .leaf (nat_lit 71537243914240) (nat_lit 34) .leaf)
  (nat_lit 71537243984144) (nat_lit 35) .leaf)) (nat_lit 71537512218624) (nat_lit 58) (.node
  (.node (.node .leaf (nat_lit 71537512284160) (nat_lit 34) .leaf) (nat_lit 71537512349712)
  (nat_lit 35) .leaf) (nat_lit 71537512419616) (nat_lit 11) (.node .leaf (nat_lit 71537780654080)
  (nat_lit 58) .leaf)))) (nat_lit 71537780719632) (nat_lit 35) (.node (.node (.node (.node (.node
  .leaf (nat_lit 71537780785184) (nat_lit 11) .leaf) (nat_lit 71537780855088) (nat_lit 11) .leaf)
  (nat_lit 71605963259904) (nat_lit 74) (.node (.node .leaf (nat_lit 71605963325440) (nat_lit 34)
  .leaf) (nat_lit 71605963391232) (nat_lit 35) .leaf)) (nat_lit 71605963461136) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 71606231695360) (nat_lit 58) .leaf) (nat_lit 71606231760896)
  (nat_lit 34) .leaf) (nat_lit 71606231826704) (nat_lit 35) (.node (.node .leaf (nat_lit
  71606231896608) (nat_lit 11) .leaf) (nat_lit 71606501179392) (nat_lit 59) .leaf))) (nat_lit
  71606501244944) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 71606501310752) (nat_lit
  11) .leaf) (nat_lit 71674682736640) (nat_lit 74) .leaf) (nat_lit 71674682802432) (nat_lit 35)
  (.node (.node .leaf (nat_lit 71674682868224) (nat_lit 19) .leaf) (nat_lit 71674682938128)
  (nat_lit 19) .leaf)) (nat_lit 71674952220672) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  71674952286464) (nat_lit 35) .leaf) (nat_lit 71674952352272) (nat_lit 19) .leaf) (nat_lit
  71675221704704) (nat_lit 43) (.node .leaf (nat_lit 71675221770512) (nat_lit 35) .leaf)))))
  (nat_lit 72636755410944) (nat_lit 82) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  72636755476480) (nat_lit 34) .leaf) (nat_lit 72636755546112) (nat_lit 35) .leaf) (nat_lit
  72636755616016) (nat_lit 27) (.node (.node .leaf (nat_lit 72637023846400) (nat_lit 58) .leaf)
  (nat_lit 72637023911936) (nat_lit 34) .leaf)) (nat_lit 72637023981584) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 72637024051488) (nat_lit 11) .leaf) (nat_lit 72637309059072)
  (nat_lit 59) .leaf) (nat_lit 72637309124624) (nat_lit 35) (.node (.node .leaf (nat_lit
  72637309194272) (nat_lit 11) .leaf) (nat_lit 72705474887680) (nat_lit 74) .leaf))) (nat_lit
  72705474953216) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 72705475023104) (nat_lit
  35) .leaf) (nat_lit 72705475093008) (nat_lit 19) .leaf) (nat_lit 72705743323136) (nat_lit 58)
  (.node (.node .leaf (nat_lit 72705743388672) (nat_lit 34) .leaf) (nat_lit 72705743458576)
  (nat_lit 35) .leaf)) (nat_lit 72705743528480) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  72706029584384) (nat_lit 59) .leaf) (nat_lit 72706029649936) (nat_lit 35) .leaf) (nat_lit
  72706029719840) (nat_lit 11) (.node .leaf (nat_lit 72778489331712) (nat_lit 75) .leaf))))
  (nat_lit 72778489397504) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  72778489467392) (nat_lit 19) .leaf) (nat_lit 72778758815744) (nat_lit 59) .leaf) (nat_lit
  72778758881536) (nat_lit 35) (.node (.node .leaf (nat_lit 72778758951440) (nat_lit 19) .leaf)
  (nat_lit 73736267038720) (nat_lit 82) .leaf)) (nat_lit 73736267108352) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 73736267177984) (nat_lit 27) .leaf) (nat_lit 73736267247888)
  (nat_lit 27) .leaf) (nat_lit 73736552251392) (nat_lit 59) (.node .leaf (nat_lit 73736552321024)
  (nat_lit 35) .leaf))) (nat_lit 73736552390672) (nat_lit 27) (.node (.node (.node (.node .leaf
  (nat_lit 73736837464064) (nat_lit 51) .leaf) (nat_lit 73736837533712) (nat_lit 35) .leaf)
  (nat_lit 73809281482752) (nat_lit 75) (.node (.node .leaf (nat_lit 73809281552384) (nat_lit 35)
  .leaf) (nat_lit 73809281622272) (nat_lit 27) .leaf)) (nat_lit 73809566695424) (nat_lit 59)
  (.node (.node (.node .leaf (nat_lit 73809566765056) (nat_lit 35) .leaf) (nat_lit 73809566834960)
  (nat_lit 27) .leaf) (nat_lit 73882295926784) (nat_lit 67) (.node .leaf (nat_lit 73882295996672)
  (nat_lit 35) .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ24 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141538691782746660) (nat_lit
  43) .leaf) (nat_lit 4951760157141538692337303584) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141538760502153745) (nat_lit 43) .leaf)) (nat_lit 4951760157141539791294308625)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141539864308683008) (nat_lit 43) .leaf)
  (nat_lit 4951760157141556284505657648) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141556284791849008) (nat_lit 43) .leaf))) (nat_lit 4951760157141556352956699168)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141556353226113312) (nat_lit 43)
  .leaf) (nat_lit 4951760157141556353512308768) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141556421407740688) (nat_lit 43) .leaf)) (nat_lit 4951760157141556421677154832)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141556421946573072) (nat_lit 43) .leaf)
  (nat_lit 4951760157141556494423163648) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141556494692581888) (nat_lit 43) .leaf)))) (nat_lit 4951760157141557383748854048)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 4951760157141557384033996832) (nat_lit
  43) .leaf) (nat_lit 4951760157141557384320188448) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141557452199895568) (nat_lit 43) .leaf)) (nat_lit 4951760157141557452468261136)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141557452468331041) (nat_lit 43) .leaf)
  (nat_lit 4951760157141557452468331042) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141557452754452496) (nat_lit 43) .leaf))) (nat_lit 4951760157141557452754522400)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141557525214269952) (nat_lit 43)
  .leaf) (nat_lit 4951760157141557525483684096) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141557525483754000) (nat_lit 43) .leaf)) (nat_lit 4951760157141557598229692928)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141558483277193232) (nat_lit 43) .leaf)
  (nat_lit 4951760157141558483562336272) (nat_lit 43) .leaf)))) (nat_lit
  4951760157141558556006424832) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141558556291567616) (nat_lit 43) .leaf) (nat_lit 4951760157141558556291637520)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141558629020799232) (nat_lit 43) .leaf)) (nat_lit
  4951760157141575044922876464) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141575045209067824) (nat_lit 43) .leaf) (nat_lit 4951760157141575113373917984)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141575113643332128) (nat_lit 43) .leaf))) (nat_lit
  4951760157141575113929523488) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  4951760157141575186389340944) (nat_lit 43) .leaf) (nat_lit 4951760157141575186658755088)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141576144166072864) (nat_lit 43) .leaf)) (nat_lit
  4951760157141576144451215648) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141576144737407008) (nat_lit 43) .leaf) (nat_lit 4951760157141576217180447248)
  (nat_lit 43) .leaf))) (nat_lit 4951760157141576217466638608) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141576217466708512) (nat_lit 43) .leaf) (nat_lit
  4951760157141576290195870208) (nat_lit 43) (.node .leaf (nat_lit 4951760157141577247989379344)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141577248274522128) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141577321003753728) (nat_lit 43) .leaf) (nat_lit
  4951760157141593805626286640) (nat_lit 43) (.node .leaf (nat_lit 4951760157141593878355518240)
  (nat_lit 43) .leaf))) (nat_lit 4951760157141593878641709600) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141594909163401760) (nat_lit 43) .leaf) (nat_lit
  4951760157141594909449593120) (nat_lit 43) (.node .leaf (nat_lit 4951760157141594982178824720)
  (nat_lit 43) .leaf)) (nat_lit 9903520314283097317349466672) (nat_lit 43) (.node (.node .leaf
  (nat_lit 9903520314283097390078698272) (nat_lit 43) .leaf) (nat_lit
  9903520314283116082061652784) (nat_lit 43) .leaf)))))
theorem hP24 : tP24.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 8191) As24 tP24) = true
  :=
  by decide +kernel
theorem hQ24 : tQ24.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 8947848) (nat_lit 72)
  Et24 tP24 tQ24) = true :=
  by decide +kernel
theorem class24 : PoleClass 3 5 A24 E24 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V24 (nat_lit 72) tP24 tQ24 p l :=
  poleClass_of_checks F24 (As := As24) (nz := (nat_lit 8191)) (Es := Es24)
    (Et := Et24) (C := C24) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP24 hQ24 (by decide +kernel)
theorem codes24 : codesOk 3 5 (nat_lit 27) A24 E24 tE24 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 24. -/
def tL24 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node (.node .leaf (nat_lit 69921)
  (nat_lit 3) .leaf) (nat_lit 69922) (nat_lit 3) .leaf)) (nat_lit 69937) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 69938) (nat_lit 3) .leaf) (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit
  70162) (nat_lit 3) (.node (.node .leaf (nat_lit 70163) (nat_lit 3) .leaf) (nat_lit 70177)
  (nat_lit 3) .leaf))) (nat_lit 70178) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  70417) (nat_lit 2) .leaf) (nat_lit 70418) (nat_lit 2) .leaf) (nat_lit 74001) (nat_lit 3) (.node
  (.node .leaf (nat_lit 74002) (nat_lit 3) .leaf) (nat_lit 74003) (nat_lit 3) .leaf)) (nat_lit
  74017) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 74018) (nat_lit 3) .leaf) (nat_lit 74257)
  (nat_lit 0) .leaf) (nat_lit 74258) (nat_lit 1) (.node .leaf (nat_lit 78097) (nat_lit 2)
  .leaf)))) (nat_lit 135441) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 135442)
  (nat_lit 3) .leaf) (nat_lit 135443) (nat_lit 3) .leaf) (nat_lit 135457) (nat_lit 3) (.node
  (.node .leaf (nat_lit 135458) (nat_lit 3) .leaf) (nat_lit 135697) (nat_lit 0) .leaf)) (nat_lit
  135698) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf) (nat_lit
  139538) (nat_lit 1) .leaf) (nat_lit 1118481) (nat_lit 3) (.node (.node .leaf (nat_lit 1118482)
  (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) .leaf))) (nat_lit 1118497) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118993) (nat_lit 3)
  .leaf) (nat_lit 1122577) (nat_lit 3) (.node (.node .leaf (nat_lit 1122593) (nat_lit 3) .leaf)
  (nat_lit 1184017) (nat_lit 3) .leaf)) (nat_lit 1184033) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 1188113) (nat_lit 3) .leaf) (nat_lit 2167057) (nat_lit 3) .leaf) (nat_lit 2167313)
  (nat_lit 3) (.node .leaf (nat_lit 2171153) (nat_lit 3) .leaf)))))
theorem labs24 : tL24.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V24
  (nat_lit 72) tP24 tQ24 (v % 8) (decL 5 y)) = true :=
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
  (nat_lit 12560) (nat_lit 26) (.node .leaf (nat_lit 16656) (nat_lit 26) .leaf))) (nat_lit
  1048576) (nat_lit 41) (.node (.node (.node .leaf (nat_lit 1048577) (nat_lit 2) .leaf) (nat_lit
  1048592) (nat_lit 10) (.node .leaf (nat_lit 1052704) (nat_lit 10) .leaf)) (nat_lit 1114112)
  (nat_lit 34) (.node (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit 2097168)
  (nat_lit 42) (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf))))) (nat_lit 3145744) (nat_lit
  42) (.node (.node (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit
  16777217) (nat_lit 2) (.node .leaf (nat_lit 16777472) (nat_lit 18) .leaf)) (nat_lit 16781824)
  (nat_lit 18) (.node (.node .leaf (nat_lit 16842752) (nat_lit 34) .leaf) (nat_lit 33554432)
  (nat_lit 49) (.node .leaf (nat_lit 33554688) (nat_lit 50) .leaf))) (nat_lit 33619968) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 50331904) (nat_lit 50) .leaf) (nat_lit 268435456)
  (nat_lit 57) (.node .leaf (nat_lit 268435457) (nat_lit 2) .leaf)) (nat_lit 268435458) (nat_lit
  2) (.node (.node .leaf (nat_lit 268435459) (nat_lit 2) .leaf) (nat_lit 268439552) (nat_lit 26)
  (.node .leaf (nat_lit 268439553) (nat_lit 3) .leaf)))) (nat_lit 268439554) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 268439555) (nat_lit 3) .leaf) (nat_lit 268443648) (nat_lit
  26) (.node .leaf (nat_lit 268443649) (nat_lit 27) .leaf)) (nat_lit 268443664) (nat_lit 26)
  (.node (.node .leaf (nat_lit 268443904) (nat_lit 26) .leaf) (nat_lit 268443920) (nat_lit 26)
  (.node .leaf (nat_lit 268447744) (nat_lit 26) .leaf))) (nat_lit 268447745) (nat_lit 27) (.node
  (.node (.node .leaf (nat_lit 268447760) (nat_lit 26) .leaf) (nat_lit 268447776) (nat_lit 10)
  (.node .leaf (nat_lit 268448000) (nat_lit 26) .leaf)) (nat_lit 268448016) (nat_lit 26) (.node
  (.node .leaf (nat_lit 268448032) (nat_lit 10) .leaf) (nat_lit 268448256) (nat_lit 18) (.node
  .leaf (nat_lit 268448272) (nat_lit 18) .leaf)))))) (nat_lit 268452112) (nat_lit 26) (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 268452128) (nat_lit 10) .leaf) (nat_lit
  268452368) (nat_lit 18) .leaf) (nat_lit 269484032) (nat_lit 42) (.node .leaf (nat_lit 269484033)
  (nat_lit 3) .leaf)) (nat_lit 269488144) (nat_lit 11) (.node (.node .leaf (nat_lit 269492256)
  (nat_lit 11) .leaf) (nat_lit 270532608) (nat_lit 42) (.node .leaf (nat_lit 270532609) (nat_lit
  43) .leaf))) (nat_lit 270532624) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 270536736)
  (nat_lit 11) .leaf) (nat_lit 270598144) (nat_lit 42) (.node .leaf (nat_lit 270598160) (nat_lit
  42) .leaf)) (nat_lit 271581200) (nat_lit 42) (.node (.node .leaf (nat_lit 271581216) (nat_lit
  10) .leaf) (nat_lit 271646736) (nat_lit 42) (.node .leaf (nat_lit 285212672) (nat_lit 50)
  .leaf)))) (nat_lit 285212673) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 285217024)
  (nat_lit 19) .leaf) (nat_lit 285221376) (nat_lit 19) (.node .leaf (nat_lit 286326784) (nat_lit
  35) .leaf)) (nat_lit 301989888) (nat_lit 50) (.node (.node .leaf (nat_lit 301989889) (nat_lit
  51) .leaf) (nat_lit 301990144) (nat_lit 50) (.node .leaf (nat_lit 301994496) (nat_lit 19)
  .leaf))) (nat_lit 302055424) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 302055680)
  (nat_lit 50) .leaf) (nat_lit 318767360) (nat_lit 50) (.node .leaf (nat_lit 318767616) (nat_lit
  18) .leaf)) (nat_lit 318832896) (nat_lit 50) (.node (.node .leaf (nat_lit 536870912) (nat_lit
  57) .leaf) (nat_lit 536870913) (nat_lit 58) (.node .leaf (nat_lit 536875008) (nat_lit 58)
  .leaf))))) (nat_lit 536875009) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  536879104) (nat_lit 26) .leaf) (nat_lit 536879105) (nat_lit 27) (.node .leaf (nat_lit 536883200)
  (nat_lit 26) .leaf)) (nat_lit 536883201) (nat_lit 27) (.node (.node .leaf (nat_lit 536883216)
  (nat_lit 26) .leaf) (nat_lit 536883456) (nat_lit 26) (.node .leaf (nat_lit 536883472) (nat_lit
  26) .leaf))) (nat_lit 536887568) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 536887584)
  (nat_lit 10) .leaf) (nat_lit 536887824) (nat_lit 18) (.node .leaf (nat_lit 536887840) (nat_lit
  10) .leaf)) (nat_lit 537919488) (nat_lit 58) (.node (.node .leaf (nat_lit 537919489) (nat_lit
  59) .leaf) (nat_lit 537923584) (nat_lit 58) (.node .leaf (nat_lit 537923585) (nat_lit 59)
  .leaf)))) (nat_lit 537927696) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 537931808)
  (nat_lit 11) .leaf) (nat_lit 537932064) (nat_lit 11) (.node .leaf (nat_lit 537936176) (nat_lit
  11) .leaf)) (nat_lit 538968064) (nat_lit 42) (.node (.node .leaf (nat_lit 538968065) (nat_lit
  43) .leaf) (nat_lit 538972176) (nat_lit 43) (.node .leaf (nat_lit 538976288) (nat_lit 11)
  .leaf))) (nat_lit 538980400) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 540016656)
  (nat_lit 42) .leaf) (nat_lit 540020768) (nat_lit 11) (.node .leaf (nat_lit 540024880) (nat_lit
  11) .leaf)) (nat_lit 540082176) (nat_lit 42) (.node (.node .leaf (nat_lit 540082192) (nat_lit
  42) .leaf) (nat_lit 540086304) (nat_lit 11) (.node .leaf (nat_lit 553648128) (nat_lit 58)
  .leaf))))))) (nat_lit 553648129) (nat_lit 59) (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 553652224) (nat_lit 58) .leaf) (nat_lit 553652225) (nat_lit 59) .leaf)
  (nat_lit 553656576) (nat_lit 27) (.node .leaf (nat_lit 553660928) (nat_lit 19) .leaf)) (nat_lit
  553660944) (nat_lit 19) (.node (.node .leaf (nat_lit 553665296) (nat_lit 19) .leaf) (nat_lit
  554696704) (nat_lit 58) (.node .leaf (nat_lit 554700800) (nat_lit 58) .leaf))) (nat_lit
  554705168) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 555810816) (nat_lit 43) .leaf)
  (nat_lit 555814928) (nat_lit 43) (.node .leaf (nat_lit 556924944) (nat_lit 35) .leaf)) (nat_lit
  570425344) (nat_lit 50) (.node (.node .leaf (nat_lit 570425345) (nat_lit 51) .leaf) (nat_lit
  570429696) (nat_lit 51) (.node .leaf (nat_lit 570434048) (nat_lit 19) .leaf)))) (nat_lit
  570438400) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 571539456) (nat_lit 51)
  .leaf) (nat_lit 571543808) (nat_lit 51) (.node .leaf (nat_lit 572653568) (nat_lit 35) .leaf))
  (nat_lit 587202816) (nat_lit 50) (.node (.node .leaf (nat_lit 587207168) (nat_lit 19) .leaf)
  (nat_lit 587211520) (nat_lit 19) (.node .leaf (nat_lit 587268096) (nat_lit 50) .leaf))) (nat_lit
  587268352) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 587272704) (nat_lit 19) .leaf)
  (nat_lit 588382464) (nat_lit 35) (.node .leaf (nat_lit 805306368) (nat_lit 57) .leaf)) (nat_lit
  805310464) (nat_lit 58) (.node (.node .leaf (nat_lit 805310465) (nat_lit 59) .leaf) (nat_lit
  805314560) (nat_lit 26) (.node .leaf (nat_lit 805314561) (nat_lit 27) .leaf))))) (nat_lit
  805318656) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 805318657) (nat_lit
  27) .leaf) (nat_lit 805323024) (nat_lit 26) (.node .leaf (nat_lit 806354944) (nat_lit 58)
  .leaf)) (nat_lit 806359040) (nat_lit 58) (.node (.node .leaf (nat_lit 806359041) (nat_lit 59)
  .leaf) (nat_lit 806363136) (nat_lit 26) (.node .leaf (nat_lit 806363137) (nat_lit 27) .leaf)))
  (nat_lit 806367248) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 806371616) (nat_lit 11)
  .leaf) (nat_lit 807403520) (nat_lit 42) (.node .leaf (nat_lit 807407616) (nat_lit 42) .leaf))
  (nat_lit 807407617) (nat_lit 43) (.node (.node .leaf (nat_lit 807411728) (nat_lit 27) .leaf)
  (nat_lit 807415840) (nat_lit 11) (.node .leaf (nat_lit 807420208) (nat_lit 11) .leaf))))
  (nat_lit 808452096) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 808456208) (nat_lit
  43) .leaf) (nat_lit 808460320) (nat_lit 11) (.node .leaf (nat_lit 808464432) (nat_lit 11)
  .leaf)) (nat_lit 822083584) (nat_lit 58) (.node (.node .leaf (nat_lit 822087680) (nat_lit 58)
  .leaf) (nat_lit 822087681) (nat_lit 59) (.node .leaf (nat_lit 822091776) (nat_lit 26) .leaf)))
  (nat_lit 822091777) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 822096128) (nat_lit 27)
  .leaf) (nat_lit 822100496) (nat_lit 19) (.node .leaf (nat_lit 823132160) (nat_lit 58) .leaf))
  (nat_lit 823136256) (nat_lit 58) (.node (.node .leaf (nat_lit 823136257) (nat_lit 59) .leaf)
  (nat_lit 823140352) (nat_lit 26) (.node .leaf (nat_lit 823140353) (nat_lit 27) .leaf))))))
  (nat_lit 823144720) (nat_lit 27) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
  75557863725914592911648) (nat_lit 43) (.node .leaf (nat_lit 75557863725914608640528) (nat_lit
  43) .leaf)) (nat_lit 75557863725914609750288) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914860302609) (nat_lit 43) .leaf) (nat_lit 75557863725914861346833) (nat_lit 43)
  .leaf))) (nat_lit 75557863725914861351200) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914862391313) (nat_lit 43) .leaf) (nat_lit 75557863725914862395424) (nat_lit
  43) (.node .leaf (nat_lit 75557863725914877075713) (nat_lit 43) .leaf)) (nat_lit
  75557863725914877080080) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914878119937)
  (nat_lit 43) .leaf) (nat_lit 75557863725914878124304) (nat_lit 43) .leaf)) (nat_lit
  75557863725914878124305) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914878128672) (nat_lit 43) .leaf) (nat_lit 75557863725914879234064) (nat_lit 43)
  .leaf) (nat_lit 75557863725914879238432) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914893848833) (nat_lit 43) .leaf) (nat_lit 75557863725914893853184) (nat_lit 43)
  .leaf)))) (nat_lit 75557863725914894962944) (nat_lit 43) (.node (.node (.node (.node (.node
  .leaf (nat_lit 75557863725914894967312) (nat_lit 43) .leaf) (nat_lit 75557863725915146563857)
  (nat_lit 43) (.node .leaf (nat_lit 75557863725915146568224) (nat_lit 43) .leaf)) (nat_lit
  75557863725915147608081) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915147612448)
  (nat_lit 43) .leaf) (nat_lit 75557863725915147616816) (nat_lit 43) .leaf)) (nat_lit
  75557863725915148722208) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725915148726576) (nat_lit 43) .leaf) (nat_lit 75557863725915163336961) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915163341328) (nat_lit 43) .leaf)) (nat_lit
  75557863725915163345696) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915164451088)
  (nat_lit 43) .leaf) (nat_lit 75557863725915164455456) (nat_lit 43) .leaf))) (nat_lit
  75557863725915165565216) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  75557863725915180179968) (nat_lit 43) .leaf) (nat_lit 75557863725915180184336) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915181294096) (nat_lit 43) .leaf)) (nat_lit
  75557863725915432829472) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915433939232)
  (nat_lit 43) .leaf) (nat_lit 75557863725915433943600) (nat_lit 43) .leaf)) (nat_lit
  75557863725915449668112) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725915449672480) (nat_lit 43) .leaf) (nat_lit 75557863725915450782240) (nat_lit 43)
  .leaf) (nat_lit 151115727451828915277827) (nat_lit 43) (.node (.node .leaf (nat_lit
  151115727451829487874593) (nat_lit 43) .leaf) (nat_lit 151115727451829774205744) (nat_lit 43)
  .leaf)))))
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
  (nat_lit 70163) (nat_lit 2) .leaf) (nat_lit 70177) (nat_lit 2) (.node (.node .leaf (nat_lit
  70178) (nat_lit 2) .leaf) (nat_lit 70417) (nat_lit 1) .leaf))) (nat_lit 70418) (nat_lit 1)
  (.node (.node (.node (.node .leaf (nat_lit 70433) (nat_lit 1) .leaf) (nat_lit 70673) (nat_lit 1)
  .leaf) (nat_lit 74001) (nat_lit 3) (.node (.node .leaf (nat_lit 74002) (nat_lit 2) .leaf)
  (nat_lit 74003) (nat_lit 2) .leaf)) (nat_lit 74017) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 74018) (nat_lit 2) .leaf) (nat_lit 74257) (nat_lit 1) .leaf) (nat_lit 74258) (nat_lit
  1) (.node (.node .leaf (nat_lit 74273) (nat_lit 1) .leaf) (nat_lit 74513) (nat_lit 1) .leaf))))
  (nat_lit 78097) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 135441) (nat_lit
  3) .leaf) (nat_lit 135442) (nat_lit 2) (.node .leaf (nat_lit 135443) (nat_lit 2) .leaf))
  (nat_lit 135457) (nat_lit 2) (.node (.node .leaf (nat_lit 135697) (nat_lit 1) .leaf) (nat_lit
  135698) (nat_lit 1) .leaf)) (nat_lit 135953) (nat_lit 1) (.node (.node (.node .leaf (nat_lit
  139537) (nat_lit 0) .leaf) (nat_lit 1118481) (nat_lit 3) .leaf) (nat_lit 1118482) (nat_lit 3)
  (.node (.node .leaf (nat_lit 1118497) (nat_lit 3) .leaf) (nat_lit 1118737) (nat_lit 3) .leaf)))
  (nat_lit 1118993) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1118994) (nat_lit 2)
  .leaf) (nat_lit 1119009) (nat_lit 2) .leaf) (nat_lit 1119249) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3) .leaf)) (nat_lit 1184017)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf) (nat_lit 1188113)
  (nat_lit 3) .leaf) (nat_lit 2167057) (nat_lit 3) (.node (.node .leaf (nat_lit 2167313) (nat_lit
  3) .leaf) (nat_lit 2167825) (nat_lit 3) .leaf)))))
theorem labs25 : tL25.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V25
  (nat_lit 56) tP25 tQ25 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 25 with their checks. -/
noncomputable def cert25 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 28), A25, E25, tE25, tL25, _, class25, codes25, labs25⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
