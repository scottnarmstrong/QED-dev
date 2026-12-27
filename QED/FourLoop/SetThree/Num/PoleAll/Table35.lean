/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone43

/-!
# Classes of faces: tables of the pole orders

For the classes 76 to 76 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP76 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit 16)
  (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 18) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 256)
  (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 258) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) .leaf)
  (nat_lit 514) (nat_lit 2) (.node .leaf (nat_lit 768) (nat_lit 17) .leaf)) (nat_lit 769) (nat_lit
  18) (.node (.node (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097) (nat_lit 2)
  .leaf) (nat_lit 4098) (nat_lit 2) (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf)))) (nat_lit
  8193) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)
  (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 65538) (nat_lit 2) (.node (.node .leaf (nat_lit
  65552) (nat_lit 10) .leaf) (nat_lit 65553) (nat_lit 3) .leaf)) (nat_lit 65554) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 65568) (nat_lit 10) .leaf) (nat_lit 65569) (nat_lit 11)
  .leaf) (nat_lit 65570) (nat_lit 3) (.node .leaf (nat_lit 65584) (nat_lit 10) .leaf))) (nat_lit
  65585) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf)
  (nat_lit 65793) (nat_lit 3) .leaf) (nat_lit 65794) (nat_lit 3) (.node .leaf (nat_lit 66048)
  (nat_lit 18) .leaf)) (nat_lit 66049) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 66050)
  (nat_lit 3) .leaf) (nat_lit 66304) (nat_lit 18) .leaf) (nat_lit 66305) (nat_lit 19) (.node .leaf
  (nat_lit 69632) (nat_lit 26) .leaf))))) (nat_lit 69633) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 69634) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit 26) .leaf)
  (nat_lit 73729) (nat_lit 27) (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit
  131073) (nat_lit 34) .leaf)) (nat_lit 131088) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  131089) (nat_lit 35) .leaf) (nat_lit 131090) (nat_lit 3) .leaf) (nat_lit 131104) (nat_lit 10)
  (.node .leaf (nat_lit 131105) (nat_lit 11) .leaf))) (nat_lit 131106) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 131120) (nat_lit 10) .leaf) (nat_lit 131121) (nat_lit 11) .leaf)
  (nat_lit 131328) (nat_lit 34) (.node .leaf (nat_lit 131329) (nat_lit 35) .leaf)) (nat_lit
  131330) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 131344) (nat_lit 34) .leaf) (nat_lit
  131345) (nat_lit 35) .leaf) (nat_lit 131346) (nat_lit 3) (.node .leaf (nat_lit 131584) (nat_lit
  18) .leaf)))) (nat_lit 131585) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  131586) (nat_lit 3) .leaf) (nat_lit 131840) (nat_lit 18) .leaf) (nat_lit 131841) (nat_lit 19)
  (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf)) (nat_lit 135169) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 135170) (nat_lit 3) .leaf) (nat_lit 139264) (nat_lit 26) .leaf) (nat_lit
  139265) (nat_lit 27) (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf))) (nat_lit 1048832)
  (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 1049088) (nat_lit 18) .leaf) (nat_lit
  2097152) (nat_lit 41) .leaf) (nat_lit 2097408) (nat_lit 42) (.node .leaf (nat_lit 3145728)
  (nat_lit 41) .leaf)) (nat_lit 16777216) (nat_lit 49) (.node (.node (.node .leaf (nat_lit
  33554432) (nat_lit 49) .leaf) (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit 268435472)
  (nat_lit 10) (.node .leaf (nat_lit 268435488) (nat_lit 10) .leaf)))))) (nat_lit 268435489)
  (nat_lit 10) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 268435490) (nat_lit
  2) .leaf) (nat_lit 268435504) (nat_lit 10) .leaf) (nat_lit 268435505) (nat_lit 10) (.node (.node
  .leaf (nat_lit 268501024) (nat_lit 10) .leaf) (nat_lit 268501025) (nat_lit 11) .leaf)) (nat_lit
  268501026) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 268501040) (nat_lit 10) .leaf)
  (nat_lit 268501041) (nat_lit 11) .leaf) (nat_lit 268566576) (nat_lit 10) (.node .leaf (nat_lit
  268566577) (nat_lit 11) .leaf))) (nat_lit 269484032) (nat_lit 42) (.node (.node (.node (.node
  .leaf (nat_lit 270532608) (nat_lit 42) .leaf) (nat_lit 271581184) (nat_lit 42) .leaf) (nat_lit
  285212672) (nat_lit 50) (.node .leaf (nat_lit 301989888) (nat_lit 50) .leaf)) (nat_lit
  536870912) (nat_lit 57) (.node (.node (.node .leaf (nat_lit 536870928) (nat_lit 58) .leaf)
  (nat_lit 536870944) (nat_lit 10) .leaf) (nat_lit 536870960) (nat_lit 10) (.node .leaf (nat_lit
  536870961) (nat_lit 10) .leaf)))) (nat_lit 536936496) (nat_lit 10) (.node (.node (.node (.node
  (.node .leaf (nat_lit 536936497) (nat_lit 11) .leaf) (nat_lit 537919488) (nat_lit 58) .leaf)
  (nat_lit 537919504) (nat_lit 58) (.node (.node .leaf (nat_lit 538968064) (nat_lit 42) .leaf)
  (nat_lit 540016640) (nat_lit 42) .leaf)) (nat_lit 553648128) (nat_lit 58) (.node (.node (.node
  .leaf (nat_lit 570425344) (nat_lit 50) .leaf) (nat_lit 4294967296) (nat_lit 65) .leaf) (nat_lit
  68719476736) (nat_lit 73) (.node .leaf (nat_lit 68719480832) (nat_lit 26) .leaf))) (nat_lit
  68719484928) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 68719484929) (nat_lit 26)
  .leaf) (nat_lit 68719550464) (nat_lit 26) .leaf) (nat_lit 68719550465) (nat_lit 27) (.node .leaf
  (nat_lit 68720525312) (nat_lit 42) .leaf)) (nat_lit 68721573888) (nat_lit 42) (.node (.node
  (.node .leaf (nat_lit 68722622464) (nat_lit 42) .leaf) (nat_lit 68991057920) (nat_lit 42) .leaf)
  (nat_lit 73014444032) (nat_lit 66) (.node .leaf (nat_lit 137438953472) (nat_lit 73) .leaf)))))
  (nat_lit 137438957568) (nat_lit 74) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  137438961664) (nat_lit 26) .leaf) (nat_lit 137440002048) (nat_lit 74) .leaf) (nat_lit
  137440006144) (nat_lit 74) (.node (.node .leaf (nat_lit 137441050624) (nat_lit 42) .leaf)
  (nat_lit 137442099200) (nat_lit 42) .leaf)) (nat_lit 141733920768) (nat_lit 74) (.node (.node
  (.node .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf) (nat_lit 1099511628032) (nat_lit 18)
  .leaf) (nat_lit 1099511628288) (nat_lit 18) (.node .leaf (nat_lit 1099511628544) (nat_lit 18)
  .leaf))) (nat_lit 1099511628545) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit
  1099511694080) (nat_lit 18) .leaf) (nat_lit 1099511694081) (nat_lit 19) .leaf) (nat_lit
  1099528404992) (nat_lit 50) (.node .leaf (nat_lit 1099545182208) (nat_lit 50) .leaf)) (nat_lit
  1099813617664) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1103806595072) (nat_lit 66)
  .leaf) (nat_lit 2199023255552) (nat_lit 81) .leaf) (nat_lit 2199023255808) (nat_lit 82) (.node
  .leaf (nat_lit 2199023256064) (nat_lit 18) .leaf)))) (nat_lit 2199023256320) (nat_lit 18) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2199040032768) (nat_lit 82) .leaf) (nat_lit
  2199040033024) (nat_lit 82) .leaf) (nat_lit 2199056809984) (nat_lit 50) (.node .leaf (nat_lit
  2203318222848) (nat_lit 82) .leaf)) (nat_lit 17592186044416) (nat_lit 89) (.node (.node (.node
  .leaf (nat_lit 17592186044672) (nat_lit 18) .leaf) (nat_lit 17592186044928) (nat_lit 18) .leaf)
  (nat_lit 17592186045184) (nat_lit 18) (.node .leaf (nat_lit 17592186109952) (nat_lit 34)
  .leaf))) (nat_lit 17592186110208) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit
  17592186110464) (nat_lit 19) .leaf) (nat_lit 17592186110720) (nat_lit 19) .leaf) (nat_lit
  17592186175488) (nat_lit 34) (.node .leaf (nat_lit 17592186175489) (nat_lit 34) .leaf)) (nat_lit
  17592186175504) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 17592186175505) (nat_lit 35)
  .leaf) (nat_lit 17592186175506) (nat_lit 3) .leaf) (nat_lit 17592186175744) (nat_lit 35) (.node
  .leaf (nat_lit 17592186175745) (nat_lit 35) .leaf))))))) (nat_lit 17592186175746) (nat_lit 3)
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17592186175760) (nat_lit
  35) .leaf) (nat_lit 17592186175761) (nat_lit 35) .leaf) (nat_lit 17592186175762) (nat_lit 3)
  (.node (.node .leaf (nat_lit 17592186176000) (nat_lit 19) .leaf) (nat_lit 17592186176001)
  (nat_lit 19) .leaf)) (nat_lit 17592186176002) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  17592186176256) (nat_lit 19) .leaf) (nat_lit 17592186176257) (nat_lit 19) .leaf) (nat_lit
  17592186179584) (nat_lit 34) (.node .leaf (nat_lit 17592186179585) (nat_lit 35) .leaf)))
  (nat_lit 17592186179586) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17592187092992)
  (nat_lit 42) .leaf) (nat_lit 17592187093248) (nat_lit 19) .leaf) (nat_lit 17592187093504)
  (nat_lit 19) (.node .leaf (nat_lit 17592188141568) (nat_lit 42) .leaf)) (nat_lit 17592188141824)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 17592189190144) (nat_lit 42) .leaf) (nat_lit
  17592454479872) (nat_lit 58) .leaf) (nat_lit 17592454545424) (nat_lit 11) (.node .leaf (nat_lit
  17592454610976) (nat_lit 11) .leaf)))) (nat_lit 17592454610977) (nat_lit 11) (.node (.node
  (.node (.node (.node .leaf (nat_lit 17592454610978) (nat_lit 3) .leaf) (nat_lit 17592455528448)
  (nat_lit 43) .leaf) (nat_lit 17592456577024) (nat_lit 43) (.node (.node .leaf (nat_lit
  17592457625600) (nat_lit 43) .leaf) (nat_lit 17592722915328) (nat_lit 58) .leaf)) (nat_lit
  17592722915344) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 17592722980896) (nat_lit 11)
  .leaf) (nat_lit 17592723046448) (nat_lit 11) .leaf) (nat_lit 17592723046449) (nat_lit 11) (.node
  .leaf (nat_lit 17592723963904) (nat_lit 59) .leaf))) (nat_lit 17592723963920) (nat_lit 59)
  (.node (.node (.node (.node .leaf (nat_lit 17592725012480) (nat_lit 43) .leaf) (nat_lit
  17592726061056) (nat_lit 43) .leaf) (nat_lit 17592739692544) (nat_lit 58) (.node .leaf (nat_lit
  17660905521152) (nat_lit 74) .leaf)) (nat_lit 17660905590784) (nat_lit 27) (.node (.node (.node
  .leaf (nat_lit 17660905660416) (nat_lit 27) .leaf) (nat_lit 17660905660417) (nat_lit 27) .leaf)
  (nat_lit 17660906569728) (nat_lit 43) (.node .leaf (nat_lit 17660907618304) (nat_lit 43)
  .leaf))))) (nat_lit 17660908666880) (nat_lit 43) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 17661176053760) (nat_lit 43) .leaf) (nat_lit 17661177102336) (nat_lit 43) .leaf)
  (nat_lit 17661445537792) (nat_lit 43) (.node (.node .leaf (nat_lit 17729624997888) (nat_lit 74)
  .leaf) (nat_lit 17729625001984) (nat_lit 74) .leaf)) (nat_lit 17729625071616) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 17729626046464) (nat_lit 75) .leaf) (nat_lit 17729626050560)
  (nat_lit 75) .leaf) (nat_lit 17729627095040) (nat_lit 43) (.node .leaf (nat_lit 17729628143616)
  (nat_lit 43) .leaf))) (nat_lit 17729896579072) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 17733919965184) (nat_lit 74) .leaf) (nat_lit 18691697672192) (nat_lit 82) .leaf)
  (nat_lit 18691697672448) (nat_lit 19) (.node .leaf (nat_lit 18691697672704) (nat_lit 19) .leaf))
  (nat_lit 18691697672960) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 18691697738240)
  (nat_lit 19) .leaf) (nat_lit 18691697738496) (nat_lit 19) .leaf) (nat_lit 18691697804032)
  (nat_lit 19) (.node .leaf (nat_lit 18691697804033) (nat_lit 19) .leaf)))) (nat_lit
  18691982884864) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit 18692268097536)
  (nat_lit 51) .leaf) (nat_lit 18764712116224) (nat_lit 67) .leaf) (nat_lit 19791209299968)
  (nat_lit 82) (.node .leaf (nat_lit 19791209300224) (nat_lit 83) .leaf)) (nat_lit 19791209300480)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 19791209300736) (nat_lit 19) .leaf) (nat_lit
  19791209366272) (nat_lit 19) .leaf) (nat_lit 19791226077184) (nat_lit 82) (.node .leaf (nat_lit
  19791226077440) (nat_lit 83) .leaf))) (nat_lit 19791511289856) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 19795504267264) (nat_lit 82) .leaf) (nat_lit 35184372088832) (nat_lit 89)
  .leaf) (nat_lit 35184372089088) (nat_lit 90) (.node .leaf (nat_lit 35184372089344) (nat_lit 18)
  .leaf)) (nat_lit 35184372089600) (nat_lit 18) (.node (.node (.node .leaf (nat_lit
  35184372154368) (nat_lit 90) .leaf) (nat_lit 35184372154624) (nat_lit 91) .leaf) (nat_lit
  35184372154880) (nat_lit 19) (.node .leaf (nat_lit 35184372155136) (nat_lit 19) .leaf))))))
  (nat_lit 35184372219904) (nat_lit 34) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 35184372220160) (nat_lit 35) .leaf) (nat_lit 35184372220416) (nat_lit 19) .leaf)
  (nat_lit 35184372220672) (nat_lit 19) (.node (.node .leaf (nat_lit 35184373137408) (nat_lit 90)
  .leaf) (nat_lit 35184373137664) (nat_lit 91) .leaf)) (nat_lit 35184373137920) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 35184373202944) (nat_lit 90) .leaf) (nat_lit 35184373203200)
  (nat_lit 91) .leaf) (nat_lit 35184373203456) (nat_lit 19) (.node .leaf (nat_lit 35184374185984)
  (nat_lit 42) .leaf))) (nat_lit 35184374186240) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 35184375234560) (nat_lit 42) .leaf) (nat_lit 35184640524288) (nat_lit 90) .leaf)
  (nat_lit 35184640524544) (nat_lit 90) (.node .leaf (nat_lit 35184640589824) (nat_lit 90) .leaf))
  (nat_lit 35184640590080) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 35184640655376)
  (nat_lit 35) .leaf) (nat_lit 35184640655632) (nat_lit 35) .leaf) (nat_lit 35184641572864)
  (nat_lit 91) (.node .leaf (nat_lit 35184641573120) (nat_lit 91) .leaf)))) (nat_lit
  35184641638400) (nat_lit 91) (.node (.node (.node (.node (.node .leaf (nat_lit 35184641638656)
  (nat_lit 91) .leaf) (nat_lit 35184642621440) (nat_lit 43) .leaf) (nat_lit 35184642621696)
  (nat_lit 43) (.node .leaf (nat_lit 35184643670016) (nat_lit 43) .leaf)) (nat_lit 35184908959744)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 35184909025296) (nat_lit 59) .leaf) (nat_lit
  35184909090848) (nat_lit 11) .leaf) (nat_lit 35184910008320) (nat_lit 59) (.node .leaf (nat_lit
  35184910073872) (nat_lit 59) .leaf))) (nat_lit 35184911056896) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 35184912105472) (nat_lit 43) .leaf) (nat_lit 35253091565568) (nat_lit 90)
  .leaf) (nat_lit 35253091631104) (nat_lit 90) (.node .leaf (nat_lit 35253091700736) (nat_lit 35)
  .leaf)) (nat_lit 35253092614144) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  35253092679680) (nat_lit 91) .leaf) (nat_lit 35253093662720) (nat_lit 43) .leaf) (nat_lit
  35253094711296) (nat_lit 43) (.node .leaf (nat_lit 35253361049600) (nat_lit 91) .leaf)))))
  (nat_lit 35253361115136) (nat_lit 91) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  35253362098176) (nat_lit 43) .leaf) (nat_lit 35253363146752) (nat_lit 43) .leaf) (nat_lit
  35253630533632) (nat_lit 43) (.node (.node .leaf (nat_lit 35253631582208) (nat_lit 43) .leaf)
  (nat_lit 35321811042304) (nat_lit 74) .leaf)) (nat_lit 35321811111936) (nat_lit 75) (.node
  (.node (.node .leaf (nat_lit 35321811181568) (nat_lit 27) .leaf) (nat_lit 35321812090880)
  (nat_lit 75) .leaf) (nat_lit 35321812160512) (nat_lit 75) (.node .leaf (nat_lit 35321813139456)
  (nat_lit 43) .leaf))) (nat_lit 35321814188032) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 35322081574912) (nat_lit 43) .leaf) (nat_lit 35322082623488) (nat_lit 43) .leaf)
  (nat_lit 35322351058944) (nat_lit 43) (.node .leaf (nat_lit 36283883716608) (nat_lit 90) .leaf))
  (nat_lit 36283883716864) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 36283883717120)
  (nat_lit 19) .leaf) (nat_lit 36283883717376) (nat_lit 19) .leaf) (nat_lit 36283883782400)
  (nat_lit 91) (.node .leaf (nat_lit 36283883782656) (nat_lit 19) .leaf)))) (nat_lit
  36283883782912) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 36283883848192)
  (nat_lit 19) .leaf) (nat_lit 36283883848448) (nat_lit 19) .leaf) (nat_lit 36284152152064)
  (nat_lit 90) (.node .leaf (nat_lit 36284152152320) (nat_lit 91) .leaf)) (nat_lit 36284152217856)
  (nat_lit 91) (.node (.node (.node .leaf (nat_lit 36284437364736) (nat_lit 59) .leaf) (nat_lit
  36352603193344) (nat_lit 90) .leaf) (nat_lit 36425617637376) (nat_lit 75) (.node .leaf (nat_lit
  37383395344384) (nat_lit 82) .leaf))) (nat_lit 37383395344640) (nat_lit 83) (.node (.node (.node
  (.node .leaf (nat_lit 37383395344896) (nat_lit 19) .leaf) (nat_lit 37383395345152) (nat_lit 19)
  .leaf) (nat_lit 37383395410432) (nat_lit 19) (.node .leaf (nat_lit 37383395410688) (nat_lit 19)
  .leaf)) (nat_lit 37383395476224) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  37383680557056) (nat_lit 83) .leaf) (nat_lit 37383680557312) (nat_lit 83) .leaf) (nat_lit
  37383965769728) (nat_lit 51) (.node .leaf (nat_lit 37456409788416) (nat_lit 83) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ76 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit
  324518553658426726783156020576256) (nat_lit 56) .leaf) (nat_lit
  324518553658426726783156020576257) (nat_lit 57) .leaf) (nat_lit
  324518553658426726783156020576272) (nat_lit 57) (.node .leaf (nat_lit
  324518553658426726783156020576273) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156020576512) (nat_lit 57) (.node (.node .leaf (nat_lit
  324518553658426726783156020576513) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020576768) (nat_lit 57) (.node .leaf (nat_lit
  324518553658426726783156020576769) (nat_lit 58) .leaf))) (nat_lit
  324518553658426726783156020577024) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020577025) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020580352) (nat_lit 57) (.node .leaf (nat_lit
  324518553658426726783156020580353) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156020641792) (nat_lit 57) (.node (.node .leaf (nat_lit
  324518553658426726783156020641793) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020641808) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156020641809) (nat_lit 59) .leaf)))) (nat_lit
  324518553658426726783156020641810) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020641824) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020641825) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726783156020642048) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156020642049) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726783156020642050) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156020642064) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156020642065) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726783156020642066) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020642304) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020642305) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726783156020642306) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726783156020642560) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783156020642561) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156020645888) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156020645889) (nat_lit 59) .leaf))))) (nat_lit
  324518553658426726783156020645890) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726783156020649984) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020649985) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726783156020707360) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156020707361) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726783156020707377) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156020707600) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156020707601) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726783156020707616) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020707617) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156020707618) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726783156020707840) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156020707841) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726783156020707856) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020707857) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726783156020707858) (nat_lit 59) .leaf)))) (nat_lit
  324518553658426726783156020708096) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020708097) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156020711440) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156020711441) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726783156020711680) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783156020711681) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156020711697) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726783156020711698) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726783156020715520) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020715521) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156021624832) (nat_lit 57) (.node .leaf (nat_lit
  324518553658426726783156021625088) (nat_lit 57) .leaf)) (nat_lit
  324518553658426726783156021625344) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783156021625600) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156022673408) (nat_lit 57) (.node .leaf (nat_lit
  324518553658426726783156022673664) (nat_lit 58) .leaf)))))) (nat_lit
  324518553658426726783156022673920) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726783156023721984) (nat_lit 57) .leaf) (nat_lit
  324518553658426726783156023722240) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156037353472) (nat_lit 57) .leaf)) (nat_lit
  324518553658426726783156289011712) (nat_lit 57) (.node (.node .leaf (nat_lit
  324518553658426726783156289011728) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156289011744) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156289011745) (nat_lit 58) .leaf))) (nat_lit
  324518553658426726783156289077280) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156289077281) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156289077282) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726783156289077296) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156289077297) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726783156289142832) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156289142833) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726783156290060288) (nat_lit 58) .leaf)))) (nat_lit
  324518553658426726783156290060304) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156291108864) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156292157440) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156305788928) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156322566144) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783156557447200) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156557447216) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156557447217) (nat_lit 58) .leaf))) (nat_lit
  324518553658426726783156557512752) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156557512753) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156558495760) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156558495776) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156559544320) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783156559544336) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156560592896) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156574224400) (nat_lit 58) .leaf))))) (nat_lit
  324518553658426726783156575272960) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726783156575272976) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156591001600) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783160315543552) (nat_lit 57) .leaf)) (nat_lit
  324518553658426726783224740052992) (nat_lit 57) (.node (.node .leaf (nat_lit
  324518553658426726783224740057088) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783224740061184) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783224740061185) (nat_lit 58) .leaf))) (nat_lit
  324518553658426726783224740126720) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726783224740126721) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783224741101568) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783224741105664) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783224742150144) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783224743198720) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783225011634176) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783229035020288) (nat_lit 58) .leaf)))) (nat_lit
  324518553658426726783293460582400) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783293460586496) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783293461626880) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783293461630976) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783293462675456) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783297755545600) (nat_lit 58) .leaf) (nat_lit
  324518553658426726784255532204032) (nat_lit 57) (.node .leaf (nat_lit
  324518553658426726784255532204288) (nat_lit 58) .leaf))) (nat_lit
  324518553658426726784255532204544) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726784255532204800) (nat_lit 58) .leaf) (nat_lit
  324518553658426726784255532204801) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726784255532270336) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726784255532270337) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726784255548981248) (nat_lit 58) .leaf) (nat_lit
  324518553658426726784255548981504) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726784255565758464) (nat_lit 58) .leaf))))))) (nat_lit
  324518553658426726784255834193920) (nat_lit 58) (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 324518553658426726784259827171328) (nat_lit 58) .leaf) (nat_lit
  324518553658426726785355043832320) (nat_lit 58) .leaf) (nat_lit
  324518553658426726785355043832576) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726785355060609280) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726785355060609536) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726785355077386496) (nat_lit 58) .leaf) (nat_lit
  324518553658426726785359338799360) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726800748206620672) (nat_lit 57) .leaf))) (nat_lit
  324518553658426726800748206620928) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726800748206621184) (nat_lit 58) .leaf) (nat_lit
  324518553658426726800748206621440) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726800748206686208) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726800748206686464) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800748206686720) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748206686976) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748206752016) (nat_lit 59) .leaf)))) (nat_lit
  324518553658426726800748206752017) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726800748206752256) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748206752257) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748206752272) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800748206752273) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800748206752274) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748206752512) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748206752513) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726800748206755856) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726800748206755857) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748206756096) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748206756097) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800748206756112) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800748206756113) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748206756114) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748207669248) (nat_lit 58) .leaf))))) (nat_lit
  324518553658426726800748207669504) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726800748207669760) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748207670016) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748207734784) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726800748207735040) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800748207735296) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748207735552) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748208717824) (nat_lit 58) .leaf))) (nat_lit
  324518553658426726800748208718080) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726800748208718336) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748209766400) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726800748209766656) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800748475056128) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726800748475056384) (nat_lit 58) .leaf) (nat_lit
  324518553658426726800748475121680) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748475121936) (nat_lit 59) .leaf)))) (nat_lit
  324518553658426726800748475187232) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726800748475187233) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748475187488) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748475187489) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800748475187490) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800748476104704) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748476104960) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748476170256) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726800748476170512) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726800748477153280) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748477153536) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748478201856) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800748478202112) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800748743557152) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748743622704) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748743622705) (nat_lit 59) .leaf)))))) (nat_lit
  324518553658426726800748744540176) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726800748744605728) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748745588736) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748745588752) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800748746637312) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800748760268816) (nat_lit 58) .leaf) (nat_lit
  324518553658426726800748761317376) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748761317392) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726800816926097408) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726800816926167040) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800816926236672) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800816926236673) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800816927145984) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800816927215616) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800816928194560) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800816929243136) (nat_lit 59) .leaf)))) (nat_lit
  324518553658426726800817196630016) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726800817197678592) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800817466114048) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800885646626816) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800885646696448) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800885647671296) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800885647675392) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800885648719872) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726800885917155328) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726800889941590016) (nat_lit 59) .leaf) (nat_lit
  324518553658426726801847718248448) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726801847718248704) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726801847718248960) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726801847718249216) (nat_lit 59) .leaf) (nat_lit
  324518553658426726801847718314496) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726801847718314752) (nat_lit 59) .leaf))))) (nat_lit
  324518553658426726801847718380288) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726801847718380289) (nat_lit 59) .leaf) (nat_lit
  324518553658426726801848003461120) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726801848003461376) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726801848288673792) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726801920732692480) (nat_lit 59) .leaf) (nat_lit
  324518553658426726802947229876736) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726802947229876992) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726802947229942528) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726802947246653696) (nat_lit 59) .leaf) (nat_lit
  324518553658426726802947246653952) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726802947531866368) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726802951524843776) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726818340392796672) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818340392796928) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818340393779712) (nat_lit 59) .leaf)))) (nat_lit
  324518553658426726818340393779968) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726818340393845248) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818340393845504) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818340394762752) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726818340394828288) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726818340661231888) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818340661232144) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818340662214912) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726818340662215168) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726818340662280464) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818340662280720) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818340663197952) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726818340663198208) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726818340663263488) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818340663263744) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818340664246528) (nat_lit 59) .leaf)))))))) (nat_lit
  324518553658426726818340929667360) (nat_lit 59) (.node (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 324518553658426726818340930650128) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818340930650384) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818340930715680) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818340930715936) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726818340931633152) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726818340931633408) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818340931698704) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818340931698960) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726818340932681728) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726818340932681984) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818409112277248) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818409113256192) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726818409113325824) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726818409114239232) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818409114304768) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818409115287808) (nat_lit 59) .leaf)))) (nat_lit
  324518553658426726818409381691392) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726818409381761040) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818409381761296) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818409382674432) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726818409382739968) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726818409382740224) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818409383723008) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818409651109888) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726818409651175440) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726818409652158464) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818477832736768) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818477832806400) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726818477833715712) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726818477833785344) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818477834764288) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726818478102151168) (nat_lit 59) .leaf))))) (nat_lit
  324518553658426726818478102220800) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726818478103199744) (nat_lit 59) .leaf) (nat_lit
  324518553658426726818478371635200) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726819439904358912) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726819439904359168) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726819439904424448) (nat_lit 59) .leaf) (nat_lit
  324518553658426726819439904424704) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726819439905341952) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726819439905342208) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726819440172794112) (nat_lit 59) .leaf) (nat_lit
  324518553658426726819440172794368) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726819440172859920) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726819440173777152) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726819440173777408) (nat_lit 59) .leaf) (nat_lit
  324518553658426726819440173842944) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726819440458006800) (nat_lit 59) .leaf)))) (nat_lit
  324518553658426726819440458989568) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726819440458989824) (nat_lit 59) .leaf) (nat_lit
  324518553658426726819440459055376) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726819508623835392) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726819508624818432) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726819508893253632) (nat_lit 59) .leaf) (nat_lit
  324518553658426726819508893319424) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726819581639262208) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726820539415921152) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726820539415921408) (nat_lit 59) .leaf) (nat_lit
  324518553658426726820539415986688) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726820539415986944) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726820539416052480) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726820539701133568) (nat_lit 59) .leaf) (nat_lit
  324518553658426726820539701133824) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726820539701199360) (nat_lit 59) .leaf)))))) (nat_lit
  324518553658426726820539986346240) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726820612430364928) (nat_lit 59) .leaf) (nat_lit
  649037107316853453566312041152768) (nat_lit 57) (.node .leaf (nat_lit
  649037107316853453566312041153024) (nat_lit 57) .leaf)) (nat_lit
  649037107316853453566312041153280) (nat_lit 57) (.node (.node .leaf (nat_lit
  649037107316853453566312041218320) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312041218321) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453566312041218560) (nat_lit 58) .leaf))) (nat_lit
  649037107316853453566312041218561) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  649037107316853453566312041218576) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312041218577) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453566312041218816) (nat_lit 58) .leaf)) (nat_lit
  649037107316853453566312041218817) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453566312041222400) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312041222401) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453566312041284129) (nat_lit 59) .leaf)))) (nat_lit
  649037107316853453566312041284369) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853453566312041287969) (nat_lit 59) .leaf) (nat_lit
  649037107316853453566312041288209) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453566312041292049) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453566312042201088) (nat_lit 57) (.node (.node .leaf (nat_lit
  649037107316853453566312042201344) (nat_lit 57) .leaf) (nat_lit
  649037107316853453566312042201600) (nat_lit 57) (.node .leaf (nat_lit
  649037107316853453566312042201856) (nat_lit 58) .leaf))) (nat_lit
  649037107316853453566312042266896) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  649037107316853453566312042266897) (nat_lit 59) .leaf) (nat_lit
  649037107316853453566312042267136) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453566312042267137) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453566312042267152) (nat_lit 58) (.node (.node .leaf (nat_lit
  649037107316853453566312042267153) (nat_lit 59) .leaf) (nat_lit
  649037107316853453566312042267392) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453566312042267393) (nat_lit 59) .leaf))))) (nat_lit
  649037107316853453566312042270736) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 649037107316853453566312042270737) (nat_lit 59) .leaf) (nat_lit
  649037107316853453566312042270976) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453566312042270977) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453566312042270993) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453566312043249664) (nat_lit 57) .leaf) (nat_lit
  649037107316853453566312043249920) (nat_lit 57) (.node .leaf (nat_lit
  649037107316853453566312043250176) (nat_lit 58) .leaf))) (nat_lit
  649037107316853453566312044298240) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  649037107316853453566312044298496) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312309653792) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453566312309653793) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453566312309719345) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453566312310636560) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312310636816) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453566312310702112) (nat_lit 58) .leaf)))) (nat_lit
  649037107316853453566312310702113) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853453566312310702368) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312310702369) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453566312311685120) (nat_lit 58) .leaf)) (nat_lit
  649037107316853453566312311685136) (nat_lit 58) (.node (.node .leaf (nat_lit
  649037107316853453566312311685376) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312311685392) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453566312312733696) (nat_lit 58) .leaf))) (nat_lit
  649037107316853453566312312733952) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  649037107316853453566312326365456) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312327413760) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453566312327414016) (nat_lit 58) .leaf)) (nat_lit
  649037107316853453566312327414032) (nat_lit 58) (.node (.node .leaf (nat_lit
  649037107316853453566312579137584) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312579137585) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453566312580120608) (nat_lit 58) .leaf))))))) (nat_lit
  649037107316853453566312581169168) (nat_lit 58) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 649037107316853453566312595849248) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312596897808) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453566312612626448) (nat_lit 58) .leaf)) (nat_lit
  649037107316853453566380761681920) (nat_lit 58) (.node (.node .leaf (nat_lit
  649037107316853453566380761751552) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566380761751553) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453566380762726400) (nat_lit 58) .leaf))) (nat_lit
  649037107316853453566380762730496) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  649037107316853453566380763774976) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566381032210432) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453566385056645120) (nat_lit 58) .leaf)) (nat_lit
  649037107316853453567411552780800) (nat_lit 58) (.node (.node .leaf (nat_lit
  649037107316853453567411552781056) (nat_lit 58) .leaf) (nat_lit
  649037107316853453567411552846592) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453567411552846593) (nat_lit 59) .leaf)))) (nat_lit
  649037107316853453567411569557760) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853453567411569558016) (nat_lit 58) .leaf) (nat_lit
  649037107316853453567411854770432) (nat_lit 58) (.node .leaf (nat_lit
  649037107316853453567415847747840) (nat_lit 58) .leaf)) (nat_lit
  649037107316853453583904227328784) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453583904227328785) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904227332624) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904227332625) (nat_lit 59) .leaf))) (nat_lit
  649037107316853453583904228311552) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  649037107316853453583904228311808) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904228377360) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904228377361) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453583904228381200) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453583904228381201) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904229294592) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904229294848) (nat_lit 59) .leaf))))) (nat_lit
  649037107316853453583904229360128) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 649037107316853453583904229360384) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904230343168) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904495764000) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453583904495764001) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453583904496746768) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904496747024) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904496812576) (nat_lit 59) .leaf))) (nat_lit
  649037107316853453583904496812577) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  649037107316853453583904496816416) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904496816417) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904496816673) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453583904496816674) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453583904497729792) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904497730048) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904497795344) (nat_lit 59) .leaf)))) (nat_lit
  649037107316853453583904497795600) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853453583904498778368) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904498778624) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904765247792) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453583904765247793) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453583904766230560) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904766230816) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904767213584) (nat_lit 59) .leaf))) (nat_lit
  649037107316853453583904767213840) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  649037107316853453583904781959456) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583904782942224) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583904782942480) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453583904783008032) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453583972947792128) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583972947861776) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583972947861777) (nat_lit 59) .leaf)))))) (nat_lit
  649037107316853453583972948771072) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 649037107316853453583972948840704) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583972949819648) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583973217206272) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453583973217275920) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453583973217276176) (nat_lit 59) .leaf) (nat_lit
  649037107316853453583973218254848) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453583973486690320) (nat_lit 59) .leaf))) (nat_lit
  649037107316853453584041668321280) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  649037107316853453584041669300224) (nat_lit 59) .leaf) (nat_lit
  649037107316853453584041937735680) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453584045963218944) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453585003738890752) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453585003738891008) (nat_lit 59) .leaf) (nat_lit
  649037107316853453585003738956560) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453585003738956561) (nat_lit 59) .leaf)))) (nat_lit
  649037107316853453585003739873792) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853453585003739874048) (nat_lit 59) .leaf) (nat_lit
  649037107316853453585004024103440) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453585004025086208) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453585004025086464) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453585004025152016) (nat_lit 59) .leaf) (nat_lit
  649037107316853453585004310298896) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453585076754317568) (nat_lit 59) .leaf))) (nat_lit
  649037107316853453586103267230464) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  649037107316853453586103267296000) (nat_lit 59) .leaf) (nat_lit
  649037107316853453586103552442880) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453586107562197504) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453601496683905808) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453601496952341024) (nat_lit 59) .leaf) (nat_lit
  649037107316853453601496953324048) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453601565403386384) (nat_lit 59) .leaf))))) (nat_lit
  649037107316853453601565404365312) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 649037107316853453601565671821600) (nat_lit 59) .leaf) (nat_lit
  649037107316853453601565672800528) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453601634122866960) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453601634123845888) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453601634392281104) (nat_lit 59) .leaf) (nat_lit
  649037107316853453602596194485008) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453602596195468032) (nat_lit 59) .leaf))) (nat_lit
  649037107316853453602596479697440) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  649037107316853453602596480680464) (nat_lit 59) .leaf) (nat_lit
  649037107316853453602664913965584) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453602664914944512) (nat_lit 59) .leaf)) (nat_lit
  649037107316853453602665200156944) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453602665200226848) (nat_lit 59) .leaf) (nat_lit
  649037107316853453602737929392384) (nat_lit 59) (.node .leaf (nat_lit
  649037107316853453603695721841424) (nat_lit 59) .leaf)))) (nat_lit
  649037107316853453603695722824448) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853453603696008036880) (nat_lit 59) .leaf) (nat_lit
  649037107316853453603768737268224) (nat_lit 59) (.node .leaf (nat_lit
  973555660975280180367060518441761) (nat_lit 59) .leaf)) (nat_lit
  973555660975280180367060803654193) (nat_lit 59) (.node (.node .leaf (nat_lit
  973555660975280180367060804633120) (nat_lit 59) .leaf) (nat_lit
  973555660975280180367129237922337) (nat_lit 59) (.node .leaf (nat_lit
  973555660975280180367129238901264) (nat_lit 59) .leaf))) (nat_lit
  973555660975280180367129524113696) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  973555660975280180368160045798177) (nat_lit 59) .leaf) (nat_lit
  973555660975280180368160046777104) (nat_lit 59) (.node .leaf (nat_lit
  973555660975280180368160331989536) (nat_lit 59) .leaf)) (nat_lit
  973555660975280180368233061224976) (nat_lit 59) (.node (.node .leaf (nat_lit
  973555660975280180385821221851936) (nat_lit 59) .leaf) (nat_lit
  973555660975280180385894236299808) (nat_lit 59) (.node .leaf (nat_lit
  973555660975280180386925044175648) (nat_lit 59) .leaf)))))))))
theorem hP76 : tP76.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 8191) As76 tP76) =
  true :=
  by decide +kernel
theorem hQ76 : tQ76.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 2290649224) (nat_lit
  80) Et76 tP76 tQ76) = true :=
  by decide +kernel
theorem class76 : PoleClass 3 7 A76 E76 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V76 (nat_lit 80) tP76 tQ76 p l
  :=
  poleClass_of_checks F76 (As := As76) (nz := (nat_lit 8191)) (Es := Es76)
    (Et := Et76) (C := C76) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP76 hQ76 (by decide +kernel)
theorem codes76 : codesOk 3 7 (nat_lit 100) A76 E76 tE76 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 76. -/
def tL76 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17895697) (nat_lit 0) .leaf)
  (nat_lit 17895698) (nat_lit 1) .leaf) (nat_lit 17895713) (nat_lit 0) (.node .leaf (nat_lit
  17895714) (nat_lit 1) .leaf)) (nat_lit 17895953) (nat_lit 0) (.node (.node .leaf (nat_lit
  17895954) (nat_lit 1) .leaf) (nat_lit 17899793) (nat_lit 1) (.node .leaf (nat_lit 17900049)
  (nat_lit 1) .leaf))) (nat_lit 17961233) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  17961489) (nat_lit 0) .leaf) (nat_lit 17965329) (nat_lit 1) .leaf) (nat_lit 18944273) (nat_lit
  0) (.node .leaf (nat_lit 18944529) (nat_lit 0) .leaf)) (nat_lit 18948369) (nat_lit 1) (.node
  (.node .leaf (nat_lit 19009809) (nat_lit 0) .leaf) (nat_lit 34672913) (nat_lit 0) (.node .leaf
  (nat_lit 34673169) (nat_lit 0) .leaf)))) (nat_lit 34677009) (nat_lit 1) (.node (.node (.node
  (.node (.node .leaf (nat_lit 34738449) (nat_lit 0) .leaf) (nat_lit 35721489) (nat_lit 0) .leaf)
  (nat_lit 286331153) (nat_lit 3) (.node .leaf (nat_lit 286331154) (nat_lit 3) .leaf)) (nat_lit
  286331169) (nat_lit 2) (.node (.node .leaf (nat_lit 286331409) (nat_lit 2) .leaf) (nat_lit
  286335249) (nat_lit 3) (.node .leaf (nat_lit 286335505) (nat_lit 2) .leaf))) (nat_lit 286396689)
  (nat_lit 1) (.node (.node (.node .leaf (nat_lit 286396945) (nat_lit 1) .leaf) (nat_lit
  286400785) (nat_lit 2) (.node .leaf (nat_lit 287379729) (nat_lit 1) .leaf)) (nat_lit 287379985)
  (nat_lit 1) (.node (.node .leaf (nat_lit 287383825) (nat_lit 1) .leaf) (nat_lit 287445265)
  (nat_lit 1) (.node .leaf (nat_lit 303108369) (nat_lit 1) .leaf))))) (nat_lit 303108625) (nat_lit
  0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 303112465) (nat_lit 2) .leaf)
  (nat_lit 303173905) (nat_lit 1) .leaf) (nat_lit 304156945) (nat_lit 0) (.node .leaf (nat_lit
  554766609) (nat_lit 3) .leaf)) (nat_lit 554766610) (nat_lit 3) (.node (.node .leaf (nat_lit
  554766625) (nat_lit 3) .leaf) (nat_lit 554766865) (nat_lit 3) (.node .leaf (nat_lit 554770705)
  (nat_lit 3) .leaf))) (nat_lit 554770961) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  554832145) (nat_lit 3) .leaf) (nat_lit 554832401) (nat_lit 2) .leaf) (nat_lit 554836241)
  (nat_lit 3) (.node .leaf (nat_lit 555815185) (nat_lit 3) .leaf)) (nat_lit 555815441) (nat_lit 2)
  (.node (.node .leaf (nat_lit 555819281) (nat_lit 3) .leaf) (nat_lit 555880721) (nat_lit 1)
  (.node .leaf (nat_lit 571543825) (nat_lit 3) .leaf)))) (nat_lit 571544081) (nat_lit 2) (.node
  (.node (.node (.node (.node .leaf (nat_lit 571547921) (nat_lit 3) .leaf) (nat_lit 571609361)
  (nat_lit 1) .leaf) (nat_lit 572592401) (nat_lit 1) (.node .leaf (nat_lit 823206417) (nat_lit 3)
  .leaf)) (nat_lit 823267601) (nat_lit 3) (.node (.node .leaf (nat_lit 823267857) (nat_lit 3)
  .leaf) (nat_lit 823271697) (nat_lit 3) (.node .leaf (nat_lit 824250641) (nat_lit 3) .leaf)))
  (nat_lit 824250897) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 824254737) (nat_lit 3)
  .leaf) (nat_lit 824316177) (nat_lit 3) (.node .leaf (nat_lit 839979281) (nat_lit 3) .leaf))
  (nat_lit 839979537) (nat_lit 3) (.node (.node .leaf (nat_lit 839983377) (nat_lit 3) .leaf)
  (nat_lit 840044817) (nat_lit 3) (.node .leaf (nat_lit 841027857) (nat_lit 3) .leaf))))))
theorem labs76 : tL76.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V76 (nat_lit 80) tP76 tQ76 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 76 with their checks. -/
noncomputable def cert76 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 100), A76, E76, tE76, tL76, _, class76, codes76, labs76⟩

end QED.FourLoop.SetThree.Num.PoleAll
