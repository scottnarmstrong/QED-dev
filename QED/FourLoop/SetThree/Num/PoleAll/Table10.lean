/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone8

/-!
# Classes of faces: tables of the pole orders

For the classes 28 to 28 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP28 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17)
  (nat_lit 2) (.node (.node .leaf (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) .leaf))
  (nat_lit 33) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit
  48) (nat_lit 9) (.node .leaf (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit 257) (nat_lit 2) (.node
  (.node .leaf (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 274) (nat_lit 2) .leaf))) (nat_lit 512)
  (nat_lit 17) (.node (.node (.node (.node .leaf (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514)
  (nat_lit 2) (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf)) (nat_lit 65536) (nat_lit 33) (.node
  (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10) .leaf))
  (nat_lit 1048608) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 1048609) (nat_lit 10) .leaf)
  (nat_lit 1048624) (nat_lit 10) (.node .leaf (nat_lit 1052672) (nat_lit 26) .leaf)) (nat_lit
  1114112) (nat_lit 34) (.node (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit
  2097168) (nat_lit 42) .leaf)))) (nat_lit 2097184) (nat_lit 10) (.node (.node (.node (.node
  (.node .leaf (nat_lit 2097200) (nat_lit 10) .leaf) (nat_lit 2101248) (nat_lit 42) (.node .leaf
  (nat_lit 2101264) (nat_lit 42) .leaf)) (nat_lit 2105344) (nat_lit 26) (.node (.node .leaf
  (nat_lit 2162688) (nat_lit 42) .leaf) (nat_lit 2162704) (nat_lit 42) .leaf)) (nat_lit 2228224)
  (nat_lit 34) (.node (.node (.node .leaf (nat_lit 3145744) (nat_lit 42) .leaf) (nat_lit 3145760)
  (nat_lit 10) (.node .leaf (nat_lit 3145776) (nat_lit 10) .leaf)) (nat_lit 3149840) (nat_lit 42)
  (.node (.node .leaf (nat_lit 3149856) (nat_lit 10) .leaf) (nat_lit 3153936) (nat_lit 26)
  .leaf))) (nat_lit 3211280) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 3211296)
  (nat_lit 10) .leaf) (nat_lit 3215376) (nat_lit 42) (.node .leaf (nat_lit 3276816) (nat_lit 34)
  .leaf)) (nat_lit 16777216) (nat_lit 49) (.node (.node .leaf (nat_lit 268435456) (nat_lit 57)
  .leaf) (nat_lit 268435712) (nat_lit 18) .leaf)) (nat_lit 268435968) (nat_lit 18) (.node (.node
  (.node .leaf (nat_lit 268435969) (nat_lit 18) .leaf) (nat_lit 268439552) (nat_lit 26) .leaf)
  (nat_lit 269492224) (nat_lit 26) (.node (.node .leaf (nat_lit 285212672) (nat_lit 50) .leaf)
  (nat_lit 536870912) (nat_lit 57) .leaf))))) (nat_lit 536871168) (nat_lit 58) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 536871424) (nat_lit 18) .leaf) (nat_lit 536875008)
  (nat_lit 58) (.node .leaf (nat_lit 536875264) (nat_lit 58) .leaf)) (nat_lit 536879104) (nat_lit
  26) (.node (.node .leaf (nat_lit 553648128) (nat_lit 58) .leaf) (nat_lit 805306624) (nat_lit 58)
  .leaf)) (nat_lit 4294967296) (nat_lit 65) (.node (.node (.node .leaf (nat_lit 68719476736)
  (nat_lit 73) .leaf) (nat_lit 68719476992) (nat_lit 18) (.node .leaf (nat_lit 68719477248)
  (nat_lit 18) .leaf)) (nat_lit 68719477249) (nat_lit 18) (.node (.node .leaf (nat_lit
  68719542272) (nat_lit 34) .leaf) (nat_lit 68720656384) (nat_lit 34) .leaf))) (nat_lit
  73014444032) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit 137438953472) (nat_lit 73)
  .leaf) (nat_lit 137438953728) (nat_lit 74) (.node .leaf (nat_lit 137438953984) (nat_lit 18)
  .leaf)) (nat_lit 137439019008) (nat_lit 74) (.node (.node .leaf (nat_lit 137439019264) (nat_lit
  74) .leaf) (nat_lit 137439084544) (nat_lit 34) .leaf)) (nat_lit 141733920768) (nat_lit 74)
  (.node (.node (.node .leaf (nat_lit 206158430464) (nat_lit 74) .leaf) (nat_lit 1099511627776)
  (nat_lit 81) (.node .leaf (nat_lit 1099511627792) (nat_lit 10) .leaf)) (nat_lit 1099511627808)
  (nat_lit 10) (.node (.node .leaf (nat_lit 1099511627809) (nat_lit 10) .leaf) (nat_lit
  1099511627824) (nat_lit 10) .leaf)))) (nat_lit 1099512676400) (nat_lit 10) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1099528404992) (nat_lit 50) .leaf) (nat_lit 1103806595072) (nat_lit
  66) (.node .leaf (nat_lit 2199023255552) (nat_lit 81) .leaf)) (nat_lit 2199023255568) (nat_lit
  82) (.node (.node .leaf (nat_lit 2199023255584) (nat_lit 10) .leaf) (nat_lit 2199023255600)
  (nat_lit 10) .leaf)) (nat_lit 2199040032768) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  2199040032784) (nat_lit 82) .leaf) (nat_lit 2203318222848) (nat_lit 82) (.node .leaf (nat_lit
  2203318222864) (nat_lit 82) .leaf)) (nat_lit 3298534883344) (nat_lit 82) (.node (.node .leaf
  (nat_lit 17592186044416) (nat_lit 89) .leaf) (nat_lit 17592186044432) (nat_lit 10) .leaf)))
  (nat_lit 17592186044448) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 17592186044449)
  (nat_lit 10) .leaf) (nat_lit 17592186044465) (nat_lit 10) (.node .leaf (nat_lit 17592186044672)
  (nat_lit 18) .leaf)) (nat_lit 17592186044689) (nat_lit 3) (.node (.node .leaf (nat_lit
  17592186044706) (nat_lit 3) .leaf) (nat_lit 17592186044928) (nat_lit 18) .leaf)) (nat_lit
  17592186044929) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 17592186044946) (nat_lit 3)
  .leaf) (nat_lit 17592186045185) (nat_lit 18) .leaf) (nat_lit 17592187092992) (nat_lit 42) (.node
  (.node .leaf (nat_lit 17592187093008) (nat_lit 11) .leaf) (nat_lit 17592187093024) (nat_lit 11)
  .leaf)))))) (nat_lit 17592187093025) (nat_lit 11) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 17592187093040) (nat_lit 11) .leaf) (nat_lit 17592187093041) (nat_lit 11)
  (.node .leaf (nat_lit 17592188141568) (nat_lit 42) .leaf)) (nat_lit 17592188141584) (nat_lit 43)
  (.node (.node .leaf (nat_lit 17592188141600) (nat_lit 11) .leaf) (nat_lit 17592188141616)
  (nat_lit 11) .leaf)) (nat_lit 17592188141617) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  17592188145664) (nat_lit 42) .leaf) (nat_lit 17592188145680) (nat_lit 43) (.node .leaf (nat_lit
  17592188207104) (nat_lit 42) .leaf)) (nat_lit 17592188207120) (nat_lit 43) (.node (.node .leaf
  (nat_lit 17592189190160) (nat_lit 43) .leaf) (nat_lit 17592189190176) (nat_lit 11) .leaf)))
  (nat_lit 17592189190192) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 17592189194256)
  (nat_lit 43) .leaf) (nat_lit 17592189194272) (nat_lit 11) (.node .leaf (nat_lit 17592189198352)
  (nat_lit 27) .leaf)) (nat_lit 17592189255696) (nat_lit 43) (.node (.node .leaf (nat_lit
  17592189255712) (nat_lit 11) .leaf) (nat_lit 17592189259792) (nat_lit 43) .leaf)) (nat_lit
  17592189259808) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 17592189321232) (nat_lit 35)
  .leaf) (nat_lit 17592454479872) (nat_lit 58) (.node .leaf (nat_lit 17592454480128) (nat_lit 19)
  .leaf)) (nat_lit 17592454480384) (nat_lit 19) (.node (.node .leaf (nat_lit 17592454480385)
  (nat_lit 19) .leaf) (nat_lit 17592454480640) (nat_lit 19) .leaf)))) (nat_lit 17592454480641)
  (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 17592455532544) (nat_lit 27)
  .leaf) (nat_lit 17592456585216) (nat_lit 27) (.node .leaf (nat_lit 17592722915328) (nat_lit 58)
  .leaf)) (nat_lit 17592722915584) (nat_lit 59) (.node (.node .leaf (nat_lit 17592722915840)
  (nat_lit 19) .leaf) (nat_lit 17592722916096) (nat_lit 19) .leaf)) (nat_lit 17592722916097)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 17592722919424) (nat_lit 58) .leaf) (nat_lit
  17592722919680) (nat_lit 59) (.node .leaf (nat_lit 17592723972096) (nat_lit 27) .leaf)) (nat_lit
  17592739692544) (nat_lit 58) (.node (.node .leaf (nat_lit 17592739692800) (nat_lit 59) .leaf)
  (nat_lit 17592991351040) (nat_lit 59) .leaf))) (nat_lit 17592991351296) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 17592991355136) (nat_lit 59) .leaf) (nat_lit 17593008128256)
  (nat_lit 59) (.node .leaf (nat_lit 17660905521152) (nat_lit 74) .leaf)) (nat_lit 17660905521408)
  (nat_lit 19) (.node (.node .leaf (nat_lit 17660905521664) (nat_lit 19) .leaf) (nat_lit
  17660905521665) (nat_lit 19) .leaf)) (nat_lit 17660905521920) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 17660905521921) (nat_lit 19) .leaf) (nat_lit 17660906635264) (nat_lit 35) .leaf)
  (nat_lit 17660907749376) (nat_lit 35) (.node (.node .leaf (nat_lit 17661173957120) (nat_lit 19)
  .leaf) (nat_lit 17661173957376) (nat_lit 19) .leaf))))) (nat_lit 17729624997888) (nat_lit 74)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17729624998144) (nat_lit 75) .leaf)
  (nat_lit 17729624998400) (nat_lit 19) (.node .leaf (nat_lit 17729624998656) (nat_lit 19) .leaf))
  (nat_lit 17729624998657) (nat_lit 19) (.node (.node .leaf (nat_lit 17729625063424) (nat_lit 74)
  .leaf) (nat_lit 17729625063680) (nat_lit 75) .leaf)) (nat_lit 17729626177536) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 17733919965184) (nat_lit 74) .leaf) (nat_lit 17733919965440)
  (nat_lit 75) (.node .leaf (nat_lit 17798344474880) (nat_lit 75) .leaf)) (nat_lit 17798344475136)
  (nat_lit 19) (.node (.node .leaf (nat_lit 17798344540416) (nat_lit 75) .leaf) (nat_lit
  17802639442176) (nat_lit 75) .leaf))) (nat_lit 18691697672192) (nat_lit 82) (.node (.node (.node
  (.node .leaf (nat_lit 18691697672208) (nat_lit 11) .leaf) (nat_lit 18691697672224) (nat_lit 11)
  (.node .leaf (nat_lit 18691697672225) (nat_lit 11) .leaf)) (nat_lit 18691697672240) (nat_lit 11)
  (.node (.node .leaf (nat_lit 18691697672241) (nat_lit 11) .leaf) (nat_lit 18691698720800)
  (nat_lit 11) .leaf)) (nat_lit 18691698720816) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  18691699769392) (nat_lit 11) .leaf) (nat_lit 18691982884864) (nat_lit 51) (.node .leaf (nat_lit
  18764712116224) (nat_lit 67) .leaf)) (nat_lit 19791209299968) (nat_lit 82) (.node (.node .leaf
  (nat_lit 19791209299984) (nat_lit 83) .leaf) (nat_lit 19791209300000) (nat_lit 11) .leaf))))
  (nat_lit 19791209300016) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  19791209300017) (nat_lit 11) .leaf) (nat_lit 19791210348592) (nat_lit 11) (.node .leaf (nat_lit
  19791226077184) (nat_lit 82) .leaf)) (nat_lit 19791226077200) (nat_lit 83) (.node (.node .leaf
  (nat_lit 19795504267264) (nat_lit 82) .leaf) (nat_lit 19795504267280) (nat_lit 83) .leaf))
  (nat_lit 20890720927760) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 20890720927776)
  (nat_lit 11) .leaf) (nat_lit 20890737704976) (nat_lit 83) (.node .leaf (nat_lit 20895015895056)
  (nat_lit 83) .leaf)) (nat_lit 35184372088832) (nat_lit 89) (.node (.node .leaf (nat_lit
  35184372088848) (nat_lit 90) .leaf) (nat_lit 35184372088864) (nat_lit 10) .leaf))) (nat_lit
  35184372089088) (nat_lit 90) (.node (.node (.node (.node .leaf (nat_lit 35184372089104) (nat_lit
  90) .leaf) (nat_lit 35184372089121) (nat_lit 11) (.node .leaf (nat_lit 35184372089344) (nat_lit
  18) .leaf)) (nat_lit 35184372089361) (nat_lit 19) (.node (.node .leaf (nat_lit 35184373137408)
  (nat_lit 90) .leaf) (nat_lit 35184373137424) (nat_lit 91) .leaf)) (nat_lit 35184373137440)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 35184373137457) (nat_lit 11) .leaf) (nat_lit
  35184373137664) (nat_lit 90) .leaf) (nat_lit 35184373137680) (nat_lit 91) (.node (.node .leaf
  (nat_lit 35184373137697) (nat_lit 11) .leaf) (nat_lit 35184374185984) (nat_lit 42) .leaf)))))))
  (nat_lit 35184374186000) (nat_lit 43) (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 35184374186016) (nat_lit 11) .leaf) (nat_lit 35184374186032) (nat_lit 11) (.node
  .leaf (nat_lit 35184374186033) (nat_lit 11) .leaf)) (nat_lit 35184375234576) (nat_lit 43) (.node
  (.node .leaf (nat_lit 35184375234592) (nat_lit 11) .leaf) (nat_lit 35184375234608) (nat_lit 11)
  .leaf)) (nat_lit 35184375238672) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  35184375238688) (nat_lit 11) .leaf) (nat_lit 35184375300112) (nat_lit 43) (.node .leaf (nat_lit
  35184375300128) (nat_lit 11) .leaf)) (nat_lit 35184375304208) (nat_lit 43) (.node (.node .leaf
  (nat_lit 35184375304224) (nat_lit 11) .leaf) (nat_lit 35184640524288) (nat_lit 90) .leaf)))
  (nat_lit 35184640524304) (nat_lit 90) (.node (.node (.node (.node .leaf (nat_lit 35184640524544)
  (nat_lit 91) .leaf) (nat_lit 35184640524560) (nat_lit 91) (.node .leaf (nat_lit 35184640524800)
  (nat_lit 19) .leaf)) (nat_lit 35184640524817) (nat_lit 19) (.node (.node .leaf (nat_lit
  35184640525057) (nat_lit 19) .leaf) (nat_lit 35184641572864) (nat_lit 90) .leaf)) (nat_lit
  35184641572880) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 35184641573120) (nat_lit 91)
  .leaf) (nat_lit 35184641573136) (nat_lit 91) (.node .leaf (nat_lit 35184642625536) (nat_lit 43)
  .leaf)) (nat_lit 35184642625552) (nat_lit 43) (.node (.node .leaf (nat_lit 35184643678224)
  (nat_lit 27) .leaf) (nat_lit 35184908959744) (nat_lit 58) .leaf)))) (nat_lit 35184908960000)
  (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit 35184908960256) (nat_lit 19)
  .leaf) (nat_lit 35184908960512) (nat_lit 19) (.node .leaf (nat_lit 35184908960513) (nat_lit 19)
  .leaf)) (nat_lit 35184910012416) (nat_lit 59) (.node (.node .leaf (nat_lit 35184910012672)
  (nat_lit 59) .leaf) (nat_lit 35184911065088) (nat_lit 27) .leaf)) (nat_lit 35185177395456)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 35185177395712) (nat_lit 19) .leaf) (nat_lit
  35185177395968) (nat_lit 19) (.node .leaf (nat_lit 35185177399552) (nat_lit 59) .leaf)) (nat_lit
  35185177399808) (nat_lit 19) (.node (.node .leaf (nat_lit 35185178452224) (nat_lit 27) .leaf)
  (nat_lit 35185194172672) (nat_lit 59) .leaf))) (nat_lit 35185194172928) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 35185194176768) (nat_lit 59) .leaf) (nat_lit 35253091565568)
  (nat_lit 90) (.node .leaf (nat_lit 35253091565584) (nat_lit 90) .leaf)) (nat_lit 35253091565824)
  (nat_lit 91) (.node (.node .leaf (nat_lit 35253091565840) (nat_lit 91) .leaf) (nat_lit
  35253091566080) (nat_lit 19) .leaf)) (nat_lit 35253091566097) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 35253091566337) (nat_lit 19) .leaf) (nat_lit 35253092614144) (nat_lit 90) .leaf)
  (nat_lit 35253092614160) (nat_lit 91) (.node (.node .leaf (nat_lit 35253092614400) (nat_lit 91)
  .leaf) (nat_lit 35253092614416) (nat_lit 91) .leaf))))) (nat_lit 35253093728256) (nat_lit 43)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 35253093728272) (nat_lit 43) .leaf)
  (nat_lit 35253094842384) (nat_lit 35) (.node .leaf (nat_lit 35253360001280) (nat_lit 91) .leaf))
  (nat_lit 35253360001536) (nat_lit 19) (.node (.node .leaf (nat_lit 35253360001792) (nat_lit 19)
  .leaf) (nat_lit 35253361049856) (nat_lit 91) .leaf)) (nat_lit 35253628436992) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 35253628437248) (nat_lit 19) .leaf) (nat_lit 35253896872704)
  (nat_lit 19) (.node .leaf (nat_lit 35321811042304) (nat_lit 74) .leaf)) (nat_lit 35321811042560)
  (nat_lit 75) (.node (.node .leaf (nat_lit 35321811042816) (nat_lit 19) .leaf) (nat_lit
  35321811043072) (nat_lit 19) .leaf))) (nat_lit 35321811043073) (nat_lit 19) (.node (.node (.node
  (.node .leaf (nat_lit 35321812156416) (nat_lit 75) .leaf) (nat_lit 35321812156672) (nat_lit 75)
  (.node .leaf (nat_lit 35321813270528) (nat_lit 35) .leaf)) (nat_lit 35322079478272) (nat_lit 19)
  (.node (.node .leaf (nat_lit 35322079478528) (nat_lit 19) .leaf) (nat_lit 35322347913984)
  (nat_lit 19) .leaf)) (nat_lit 35390530519296) (nat_lit 75) (.node (.node (.node .leaf (nat_lit
  35390530519552) (nat_lit 19) .leaf) (nat_lit 35390530519808) (nat_lit 19) (.node .leaf (nat_lit
  35390530584832) (nat_lit 75) .leaf)) (nat_lit 35390530585088) (nat_lit 19) (.node (.node .leaf
  (nat_lit 35390531698944) (nat_lit 35) .leaf) (nat_lit 35390798955264) (nat_lit 19) .leaf))))
  (nat_lit 35394825486592) (nat_lit 75) (.node (.node (.node (.node (.node .leaf (nat_lit
  35394825486848) (nat_lit 19) .leaf) (nat_lit 35394825552128) (nat_lit 75) (.node .leaf (nat_lit
  36283883716608) (nat_lit 90) .leaf)) (nat_lit 36283883716624) (nat_lit 91) (.node (.node .leaf
  (nat_lit 36283883716640) (nat_lit 11) .leaf) (nat_lit 36283883716657) (nat_lit 11) .leaf))
  (nat_lit 36283883716864) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 36283883716880)
  (nat_lit 91) .leaf) (nat_lit 36283883716897) (nat_lit 11) (.node .leaf (nat_lit 36283884765200)
  (nat_lit 91) .leaf)) (nat_lit 36283884765216) (nat_lit 11) (.node (.node .leaf (nat_lit
  36283884765232) (nat_lit 11) .leaf) (nat_lit 36283885813792) (nat_lit 11) .leaf))) (nat_lit
  36283885813808) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 36283886862384) (nat_lit
  11) .leaf) (nat_lit 36284152152064) (nat_lit 90) (.node .leaf (nat_lit 36284152152080) (nat_lit
  91) .leaf)) (nat_lit 36284152152320) (nat_lit 91) (.node (.node .leaf (nat_lit 36284152152336)
  (nat_lit 91) .leaf) (nat_lit 36284153200656) (nat_lit 91) .leaf)) (nat_lit 36284437364736)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 36284437364992) (nat_lit 59) .leaf) (nat_lit
  36284722577664) (nat_lit 51) .leaf) (nat_lit 36352603193344) (nat_lit 90) (.node (.node .leaf
  (nat_lit 36352603193360) (nat_lit 91) .leaf) (nat_lit 36352603193600) (nat_lit 91) .leaf))))))
  (nat_lit 36352603193616) (nat_lit 91) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 36352604241936) (nat_lit 91) .leaf) (nat_lit 36352871629056) (nat_lit 91) (.node .leaf
  (nat_lit 36352872677648) (nat_lit 91) .leaf)) (nat_lit 36425617637376) (nat_lit 75) (.node
  (.node .leaf (nat_lit 36425617637632) (nat_lit 75) .leaf) (nat_lit 36498632081664) (nat_lit 67)
  .leaf)) (nat_lit 37383395344384) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  37383395344400) (nat_lit 83) .leaf) (nat_lit 37383395344416) (nat_lit 11) (.node .leaf (nat_lit
  37383395344432) (nat_lit 11) .leaf)) (nat_lit 37383395344433) (nat_lit 11) (.node (.node .leaf
  (nat_lit 37383396392992) (nat_lit 11) .leaf) (nat_lit 37383396393008) (nat_lit 11) .leaf)))
  (nat_lit 37383397441584) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 37383680557056)
  (nat_lit 83) .leaf) (nat_lit 37383680557072) (nat_lit 83) (.node .leaf (nat_lit 37383965769728)
  (nat_lit 51) .leaf)) (nat_lit 37456409788416) (nat_lit 83) (.node (.node .leaf (nat_lit
  37456409788432) (nat_lit 83) .leaf) (nat_lit 37529424232448) (nat_lit 67) .leaf)) (nat_lit
  38482906972176) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 38482906972192) (nat_lit 11)
  .leaf) (nat_lit 38482906972208) (nat_lit 11) (.node .leaf (nat_lit 38482908020784) (nat_lit 11)
  .leaf)) (nat_lit 38482923749392) (nat_lit 83) (.node (.node .leaf (nat_lit 38482923749408)
  (nat_lit 11) .leaf) (nat_lit 38483208962064) (nat_lit 51) .leaf)))) (nat_lit 38487201939472)
  (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit 38487201939488) (nat_lit 11)
  .leaf) (nat_lit 38487218716688) (nat_lit 83) (.node .leaf (nat_lit 38560216383504) (nat_lit 67)
  .leaf)) (nat_lit 52776558133248) (nat_lit 89) (.node (.node .leaf (nat_lit 52776558133264)
  (nat_lit 90) .leaf) (nat_lit 52776558133504) (nat_lit 90) .leaf)) (nat_lit 52776558133520)
  (nat_lit 90) (.node (.node (.node .leaf (nat_lit 52776559181824) (nat_lit 90) .leaf) (nat_lit
  52776559181840) (nat_lit 91) (.node .leaf (nat_lit 52776559182080) (nat_lit 90) .leaf)) (nat_lit
  52776559182096) (nat_lit 91) (.node (.node .leaf (nat_lit 52776559182112) (nat_lit 11) .leaf)
  (nat_lit 52776560230400) (nat_lit 42) .leaf))) (nat_lit 52776560230416) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 52776560230432) (nat_lit 11) .leaf) (nat_lit 52776560230656)
  (nat_lit 42) (.node .leaf (nat_lit 52776560230672) (nat_lit 43) .leaf)) (nat_lit 52776560230688)
  (nat_lit 11) (.node (.node .leaf (nat_lit 52776560230705) (nat_lit 11) .leaf) (nat_lit
  52776561278992) (nat_lit 43) .leaf)) (nat_lit 52776561279008) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 52776561279024) (nat_lit 11) .leaf) (nat_lit 52776826568704) (nat_lit 90) .leaf)
  (nat_lit 52776826568720) (nat_lit 90) (.node (.node .leaf (nat_lit 52776826568960) (nat_lit 91)
  .leaf) (nat_lit 52776826568976) (nat_lit 91) .leaf))))) (nat_lit 52776826569232) (nat_lit 19)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 52776827617280) (nat_lit 90) .leaf)
  (nat_lit 52776827617296) (nat_lit 91) (.node .leaf (nat_lit 52776827617536) (nat_lit 91) .leaf))
  (nat_lit 52776827617552) (nat_lit 91) (.node (.node .leaf (nat_lit 52776827617568) (nat_lit 11)
  .leaf) (nat_lit 52776827617808) (nat_lit 19) .leaf)) (nat_lit 52776827617825) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 52776828665856) (nat_lit 42) .leaf) (nat_lit 52776828665872)
  (nat_lit 43) (.node .leaf (nat_lit 52776828665888) (nat_lit 11) .leaf)) (nat_lit 52776828666112)
  (nat_lit 43) (.node (.node .leaf (nat_lit 52776828666128) (nat_lit 43) .leaf) (nat_lit
  52776828666144) (nat_lit 11) .leaf))) (nat_lit 52776829718544) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 52776829718560) (nat_lit 11) .leaf) (nat_lit 52777095004160) (nat_lit 58)
  (.node .leaf (nat_lit 52777095004176) (nat_lit 58) .leaf)) (nat_lit 52777095004416) (nat_lit 59)
  (.node (.node .leaf (nat_lit 52777095004432) (nat_lit 59) .leaf) (nat_lit 52777095004672)
  (nat_lit 19) .leaf)) (nat_lit 52777095004688) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  52777095004945) (nat_lit 19) .leaf) (nat_lit 52777096052736) (nat_lit 58) (.node .leaf (nat_lit
  52777096052752) (nat_lit 59) .leaf)) (nat_lit 52777096052992) (nat_lit 59) (.node (.node .leaf
  (nat_lit 52777096053008) (nat_lit 59) .leaf) (nat_lit 52777096053248) (nat_lit 19) .leaf))))
  (nat_lit 52777096053264) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  52777097105408) (nat_lit 43) .leaf) (nat_lit 52777097105424) (nat_lit 43) (.node .leaf (nat_lit
  52777097105664) (nat_lit 43) .leaf)) (nat_lit 52777097105680) (nat_lit 43) (.node (.node .leaf
  (nat_lit 52777098158096) (nat_lit 27) .leaf) (nat_lit 52777363439872) (nat_lit 59) .leaf))
  (nat_lit 52777363440128) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 52777363440384)
  (nat_lit 19) .leaf) (nat_lit 52777364492288) (nat_lit 59) (.node .leaf (nat_lit 52777364492544)
  (nat_lit 59) .leaf)) (nat_lit 52777364492800) (nat_lit 19) (.node (.node .leaf (nat_lit
  52777365545216) (nat_lit 27) .leaf) (nat_lit 52845277609984) (nat_lit 90) .leaf))) (nat_lit
  52845277610000) (nat_lit 90) (.node (.node (.node (.node .leaf (nat_lit 52845277610240) (nat_lit
  91) .leaf) (nat_lit 52845277610256) (nat_lit 91) (.node .leaf (nat_lit 52845277610512) (nat_lit
  19) .leaf)) (nat_lit 52845278658560) (nat_lit 90) (.node (.node .leaf (nat_lit 52845278658576)
  (nat_lit 91) .leaf) (nat_lit 52845278658816) (nat_lit 91) .leaf)) (nat_lit 52845278658832)
  (nat_lit 91) (.node (.node (.node .leaf (nat_lit 52845278658848) (nat_lit 11) .leaf) (nat_lit
  52845278659088) (nat_lit 19) .leaf) (nat_lit 52845278659105) (nat_lit 11) (.node (.node .leaf
  (nat_lit 52845279707136) (nat_lit 42) .leaf) (nat_lit 52845279707152) (nat_lit 43) .leaf))))))))
  (nat_lit 52845279707168) (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 52845279707392) (nat_lit 43) .leaf) (nat_lit 52845279707408) (nat_lit 43)
  (.node .leaf (nat_lit 52845279707424) (nat_lit 11) .leaf)) (nat_lit 52845280821264) (nat_lit 43)
  (.node (.node .leaf (nat_lit 52845280821280) (nat_lit 11) .leaf) (nat_lit 52845546045440)
  (nat_lit 90) .leaf)) (nat_lit 52845546045696) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  52845546045952) (nat_lit 19) .leaf) (nat_lit 52845546046225) (nat_lit 19) (.node .leaf (nat_lit
  52845547094016) (nat_lit 90) .leaf)) (nat_lit 52845547094272) (nat_lit 91) (.node (.node .leaf
  (nat_lit 52845547094528) (nat_lit 19) .leaf) (nat_lit 52845547094544) (nat_lit 19) .leaf)))
  (nat_lit 52845548142592) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 52845548142848)
  (nat_lit 43) .leaf) (nat_lit 52845548142864) (nat_lit 43) (.node .leaf (nat_lit 52845549260816)
  (nat_lit 43) .leaf)) (nat_lit 52845814481152) (nat_lit 59) (.node (.node .leaf (nat_lit
  52845814481408) (nat_lit 19) .leaf) (nat_lit 52845814481664) (nat_lit 19) .leaf)) (nat_lit
  52845815529728) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 52845815529984) (nat_lit 19)
  .leaf) (nat_lit 52845816582400) (nat_lit 43) (.node .leaf (nat_lit 52846082916864) (nat_lit 19)
  .leaf)) (nat_lit 52846082917120) (nat_lit 19) (.node (.node .leaf (nat_lit 52846083969536)
  (nat_lit 19) .leaf) (nat_lit 52913997086720) (nat_lit 74) .leaf)))) (nat_lit 52913997086736)
  (nat_lit 74) (.node (.node (.node (.node (.node .leaf (nat_lit 52913997086976) (nat_lit 75)
  .leaf) (nat_lit 52913997086992) (nat_lit 75) (.node .leaf (nat_lit 52913997087232) (nat_lit 19)
  .leaf)) (nat_lit 52913997087248) (nat_lit 19) (.node (.node .leaf (nat_lit 52913997087505)
  (nat_lit 19) .leaf) (nat_lit 52913998135296) (nat_lit 74) .leaf)) (nat_lit 52913998135312)
  (nat_lit 75) (.node (.node (.node .leaf (nat_lit 52913998135552) (nat_lit 75) .leaf) (nat_lit
  52913998135568) (nat_lit 75) (.node .leaf (nat_lit 52913998135808) (nat_lit 19) .leaf)) (nat_lit
  52913998135824) (nat_lit 19) (.node (.node .leaf (nat_lit 52913999249408) (nat_lit 43) .leaf)
  (nat_lit 52913999249424) (nat_lit 43) .leaf))) (nat_lit 52913999249664) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 52913999249680) (nat_lit 43) .leaf) (nat_lit 52914000363536)
  (nat_lit 35) (.node .leaf (nat_lit 52914265522432) (nat_lit 75) .leaf)) (nat_lit 52914265522688)
  (nat_lit 19) (.node (.node .leaf (nat_lit 52914265522944) (nat_lit 19) .leaf) (nat_lit
  52914266571008) (nat_lit 75) .leaf)) (nat_lit 52914266571264) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 52914267685120) (nat_lit 43) .leaf) (nat_lit 52914533958144) (nat_lit 19) .leaf)
  (nat_lit 52914533958400) (nat_lit 19) (.node (.node .leaf (nat_lit 52914535006720) (nat_lit 19)
  .leaf) (nat_lit 52914802393856) (nat_lit 19) .leaf))))) (nat_lit 52982716563712) (nat_lit 75)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 52982716563968) (nat_lit 19) .leaf)
  (nat_lit 52982716564224) (nat_lit 19) (.node .leaf (nat_lit 52982717677568) (nat_lit 75) .leaf))
  (nat_lit 52982717677824) (nat_lit 75) (.node (.node .leaf (nat_lit 52982717678080) (nat_lit 19)
  .leaf) (nat_lit 52982718791936) (nat_lit 35) .leaf)) (nat_lit 52982984999424) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 52982984999680) (nat_lit 19) .leaf) (nat_lit 52982986113536)
  (nat_lit 19) (.node .leaf (nat_lit 52983253435136) (nat_lit 19) .leaf)) (nat_lit 53876069761024)
  (nat_lit 90) (.node (.node .leaf (nat_lit 53876069761040) (nat_lit 91) .leaf) (nat_lit
  53876069761280) (nat_lit 90) .leaf))) (nat_lit 53876069761296) (nat_lit 91) (.node (.node (.node
  (.node .leaf (nat_lit 53876069761312) (nat_lit 11) .leaf) (nat_lit 53876070809600) (nat_lit 90)
  (.node .leaf (nat_lit 53876070809616) (nat_lit 91) .leaf)) (nat_lit 53876070809632) (nat_lit 11)
  (.node (.node .leaf (nat_lit 53876070809905) (nat_lit 11) .leaf) (nat_lit 53876071858192)
  (nat_lit 43) .leaf)) (nat_lit 53876071858208) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  53876071858224) (nat_lit 11) .leaf) (nat_lit 53876072906784) (nat_lit 11) (.node .leaf (nat_lit
  53876072906800) (nat_lit 11) .leaf)) (nat_lit 53876338196480) (nat_lit 90) (.node (.node .leaf
  (nat_lit 53876338196496) (nat_lit 91) .leaf) (nat_lit 53876338196736) (nat_lit 91) .leaf))))
  (nat_lit 53876338196752) (nat_lit 91) (.node (.node (.node (.node (.node .leaf (nat_lit
  53876338196768) (nat_lit 11) .leaf) (nat_lit 53876338197008) (nat_lit 19) (.node .leaf (nat_lit
  53876338197025) (nat_lit 11) .leaf)) (nat_lit 53876339245056) (nat_lit 90) (.node (.node .leaf
  (nat_lit 53876339245072) (nat_lit 91) .leaf) (nat_lit 53876339245088) (nat_lit 11) .leaf))
  (nat_lit 53876339245344) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 53876340293648)
  (nat_lit 43) .leaf) (nat_lit 53876340293664) (nat_lit 11) (.node .leaf (nat_lit 53876341346336)
  (nat_lit 11) .leaf)) (nat_lit 53876606631936) (nat_lit 58) (.node (.node .leaf (nat_lit
  53876606631952) (nat_lit 59) .leaf) (nat_lit 53876606632192) (nat_lit 59) .leaf))) (nat_lit
  53876606632208) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 53876606632448) (nat_lit
  19) .leaf) (nat_lit 53876606632464) (nat_lit 19) (.node .leaf (nat_lit 53876607680512) (nat_lit
  58) .leaf)) (nat_lit 53876607680528) (nat_lit 59) (.node (.node .leaf (nat_lit 53876607680784)
  (nat_lit 59) .leaf) (nat_lit 53876608733200) (nat_lit 43) .leaf)) (nat_lit 53876891844864)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 53876891845120) (nat_lit 19) .leaf) (nat_lit
  53876892897280) (nat_lit 59) .leaf) (nat_lit 53876892897536) (nat_lit 59) (.node (.node .leaf
  (nat_lit 53944789237760) (nat_lit 90) .leaf) (nat_lit 53944789237776) (nat_lit 91) .leaf))))))
  (nat_lit 53944789238016) (nat_lit 91) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 53944789238032) (nat_lit 91) .leaf) (nat_lit 53944789238048) (nat_lit 11) (.node .leaf
  (nat_lit 53944789238288) (nat_lit 19) .leaf)) (nat_lit 53944789238305) (nat_lit 11) (.node
  (.node .leaf (nat_lit 53944790286336) (nat_lit 90) .leaf) (nat_lit 53944790286352) (nat_lit 91)
  .leaf)) (nat_lit 53944790286368) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  53944790286624) (nat_lit 11) .leaf) (nat_lit 53944791334928) (nat_lit 43) (.node .leaf (nat_lit
  53944791334944) (nat_lit 11) .leaf)) (nat_lit 53944792449056) (nat_lit 11) (.node (.node .leaf
  (nat_lit 53945057673216) (nat_lit 90) .leaf) (nat_lit 53945057673472) (nat_lit 91) .leaf)))
  (nat_lit 53945057673728) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 53945057673744)
  (nat_lit 19) .leaf) (nat_lit 53945058721792) (nat_lit 90) (.node .leaf (nat_lit 53945058722064)
  (nat_lit 91) .leaf)) (nat_lit 53945058722337) (nat_lit 11) (.node (.node .leaf (nat_lit
  53945059770384) (nat_lit 43) .leaf) (nat_lit 53945059770656) (nat_lit 11) .leaf)) (nat_lit
  53945060888608) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 53945326108928) (nat_lit 59)
  .leaf) (nat_lit 53945326109184) (nat_lit 19) (.node .leaf (nat_lit 53945327157504) (nat_lit 59)
  .leaf)) (nat_lit 53945327157776) (nat_lit 19) (.node (.node .leaf (nat_lit 53945328210192)
  (nat_lit 43) .leaf) (nat_lit 53945611321856) (nat_lit 19) .leaf)))) (nat_lit 53945612374528)
  (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 54013508714496) (nat_lit 74)
  .leaf) (nat_lit 54013508714512) (nat_lit 75) (.node .leaf (nat_lit 54013508714752) (nat_lit 75)
  .leaf)) (nat_lit 54013508714768) (nat_lit 75) (.node (.node .leaf (nat_lit 54013508715008)
  (nat_lit 19) .leaf) (nat_lit 54013508715024) (nat_lit 19) .leaf)) (nat_lit 54013509763072)
  (nat_lit 74) (.node (.node (.node .leaf (nat_lit 54013509763088) (nat_lit 75) .leaf) (nat_lit
  54013509763344) (nat_lit 75) (.node .leaf (nat_lit 54013510877200) (nat_lit 43) .leaf)) (nat_lit
  54013777150208) (nat_lit 75) (.node (.node .leaf (nat_lit 54013777150464) (nat_lit 19) .leaf)
  (nat_lit 54013778198784) (nat_lit 75) .leaf))) (nat_lit 54013778199056) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 54013779312912) (nat_lit 43) .leaf) (nat_lit 54014045585920)
  (nat_lit 19) (.node .leaf (nat_lit 54014046634496) (nat_lit 19) .leaf)) (nat_lit 54086523158784)
  (nat_lit 75) (.node (.node .leaf (nat_lit 54086523159040) (nat_lit 19) .leaf) (nat_lit
  54086524272640) (nat_lit 75) .leaf)) (nat_lit 54086524272896) (nat_lit 75) (.node (.node (.node
  .leaf (nat_lit 54086791594496) (nat_lit 19) .leaf) (nat_lit 54086792708608) (nat_lit 19) .leaf)
  (nat_lit 54975581388800) (nat_lit 82) (.node (.node .leaf (nat_lit 54975581388816) (nat_lit 83)
  .leaf) (nat_lit 54975581388832) (nat_lit 11) .leaf))))) (nat_lit 54975581389056) (nat_lit 82)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 54975581389072) (nat_lit 83) .leaf)
  (nat_lit 54975581389088) (nat_lit 11) (.node .leaf (nat_lit 54975581389105) (nat_lit 11) .leaf))
  (nat_lit 54975582437392) (nat_lit 83) (.node (.node .leaf (nat_lit 54975582437408) (nat_lit 11)
  .leaf) (nat_lit 54975582437424) (nat_lit 11) .leaf)) (nat_lit 54975583485984) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 54975583486000) (nat_lit 11) .leaf) (nat_lit 54975584534576)
  (nat_lit 11) (.node .leaf (nat_lit 54975849824256) (nat_lit 82) .leaf)) (nat_lit 54975849824272)
  (nat_lit 83) (.node (.node .leaf (nat_lit 54975849824288) (nat_lit 11) .leaf) (nat_lit
  54975849824512) (nat_lit 83) .leaf))) (nat_lit 54975849824528) (nat_lit 83) (.node (.node (.node
  (.node .leaf (nat_lit 54975849824544) (nat_lit 11) .leaf) (nat_lit 54975850872848) (nat_lit 83)
  (.node .leaf (nat_lit 54975850872864) (nat_lit 11) .leaf)) (nat_lit 54975851921440) (nat_lit 11)
  (.node (.node .leaf (nat_lit 54976135036928) (nat_lit 59) .leaf) (nat_lit 54976135036944)
  (nat_lit 59) .leaf)) (nat_lit 54976135037184) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  54976135037200) (nat_lit 59) .leaf) (nat_lit 54976136085520) (nat_lit 59) (.node .leaf (nat_lit
  54976420249856) (nat_lit 51) .leaf)) (nat_lit 55044300865536) (nat_lit 82) (.node (.node .leaf
  (nat_lit 55044300865552) (nat_lit 83) .leaf) (nat_lit 55044300865568) (nat_lit 11) .leaf))))
  (nat_lit 55044300865792) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit
  55044300865808) (nat_lit 83) .leaf) (nat_lit 55044300865824) (nat_lit 11) (.node .leaf (nat_lit
  55044301914128) (nat_lit 83) .leaf)) (nat_lit 55044301914144) (nat_lit 11) (.node (.node .leaf
  (nat_lit 55044302962720) (nat_lit 11) .leaf) (nat_lit 55044569300992) (nat_lit 82) .leaf))
  (nat_lit 55044569301248) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 55044569301264)
  (nat_lit 83) .leaf) (nat_lit 55044570349584) (nat_lit 83) (.node .leaf (nat_lit 55044570349856)
  (nat_lit 11) .leaf)) (nat_lit 55044571398176) (nat_lit 11) (.node (.node .leaf (nat_lit
  55044854513920) (nat_lit 59) .leaf) (nat_lit 55044855562512) (nat_lit 59) .leaf))) (nat_lit
  55117315309568) (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit 55117315309584) (nat_lit
  75) .leaf) (nat_lit 55117315309824) (nat_lit 75) (.node .leaf (nat_lit 55117315309840) (nat_lit
  75) .leaf)) (nat_lit 55117316358160) (nat_lit 75) (.node (.node .leaf (nat_lit 55117583745280)
  (nat_lit 75) .leaf) (nat_lit 55117584793872) (nat_lit 75) .leaf)) (nat_lit 55190329753856)
  (nat_lit 67) (.node (.node (.node .leaf (nat_lit 56075093016592) (nat_lit 83) .leaf) (nat_lit
  56075093016608) (nat_lit 11) .leaf) (nat_lit 56075093016624) (nat_lit 11) (.node (.node .leaf
  (nat_lit 56075094065184) (nat_lit 11) .leaf) (nat_lit 56075094065200) (nat_lit 11) .leaf)))))))
  (nat_lit 56075095113776) (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 56075378229248) (nat_lit 83) .leaf) (nat_lit 56075378229264) (nat_lit 83) (.node
  .leaf (nat_lit 56075378229280) (nat_lit 11) .leaf)) (nat_lit 56075379277856) (nat_lit 11) (.node
  (.node .leaf (nat_lit 56075663441936) (nat_lit 51) .leaf) (nat_lit 56148107460608) (nat_lit 83)
  .leaf)) (nat_lit 56148107460624) (nat_lit 83) (.node (.node (.node .leaf (nat_lit
  56148107460640) (nat_lit 11) .leaf) (nat_lit 56148108509216) (nat_lit 11) (.node .leaf (nat_lit
  56148392673280) (nat_lit 83) .leaf)) (nat_lit 56148392673296) (nat_lit 83) (.node (.node .leaf
  (nat_lit 56148393721888) (nat_lit 11) .leaf) (nat_lit 56221121904656) (nat_lit 67) .leaf)))
  (nat_lit 70368745226256) (nat_lit 91) (.node (.node (.node (.node .leaf (nat_lit 70368745226512)
  (nat_lit 91) .leaf) (nat_lit 70369012613376) (nat_lit 91) (.node .leaf (nat_lit 70369012613392)
  (nat_lit 91) .leaf)) (nat_lit 70369013661696) (nat_lit 90) (.node (.node .leaf (nat_lit
  70369013661712) (nat_lit 91) .leaf) (nat_lit 70369013661952) (nat_lit 91) .leaf)) (nat_lit
  70369013661968) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 70369014710288) (nat_lit 43)
  .leaf) (nat_lit 70369014710544) (nat_lit 43) (.node .leaf (nat_lit 70369282097408) (nat_lit 59)
  .leaf)) (nat_lit 70369282097424) (nat_lit 59) (.node (.node .leaf (nat_lit 70369283146000)
  (nat_lit 43) .leaf) (nat_lit 70437463654656) (nat_lit 91) .leaf)))) (nat_lit 70437463654672)
  (nat_lit 91) (.node (.node (.node (.node (.node .leaf (nat_lit 70437464702976) (nat_lit 90)
  .leaf) (nat_lit 70437464702992) (nat_lit 91) (.node .leaf (nat_lit 70437464703232) (nat_lit 91)
  .leaf)) (nat_lit 70437464703248) (nat_lit 91) (.node (.node .leaf (nat_lit 70437465751568)
  (nat_lit 43) .leaf) (nat_lit 70437465751824) (nat_lit 43) .leaf)) (nat_lit 70437732090112)
  (nat_lit 91) (.node (.node (.node .leaf (nat_lit 70437733138432) (nat_lit 90) .leaf) (nat_lit
  70437733138688) (nat_lit 91) (.node .leaf (nat_lit 70437734187008) (nat_lit 42) .leaf)) (nat_lit
  70437734187264) (nat_lit 43) (.node (.node .leaf (nat_lit 70437734187280) (nat_lit 43) .leaf)
  (nat_lit 70437735235600) (nat_lit 43) .leaf))) (nat_lit 70437735235856) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 70437735235872) (nat_lit 11) .leaf) (nat_lit 70438001574144)
  (nat_lit 59) (.node .leaf (nat_lit 70438002622720) (nat_lit 43) .leaf)) (nat_lit 70438002622992)
  (nat_lit 19) (.node (.node .leaf (nat_lit 70438003675408) (nat_lit 43) .leaf) (nat_lit
  70506184179968) (nat_lit 75) .leaf)) (nat_lit 70506184179984) (nat_lit 75) (.node (.node (.node
  .leaf (nat_lit 70506185228560) (nat_lit 43) .leaf) (nat_lit 70506452615424) (nat_lit 75) .leaf)
  (nat_lit 70506453664000) (nat_lit 43) (.node (.node .leaf (nat_lit 70506453664272) (nat_lit 19)
  .leaf) (nat_lit 70506454778128) (nat_lit 43) .leaf))))) (nat_lit 71468255805456) (nat_lit 91)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 71468255805712) (nat_lit 91) .leaf)
  (nat_lit 71468256854032) (nat_lit 91) (.node .leaf (nat_lit 71468524240896) (nat_lit 90) .leaf))
  (nat_lit 71468524240912) (nat_lit 91) (.node (.node .leaf (nat_lit 71468524241152) (nat_lit 91)
  .leaf) (nat_lit 71468524241168) (nat_lit 91) .leaf)) (nat_lit 71468525289472) (nat_lit 90)
  (.node (.node (.node .leaf (nat_lit 71468525289488) (nat_lit 91) .leaf) (nat_lit 71468526338064)
  (nat_lit 43) (.node .leaf (nat_lit 71468792676608) (nat_lit 59) .leaf)) (nat_lit 71468792676624)
  (nat_lit 59) (.node (.node .leaf (nat_lit 71468793724928) (nat_lit 58) .leaf) (nat_lit
  71468793724944) (nat_lit 59) .leaf))) (nat_lit 71468793725200) (nat_lit 59) (.node (.node (.node
  (.node .leaf (nat_lit 71468794773520) (nat_lit 43) .leaf) (nat_lit 71469062160640) (nat_lit 59)
  (.node .leaf (nat_lit 71469062160656) (nat_lit 59) .leaf)) (nat_lit 71469062160912) (nat_lit 19)
  (.node (.node .leaf (nat_lit 71469063213328) (nat_lit 43) .leaf) (nat_lit 71536975282176)
  (nat_lit 90) .leaf)) (nat_lit 71536975282192) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  71536975282432) (nat_lit 91) .leaf) (nat_lit 71536975282448) (nat_lit 91) (.node .leaf (nat_lit
  71536976330752) (nat_lit 90) .leaf)) (nat_lit 71536976330768) (nat_lit 91) (.node (.node .leaf
  (nat_lit 71536977379344) (nat_lit 43) .leaf) (nat_lit 71537243717632) (nat_lit 90) .leaf))))
  (nat_lit 71537243717888) (nat_lit 91) (.node (.node (.node (.node (.node .leaf (nat_lit
  71537244766208) (nat_lit 90) .leaf) (nat_lit 71537244766480) (nat_lit 91) (.node .leaf (nat_lit
  71537245814784) (nat_lit 42) .leaf)) (nat_lit 71537245814800) (nat_lit 43) (.node (.node .leaf
  (nat_lit 71537245815072) (nat_lit 11) .leaf) (nat_lit 71537246863376) (nat_lit 43) .leaf))
  (nat_lit 71537246863392) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 71537246863664)
  (nat_lit 11) .leaf) (nat_lit 71537512153344) (nat_lit 59) (.node .leaf (nat_lit 71537513201664)
  (nat_lit 58) .leaf)) (nat_lit 71537513201920) (nat_lit 59) (.node (.node .leaf (nat_lit
  71537513202192) (nat_lit 19) .leaf) (nat_lit 71537514250240) (nat_lit 42) .leaf))) (nat_lit
  71537514250512) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 71537514250784) (nat_lit
  11) .leaf) (nat_lit 71537515302928) (nat_lit 43) (.node .leaf (nat_lit 71537515303200) (nat_lit
  11) .leaf)) (nat_lit 71537781637376) (nat_lit 59) (.node (.node .leaf (nat_lit 71537781637632)
  (nat_lit 19) .leaf) (nat_lit 71537781637904) (nat_lit 19) .leaf)) (nat_lit 71537782690048)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 71537782690320) (nat_lit 19) .leaf) (nat_lit
  71537783742736) (nat_lit 27) .leaf) (nat_lit 71605694759168) (nat_lit 75) (.node (.node .leaf
  (nat_lit 71605694759184) (nat_lit 75) .leaf) (nat_lit 71605695807488) (nat_lit 74) .leaf))))))
  (nat_lit 71605695807504) (nat_lit 75) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 71605695807760) (nat_lit 75) .leaf) (nat_lit 71605696856080) (nat_lit 43) (.node .leaf
  (nat_lit 71605963194624) (nat_lit 75) .leaf)) (nat_lit 71605964242944) (nat_lit 74) (.node
  (.node .leaf (nat_lit 71605964243200) (nat_lit 75) .leaf) (nat_lit 71605964243472) (nat_lit 19)
  .leaf)) (nat_lit 71605965291520) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  71605965291792) (nat_lit 43) .leaf) (nat_lit 71605965292064) (nat_lit 11) (.node .leaf (nat_lit
  71605966405648) (nat_lit 43) .leaf)) (nat_lit 71605966405920) (nat_lit 11) (.node (.node .leaf
  (nat_lit 71606232678656) (nat_lit 59) .leaf) (nat_lit 71606232678912) (nat_lit 19) .leaf)))
  (nat_lit 71606232679184) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 71606233727232)
  (nat_lit 43) .leaf) (nat_lit 71606233727504) (nat_lit 19) (.node .leaf (nat_lit 71606234845456)
  (nat_lit 43) .leaf)) (nat_lit 71606501114368) (nat_lit 19) (.node (.node .leaf (nat_lit
  71606501114624) (nat_lit 19) .leaf) (nat_lit 71606502167040) (nat_lit 19) .leaf)) (nat_lit
  71674415284480) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 71674415284496) (nat_lit 75)
  .leaf) (nat_lit 71674415284752) (nat_lit 19) (.node .leaf (nat_lit 71674416398608) (nat_lit 43)
  .leaf)) (nat_lit 71674683719936) (nat_lit 75) (.node (.node .leaf (nat_lit 71674683720192)
  (nat_lit 19) .leaf) (nat_lit 71674683720464) (nat_lit 19) .leaf)))) (nat_lit 71674684834048)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 71674684834320) (nat_lit 19)
  .leaf) (nat_lit 71674685948176) (nat_lit 35) (.node .leaf (nat_lit 71674952155648) (nat_lit 19)
  .leaf)) (nat_lit 71674952155904) (nat_lit 19) (.node (.node .leaf (nat_lit 71674953269760)
  (nat_lit 19) .leaf) (nat_lit 71675220591360) (nat_lit 19) .leaf)) (nat_lit 72568035868688)
  (nat_lit 83) (.node (.node (.node .leaf (nat_lit 72568035868944) (nat_lit 83) .leaf) (nat_lit
  72568036917264) (nat_lit 83) (.node .leaf (nat_lit 72568304304400) (nat_lit 59) .leaf)) (nat_lit
  72568305352720) (nat_lit 59) (.node (.node .leaf (nat_lit 72568590565648) (nat_lit 59) .leaf)
  (nat_lit 72636486909968) (nat_lit 83) .leaf))) (nat_lit 72636486910224) (nat_lit 83) (.node
  (.node (.node (.node .leaf (nat_lit 72636487958544) (nat_lit 83) .leaf) (nat_lit 72636755345408)
  (nat_lit 82) (.node .leaf (nat_lit 72636755345664) (nat_lit 83) .leaf)) (nat_lit 72636755345680)
  (nat_lit 83) (.node (.node .leaf (nat_lit 72636756393984) (nat_lit 82) .leaf) (nat_lit
  72636756394000) (nat_lit 83) .leaf)) (nat_lit 72636756394272) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 72636757442576) (nat_lit 43) .leaf) (nat_lit 72636757442592) (nat_lit 11) .leaf)
  (nat_lit 72636757442864) (nat_lit 11) (.node (.node .leaf (nat_lit 72636758491168) (nat_lit 11)
  .leaf) (nat_lit 72636758491184) (nat_lit 11) .leaf))))) (nat_lit 72637023781120) (nat_lit 59)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 72637023781392) (nat_lit 19) .leaf)
  (nat_lit 72637024829440) (nat_lit 58) (.node .leaf (nat_lit 72637024829712) (nat_lit 59) .leaf))
  (nat_lit 72637024829984) (nat_lit 11) (.node (.node .leaf (nat_lit 72637025878032) (nat_lit 43)
  .leaf) (nat_lit 72637025878304) (nat_lit 11) .leaf)) (nat_lit 72637026930720) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 72637310042368) (nat_lit 59) .leaf) (nat_lit 72637310042640)
  (nat_lit 19) (.node .leaf (nat_lit 72637311095056) (nat_lit 43) .leaf)) (nat_lit 72705206386960)
  (nat_lit 75) (.node (.node .leaf (nat_lit 72705207435280) (nat_lit 75) .leaf) (nat_lit
  72705474822400) (nat_lit 75) .leaf))) (nat_lit 72705474822672) (nat_lit 19) (.node (.node (.node
  (.node .leaf (nat_lit 72705475870720) (nat_lit 74) .leaf) (nat_lit 72705475870992) (nat_lit 75)
  (.node .leaf (nat_lit 72705475871264) (nat_lit 11) .leaf)) (nat_lit 72705476919312) (nat_lit 43)
  (.node (.node .leaf (nat_lit 72705476919584) (nat_lit 11) .leaf) (nat_lit 72705478033440)
  (nat_lit 11) .leaf)) (nat_lit 72705744306432) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  72705744306704) (nat_lit 19) .leaf) (nat_lit 72705745355024) (nat_lit 43) (.node .leaf (nat_lit
  72705745355296) (nat_lit 11) .leaf)) (nat_lit 72705746473248) (nat_lit 11) (.node (.node .leaf
  (nat_lit 72706029519360) (nat_lit 19) .leaf) (nat_lit 72706030572048) (nat_lit 19) .leaf))))
  (nat_lit 72778221879568) (nat_lit 75) (.node (.node (.node (.node (.node .leaf (nat_lit
  72778490315008) (nat_lit 75) .leaf) (nat_lit 72778490315280) (nat_lit 19) (.node .leaf (nat_lit
  72778491429136) (nat_lit 43) .leaf)) (nat_lit 72778758750720) (nat_lit 19) (.node (.node .leaf
  (nat_lit 72778759864848) (nat_lit 19) .leaf) (nat_lit 73736266973200) (nat_lit 83) .leaf))
  (nat_lit 73736266973456) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 73736266973472)
  (nat_lit 11) .leaf) (nat_lit 73736268021776) (nat_lit 83) (.node .leaf (nat_lit 73736268021792)
  (nat_lit 11) .leaf)) (nat_lit 73736268022064) (nat_lit 11) (.node (.node .leaf (nat_lit
  73736269070368) (nat_lit 11) .leaf) (nat_lit 73736269070384) (nat_lit 11) .leaf))) (nat_lit
  73736270118960) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 73736552186128) (nat_lit
  59) .leaf) (nat_lit 73736553234448) (nat_lit 59) (.node .leaf (nat_lit 73736553234720) (nat_lit
  11) .leaf)) (nat_lit 73736554283040) (nat_lit 11) (.node (.node .leaf (nat_lit 73736838447376)
  (nat_lit 51) .leaf) (nat_lit 73809281417488) (nat_lit 75) .leaf)) (nat_lit 73809282465808)
  (nat_lit 75) (.node (.node (.node .leaf (nat_lit 73809282466080) (nat_lit 11) .leaf) (nat_lit
  73809283514400) (nat_lit 11) .leaf) (nat_lit 73809567678736) (nat_lit 59) (.node (.node .leaf
  (nat_lit 73809568727328) (nat_lit 11) .leaf) (nat_lit 73882296910096) (nat_lit 67)
  .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ28 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  4951760157141521099596496896) (nat_lit 40) .leaf) (nat_lit 4951760157141521099596496912)
  (nat_lit 41) .leaf) (nat_lit 4951760157141521099596496928) (nat_lit 41) (.node (.node .leaf
  (nat_lit 4951760157141521099596497152) (nat_lit 41) .leaf) (nat_lit
  4951760157141521099596497408) (nat_lit 41) .leaf)) (nat_lit 4951760157141521099597545488)
  (nat_lit 42) (.node (.node (.node .leaf (nat_lit 4951760157141521099597545504) (nat_lit 42)
  .leaf) (nat_lit 4951760157141521099597549568) (nat_lit 42) .leaf) (nat_lit
  4951760157141521099597549584) (nat_lit 42) (.node .leaf (nat_lit 4951760157141521099597611008)
  (nat_lit 42) .leaf))) (nat_lit 4951760157141521099597611024) (nat_lit 42) (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141521099864932608) (nat_lit 42) .leaf) (nat_lit
  4951760157141521099864932864) (nat_lit 42) .leaf) (nat_lit 4951760157141521099864936448)
  (nat_lit 42) (.node (.node .leaf (nat_lit 4951760157141521099864936704) (nat_lit 42) .leaf)
  (nat_lit 4951760157141521099881709568) (nat_lit 42) .leaf)) (nat_lit
  4951760157141521168315973888) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  4951760157141521168315974144) (nat_lit 42) .leaf) (nat_lit 4951760157141521168316039168)
  (nat_lit 42) .leaf) (nat_lit 4951760157141521168316039424) (nat_lit 42) (.node .leaf (nat_lit
  4951760157141521172610940928) (nat_lit 42) .leaf)))) (nat_lit 4951760157141522199108124688)
  (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit 4951760157141522199108124704)
  (nat_lit 42) .leaf) (nat_lit 4951760157141522199124901904) (nat_lit 42) .leaf) (nat_lit
  4951760157141522203403091984) (nat_lit 42) (.node (.node .leaf (nat_lit
  4951760157141538691782541584) (nat_lit 42) .leaf) (nat_lit 4951760157141538691782541858)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141538691783589904) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141538691783589920) (nat_lit 43) .leaf) (nat_lit
  4951760157141538691783590160) (nat_lit 43) .leaf) (nat_lit 4951760157141538691783590177)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141538691784638512) (nat_lit 43) .leaf))) (nat_lit
  4951760157141538691784642592) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141538691784704032) (nat_lit 43) .leaf) (nat_lit 4951760157141538691784708112)
  (nat_lit 43) .leaf) (nat_lit 4951760157141538691784708128) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141538691785756720) (nat_lit 43) .leaf) (nat_lit
  4951760157141538691785760800) (nat_lit 43) .leaf)) (nat_lit 4951760157141538691785822240)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141538692050977024) (nat_lit 43)
  .leaf) (nat_lit 4951760157141538692050977040) (nat_lit 43) .leaf) (nat_lit
  4951760157141538692050977280) (nat_lit 43) (.node .leaf (nat_lit 4951760157141538692050977297)
  (nat_lit 43) .leaf))))) (nat_lit 4951760157141538692052029456) (nat_lit 43) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 4951760157141538692052029696) (nat_lit 43) .leaf) (nat_lit
  4951760157141538692052029712) (nat_lit 43) .leaf) (nat_lit 4951760157141538692053082128)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141538692319416832) (nat_lit 43) .leaf)
  (nat_lit 4951760157141538692320469248) (nat_lit 43) .leaf)) (nat_lit
  4951760157141538692336193792) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  4951760157141538760502018304) (nat_lit 43) .leaf) (nat_lit 4951760157141538760502018320)
  (nat_lit 43) .leaf) (nat_lit 4951760157141538760502018560) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141538760502018577) (nat_lit 43) .leaf))) (nat_lit 4951760157141538760503132176)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 4951760157141538760503132416) (nat_lit
  43) .leaf) (nat_lit 4951760157141538760503132432) (nat_lit 43) .leaf) (nat_lit
  4951760157141538760504246288) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141538760770454016) (nat_lit 43) .leaf) (nat_lit 4951760157141538829221560832)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141538829222674688) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141538833516527872) (nat_lit 43) .leaf) (nat_lit
  4951760157141539791294169104) (nat_lit 43) .leaf) (nat_lit 4951760157141539791294169120)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141539791294169377) (nat_lit 43) .leaf)))) (nat_lit
  4951760157141539791295217696) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141539791295217712) (nat_lit 43) .leaf) (nat_lit 4951760157141539791296266288)
  (nat_lit 43) .leaf) (nat_lit 4951760157141539791579381776) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141539791579382032) (nat_lit 43) .leaf) (nat_lit
  4951760157141539864308613136) (nat_lit 43) .leaf)) (nat_lit 4951760157141539864308613392)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141540890805796912) (nat_lit 43)
  .leaf) (nat_lit 4951760157141540890806845488) (nat_lit 43) .leaf) (nat_lit
  4951760157141540890822574112) (nat_lit 43) (.node .leaf (nat_lit 4951760157141540895100764192)
  (nat_lit 43) .leaf))) (nat_lit 4951760157141556283970683185) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141556283971801136) (nat_lit 43) .leaf) (nat_lit
  4951760157141556284238070305) (nat_lit 43) .leaf) (nat_lit 4951760157141556284239122720)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141556284240240672) (nat_lit 43) .leaf)
  (nat_lit 4951760157141556284505457425) (nat_lit 43) .leaf)) (nat_lit
  4951760157141556284506509840) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  4951760157141556284507562256) (nat_lit 43) .leaf) (nat_lit 4951760157141556352689111585)
  (nat_lit 43) .leaf) (nat_lit 4951760157141556352690225440) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141556352691343392) (nat_lit 43) .leaf)))))) (nat_lit 4951760157141556352956498705)
  (nat_lit 43) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141556352957547024) (nat_lit 43) .leaf) (nat_lit 4951760157141556352958664976)
  (nat_lit 43) .leaf) (nat_lit 4951760157141556353224934144) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141556353225986560) (nat_lit 43) .leaf) (nat_lit
  4951760157141556421407539985) (nat_lit 43) .leaf)) (nat_lit 4951760157141556421408653840)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141556421409767696) (nat_lit 43)
  .leaf) (nat_lit 4951760157141556421675975424) (nat_lit 43) .leaf) (nat_lit
  4951760157141556421677089280) (nat_lit 43) (.node .leaf (nat_lit 4951760157141557383481262385)
  (nat_lit 43) .leaf))) (nat_lit 4951760157141557383482310704) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141557383483428912) (nat_lit 43) .leaf) (nat_lit
  4951760157141557383748649505) (nat_lit 43) .leaf) (nat_lit 4951760157141557383749697824)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141557383750750240) (nat_lit 43) .leaf)
  (nat_lit 4951760157141557384033862160) (nat_lit 43) .leaf)) (nat_lit
  4951760157141557384034914576) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  4951760157141557452199690785) (nat_lit 43) .leaf) (nat_lit 4951760157141557452200739104)
  (nat_lit 43) .leaf) (nat_lit 4951760157141557452201852960) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141557452468126224) (nat_lit 43) .leaf)))) (nat_lit 4951760157141557452469174544)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 4951760157141557452469174817)
  (nat_lit 43) .leaf) (nat_lit 4951760157141557452470292768) (nat_lit 43) .leaf) (nat_lit
  4951760157141557452754391568) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141557525214134800) (nat_lit 43) .leaf) (nat_lit 4951760157141557525215248656)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141557525483684368) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141558482991841585) (nat_lit 43) .leaf) (nat_lit
  4951760157141558482992889904) (nat_lit 43) .leaf) (nat_lit 4951760157141558482993938480)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141558483277054240) (nat_lit 43) .leaf))) (nat_lit
  4951760157141558483278102560) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141558556006285600) (nat_lit 43) .leaf) (nat_lit 4951760157141558556007333920)
  (nat_lit 43) .leaf) (nat_lit 4951760157141558556292546848) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141575044656267825) (nat_lit 43) .leaf) (nat_lit
  4951760157141575044657385776) (nat_lit 43) .leaf)) (nat_lit 4951760157141575044923654945)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141575044924707360) (nat_lit 43)
  .leaf) (nat_lit 4951760157141575044925825312) (nat_lit 43) .leaf) (nat_lit
  4951760157141575045208871696) (nat_lit 43) (.node .leaf (nat_lit 4951760157141575045209924112)
  (nat_lit 43) .leaf))))) (nat_lit 4951760157141575113374696225) (nat_lit 43) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 4951760157141575113375810080) (nat_lit 43) .leaf) (nat_lit
  4951760157141575113376928032) (nat_lit 43) .leaf) (nat_lit 4951760157141575113643131664)
  (nat_lit 43) (.node (.node .leaf (nat_lit 4951760157141575113644249616) (nat_lit 43) .leaf)
  (nat_lit 4951760157141575113928348416) (nat_lit 43) .leaf)) (nat_lit
  4951760157141575186389205776) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  4951760157141575186390319632) (nat_lit 43) .leaf) (nat_lit 4951760157141575186657641216)
  (nat_lit 43) .leaf) (nat_lit 4951760157141576144166847025) (nat_lit 43) (.node .leaf (nat_lit
  4951760157141576144167895344) (nat_lit 43) .leaf))) (nat_lit 4951760157141576144169013296)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 4951760157141576144452059680) (nat_lit
  43) .leaf) (nat_lit 4951760157141576144453112096) (nat_lit 43) .leaf) (nat_lit
  4951760157141576144737276432) (nat_lit 43) (.node (.node .leaf (nat_lit
  4951760157141576217181291040) (nat_lit 43) .leaf) (nat_lit 4951760157141576217182404896)
  (nat_lit 43) .leaf)) (nat_lit 4951760157141576217466503696) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 4951760157141576217467621920) (nat_lit 43) .leaf) (nat_lit
  4951760157141576290195800592) (nat_lit 43) .leaf) (nat_lit 4951760157141577247990219056)
  (nat_lit 43) (.node .leaf (nat_lit 4951760157141577247991267376) (nat_lit 43) .leaf)))) (nat_lit
  4951760157141577248275431712) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141577321004663072) (nat_lit 43) .leaf) (nat_lit 4951760157141593805342970416)
  (nat_lit 43) .leaf) (nat_lit 4951760157141593805627069216) (nat_lit 43) (.node (.node .leaf
  (nat_lit 4951760157141593805628187168) (nat_lit 43) .leaf) (nat_lit
  4951760157141593878356362016) (nat_lit 43) .leaf)) (nat_lit 4951760157141593878357479968)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4951760157141593878641578768) (nat_lit 43)
  .leaf) (nat_lit 4951760157141594909165224496) (nat_lit 43) .leaf) (nat_lit
  4951760157141594909166342448) (nat_lit 43) (.node .leaf (nat_lit 4951760157141594909450441248)
  (nat_lit 43) .leaf))) (nat_lit 4951760157141594982179734048) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 9903520314283059860368069136) (nat_lit 43) .leaf) (nat_lit
  9903520314283060891176931616) (nat_lit 43) .leaf) (nat_lit 9903520314283060963906224416)
  (nat_lit 43) (.node (.node .leaf (nat_lit 9903520314283078552067907888) (nat_lit 43) .leaf)
  (nat_lit 9903520314283078552352006688) (nat_lit 43) .leaf)) (nat_lit
  9903520314283078625081299488) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  9903520314283079655890161968) (nat_lit 43) .leaf) (nat_lit 9903520314283097317064119089)
  (nat_lit 43) .leaf) (nat_lit 9903520314283097317065237040) (nat_lit 43) (.node .leaf (nat_lit
  9903520314283116082062566192) (nat_lit 43) .leaf)))))))
theorem hP28 : tP28.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 8191) As28 tP28) = true
  :=
  by decide +kernel
theorem hQ28 : tQ28.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 8947848) (nat_lit 72)
  Et28 tP28 tQ28) = true :=
  by decide +kernel
theorem class28 : PoleClass 3 5 A28 E28 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V28 (nat_lit 72) tP28 tQ28 p l :=
  poleClass_of_checks F28 (As := As28) (nz := (nat_lit 8191)) (Es := Es28)
    (Et := Et28) (C := C28) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP28 hQ28 (by decide +kernel)
theorem codes28 : codesOk 3 5 (nat_lit 33) A28 E28 tE28 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 28. -/
def tL28 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 2) (.node .leaf (nat_lit 69921)
  (nat_lit 3) .leaf)) (nat_lit 69922) (nat_lit 2) (.node (.node .leaf (nat_lit 69923) (nat_lit 2)
  .leaf) (nat_lit 69937) (nat_lit 2) (.node .leaf (nat_lit 69938) (nat_lit 2) .leaf))) (nat_lit
  69953) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit
  70162) (nat_lit 2) .leaf) (nat_lit 70163) (nat_lit 2) (.node .leaf (nat_lit 70177) (nat_lit 0)
  .leaf)) (nat_lit 70178) (nat_lit 1) (.node (.node .leaf (nat_lit 70193) (nat_lit 0) .leaf)
  (nat_lit 70417) (nat_lit 2) (.node .leaf (nat_lit 74001) (nat_lit 3) .leaf)))) (nat_lit 74002)
  (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 74003) (nat_lit 2) .leaf) (nat_lit
  74017) (nat_lit 0) .leaf) (nat_lit 74018) (nat_lit 1) (.node .leaf (nat_lit 74033) (nat_lit 0)
  .leaf)) (nat_lit 74257) (nat_lit 1) (.node (.node .leaf (nat_lit 74258) (nat_lit 2) .leaf)
  (nat_lit 74273) (nat_lit 0) (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf))) (nat_lit 135442)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 135443) (nat_lit 2) .leaf) (nat_lit
  135457) (nat_lit 1) .leaf) (nat_lit 135458) (nat_lit 2) (.node .leaf (nat_lit 135473) (nat_lit
  1) .leaf)) (nat_lit 135697) (nat_lit 0) (.node (.node .leaf (nat_lit 135698) (nat_lit 1) .leaf)
  (nat_lit 135713) (nat_lit 0) (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf))))) (nat_lit
  139538) (nat_lit 1) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 139553) (nat_lit 0)
  .leaf) (nat_lit 200977) (nat_lit 2) .leaf) (nat_lit 200978) (nat_lit 2) (.node .leaf (nat_lit
  200993) (nat_lit 1) .leaf)) (nat_lit 1118481) (nat_lit 3) (.node (.node .leaf (nat_lit 1118482)
  (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) (.node .leaf (nat_lit 1118497) (nat_lit 3)
  .leaf))) (nat_lit 1118498) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1118513)
  (nat_lit 3) .leaf) (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3) (.node
  .leaf (nat_lit 1118753) (nat_lit 3) .leaf)) (nat_lit 1122577) (nat_lit 3) (.node (.node .leaf
  (nat_lit 1122578) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3) (.node .leaf (nat_lit
  1122833) (nat_lit 3) .leaf)))) (nat_lit 1122849) (nat_lit 1) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1184017) (nat_lit 3) .leaf) (nat_lit 1184018) (nat_lit 3) .leaf) (nat_lit
  1184033) (nat_lit 3) (.node .leaf (nat_lit 1184273) (nat_lit 3) .leaf)) (nat_lit 1184289)
  (nat_lit 1) (.node (.node .leaf (nat_lit 1188113) (nat_lit 3) .leaf) (nat_lit 1188129) (nat_lit
  1) (.node .leaf (nat_lit 2167057) (nat_lit 3) .leaf))) (nat_lit 2167058) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 2167073) (nat_lit 3) .leaf) (nat_lit 2167089) (nat_lit 3)
  .leaf) (nat_lit 2167329) (nat_lit 3) (.node .leaf (nat_lit 2171169) (nat_lit 3) .leaf)) (nat_lit
  2171425) (nat_lit 3) (.node (.node .leaf (nat_lit 2232609) (nat_lit 3) .leaf) (nat_lit 2232865)
  (nat_lit 3) (.node .leaf (nat_lit 2236705) (nat_lit 3) .leaf))))))
theorem labs28 : tL28.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V28
  (nat_lit 72) tP28 tQ28 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 28 with their checks. -/
noncomputable def cert28 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 33), A28, E28, tE28, tL28, _, class28, codes28, labs28⟩

end QED.FourLoop.SetThree.Num.PoleAll
