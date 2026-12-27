/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone19
public import QED.FourLoop.SetThree.Num.PoleAll.Cone20

/-!
# Classes of faces: tables of the pole orders

For the classes 50 to 51 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP50 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16)
  (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf))
  (nat_lit 19) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33)
  (nat_lit 10) (.node .leaf (nat_lit 34) (nat_lit 2) .leaf)) (nat_lit 35) (nat_lit 2) (.node
  (.node .leaf (nat_lit 36) (nat_lit 2) .leaf) (nat_lit 48) (nat_lit 9) .leaf))) (nat_lit 49)
  (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 50) (nat_lit 2) .leaf) (nat_lit 51)
  (nat_lit 2) (.node .leaf (nat_lit 52) (nat_lit 2) .leaf)) (nat_lit 256) (nat_lit 17) (.node
  (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) .leaf)) (nat_lit 259)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 272) (nat_lit 10) .leaf) (nat_lit 273) (nat_lit
  3) (.node .leaf (nat_lit 274) (nat_lit 3) .leaf)) (nat_lit 275) (nat_lit 3) (.node (.node .leaf
  (nat_lit 276) (nat_lit 3) .leaf) (nat_lit 288) (nat_lit 10) .leaf)))) (nat_lit 289) (nat_lit 11)
  (.node (.node (.node (.node (.node .leaf (nat_lit 290) (nat_lit 3) .leaf) (nat_lit 291) (nat_lit
  3) (.node .leaf (nat_lit 292) (nat_lit 3) .leaf)) (nat_lit 305) (nat_lit 11) (.node (.node .leaf
  (nat_lit 306) (nat_lit 3) .leaf) (nat_lit 307) (nat_lit 3) .leaf)) (nat_lit 308) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node
  .leaf (nat_lit 514) (nat_lit 2) .leaf)) (nat_lit 515) (nat_lit 2) (.node (.node .leaf (nat_lit
  516) (nat_lit 2) .leaf) (nat_lit 528) (nat_lit 18) .leaf))) (nat_lit 529) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 530) (nat_lit 3) .leaf) (nat_lit 531) (nat_lit 3) (.node
  .leaf (nat_lit 532) (nat_lit 3) .leaf)) (nat_lit 545) (nat_lit 11) (.node (.node .leaf (nat_lit
  546) (nat_lit 3) .leaf) (nat_lit 547) (nat_lit 3) .leaf)) (nat_lit 548) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 768) (nat_lit 17) .leaf) (nat_lit 769) (nat_lit 18) .leaf) (nat_lit
  770) (nat_lit 2) (.node (.node .leaf (nat_lit 771) (nat_lit 2) .leaf) (nat_lit 772) (nat_lit 2)
  .leaf))))) (nat_lit 785) (nat_lit 19) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  786) (nat_lit 3) .leaf) (nat_lit 787) (nat_lit 3) (.node .leaf (nat_lit 788) (nat_lit 3) .leaf))
  (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit
  1048576) (nat_lit 41) .leaf)) (nat_lit 1048592) (nat_lit 10) (.node (.node (.node .leaf (nat_lit
  1048608) (nat_lit 10) .leaf) (nat_lit 1048624) (nat_lit 10) (.node .leaf (nat_lit 1048625)
  (nat_lit 10) .leaf)) (nat_lit 1048626) (nat_lit 2) (.node (.node .leaf (nat_lit 1052672)
  (nat_lit 26) .leaf) (nat_lit 1114112) (nat_lit 34) .leaf))) (nat_lit 2097168) (nat_lit 42)
  (.node (.node (.node (.node .leaf (nat_lit 2097184) (nat_lit 10) .leaf) (nat_lit 2097200)
  (nat_lit 10) (.node .leaf (nat_lit 2101264) (nat_lit 42) .leaf)) (nat_lit 2162704) (nat_lit 42)
  (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 268435456) (nat_lit 57)
  .leaf)) (nat_lit 268435712) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 268435968) (nat_lit
  18) .leaf) (nat_lit 268436224) (nat_lit 18) (.node .leaf (nat_lit 268436225) (nat_lit 18)
  .leaf)) (nat_lit 268436226) (nat_lit 2) (.node (.node .leaf (nat_lit 268439552) (nat_lit 26)
  .leaf) (nat_lit 285212672) (nat_lit 50) .leaf)))) (nat_lit 536871168) (nat_lit 58) (.node (.node
  (.node (.node (.node .leaf (nat_lit 536871424) (nat_lit 18) .leaf) (nat_lit 536871680) (nat_lit
  18) (.node .leaf (nat_lit 536875264) (nat_lit 58) .leaf)) (nat_lit 553648384) (nat_lit 58)
  (.node (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf) (nat_lit 68719476736) (nat_lit 73)
  .leaf)) (nat_lit 68719476992) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 68719477248)
  (nat_lit 18) .leaf) (nat_lit 68719477504) (nat_lit 18) (.node .leaf (nat_lit 68719477505)
  (nat_lit 18) .leaf)) (nat_lit 68719477506) (nat_lit 2) (.node (.node .leaf (nat_lit 68719542272)
  (nat_lit 34) .leaf) (nat_lit 73014444032) (nat_lit 66) .leaf))) (nat_lit 137438953728) (nat_lit
  74) (.node (.node (.node (.node .leaf (nat_lit 137438953984) (nat_lit 18) .leaf) (nat_lit
  137438954240) (nat_lit 18) (.node .leaf (nat_lit 137439019264) (nat_lit 74) .leaf)) (nat_lit
  141733921024) (nat_lit 74) (.node (.node .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf)
  (nat_lit 1099511627792) (nat_lit 10) .leaf)) (nat_lit 1099511627808) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 1099511627824) (nat_lit 10) .leaf) (nat_lit 1099511627825) (nat_lit 10)
  .leaf) (nat_lit 1099511627826) (nat_lit 2) (.node (.node .leaf (nat_lit 1099528404992) (nat_lit
  50) .leaf) (nat_lit 1103806595072) (nat_lit 66) .leaf)))))) (nat_lit 2199023255568) (nat_lit 82)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2199023255584) (nat_lit 10)
  .leaf) (nat_lit 2199023255600) (nat_lit 10) (.node .leaf (nat_lit 2199040032784) (nat_lit 82)
  .leaf)) (nat_lit 2203318222864) (nat_lit 82) (.node (.node .leaf (nat_lit 17592186044416)
  (nat_lit 89) .leaf) (nat_lit 17592186044432) (nat_lit 10) .leaf)) (nat_lit 17592186044448)
  (nat_lit 10) (.node (.node (.node .leaf (nat_lit 17592186044464) (nat_lit 10) .leaf) (nat_lit
  17592186044465) (nat_lit 10) (.node .leaf (nat_lit 17592186044466) (nat_lit 2) .leaf)) (nat_lit
  17592186044672) (nat_lit 18) (.node (.node .leaf (nat_lit 17592186044688) (nat_lit 11) .leaf)
  (nat_lit 17592186044704) (nat_lit 11) .leaf))) (nat_lit 17592186044705) (nat_lit 11) (.node
  (.node (.node (.node .leaf (nat_lit 17592186044706) (nat_lit 3) .leaf) (nat_lit 17592186044720)
  (nat_lit 11) (.node .leaf (nat_lit 17592186044721) (nat_lit 11) .leaf)) (nat_lit 17592186044722)
  (nat_lit 3) (.node (.node .leaf (nat_lit 17592186044723) (nat_lit 3) .leaf) (nat_lit
  17592186044724) (nat_lit 3) .leaf)) (nat_lit 17592186044928) (nat_lit 18) (.node (.node (.node
  .leaf (nat_lit 17592186044944) (nat_lit 19) .leaf) (nat_lit 17592186044945) (nat_lit 19) (.node
  .leaf (nat_lit 17592186044946) (nat_lit 3) .leaf)) (nat_lit 17592186044960) (nat_lit 11) (.node
  (.node .leaf (nat_lit 17592186044961) (nat_lit 11) .leaf) (nat_lit 17592186044962) (nat_lit 3)
  .leaf)))) (nat_lit 17592186044963) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  17592186044964) (nat_lit 3) .leaf) (nat_lit 17592186045184) (nat_lit 18) (.node .leaf (nat_lit
  17592186045185) (nat_lit 18) .leaf)) (nat_lit 17592186045186) (nat_lit 2) (.node (.node .leaf
  (nat_lit 17592186045200) (nat_lit 19) .leaf) (nat_lit 17592186045201) (nat_lit 19) .leaf))
  (nat_lit 17592186045202) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17592186045203)
  (nat_lit 3) .leaf) (nat_lit 17592186045204) (nat_lit 3) (.node .leaf (nat_lit 17592187092992)
  (nat_lit 42) .leaf)) (nat_lit 17592187093008) (nat_lit 11) (.node (.node .leaf (nat_lit
  17592187093024) (nat_lit 11) .leaf) (nat_lit 17592187093040) (nat_lit 11) .leaf))) (nat_lit
  17592187093041) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 17592187093042) (nat_lit
  3) .leaf) (nat_lit 17592188141584) (nat_lit 43) (.node .leaf (nat_lit 17592188141600) (nat_lit
  11) .leaf)) (nat_lit 17592188141616) (nat_lit 11) (.node (.node .leaf (nat_lit 17592188145680)
  (nat_lit 43) .leaf) (nat_lit 17592188207120) (nat_lit 43) .leaf)) (nat_lit 17592454479872)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 17592454480128) (nat_lit 19) .leaf) (nat_lit
  17592454480384) (nat_lit 19) .leaf) (nat_lit 17592454480640) (nat_lit 19) (.node (.node .leaf
  (nat_lit 17592454480641) (nat_lit 19) .leaf) (nat_lit 17592454480642) (nat_lit 3) .leaf)))))
  (nat_lit 17592455532544) (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17592722915584) (nat_lit 59) .leaf) (nat_lit 17592722915840) (nat_lit 19) (.node .leaf (nat_lit
  17592722916096) (nat_lit 19) .leaf)) (nat_lit 17592722919680) (nat_lit 59) (.node (.node .leaf
  (nat_lit 17592739692800) (nat_lit 59) .leaf) (nat_lit 17660905521152) (nat_lit 74) .leaf))
  (nat_lit 17660905521408) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 17660905521664)
  (nat_lit 19) .leaf) (nat_lit 17660905521920) (nat_lit 19) (.node .leaf (nat_lit 17660905521921)
  (nat_lit 19) .leaf)) (nat_lit 17660905521922) (nat_lit 3) (.node (.node .leaf (nat_lit
  17660906635264) (nat_lit 35) .leaf) (nat_lit 17661173957376) (nat_lit 19) .leaf))) (nat_lit
  17729624998144) (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit 17729624998400) (nat_lit
  19) .leaf) (nat_lit 17729624998656) (nat_lit 19) (.node .leaf (nat_lit 17729625063680) (nat_lit
  75) .leaf)) (nat_lit 17733919965440) (nat_lit 75) (.node (.node .leaf (nat_lit 18691697672192)
  (nat_lit 82) .leaf) (nat_lit 18691697672208) (nat_lit 11) .leaf)) (nat_lit 18691697672224)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 18691697672240) (nat_lit 11) .leaf) (nat_lit
  18691697672241) (nat_lit 11) (.node .leaf (nat_lit 18691697672242) (nat_lit 3) .leaf)) (nat_lit
  18691698720816) (nat_lit 11) (.node (.node .leaf (nat_lit 18691982884864) (nat_lit 51) .leaf)
  (nat_lit 18764712116224) (nat_lit 67) .leaf)))) (nat_lit 19791209299984) (nat_lit 83) (.node
  (.node (.node (.node (.node .leaf (nat_lit 19791209300000) (nat_lit 11) .leaf) (nat_lit
  19791209300016) (nat_lit 11) (.node .leaf (nat_lit 19791226077200) (nat_lit 83) .leaf)) (nat_lit
  19795504267280) (nat_lit 83) (.node (.node .leaf (nat_lit 35184372088832) (nat_lit 89) .leaf)
  (nat_lit 35184372088848) (nat_lit 90) .leaf)) (nat_lit 35184372088864) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 35184372088880) (nat_lit 10) .leaf) (nat_lit 35184372089088)
  (nat_lit 90) (.node .leaf (nat_lit 35184372089104) (nat_lit 91) .leaf)) (nat_lit 35184372089120)
  (nat_lit 11) (.node (.node .leaf (nat_lit 35184372089136) (nat_lit 11) .leaf) (nat_lit
  35184372089137) (nat_lit 11) .leaf))) (nat_lit 35184372089138) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 35184372089344) (nat_lit 18) .leaf) (nat_lit 35184372089360) (nat_lit 19)
  (.node .leaf (nat_lit 35184372089376) (nat_lit 11) .leaf)) (nat_lit 35184372089377) (nat_lit 11)
  (.node (.node .leaf (nat_lit 35184372089378) (nat_lit 3) .leaf) (nat_lit 35184372089600)
  (nat_lit 18) .leaf)) (nat_lit 35184372089616) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  35184372089617) (nat_lit 19) .leaf) (nat_lit 35184372089618) (nat_lit 3) .leaf) (nat_lit
  35184373137408) (nat_lit 90) (.node (.node .leaf (nat_lit 35184373137424) (nat_lit 91) .leaf)
  (nat_lit 35184373137440) (nat_lit 11) .leaf))))))) (nat_lit 35184373137456) (nat_lit 11) (.node
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 35184373137664) (nat_lit 90)
  .leaf) (nat_lit 35184373137680) (nat_lit 91) (.node .leaf (nat_lit 35184373137696) (nat_lit 11)
  .leaf)) (nat_lit 35184373137712) (nat_lit 11) (.node (.node .leaf (nat_lit 35184373137713)
  (nat_lit 11) .leaf) (nat_lit 35184373137714) (nat_lit 3) .leaf)) (nat_lit 35184374186000)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 35184374186016) (nat_lit 11) .leaf) (nat_lit
  35184374186032) (nat_lit 11) (.node .leaf (nat_lit 35184640524288) (nat_lit 90) .leaf)) (nat_lit
  35184640524304) (nat_lit 90) (.node (.node .leaf (nat_lit 35184640524544) (nat_lit 91) .leaf)
  (nat_lit 35184640524560) (nat_lit 91) .leaf))) (nat_lit 35184640524800) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 35184640524816) (nat_lit 19) .leaf) (nat_lit 35184640525056)
  (nat_lit 19) (.node .leaf (nat_lit 35184640525072) (nat_lit 19) .leaf)) (nat_lit 35184640525073)
  (nat_lit 19) (.node (.node .leaf (nat_lit 35184640525074) (nat_lit 3) .leaf) (nat_lit
  35184641572864) (nat_lit 90) .leaf)) (nat_lit 35184641572880) (nat_lit 91) (.node (.node (.node
  .leaf (nat_lit 35184641573120) (nat_lit 91) .leaf) (nat_lit 35184641573136) (nat_lit 91) (.node
  .leaf (nat_lit 35184642625552) (nat_lit 43) .leaf)) (nat_lit 35184908960000) (nat_lit 59) (.node
  (.node .leaf (nat_lit 35184908960256) (nat_lit 19) .leaf) (nat_lit 35184908960512) (nat_lit 19)
  .leaf)))) (nat_lit 35184910012416) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 35184910012672) (nat_lit 59) .leaf) (nat_lit 35253091565568) (nat_lit 90) (.node .leaf
  (nat_lit 35253091565584) (nat_lit 90) .leaf)) (nat_lit 35253091565824) (nat_lit 91) (.node
  (.node .leaf (nat_lit 35253091565840) (nat_lit 91) .leaf) (nat_lit 35253091566080) (nat_lit 19)
  .leaf)) (nat_lit 35253091566096) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  35253091566336) (nat_lit 19) .leaf) (nat_lit 35253091566352) (nat_lit 19) (.node .leaf (nat_lit
  35253091566353) (nat_lit 19) .leaf)) (nat_lit 35253091566354) (nat_lit 3) (.node (.node .leaf
  (nat_lit 35253092614144) (nat_lit 90) .leaf) (nat_lit 35253092614160) (nat_lit 91) .leaf)))
  (nat_lit 35253092614400) (nat_lit 91) (.node (.node (.node (.node .leaf (nat_lit 35253092614416)
  (nat_lit 91) .leaf) (nat_lit 35253093728272) (nat_lit 43) (.node .leaf (nat_lit 35253360001536)
  (nat_lit 19) .leaf)) (nat_lit 35253360001792) (nat_lit 19) (.node (.node .leaf (nat_lit
  35253628437248) (nat_lit 19) .leaf) (nat_lit 35321811042560) (nat_lit 75) .leaf)) (nat_lit
  35321811042816) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 35321811043072) (nat_lit 19)
  .leaf) (nat_lit 35321812156416) (nat_lit 75) .leaf) (nat_lit 35321812156672) (nat_lit 75) (.node
  (.node .leaf (nat_lit 35322079478528) (nat_lit 19) .leaf) (nat_lit 36283883716608) (nat_lit 90)
  .leaf))))) (nat_lit 36283883716624) (nat_lit 91) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 36283883716640) (nat_lit 11) .leaf) (nat_lit 36283883716656) (nat_lit 11) (.node .leaf
  (nat_lit 36283883716864) (nat_lit 90) .leaf)) (nat_lit 36283883716880) (nat_lit 91) (.node
  (.node .leaf (nat_lit 36283883716896) (nat_lit 11) .leaf) (nat_lit 36283883716912) (nat_lit 11)
  .leaf)) (nat_lit 36283883716913) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  36283883716914) (nat_lit 3) .leaf) (nat_lit 36283884765216) (nat_lit 11) (.node .leaf (nat_lit
  36283884765232) (nat_lit 11) .leaf)) (nat_lit 36283885813808) (nat_lit 11) (.node (.node .leaf
  (nat_lit 36284152152064) (nat_lit 90) .leaf) (nat_lit 36284152152080) (nat_lit 91) .leaf)))
  (nat_lit 36284152152320) (nat_lit 91) (.node (.node (.node (.node .leaf (nat_lit 36284152152336)
  (nat_lit 91) .leaf) (nat_lit 36284437364992) (nat_lit 59) (.node .leaf (nat_lit 36352603193344)
  (nat_lit 90) .leaf)) (nat_lit 36352603193360) (nat_lit 91) (.node (.node .leaf (nat_lit
  36352603193600) (nat_lit 91) .leaf) (nat_lit 36352603193616) (nat_lit 91) .leaf)) (nat_lit
  36425617637632) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 37383395344400) (nat_lit 83)
  .leaf) (nat_lit 37383395344416) (nat_lit 11) (.node .leaf (nat_lit 37383395344432) (nat_lit 11)
  .leaf)) (nat_lit 37383396393008) (nat_lit 11) (.node (.node .leaf (nat_lit 37383680557056)
  (nat_lit 83) .leaf) (nat_lit 37383680557072) (nat_lit 83) .leaf)))) (nat_lit 37456409788416)
  (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit 37456409788432) (nat_lit 83)
  .leaf) (nat_lit 52776558133520) (nat_lit 91) (.node .leaf (nat_lit 52776559181824) (nat_lit 90)
  .leaf)) (nat_lit 52776559181840) (nat_lit 91) (.node (.node .leaf (nat_lit 52776559182080)
  (nat_lit 90) .leaf) (nat_lit 52776559182096) (nat_lit 91) .leaf)) (nat_lit 52776559182112)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 52776560230416) (nat_lit 43) .leaf) (nat_lit
  52776560230432) (nat_lit 11) (.node .leaf (nat_lit 52776560230672) (nat_lit 43) .leaf)) (nat_lit
  52776560230688) (nat_lit 11) (.node (.node .leaf (nat_lit 52776560230704) (nat_lit 11) .leaf)
  (nat_lit 52776826568704) (nat_lit 90) .leaf))) (nat_lit 52776826568720) (nat_lit 90) (.node
  (.node (.node (.node .leaf (nat_lit 52776826568960) (nat_lit 91) .leaf) (nat_lit 52776826568976)
  (nat_lit 91) (.node .leaf (nat_lit 52776826569232) (nat_lit 19) .leaf)) (nat_lit 52776827617280)
  (nat_lit 90) (.node (.node .leaf (nat_lit 52776827617296) (nat_lit 91) .leaf) (nat_lit
  52776827617536) (nat_lit 91) .leaf)) (nat_lit 52776827617552) (nat_lit 91) (.node (.node (.node
  .leaf (nat_lit 52776827617808) (nat_lit 19) .leaf) (nat_lit 52776827617824) (nat_lit 11) .leaf)
  (nat_lit 52776828665872) (nat_lit 43) (.node (.node .leaf (nat_lit 52776828666128) (nat_lit 43)
  .leaf) (nat_lit 52776828666144) (nat_lit 11) .leaf)))))) (nat_lit 52777095004416) (nat_lit 59)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 52777095004432) (nat_lit 59)
  .leaf) (nat_lit 52777095004672) (nat_lit 19) (.node .leaf (nat_lit 52777095004688) (nat_lit 19)
  .leaf)) (nat_lit 52777095004944) (nat_lit 19) (.node (.node .leaf (nat_lit 52777096052992)
  (nat_lit 59) .leaf) (nat_lit 52777096053008) (nat_lit 59) .leaf)) (nat_lit 52777096053264)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 52777097105680) (nat_lit 43) .leaf) (nat_lit
  52845277609984) (nat_lit 90) (.node .leaf (nat_lit 52845277610000) (nat_lit 90) .leaf)) (nat_lit
  52845277610240) (nat_lit 91) (.node (.node .leaf (nat_lit 52845277610256) (nat_lit 91) .leaf)
  (nat_lit 52845277610512) (nat_lit 19) .leaf))) (nat_lit 52845278658560) (nat_lit 90) (.node
  (.node (.node (.node .leaf (nat_lit 52845278658576) (nat_lit 91) .leaf) (nat_lit 52845278658816)
  (nat_lit 91) (.node .leaf (nat_lit 52845278658832) (nat_lit 91) .leaf)) (nat_lit 52845278659088)
  (nat_lit 19) (.node (.node .leaf (nat_lit 52845278659104) (nat_lit 11) .leaf) (nat_lit
  52845279707152) (nat_lit 43) .leaf)) (nat_lit 52845279707408) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 52845279707424) (nat_lit 11) .leaf) (nat_lit 52845546045696) (nat_lit 91) (.node
  .leaf (nat_lit 52845546045952) (nat_lit 19) .leaf)) (nat_lit 52845546046224) (nat_lit 19) (.node
  (.node .leaf (nat_lit 52845547094272) (nat_lit 91) .leaf) (nat_lit 52845547094544) (nat_lit 19)
  .leaf)))) (nat_lit 52845548142864) (nat_lit 43) (.node (.node (.node (.node (.node .leaf
  (nat_lit 52845814481408) (nat_lit 19) .leaf) (nat_lit 52845814481664) (nat_lit 19) (.node .leaf
  (nat_lit 52845815529984) (nat_lit 19) .leaf)) (nat_lit 52913997086976) (nat_lit 75) (.node
  (.node .leaf (nat_lit 52913997086992) (nat_lit 75) .leaf) (nat_lit 52913997087232) (nat_lit 19)
  .leaf)) (nat_lit 52913997087248) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  52913997087504) (nat_lit 19) .leaf) (nat_lit 52913998135552) (nat_lit 75) (.node .leaf (nat_lit
  52913998135568) (nat_lit 75) .leaf)) (nat_lit 52913998135824) (nat_lit 19) (.node (.node .leaf
  (nat_lit 52913999249680) (nat_lit 43) .leaf) (nat_lit 52914265522688) (nat_lit 19) .leaf)))
  (nat_lit 52914265522944) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 52914266571264)
  (nat_lit 19) .leaf) (nat_lit 52914533958400) (nat_lit 19) (.node .leaf (nat_lit 53876069761024)
  (nat_lit 90) .leaf)) (nat_lit 53876069761040) (nat_lit 91) (.node (.node .leaf (nat_lit
  53876069761280) (nat_lit 90) .leaf) (nat_lit 53876069761296) (nat_lit 91) .leaf)) (nat_lit
  53876069761312) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 53876070809616) (nat_lit 91)
  .leaf) (nat_lit 53876070809632) (nat_lit 11) .leaf) (nat_lit 53876070809904) (nat_lit 11) (.node
  (.node .leaf (nat_lit 53876071858208) (nat_lit 11) .leaf) (nat_lit 53876071858224) (nat_lit 11)
  .leaf))))) (nat_lit 53876338196480) (nat_lit 90) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 53876338196496) (nat_lit 91) .leaf) (nat_lit 53876338196736) (nat_lit 91) (.node .leaf
  (nat_lit 53876338196752) (nat_lit 91) .leaf)) (nat_lit 53876338197008) (nat_lit 19) (.node
  (.node .leaf (nat_lit 53876338197024) (nat_lit 11) .leaf) (nat_lit 53876339245072) (nat_lit 91)
  .leaf)) (nat_lit 53876339245344) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  53876340293664) (nat_lit 11) .leaf) (nat_lit 53876606632192) (nat_lit 59) (.node .leaf (nat_lit
  53876606632208) (nat_lit 59) .leaf)) (nat_lit 53876606632464) (nat_lit 19) (.node (.node .leaf
  (nat_lit 53876607680784) (nat_lit 59) .leaf) (nat_lit 53944789237760) (nat_lit 90) .leaf)))
  (nat_lit 53944789237776) (nat_lit 91) (.node (.node (.node (.node .leaf (nat_lit 53944789238016)
  (nat_lit 91) .leaf) (nat_lit 53944789238032) (nat_lit 91) (.node .leaf (nat_lit 53944789238288)
  (nat_lit 19) .leaf)) (nat_lit 53944789238304) (nat_lit 11) (.node (.node .leaf (nat_lit
  53944790286352) (nat_lit 91) .leaf) (nat_lit 53944790286624) (nat_lit 11) .leaf)) (nat_lit
  53944791334944) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 53945057673472) (nat_lit 91)
  .leaf) (nat_lit 53945057673744) (nat_lit 19) (.node .leaf (nat_lit 53945058722064) (nat_lit 91)
  .leaf)) (nat_lit 53945058722336) (nat_lit 11) (.node (.node .leaf (nat_lit 53945059770656)
  (nat_lit 11) .leaf) (nat_lit 53945326109184) (nat_lit 19) .leaf)))) (nat_lit 53945327157776)
  (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 54013508714752) (nat_lit 75)
  .leaf) (nat_lit 54013508714768) (nat_lit 75) (.node .leaf (nat_lit 54013508715024) (nat_lit 19)
  .leaf)) (nat_lit 54013509763344) (nat_lit 75) (.node (.node .leaf (nat_lit 54013777150464)
  (nat_lit 19) .leaf) (nat_lit 54013778199056) (nat_lit 19) .leaf)) (nat_lit 54975581388816)
  (nat_lit 83) (.node (.node (.node .leaf (nat_lit 54975581388832) (nat_lit 11) .leaf) (nat_lit
  54975581389072) (nat_lit 83) (.node .leaf (nat_lit 54975581389088) (nat_lit 11) .leaf)) (nat_lit
  54975581389104) (nat_lit 11) (.node (.node .leaf (nat_lit 54975582437408) (nat_lit 11) .leaf)
  (nat_lit 54975582437424) (nat_lit 11) .leaf))) (nat_lit 54975583486000) (nat_lit 11) (.node
  (.node (.node (.node .leaf (nat_lit 54975849824272) (nat_lit 83) .leaf) (nat_lit 54975849824528)
  (nat_lit 83) (.node .leaf (nat_lit 54975849824544) (nat_lit 11) .leaf)) (nat_lit 54975850872864)
  (nat_lit 11) (.node (.node .leaf (nat_lit 54976135037200) (nat_lit 59) .leaf) (nat_lit
  55044300865552) (nat_lit 83) .leaf)) (nat_lit 55044300865808) (nat_lit 83) (.node (.node (.node
  .leaf (nat_lit 55044300865824) (nat_lit 11) .leaf) (nat_lit 55044301914144) (nat_lit 11) .leaf)
  (nat_lit 55044569301264) (nat_lit 83) (.node (.node .leaf (nat_lit 55044570349856) (nat_lit 11)
  .leaf) (nat_lit 55117315309840) (nat_lit 75) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ50 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  1267650600228229401496703205392) (nat_lit 49) .leaf) (nat_lit 1267650600228229401496703205408)
  (nat_lit 49) .leaf) (nat_lit 1267650600228229401496703205409) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1267650600228229401496703205424) (nat_lit 49) .leaf) (nat_lit
  1267650600228229401496703205425) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496703205426)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703205632) (nat_lit 49)
  .leaf) (nat_lit 1267650600228229401496703205648) (nat_lit 49) .leaf) (nat_lit
  1267650600228229401496703205649) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401496703205664) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703205665)
  (nat_lit 51) .leaf))) (nat_lit 1267650600228229401496703205666) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 1267650600228229401496703205681) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703205682) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703205683)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229401496703205684) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229401496703205888) (nat_lit 49) .leaf)) (nat_lit
  1267650600228229401496703205889) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703205904) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703205905)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703205906) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229401496703205921) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703205922) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229401496703205923) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703205924) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703205940)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703206144) (nat_lit 49) (.node (.node .leaf
  (nat_lit 1267650600228229401496703206145) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496703206146) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496703206161)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703206163) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229401496703206164) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703206180) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229401496704253968) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496704253984)
  (nat_lit 50) .leaf))) (nat_lit 1267650600228229401496704254000) (nat_lit 50) (.node (.node
  (.node (.node .leaf (nat_lit 1267650600228229401496704254001) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496704254002) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496704258064)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401496704319504) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401496705302576) (nat_lit 50) .leaf)) (nat_lit
  1267650600228229401496705306656) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  1267650600228229401496705368096) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496971641088)
  (nat_lit 50) .leaf) (nat_lit 1267650600228229401496971641344) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1267650600228229401496971641600) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496971641601) (nat_lit 50) .leaf))))) (nat_lit
  1267650600228229401496988418304) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229401565422682368) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401565422682624) (nat_lit 50) .leaf) (nat_lit 1267650600228229401565422682880)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401565422682881) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401569717649664) (nat_lit 50) .leaf)) (nat_lit
  1267650600228229402596214833168) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  1267650600228229402596214833184) (nat_lit 50) .leaf) (nat_lit 1267650600228229402596214833200)
  (nat_lit 50) .leaf) (nat_lit 1267650600228229402596214833201) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1267650600228229402596231610384) (nat_lit 50) .leaf) (nat_lit
  1267650600228229402600509800464) (nat_lit 50) .leaf))) (nat_lit 1267650600228229419088889250064)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229419088889250080)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889250096) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889250097) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419088889250098) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889250320)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088889250336) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229419088889250337) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889250338) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889250354)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419088889250355) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419088889250356) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229419088889250576) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229419088889250577) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889250578)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889250594) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229419088889250595) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889250596) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088890298400)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419088890298416) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229419088890298640) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088890298656) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419088890298672) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088890298673)
  (nat_lit 51) .leaf))) (nat_lit 1267650600228229419088890298674) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 1267650600228229419088891346992) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088891351072) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088891412512)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419089157685520) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419089157685760) (nat_lit 51) .leaf)) (nat_lit
  1267650600228229419089157685776) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229419089157686016) (nat_lit 51) .leaf) (nat_lit 1267650600228229419089157686032)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419089157686033) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419089157686034) (nat_lit 51) .leaf)))))) (nat_lit
  1267650600228229419089158738192) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1267650600228229419089426121472) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419089426125312) (nat_lit 51) .leaf) (nat_lit 1267650600228229419089442898432)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419157608726800) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419157608727040) (nat_lit 51) .leaf)) (nat_lit
  1267650600228229419157608727056) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229419157608727296) (nat_lit 51) .leaf) (nat_lit 1267650600228229419157608727312)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419157608727313) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229419157608727314) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419157609840912) (nat_lit 51) .leaf))) (nat_lit 1267650600228229419157877162752)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229419226328204032)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419226328269312) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419230623171072) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229420188400877600) (nat_lit 51) .leaf) (nat_lit 1267650600228229420188400877616)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229420188400877840) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229420188400877856) (nat_lit 51) .leaf) (nat_lit
  1267650600228229420188400877872) (nat_lit 51) .leaf) (nat_lit 1267650600228229420188400877873)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229420188400877874) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229420188401926192) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229420188686090512) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229420261415321872) (nat_lit 51) .leaf) (nat_lit 1267650600228229421287912505392)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229421287929282592) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229421292207472672) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436681076343344) (nat_lit 51) .leaf)) (nat_lit 1267650600228229436681076343345)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229436681076343346) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229436681077391664) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436681343730464) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229436681343730465) (nat_lit 51) .leaf) (nat_lit 1267650600228229436681343730466)
  (nat_lit 51) .leaf))) (nat_lit 1267650600228229436681344778784) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 1267650600228229436681345831200) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436681612165904) (nat_lit 51) .leaf) (nat_lit 1267650600228229436681613218320)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229436749794771744) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229436749794771745) (nat_lit 51) .leaf)) (nat_lit
  1267650600228229436749794771746) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229436749795820064) (nat_lit 51) .leaf) (nat_lit 1267650600228229436749796933920)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229436750063207184) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229436750064255504) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436750331642624) (nat_lit 51) .leaf))))) (nat_lit
  1267650600228229436818514248464) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229436818515362320) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436818782683904) (nat_lit 51) .leaf) (nat_lit 1267650600228229437780586922544)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229437780586922545) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229437780586922546) (nat_lit 51) .leaf)) (nat_lit
  1267650600228229437780587970864) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229437780589019184) (nat_lit 51) .leaf) (nat_lit 1267650600228229437780855357984)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229437780856406304) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229437781140570640) (nat_lit 51) .leaf) (nat_lit
  1267650600228229437849306399264) (nat_lit 51) .leaf))) (nat_lit 1267650600228229437849307447584)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229437849574834704)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229437849575883296) (nat_lit 51) .leaf) (nat_lit
  1267650600228229437922320843280) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229438880098550064) (nat_lit 51) .leaf) (nat_lit 1267650600228229438880099598384)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229438880383762720) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229438953112994080) (nat_lit 51) .leaf) (nat_lit
  1267650600228229455441762976304) (nat_lit 51) .leaf) (nat_lit 1267650600228229455442030363424)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229455442031415840) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229455510481404704) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229455510482518560) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229455510749840144) (nat_lit 51) .leaf) (nat_lit 1267650600228229456541273555504)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229456541274603824) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229456541558768160) (nat_lit 51) .leaf) (nat_lit
  1267650600228229456614287999520) (nat_lit 51) .leaf)) (nat_lit 2535301200456458802993406411297)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 2535301200456458820585592455988) (nat_lit 51)
  .leaf) (nat_lit 2535301200456458820585593504305) (nat_lit 51) .leaf) (nat_lit
  2535301200456458820585593504306) (nat_lit 51) (.node (.node .leaf (nat_lit
  2535301200456458820585594622256) (nat_lit 51) .leaf) (nat_lit 2535301200456458820585860891425)
  (nat_lit 51) .leaf))) (nat_lit 2535301200456458820654311932705) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 2535301200456458820654580368144) (nat_lit 51) .leaf) (nat_lit
  2535301200456458821685104083505) (nat_lit 51) .leaf) (nat_lit 2535301200456458821685389296160)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458821758118527520) (nat_lit 51) .leaf)
  (nat_lit 2535301200456458839346279088946) (nat_lit 51) .leaf)) (nat_lit
  2535301200456458839346280206896) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  2535301200456458839346564305696) (nat_lit 51) .leaf) (nat_lit 2535301200456458839419293598496)
  (nat_lit 51) .leaf) (nat_lit 2535301200456458840450102460976) (nat_lit 51) (.node .leaf (nat_lit
  2535301200456458858111277536048) (nat_lit 51) .leaf)))))))
theorem hP50 : tP50.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 8191) As50 tP50) = true
  :=
  by decide +kernel
theorem hQ50 : tQ50.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 143165576) (nat_lit 76)
  Et50 tP50 tQ50) = true :=
  by decide +kernel
theorem class50 : PoleClass 3 6 A50 E50 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V50 (nat_lit 76) tP50 tQ50 p l :=
  poleClass_of_checks F50 (As := As50) (nz := (nat_lit 8191)) (Es := Es50)
    (Et := Et50) (C := C50) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP50 hQ50 (by decide +kernel)
theorem codes50 : codesOk 3 6 (nat_lit 53) A50 E50 tE50 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 50. -/
def tL50 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit
  1118498) (nat_lit 3) .leaf)) (nat_lit 1118513) (nat_lit 3) (.node (.node .leaf (nat_lit 1118737)
  (nat_lit 1) .leaf) (nat_lit 1118738) (nat_lit 2) (.node .leaf (nat_lit 1118753) (nat_lit 2)
  .leaf))) (nat_lit 1118993) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 1122577)
  (nat_lit 1) .leaf) (nat_lit 1122578) (nat_lit 2) .leaf) (nat_lit 1122593) (nat_lit 2) (.node
  .leaf (nat_lit 1122833) (nat_lit 0) .leaf)) (nat_lit 1126673) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1184017) (nat_lit 1) .leaf) (nat_lit 1184018) (nat_lit 2) (.node .leaf (nat_lit
  1184033) (nat_lit 2) .leaf)))) (nat_lit 1184273) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1188113) (nat_lit 1) .leaf) (nat_lit 2167057) (nat_lit 1) .leaf) (nat_lit
  2167058) (nat_lit 2) (.node .leaf (nat_lit 2167073) (nat_lit 2) .leaf)) (nat_lit 2167313)
  (nat_lit 1) (.node (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf) (nat_lit 2171169) (nat_lit
  1) (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf))) (nat_lit 2232609) (nat_lit 1) (.node
  (.node (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) (.node
  .leaf (nat_lit 17895699) (nat_lit 3) .leaf)) (nat_lit 17895713) (nat_lit 3) (.node (.node .leaf
  (nat_lit 17895714) (nat_lit 3) .leaf) (nat_lit 17895729) (nat_lit 3) (.node .leaf (nat_lit
  17895953) (nat_lit 3) .leaf))))) (nat_lit 17895954) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 17895969) (nat_lit 3) .leaf) (nat_lit 17896209) (nat_lit 2) .leaf)
  (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit 17899794) (nat_lit 3) .leaf)) (nat_lit
  17899809) (nat_lit 3) (.node (.node .leaf (nat_lit 17900049) (nat_lit 1) .leaf) (nat_lit
  17961233) (nat_lit 3) (.node .leaf (nat_lit 17961249) (nat_lit 3) .leaf))) (nat_lit 17965329)
  (nat_lit 1) (.node (.node (.node .leaf (nat_lit 18944273) (nat_lit 3) .leaf) (nat_lit 18944289)
  (nat_lit 3) (.node .leaf (nat_lit 18948369) (nat_lit 1) .leaf)) (nat_lit 18948385) (nat_lit 2)
  (.node (.node .leaf (nat_lit 19009809) (nat_lit 1) .leaf) (nat_lit 19009825) (nat_lit 2) (.node
  .leaf (nat_lit 34672913) (nat_lit 3) .leaf)))) (nat_lit 34672914) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 34672915) (nat_lit 3) .leaf) (nat_lit 34673169) (nat_lit 3)
  .leaf) (nat_lit 34673170) (nat_lit 3) (.node .leaf (nat_lit 34673185) (nat_lit 3) .leaf))
  (nat_lit 34673425) (nat_lit 3) (.node (.node .leaf (nat_lit 34677009) (nat_lit 3) .leaf)
  (nat_lit 34677025) (nat_lit 3) (.node .leaf (nat_lit 34738449) (nat_lit 3) .leaf))) (nat_lit
  34738465) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34742545) (nat_lit 3) .leaf) (nat_lit
  35721489) (nat_lit 3) (.node .leaf (nat_lit 35721505) (nat_lit 3) .leaf)) (nat_lit 35725585)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35725601) (nat_lit 3) .leaf) (nat_lit 35787025)
  (nat_lit 3) (.node .leaf (nat_lit 35787041) (nat_lit 3) .leaf))))))
theorem labs50 : tL50.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V50 (nat_lit 76) tP50 tQ50 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 50 with their checks. -/
noncomputable def cert50 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 53), A50, E50, tE50, tL50, _, class50, codes50, labs50⟩

/-- The orders for the states without numerators. -/
def tP51 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17)
  (nat_lit 2) .leaf)) (nat_lit 18) (nat_lit 2) (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf)
  (nat_lit 33) (nat_lit 10) (.node .leaf (nat_lit 48) (nat_lit 9) .leaf))) (nat_lit 49) (nat_lit
  10) (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 272) (nat_lit 10)
  (.node .leaf (nat_lit 288) (nat_lit 10) .leaf)) (nat_lit 304) (nat_lit 10) (.node (.node .leaf
  (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 528) (nat_lit 18) (.node .leaf (nat_lit 544) (nat_lit
  10) .leaf)))) (nat_lit 768) (nat_lit 17) (.node (.node (.node (.node (.node .leaf (nat_lit 784)
  (nat_lit 18) .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 65536) (nat_lit 33) (.node .leaf
  (nat_lit 65537) (nat_lit 2) .leaf)) (nat_lit 65792) (nat_lit 18) (.node (.node .leaf (nat_lit
  66048) (nat_lit 18) .leaf) (nat_lit 66304) (nat_lit 18) (.node .leaf (nat_lit 69632) (nat_lit
  26) .leaf))) (nat_lit 131328) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 131584) (nat_lit
  18) .leaf) (nat_lit 131840) (nat_lit 18) (.node .leaf (nat_lit 135424) (nat_lit 34) .leaf))
  (nat_lit 1048576) (nat_lit 41) (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf)
  (nat_lit 16777217) (nat_lit 2) (.node .leaf (nat_lit 16777472) (nat_lit 18) .leaf))))) (nat_lit
  16777728) (nat_lit 18) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16777984)
  (nat_lit 18) .leaf) (nat_lit 17825792) (nat_lit 42) .leaf) (nat_lit 33554688) (nat_lit 50)
  (.node .leaf (nat_lit 33554944) (nat_lit 18) .leaf)) (nat_lit 33555200) (nat_lit 18) (.node
  (.node .leaf (nat_lit 34603264) (nat_lit 50) .leaf) (nat_lit 268435456) (nat_lit 57) (.node
  .leaf (nat_lit 268435472) (nat_lit 10) .leaf))) (nat_lit 268435488) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 268435504) (nat_lit 10) .leaf) (nat_lit 268435505) (nat_lit 10) (.node
  .leaf (nat_lit 268439552) (nat_lit 26) .leaf)) (nat_lit 269484032) (nat_lit 42) (.node (.node
  .leaf (nat_lit 536870928) (nat_lit 58) .leaf) (nat_lit 536870944) (nat_lit 10) (.node .leaf
  (nat_lit 536870960) (nat_lit 10) .leaf)))) (nat_lit 536875024) (nat_lit 58) (.node (.node (.node
  (.node .leaf (nat_lit 537919504) (nat_lit 58) .leaf) (nat_lit 4294967296) (nat_lit 65) (.node
  .leaf (nat_lit 4294967297) (nat_lit 2) .leaf)) (nat_lit 4294967312) (nat_lit 10) (.node (.node
  .leaf (nat_lit 4294967313) (nat_lit 3) .leaf) (nat_lit 4294967328) (nat_lit 10) (.node .leaf
  (nat_lit 4294967329) (nat_lit 11) .leaf))) (nat_lit 4294967344) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 4294967345) (nat_lit 11) .leaf) (nat_lit 4294967552) (nat_lit 18) (.node
  .leaf (nat_lit 4294967568) (nat_lit 11) .leaf)) (nat_lit 4294967584) (nat_lit 11) (.node (.node
  .leaf (nat_lit 4294967600) (nat_lit 11) .leaf) (nat_lit 4294967808) (nat_lit 18) (.node .leaf
  (nat_lit 4294967824) (nat_lit 19) .leaf)))))) (nat_lit 4294967840) (nat_lit 11) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 4294968064) (nat_lit 18) .leaf) (nat_lit
  4294968080) (nat_lit 19) .leaf) (nat_lit 4295032832) (nat_lit 34) (.node .leaf (nat_lit
  4295032833) (nat_lit 3) .leaf)) (nat_lit 4295033088) (nat_lit 19) (.node (.node .leaf (nat_lit
  4295033344) (nat_lit 19) .leaf) (nat_lit 4295033600) (nat_lit 19) (.node .leaf (nat_lit
  4295098624) (nat_lit 35) .leaf))) (nat_lit 4295098880) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 4295099136) (nat_lit 19) .leaf) (nat_lit 4295102720) (nat_lit 35) (.node .leaf (nat_lit
  4311744512) (nat_lit 50) .leaf)) (nat_lit 4311744513) (nat_lit 3) (.node (.node .leaf (nat_lit
  4311744768) (nat_lit 19) .leaf) (nat_lit 4311745024) (nat_lit 19) (.node .leaf (nat_lit
  4311745280) (nat_lit 19) .leaf)))) (nat_lit 4311810816) (nat_lit 19) (.node (.node (.node (.node
  .leaf (nat_lit 4328521984) (nat_lit 51) .leaf) (nat_lit 4328522240) (nat_lit 19) (.node .leaf
  (nat_lit 4328522496) (nat_lit 19) .leaf)) (nat_lit 4329570560) (nat_lit 51) (.node (.node .leaf
  (nat_lit 4563402752) (nat_lit 58) .leaf) (nat_lit 4563402768) (nat_lit 11) (.node .leaf (nat_lit
  4563402784) (nat_lit 11) .leaf))) (nat_lit 4563402800) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 4563402801) (nat_lit 11) .leaf) (nat_lit 4563472384) (nat_lit 27) (.node .leaf (nat_lit
  4581228544) (nat_lit 43) .leaf)) (nat_lit 4831838224) (nat_lit 59) (.node (.node .leaf (nat_lit
  4831838240) (nat_lit 11) .leaf) (nat_lit 4831838256) (nat_lit 11) (.node .leaf (nat_lit
  4831842320) (nat_lit 59) .leaf))))) (nat_lit 4832886800) (nat_lit 59) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 8589934592) (nat_lit 65) .leaf) (nat_lit 8589934608)
  (nat_lit 66) .leaf) (nat_lit 8589934609) (nat_lit 67) (.node .leaf (nat_lit 8589934624) (nat_lit
  10) .leaf)) (nat_lit 8589934625) (nat_lit 11) (.node (.node .leaf (nat_lit 8589934640) (nat_lit
  10) .leaf) (nat_lit 8589934641) (nat_lit 11) (.node .leaf (nat_lit 8589934848) (nat_lit 66)
  .leaf))) (nat_lit 8589934864) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 8589934880)
  (nat_lit 11) .leaf) (nat_lit 8589934896) (nat_lit 11) (.node .leaf (nat_lit 8589935104) (nat_lit
  18) .leaf)) (nat_lit 8589935120) (nat_lit 19) (.node (.node .leaf (nat_lit 8589935136) (nat_lit
  11) .leaf) (nat_lit 8589935376) (nat_lit 19) (.node .leaf (nat_lit 8590000128) (nat_lit 66)
  .leaf)))) (nat_lit 8590000144) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  8590000145) (nat_lit 67) .leaf) (nat_lit 8590000384) (nat_lit 67) (.node .leaf (nat_lit
  8590000400) (nat_lit 67) .leaf)) (nat_lit 8590000640) (nat_lit 19) (.node (.node .leaf (nat_lit
  8590000656) (nat_lit 19) .leaf) (nat_lit 8590000896) (nat_lit 19) (.node .leaf (nat_lit
  8590000912) (nat_lit 19) .leaf))) (nat_lit 8590065920) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 8590066176) (nat_lit 19) .leaf) (nat_lit 8590066432) (nat_lit 19) (.node .leaf (nat_lit
  8606711808) (nat_lit 66) .leaf)) (nat_lit 8606711824) (nat_lit 66) (.node (.node .leaf (nat_lit
  8606711825) (nat_lit 67) .leaf) (nat_lit 8606712064) (nat_lit 67) (.node .leaf (nat_lit
  8606712080) (nat_lit 67) .leaf))))))) (nat_lit 8606712320) (nat_lit 19) (.node (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 8606712336) (nat_lit 19) .leaf) (nat_lit
  8606712576) (nat_lit 19) .leaf) (nat_lit 8606712592) (nat_lit 19) (.node .leaf (nat_lit
  8606777856) (nat_lit 19) .leaf)) (nat_lit 8606778112) (nat_lit 19) (.node (.node .leaf (nat_lit
  8606843648) (nat_lit 19) .leaf) (nat_lit 8623489280) (nat_lit 51) (.node .leaf (nat_lit
  8623489536) (nat_lit 19) .leaf))) (nat_lit 8623489792) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 8623555328) (nat_lit 19) .leaf) (nat_lit 8858370048) (nat_lit 66) (.node .leaf (nat_lit
  8858370064) (nat_lit 67) .leaf)) (nat_lit 8858370080) (nat_lit 11) (.node (.node .leaf (nat_lit
  8858370096) (nat_lit 11) .leaf) (nat_lit 8858370097) (nat_lit 11) (.node .leaf (nat_lit
  8858370304) (nat_lit 66) .leaf)))) (nat_lit 8858370320) (nat_lit 67) (.node (.node (.node (.node
  (.node .leaf (nat_lit 8858370336) (nat_lit 11) .leaf) (nat_lit 8858370352) (nat_lit 11) .leaf)
  (nat_lit 8858435584) (nat_lit 66) (.node .leaf (nat_lit 8858435600) (nat_lit 67) .leaf))
  (nat_lit 8858435840) (nat_lit 67) (.node (.node .leaf (nat_lit 8858435856) (nat_lit 67) .leaf)
  (nat_lit 8858505472) (nat_lit 35) (.node .leaf (nat_lit 8875147264) (nat_lit 66) .leaf)))
  (nat_lit 8875147280) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 8875147520) (nat_lit 67)
  .leaf) (nat_lit 8875147536) (nat_lit 67) (.node .leaf (nat_lit 8892973312) (nat_lit 51) .leaf))
  (nat_lit 9126805520) (nat_lit 59) (.node (.node .leaf (nat_lit 9126805536) (nat_lit 11) .leaf)
  (nat_lit 9126805552) (nat_lit 11) (.node .leaf (nat_lit 9126875136) (nat_lit 59) .leaf)))))
  (nat_lit 9126875152) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  9144631296) (nat_lit 59) .leaf) (nat_lit 9144631312) (nat_lit 59) .leaf) (nat_lit 12884901904)
  (nat_lit 66) (.node .leaf (nat_lit 12884901920) (nat_lit 10) .leaf)) (nat_lit 12884902160)
  (nat_lit 67) (.node (.node .leaf (nat_lit 12884902176) (nat_lit 11) .leaf) (nat_lit 12884902192)
  (nat_lit 11) (.node .leaf (nat_lit 12884967424) (nat_lit 66) .leaf))) (nat_lit 12884967440)
  (nat_lit 66) (.node (.node (.node .leaf (nat_lit 12884967680) (nat_lit 67) .leaf) (nat_lit
  12884967696) (nat_lit 67) (.node .leaf (nat_lit 12884967712) (nat_lit 11) .leaf)) (nat_lit
  12884967952) (nat_lit 19) (.node (.node .leaf (nat_lit 12884967968) (nat_lit 11) .leaf) (nat_lit
  12885033216) (nat_lit 35) (.node .leaf (nat_lit 12885033232) (nat_lit 35) .leaf)))) (nat_lit
  12885033472) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 12885033488) (nat_lit 19)
  .leaf) (nat_lit 12885033744) (nat_lit 19) (.node .leaf (nat_lit 12901679104) (nat_lit 66)
  .leaf)) (nat_lit 12901679120) (nat_lit 66) (.node (.node .leaf (nat_lit 12901679360) (nat_lit
  67) .leaf) (nat_lit 12901679376) (nat_lit 67) (.node .leaf (nat_lit 12901679392) (nat_lit 11)
  .leaf))) (nat_lit 12901679632) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 12901679648)
  (nat_lit 11) .leaf) (nat_lit 12901744896) (nat_lit 67) (.node .leaf (nat_lit 12901744912)
  (nat_lit 67) .leaf)) (nat_lit 12901745152) (nat_lit 19) (.node (.node .leaf (nat_lit
  12901745168) (nat_lit 19) .leaf) (nat_lit 12901745424) (nat_lit 19) (.node .leaf (nat_lit
  12901810688) (nat_lit 19) .leaf)))))) (nat_lit 12901810944) (nat_lit 19) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 12918456576) (nat_lit 51) .leaf) (nat_lit
  12918456592) (nat_lit 51) .leaf) (nat_lit 12918456832) (nat_lit 19) (.node .leaf (nat_lit
  12918456848) (nat_lit 19) .leaf)) (nat_lit 12918457104) (nat_lit 19) (.node (.node .leaf
  (nat_lit 12918522368) (nat_lit 19) .leaf) (nat_lit 12918522624) (nat_lit 19) (.node .leaf
  (nat_lit 12918588160) (nat_lit 19) .leaf))) (nat_lit 13153337344) (nat_lit 66) (.node (.node
  (.node .leaf (nat_lit 13153337360) (nat_lit 67) .leaf) (nat_lit 13153337376) (nat_lit 11) (.node
  .leaf (nat_lit 13153337392) (nat_lit 11) .leaf)) (nat_lit 13153337600) (nat_lit 66) (.node
  (.node .leaf (nat_lit 13153337616) (nat_lit 67) .leaf) (nat_lit 13153337632) (nat_lit 11) (.node
  .leaf (nat_lit 13153337648) (nat_lit 11) .leaf)))) (nat_lit 13153402880) (nat_lit 66) (.node
  (.node (.node (.node .leaf (nat_lit 13153402896) (nat_lit 67) .leaf) (nat_lit 13153402912)
  (nat_lit 11) (.node .leaf (nat_lit 13153403136) (nat_lit 67) .leaf)) (nat_lit 13153403152)
  (nat_lit 67) (.node (.node .leaf (nat_lit 13153403168) (nat_lit 11) .leaf) (nat_lit 13153403408)
  (nat_lit 19) (.node .leaf (nat_lit 13153403424) (nat_lit 11) .leaf))) (nat_lit 13153468672)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 13153468688) (nat_lit 35) .leaf) (nat_lit
  13153468944) (nat_lit 19) (.node .leaf (nat_lit 13170114560) (nat_lit 66) .leaf)) (nat_lit
  13170114576) (nat_lit 67) (.node (.node .leaf (nat_lit 13170114592) (nat_lit 11) .leaf) (nat_lit
  13170114816) (nat_lit 67) (.node .leaf (nat_lit 13170114832) (nat_lit 67) .leaf))))) (nat_lit
  13170114848) (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 13170115088)
  (nat_lit 19) .leaf) (nat_lit 13170115104) (nat_lit 11) .leaf) (nat_lit 13170180352) (nat_lit 67)
  (.node .leaf (nat_lit 13170180368) (nat_lit 67) .leaf)) (nat_lit 13170180384) (nat_lit 11)
  (.node (.node .leaf (nat_lit 13170180624) (nat_lit 19) .leaf) (nat_lit 13170180640) (nat_lit 11)
  (.node .leaf (nat_lit 13170246144) (nat_lit 19) .leaf))) (nat_lit 13170246160) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 13186892032) (nat_lit 51) .leaf) (nat_lit 13186892048)
  (nat_lit 51) (.node .leaf (nat_lit 13186892304) (nat_lit 19) .leaf)) (nat_lit 13186957824)
  (nat_lit 19) (.node (.node .leaf (nat_lit 13186957840) (nat_lit 19) .leaf) (nat_lit 13421772816)
  (nat_lit 59) (.node .leaf (nat_lit 13421772832) (nat_lit 11) .leaf)))) (nat_lit 13421772848)
  (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 13421773072) (nat_lit 59) .leaf)
  (nat_lit 13421773088) (nat_lit 11) (.node .leaf (nat_lit 13421773104) (nat_lit 11) .leaf))
  (nat_lit 13421838352) (nat_lit 59) (.node (.node .leaf (nat_lit 13421838368) (nat_lit 11) .leaf)
  (nat_lit 13421838608) (nat_lit 59) (.node .leaf (nat_lit 13421838624) (nat_lit 11) .leaf)))
  (nat_lit 13421908240) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 13438550032) (nat_lit 59)
  .leaf) (nat_lit 13438550048) (nat_lit 11) (.node .leaf (nat_lit 13438550288) (nat_lit 59)
  .leaf)) (nat_lit 13438550304) (nat_lit 11) (.node (.node .leaf (nat_lit 13438615824) (nat_lit
  59) .leaf) (nat_lit 13438615840) (nat_lit 11) (.node .leaf (nat_lit 13456376080) (nat_lit 51)
  .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ51 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724781072)
  (nat_lit 49) .leaf) (nat_lit 309485009821345068724781088) (nat_lit 49) (.node .leaf (nat_lit
  309485009821345068724781104) (nat_lit 49) .leaf)) (nat_lit 309485009821345068724781312) (nat_lit
  49) (.node (.node .leaf (nat_lit 309485009821345068724781328) (nat_lit 49) .leaf) (nat_lit
  309485009821345068724781344) (nat_lit 50) (.node .leaf (nat_lit 309485009821345068724781345)
  (nat_lit 50) .leaf))) (nat_lit 309485009821345068724781360) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 309485009821345068724781568) (nat_lit 49) .leaf) (nat_lit
  309485009821345068724781584) (nat_lit 50) (.node .leaf (nat_lit 309485009821345068724781600)
  (nat_lit 50) .leaf)) (nat_lit 309485009821345068724781824) (nat_lit 49) (.node (.node .leaf
  (nat_lit 309485009821345068724781840) (nat_lit 50) .leaf) (nat_lit 309485009821345068724846848)
  (nat_lit 50) (.node .leaf (nat_lit 309485009821345068724847104) (nat_lit 50) .leaf)))) (nat_lit
  309485009821345068724847360) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724850944) (nat_lit 50) .leaf) (nat_lit 309485009821345068741558528) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345068741558784) (nat_lit 50) .leaf)) (nat_lit
  309485009821345068741559040) (nat_lit 50) (.node (.node .leaf (nat_lit
  309485009821345068742607104) (nat_lit 50) .leaf) (nat_lit 309485009821345068993216528) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345068993216544) (nat_lit 50) .leaf))) (nat_lit
  309485009821345068993216560) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  309485009821345068993220624) (nat_lit 50) .leaf) (nat_lit 309485009821345068994265104) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345073019748385) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073019748401) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345073019748624) (nat_lit 50) .leaf) (nat_lit 309485009821345073019748625) (nat_lit
  51) .leaf)))) (nat_lit 309485009821345073019748640) (nat_lit 51) (.node (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345073019748641) (nat_lit 51) .leaf) (nat_lit
  309485009821345073019748656) (nat_lit 51) (.node .leaf (nat_lit 309485009821345073019748657)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073019748880) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073019748896) (nat_lit 51) .leaf) (nat_lit 309485009821345073019748912)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073019749136) (nat_lit 51) .leaf))) (nat_lit
  309485009821345073019749152) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345073019814160) (nat_lit 51) .leaf) (nat_lit 309485009821345073019814161) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073019814400) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073019814416) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345073019814656) (nat_lit 51) .leaf) (nat_lit 309485009821345073019814672) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073019879936) (nat_lit 51) .leaf)))) (nat_lit
  309485009821345073019880192) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345073019884032) (nat_lit 51) .leaf) (nat_lit 309485009821345073036525840) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073036525841) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073036526080) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345073036526096) (nat_lit 51) .leaf) (nat_lit 309485009821345073036526336) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073036526352) (nat_lit 51) .leaf))) (nat_lit
  309485009821345073036591872) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345073053303296) (nat_lit 51) .leaf) (nat_lit 309485009821345073053303552) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073054351872) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073288183840) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345073288183856) (nat_lit 51) .leaf) (nat_lit 309485009821345073288183857) (nat_lit
  51) .leaf))))) (nat_lit 309485009821345073288184080) (nat_lit 51) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 309485009821345073288184096) (nat_lit 51) .leaf) (nat_lit
  309485009821345073288184112) (nat_lit 51) (.node .leaf (nat_lit 309485009821345073288253712)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073306009872) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073556619312) (nat_lit 51) .leaf) (nat_lit 309485009821345073556623392)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073557667872) (nat_lit 51) .leaf))) (nat_lit
  309485009821345077314715953) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345077314716208) (nat_lit 51) .leaf) (nat_lit 309485009821345077314781473) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077314781728) (nat_lit 51) .leaf)) (nat_lit
  309485009821345077314781984) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345077314847248) (nat_lit 51) .leaf) (nat_lit 309485009821345077314847504) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077331493153) (nat_lit 51) .leaf)))) (nat_lit
  309485009821345077331493408) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345077331493664) (nat_lit 51) .leaf) (nat_lit 309485009821345077331558928) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077331559184) (nat_lit 51) .leaf)) (nat_lit
  309485009821345077331624704) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345077348270608) (nat_lit 51) .leaf) (nat_lit 309485009821345077348270864) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077348336384) (nat_lit 51) .leaf))) (nat_lit
  309485009821345077583151153) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345077583151408) (nat_lit 51) .leaf) (nat_lit 309485009821345077583151664) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077583216928) (nat_lit 51) .leaf)) (nat_lit
  309485009821345077583217184) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345077583286800) (nat_lit 51) .leaf) (nat_lit 309485009821345077599928608) (nat_lit
  51) .leaf)))) (nat_lit 309485009821345077599928864) (nat_lit 51) (.node (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345077599994384) (nat_lit 51) .leaf) (nat_lit
  309485009821345077599994400) (nat_lit 51) (.node .leaf (nat_lit 309485009821345077617754640)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345077851586608) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345077851586864) (nat_lit 51) .leaf) (nat_lit 309485009821345077851656480)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345077869412640) (nat_lit 51) .leaf))) (nat_lit
  309485009821345081894961712) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345081895027232) (nat_lit 51) .leaf) (nat_lit 309485009821345081895027488) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345081911738912) (nat_lit 51) .leaf)) (nat_lit
  309485009821345081911739168) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345081911804688) (nat_lit 51) .leaf) (nat_lit 309485009821345082163396912) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345082163397168) (nat_lit 51) .leaf)))) (nat_lit
  309485009821345082163466784) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345082181222944) (nat_lit 51) .leaf) (nat_lit 618970019642690137449562656) (nat_lit
  50) (.node .leaf (nat_lit 618970019642690141744595744) (nat_lit 51) .leaf)) (nat_lit
  618970019642690141761307424) (nat_lit 51) (.node (.node .leaf (nat_lit
  618970019642690141761372944) (nat_lit 51) .leaf) (nat_lit 618970019642690142012965424) (nat_lit
  51) (.node .leaf (nat_lit 618970019642690142013035040) (nat_lit 51) .leaf))) (nat_lit
  618970019642690142030791200) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  618970019642690146324775473) (nat_lit 51) .leaf) (nat_lit 618970019642690146324775728) (nat_lit
  51) (.node .leaf (nat_lit 618970019642690146324845344) (nat_lit 51) .leaf)) (nat_lit
  618970019642690146342601504) (nat_lit 51) (.node (.node .leaf (nat_lit
  618970019642690146594263600) (nat_lit 51) .leaf) (nat_lit 618970019642690150906073904) (nat_lit
  51) .leaf))))))
theorem hP51 : tP51.all (stepPk (nat_lit 9838263505978427528) (nat_lit 1023) As51 tP51) = true :=
  by decide +kernel
theorem hQ51 : tQ51.all (stepQk (nat_lit 9838263505978427528) (nat_lit 143165576) (nat_lit 64)
  Et51 tP51 tQ51) = true :=
  by decide +kernel
theorem class51 : PoleClass 3 6 A51 E51 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V51 (nat_lit 64) tP51 tQ51 p l :=
  poleClass_of_checks F51 (As := As51) (nz := (nat_lit 1023)) (Es := Es51)
    (Et := Et51) (C := C51) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP51 hQ51 (by decide +kernel)
theorem codes51 : codesOk 3 6 (nat_lit 54) A51 E51 tE51 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 51. -/
def tL51 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 2) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118497) (nat_lit 2) .leaf)) (nat_lit 1118498) (nat_lit 2) (.node (.node .leaf (nat_lit 1118513)
  (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 2) (.node .leaf (nat_lit 1118738) (nat_lit 2)
  .leaf))) (nat_lit 1118753) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 1118993)
  (nat_lit 2) .leaf) (nat_lit 1122577) (nat_lit 1) .leaf) (nat_lit 1122578) (nat_lit 1) (.node
  .leaf (nat_lit 1122593) (nat_lit 1) .leaf)) (nat_lit 1122609) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1122833) (nat_lit 1) .leaf) (nat_lit 1184017) (nat_lit 1) (.node .leaf (nat_lit
  1184018) (nat_lit 1) .leaf)))) (nat_lit 1184033) (nat_lit 1) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1184049) (nat_lit 1) .leaf) (nat_lit 1184273) (nat_lit 1) .leaf) (nat_lit
  1188113) (nat_lit 1) (.node .leaf (nat_lit 1188129) (nat_lit 1) .leaf)) (nat_lit 1249553)
  (nat_lit 1) (.node (.node .leaf (nat_lit 2167057) (nat_lit 1) .leaf) (nat_lit 2167058) (nat_lit
  1) (.node .leaf (nat_lit 2167073) (nat_lit 1) .leaf))) (nat_lit 2167313) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf) (nat_lit 2171169) (nat_lit 0) (.node
  .leaf (nat_lit 2232593) (nat_lit 0) .leaf)) (nat_lit 2232609) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) (.node .leaf (nat_lit
  17895699) (nat_lit 2) .leaf))))) (nat_lit 17895713) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 17895714) (nat_lit 2) .leaf) (nat_lit 17895729) (nat_lit 2) .leaf)
  (nat_lit 17895953) (nat_lit 3) (.node .leaf (nat_lit 17895954) (nat_lit 2) .leaf)) (nat_lit
  17899793) (nat_lit 3) (.node (.node .leaf (nat_lit 17899794) (nat_lit 2) .leaf) (nat_lit
  17899809) (nat_lit 2) (.node .leaf (nat_lit 17899825) (nat_lit 2) .leaf))) (nat_lit 17961233)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17961234) (nat_lit 2) .leaf) (nat_lit
  17961249) (nat_lit 2) .leaf) (nat_lit 17961265) (nat_lit 2) (.node .leaf (nat_lit 17965329)
  (nat_lit 1) .leaf)) (nat_lit 17965345) (nat_lit 1) (.node (.node .leaf (nat_lit 18944273)
  (nat_lit 3) .leaf) (nat_lit 18944289) (nat_lit 2) (.node .leaf (nat_lit 18948369) (nat_lit 1)
  .leaf)))) (nat_lit 18948385) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit
  19009809) (nat_lit 1) .leaf) (nat_lit 19009825) (nat_lit 1) .leaf) (nat_lit 34672913) (nat_lit
  3) (.node .leaf (nat_lit 34672914) (nat_lit 3) .leaf)) (nat_lit 34673169) (nat_lit 3) (.node
  (.node .leaf (nat_lit 34677009) (nat_lit 3) .leaf) (nat_lit 34677025) (nat_lit 3) (.node .leaf
  (nat_lit 34738449) (nat_lit 3) .leaf))) (nat_lit 34738465) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 34742545) (nat_lit 3) .leaf) (nat_lit 35721489) (nat_lit 3) (.node .leaf (nat_lit
  35721505) (nat_lit 3) .leaf)) (nat_lit 35725585) (nat_lit 3) (.node (.node .leaf (nat_lit
  35725601) (nat_lit 2) .leaf) (nat_lit 35787025) (nat_lit 3) (.node .leaf (nat_lit 35787041)
  (nat_lit 2) .leaf))))))
theorem labs51 : tL51.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V51 (nat_lit 64) tP51 tQ51 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 51 with their checks. -/
noncomputable def cert51 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 54), A51, E51, tE51, tL51, _, class51, codes51, labs51⟩

end QED.FourLoop.SetThree.Num.PoleAll
