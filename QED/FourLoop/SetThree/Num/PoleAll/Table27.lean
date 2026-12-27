/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone27

/-!
# Classes of faces: tables of the pole orders

For the classes 60 to 60 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP60 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17)
  (nat_lit 2) (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 256) (nat_lit 17)
  .leaf)) (nat_lit 257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf)
  (nat_lit 4096) (nat_lit 25) (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf)) (nat_lit 65536)
  (nat_lit 33) (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 1048576) (nat_lit
  41) .leaf))) (nat_lit 1052672) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 1056768)
  (nat_lit 26) .leaf) (nat_lit 1114112) (nat_lit 34) (.node .leaf (nat_lit 1179648) (nat_lit 34)
  .leaf)) (nat_lit 2097152) (nat_lit 41) (.node (.node .leaf (nat_lit 2101248) (nat_lit 42) .leaf)
  (nat_lit 2105344) (nat_lit 26) .leaf)) (nat_lit 2162688) (nat_lit 42) (.node (.node (.node .leaf
  (nat_lit 2166784) (nat_lit 42) .leaf) (nat_lit 2228224) (nat_lit 34) .leaf) (nat_lit 16777216)
  (nat_lit 49) (.node (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit 268435472)
  (nat_lit 10) .leaf)))) (nat_lit 268435488) (nat_lit 10) (.node (.node (.node (.node (.node .leaf
  (nat_lit 268439552) (nat_lit 26) .leaf) (nat_lit 268443648) (nat_lit 26) (.node .leaf (nat_lit
  285212672) (nat_lit 50) .leaf)) (nat_lit 536870928) (nat_lit 58) (.node (.node .leaf (nat_lit
  536870944) (nat_lit 10) .leaf) (nat_lit 536875008) (nat_lit 58) .leaf)) (nat_lit 536875024)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 536879104) (nat_lit 26) .leaf) (nat_lit
  553648128) (nat_lit 58) .leaf) (nat_lit 4294967296) (nat_lit 65) (.node (.node .leaf (nat_lit
  4294967552) (nat_lit 18) .leaf) (nat_lit 4294967808) (nat_lit 18) .leaf))) (nat_lit 4295032832)
  (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 4295098368) (nat_lit 34) .leaf) (nat_lit
  4311744512) (nat_lit 50) (.node .leaf (nat_lit 8589934848) (nat_lit 66) .leaf)) (nat_lit
  8589935104) (nat_lit 18) (.node (.node .leaf (nat_lit 8590000128) (nat_lit 66) .leaf) (nat_lit
  8590000384) (nat_lit 66) .leaf)) (nat_lit 8590065664) (nat_lit 34) (.node (.node (.node .leaf
  (nat_lit 8606711808) (nat_lit 66) .leaf) (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit
  1099511627776) (nat_lit 81) (.node (.node .leaf (nat_lit 1099511627792) (nat_lit 10) .leaf)
  (nat_lit 1099511627808) (nat_lit 10) .leaf))))) (nat_lit 1099511693312) (nat_lit 34) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 1099511758848) (nat_lit 34) .leaf) (nat_lit
  1168231104512) (nat_lit 74) (.node .leaf (nat_lit 2199023255568) (nat_lit 82) .leaf)) (nat_lit
  2199023255584) (nat_lit 10) (.node (.node .leaf (nat_lit 2199023321088) (nat_lit 82) .leaf)
  (nat_lit 2199023321104) (nat_lit 82) .leaf)) (nat_lit 2199023386624) (nat_lit 34) (.node (.node
  (.node .leaf (nat_lit 2267742732288) (nat_lit 82) .leaf) (nat_lit 17592186044416) (nat_lit 89)
  (.node .leaf (nat_lit 17592186044672) (nat_lit 18) .leaf)) (nat_lit 17592186044928) (nat_lit 18)
  (.node (.node .leaf (nat_lit 17592186048512) (nat_lit 26) .leaf) (nat_lit 17592186052608)
  (nat_lit 26) .leaf))) (nat_lit 17660905521152) (nat_lit 74) (.node (.node (.node (.node .leaf
  (nat_lit 35184372089088) (nat_lit 90) .leaf) (nat_lit 35184372089344) (nat_lit 18) (.node .leaf
  (nat_lit 35184372092928) (nat_lit 90) .leaf)) (nat_lit 35184372093184) (nat_lit 90) (.node
  (.node .leaf (nat_lit 35184372097024) (nat_lit 26) .leaf) (nat_lit 35253091565568) (nat_lit 90)
  .leaf)) (nat_lit 281474976710656) (nat_lit 97) (.node (.node (.node .leaf (nat_lit
  281474976710657) (nat_lit 2) .leaf) (nat_lit 281474976710672) (nat_lit 10) .leaf) (nat_lit
  281474976710673) (nat_lit 3) (.node (.node .leaf (nat_lit 281474976710688) (nat_lit 10) .leaf)
  (nat_lit 281474976710912) (nat_lit 18) .leaf)))) (nat_lit 281474976710913) (nat_lit 3) (.node
  (.node (.node (.node (.node .leaf (nat_lit 281474976711168) (nat_lit 18) .leaf) (nat_lit
  281474976714752) (nat_lit 26) (.node .leaf (nat_lit 281474976718848) (nat_lit 26) .leaf))
  (nat_lit 281474976776192) (nat_lit 34) (.node (.node .leaf (nat_lit 281474976841728) (nat_lit
  34) .leaf) (nat_lit 281474977759232) (nat_lit 42) .leaf)) (nat_lit 281474977763328) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 281474977767424) (nat_lit 27) .leaf) (nat_lit
  281474977824768) (nat_lit 35) .leaf) (nat_lit 281474977890304) (nat_lit 35) (.node (.node .leaf
  (nat_lit 281474978807808) (nat_lit 42) .leaf) (nat_lit 281474978811904) (nat_lit 43) .leaf)))
  (nat_lit 281474978816000) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  281474978873344) (nat_lit 43) .leaf) (nat_lit 281474978877440) (nat_lit 43) (.node .leaf
  (nat_lit 281474978938880) (nat_lit 35) .leaf)) (nat_lit 281475245146112) (nat_lit 58) (.node
  (.node .leaf (nat_lit 281475245146128) (nat_lit 11) .leaf) (nat_lit 281475245146144) (nat_lit
  11) .leaf)) (nat_lit 281475245150208) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  281475245154304) (nat_lit 27) .leaf) (nat_lit 281475246202880) (nat_lit 27) .leaf) (nat_lit
  281475513581584) (nat_lit 59) (.node (.node .leaf (nat_lit 281475513581600) (nat_lit 11) .leaf)
  (nat_lit 281475513585664) (nat_lit 59) .leaf)))))) (nat_lit 281475513585680) (nat_lit 59) (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 281475513589760) (nat_lit 27) .leaf)
  (nat_lit 281475530358784) (nat_lit 58) (.node .leaf (nat_lit 281479271677952) (nat_lit 66)
  .leaf)) (nat_lit 281479271678208) (nat_lit 19) (.node (.node .leaf (nat_lit 281479271678464)
  (nat_lit 19) .leaf) (nat_lit 281479271743488) (nat_lit 35) .leaf)) (nat_lit 281479271809024)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 281479272857600) (nat_lit 35) .leaf) (nat_lit
  281479556890624) (nat_lit 51) (.node .leaf (nat_lit 281483566645504) (nat_lit 67) .leaf))
  (nat_lit 281483566645760) (nat_lit 19) (.node (.node .leaf (nat_lit 281483566710784) (nat_lit
  67) .leaf) (nat_lit 281483566711040) (nat_lit 67) .leaf))) (nat_lit 281483566776320) (nat_lit
  35) (.node (.node (.node (.node .leaf (nat_lit 281483583422464) (nat_lit 66) .leaf) (nat_lit
  282574488338432) (nat_lit 82) (.node .leaf (nat_lit 282574488338448) (nat_lit 11) .leaf))
  (nat_lit 282574488338464) (nat_lit 11) (.node (.node .leaf (nat_lit 282574488403968) (nat_lit
  35) .leaf) (nat_lit 282574488469504) (nat_lit 35) .leaf)) (nat_lit 282574489518080) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 282574756773920) (nat_lit 11) .leaf) (nat_lit
  282578783436800) (nat_lit 35) .leaf) (nat_lit 283673999966224) (nat_lit 83) (.node (.node .leaf
  (nat_lit 283673999966240) (nat_lit 11) .leaf) (nat_lit 283674000031744) (nat_lit 83) .leaf))))
  (nat_lit 283674000031760) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit
  283674000097280) (nat_lit 35) .leaf) (nat_lit 283742719442944) (nat_lit 82) (.node .leaf
  (nat_lit 299067162755072) (nat_lit 90) .leaf)) (nat_lit 299067162755328) (nat_lit 19) (.node
  (.node .leaf (nat_lit 299067162755584) (nat_lit 19) .leaf) (nat_lit 299067162759168) (nat_lit
  27) .leaf)) (nat_lit 299067162763264) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  299067163811840) (nat_lit 27) .leaf) (nat_lit 299067431198720) (nat_lit 27) .leaf) (nat_lit
  299071457722880) (nat_lit 19) (.node (.node .leaf (nat_lit 300235393859584) (nat_lit 75) .leaf)
  (nat_lit 316659348799744) (nat_lit 91) .leaf))) (nat_lit 316659348800000) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 316659348803584) (nat_lit 91) .leaf) (nat_lit
  316659348803840) (nat_lit 91) (.node .leaf (nat_lit 316659348807680) (nat_lit 27) .leaf))
  (nat_lit 316728068276224) (nat_lit 90) (.node (.node .leaf (nat_lit 562949953421312) (nat_lit
  97) .leaf) (nat_lit 562949953421328) (nat_lit 98) .leaf)) (nat_lit 562949953421568) (nat_lit 98)
  (.node (.node (.node .leaf (nat_lit 562949953425408) (nat_lit 98) .leaf) (nat_lit
  562949953486848) (nat_lit 98) .leaf) (nat_lit 562949954469888) (nat_lit 98) (.node (.node .leaf
  (nat_lit 562949954473984) (nat_lit 99) .leaf) (nat_lit 562949954535424) (nat_lit 99) .leaf)))))
  (nat_lit 562949955518464) (nat_lit 42) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  562949955522560) (nat_lit 43) .leaf) (nat_lit 562949955526656) (nat_lit 27) (.node .leaf
  (nat_lit 562949955584000) (nat_lit 43) .leaf)) (nat_lit 562949955588096) (nat_lit 43) (.node
  (.node .leaf (nat_lit 562949955649536) (nat_lit 35) .leaf) (nat_lit 562950221856768) (nat_lit
  98) .leaf)) (nat_lit 562950221856784) (nat_lit 99) (.node (.node (.node .leaf (nat_lit
  562950221856800) (nat_lit 11) .leaf) (nat_lit 562950221860864) (nat_lit 99) .leaf) (nat_lit
  562950222909440) (nat_lit 99) (.node (.node .leaf (nat_lit 562950222913536) (nat_lit 27) .leaf)
  (nat_lit 562950223962112) (nat_lit 27) .leaf))) (nat_lit 562950490292240) (nat_lit 59) (.node
  (.node (.node (.node .leaf (nat_lit 562950490292256) (nat_lit 11) .leaf) (nat_lit
  562950490296320) (nat_lit 59) (.node .leaf (nat_lit 562950490296336) (nat_lit 59) .leaf))
  (nat_lit 562950490300416) (nat_lit 27) (.node (.node .leaf (nat_lit 562950491348992) (nat_lit
  27) .leaf) (nat_lit 562954248388608) (nat_lit 98) .leaf)) (nat_lit 562954248388864) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 562954248389120) (nat_lit 19) .leaf) (nat_lit
  562954248454144) (nat_lit 99) .leaf) (nat_lit 562954249502720) (nat_lit 99) (.node (.node .leaf
  (nat_lit 562954249568256) (nat_lit 35) .leaf) (nat_lit 562954250616832) (nat_lit 35) .leaf))))
  (nat_lit 562954516824064) (nat_lit 98) (.node (.node (.node (.node (.node .leaf (nat_lit
  562954802036736) (nat_lit 59) .leaf) (nat_lit 562958543355904) (nat_lit 66) (.node .leaf
  (nat_lit 562958543356160) (nat_lit 67) .leaf)) (nat_lit 562958543356416) (nat_lit 19) (.node
  (.node .leaf (nat_lit 562958543421440) (nat_lit 67) .leaf) (nat_lit 562958543421696) (nat_lit
  67) .leaf)) (nat_lit 562958543486976) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  562958544535552) (nat_lit 35) .leaf) (nat_lit 562958828568576) (nat_lit 67) .leaf) (nat_lit
  564049465049088) (nat_lit 98) (.node (.node .leaf (nat_lit 564049465049104) (nat_lit 99) .leaf)
  (nat_lit 564049465049120) (nat_lit 11) .leaf))) (nat_lit 564049465114624) (nat_lit 99) (.node
  (.node (.node (.node .leaf (nat_lit 564049466163200) (nat_lit 99) .leaf) (nat_lit
  564049466228736) (nat_lit 35) (.node .leaf (nat_lit 564049467277312) (nat_lit 35) .leaf))
  (nat_lit 564049733484560) (nat_lit 99) (.node (.node .leaf (nat_lit 564049733484576) (nat_lit
  11) .leaf) (nat_lit 564050001920032) (nat_lit 11) .leaf)) (nat_lit 564053760081920) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 564053760147456) (nat_lit 35) .leaf) (nat_lit
  564058055114752) (nat_lit 35) .leaf) (nat_lit 565148976676880) (nat_lit 83) (.node (.node .leaf
  (nat_lit 565148976676896) (nat_lit 11) .leaf) (nat_lit 565148976742400) (nat_lit 83)
  .leaf))))))) (nat_lit 565148976742416) (nat_lit 83) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 565148976807936) (nat_lit 35) .leaf) (nat_lit 565148977856512)
  (nat_lit 35) (.node .leaf (nat_lit 565149245112352) (nat_lit 11) .leaf)) (nat_lit
  565153271775232) (nat_lit 35) (.node (.node .leaf (nat_lit 580542139465728) (nat_lit 98) .leaf)
  (nat_lit 580542139465984) (nat_lit 99) .leaf)) (nat_lit 580542139466240) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 580542139469824) (nat_lit 99) .leaf) (nat_lit 580542140518400)
  (nat_lit 99) (.node .leaf (nat_lit 580542140522496) (nat_lit 27) .leaf)) (nat_lit
  580542141571072) (nat_lit 27) (.node (.node .leaf (nat_lit 580542407905280) (nat_lit 99) .leaf)
  (nat_lit 580542407909376) (nat_lit 27) .leaf))) (nat_lit 580542676344832) (nat_lit 27) (.node
  (.node (.node (.node .leaf (nat_lit 580546434433280) (nat_lit 99) .leaf) (nat_lit
  580546434433536) (nat_lit 19) (.node .leaf (nat_lit 580550729400832) (nat_lit 19) .leaf))
  (nat_lit 581641651093504) (nat_lit 98) (.node (.node .leaf (nat_lit 582809882198016) (nat_lit
  83) .leaf) (nat_lit 598134325510144) (nat_lit 90) .leaf)) (nat_lit 598134325510400) (nat_lit 91)
  (.node (.node (.node .leaf (nat_lit 598134325510656) (nat_lit 19) .leaf) (nat_lit
  598134325514240) (nat_lit 91) .leaf) (nat_lit 598134325514496) (nat_lit 91) (.node (.node .leaf
  (nat_lit 598134325518336) (nat_lit 27) .leaf) (nat_lit 598134326566912) (nat_lit 27) .leaf))))
  (nat_lit 598134593953792) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit
  598138620477952) (nat_lit 19) .leaf) (nat_lit 599302556614656) (nat_lit 91) (.node .leaf
  (nat_lit 844424930131968) (nat_lit 97) .leaf)) (nat_lit 844424930131984) (nat_lit 98) (.node
  (.node .leaf (nat_lit 844424930132224) (nat_lit 98) .leaf) (nat_lit 844424931180544) (nat_lit
  98) .leaf)) (nat_lit 844424931184640) (nat_lit 99) (.node (.node (.node .leaf (nat_lit
  844424931246080) (nat_lit 99) .leaf) (nat_lit 844424932229120) (nat_lit 42) .leaf) (nat_lit
  844424932233216) (nat_lit 43) (.node (.node .leaf (nat_lit 844424932294656) (nat_lit 43) .leaf)
  (nat_lit 844425198567424) (nat_lit 98) .leaf))) (nat_lit 844425198567440) (nat_lit 99) (.node
  (.node (.node (.node .leaf (nat_lit 844425198571520) (nat_lit 99) .leaf) (nat_lit
  844425199616000) (nat_lit 98) (.node .leaf (nat_lit 844425199616016) (nat_lit 99) .leaf))
  (nat_lit 844425199620096) (nat_lit 99) (.node (.node .leaf (nat_lit 844425200668672) (nat_lit
  43) .leaf) (nat_lit 844425467002896) (nat_lit 59) .leaf)) (nat_lit 844425467002912) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 844425467006976) (nat_lit 59) .leaf) (nat_lit
  844425468055552) (nat_lit 59) .leaf) (nat_lit 844425468055568) (nat_lit 59) (.node (.node .leaf
  (nat_lit 844425469108224) (nat_lit 27) .leaf) (nat_lit 844429225099264) (nat_lit 98) .leaf)))))
  (nat_lit 844429225099520) (nat_lit 99) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  844429225164800) (nat_lit 99) .leaf) (nat_lit 844429226147840) (nat_lit 98) (.node .leaf
  (nat_lit 844429226148096) (nat_lit 99) .leaf)) (nat_lit 844429226213376) (nat_lit 99) (.node
  (.node .leaf (nat_lit 844429227261952) (nat_lit 43) .leaf) (nat_lit 844429493534720) (nat_lit
  98) .leaf)) (nat_lit 844429493534736) (nat_lit 99) (.node (.node (.node .leaf (nat_lit
  844429493534976) (nat_lit 99) .leaf) (nat_lit 844429493534992) (nat_lit 99) .leaf) (nat_lit
  844429494583296) (nat_lit 98) (.node (.node .leaf (nat_lit 844429494587392) (nat_lit 99) .leaf)
  (nat_lit 844429494648832) (nat_lit 99) .leaf))) (nat_lit 844429495701504) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 844429761970192) (nat_lit 59) .leaf) (nat_lit
  844429763022848) (nat_lit 59) (.node .leaf (nat_lit 844433520066816) (nat_lit 67) .leaf))
  (nat_lit 844433520067072) (nat_lit 19) (.node (.node .leaf (nat_lit 844433520132096) (nat_lit
  67) .leaf) (nat_lit 844433521180672) (nat_lit 67) .leaf)) (nat_lit 844433521180928) (nat_lit 67)
  (.node (.node (.node .leaf (nat_lit 844433522294784) (nat_lit 35) .leaf) (nat_lit
  844433788502016) (nat_lit 66) .leaf) (nat_lit 844433788502272) (nat_lit 67) (.node (.node .leaf
  (nat_lit 844433789616128) (nat_lit 67) .leaf) (nat_lit 844434073714688) (nat_lit 59) .leaf))))
  (nat_lit 845524441759744) (nat_lit 98) (.node (.node (.node (.node (.node .leaf (nat_lit
  845524441759760) (nat_lit 99) .leaf) (nat_lit 845524441825280) (nat_lit 99) (.node .leaf
  (nat_lit 845524442808320) (nat_lit 98) .leaf)) (nat_lit 845524442808336) (nat_lit 99) (.node
  (.node .leaf (nat_lit 845524442873856) (nat_lit 99) .leaf) (nat_lit 845524443922432) (nat_lit
  43) .leaf)) (nat_lit 845524710195200) (nat_lit 98) (.node (.node (.node .leaf (nat_lit
  845524710195216) (nat_lit 99) .leaf) (nat_lit 845524710195232) (nat_lit 11) .leaf) (nat_lit
  845524711243792) (nat_lit 99) (.node (.node .leaf (nat_lit 845524711247872) (nat_lit 99) .leaf)
  (nat_lit 845524711309312) (nat_lit 99) .leaf))) (nat_lit 845524712361984) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 845524978630672) (nat_lit 59) .leaf) (nat_lit
  845524978630688) (nat_lit 11) (.node .leaf (nat_lit 845524979683344) (nat_lit 59) .leaf))
  (nat_lit 845528736727040) (nat_lit 98) (.node (.node .leaf (nat_lit 845528736727056) (nat_lit
  99) .leaf) (nat_lit 845528736727296) (nat_lit 99) .leaf)) (nat_lit 845528736727312) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 845528736792576) (nat_lit 99) .leaf) (nat_lit
  845528737841152) (nat_lit 99) .leaf) (nat_lit 845528738955264) (nat_lit 35) (.node (.node .leaf
  (nat_lit 845529005162496) (nat_lit 98) .leaf) (nat_lit 845529005162512) (nat_lit 99) .leaf))))))
  (nat_lit 845529005228032) (nat_lit 99) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 845529006276608) (nat_lit 99) .leaf) (nat_lit 845529273597968) (nat_lit 59) (.node
  .leaf (nat_lit 845533031759872) (nat_lit 67) .leaf)) (nat_lit 845533031760128) (nat_lit 67)
  (.node (.node .leaf (nat_lit 845533032873984) (nat_lit 35) .leaf) (nat_lit 845533300195328)
  (nat_lit 67) .leaf)) (nat_lit 846623953387536) (nat_lit 83) (.node (.node (.node .leaf (nat_lit
  846623953387552) (nat_lit 11) .leaf) (nat_lit 846623953453056) (nat_lit 83) (.node .leaf
  (nat_lit 846623954501632) (nat_lit 83) .leaf)) (nat_lit 846623954501648) (nat_lit 83) (.node
  (.node .leaf (nat_lit 846623955615744) (nat_lit 35) .leaf) (nat_lit 846624221822992) (nat_lit
  83) .leaf))) (nat_lit 846624221823008) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  846624222937104) (nat_lit 83) .leaf) (nat_lit 846624490258464) (nat_lit 11) (.node .leaf
  (nat_lit 846628248420352) (nat_lit 83) .leaf)) (nat_lit 846628248420368) (nat_lit 83) (.node
  (.node .leaf (nat_lit 846628249534464) (nat_lit 35) .leaf) (nat_lit 846628516855824) (nat_lit
  83) .leaf)) (nat_lit 846632543453184) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  862017116176384) (nat_lit 98) .leaf) (nat_lit 862017116176640) (nat_lit 99) .leaf) (nat_lit
  862017116180480) (nat_lit 99) (.node (.node .leaf (nat_lit 862017117224960) (nat_lit 98) .leaf)
  (nat_lit 862017117225216) (nat_lit 99) .leaf)))) (nat_lit 862017117229056) (nat_lit 99) (.node
  (.node (.node (.node (.node .leaf (nat_lit 862017118277632) (nat_lit 43) .leaf) (nat_lit
  862017384611840) (nat_lit 98) (.node .leaf (nat_lit 862017384611856) (nat_lit 99) .leaf))
  (nat_lit 862017384612096) (nat_lit 99) (.node (.node .leaf (nat_lit 862017384612112) (nat_lit
  99) .leaf) (nat_lit 862017384615936) (nat_lit 99) .leaf)) (nat_lit 862017385664512) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 862017386717184) (nat_lit 27) .leaf) (nat_lit
  862017653051392) (nat_lit 59) .leaf) (nat_lit 862017653051408) (nat_lit 59) (.node (.node .leaf
  (nat_lit 862017654104064) (nat_lit 27) .leaf) (nat_lit 862021411143680) (nat_lit 98) .leaf)))
  (nat_lit 862021411143936) (nat_lit 99) (.node (.node (.node (.node .leaf (nat_lit
  862021411144192) (nat_lit 19) .leaf) (nat_lit 862021412192512) (nat_lit 99) (.node .leaf
  (nat_lit 862021412196352) (nat_lit 99) .leaf)) (nat_lit 862021412257792) (nat_lit 99) (.node
  (.node .leaf (nat_lit 862021413310464) (nat_lit 43) .leaf) (nat_lit 862021679579136) (nat_lit
  98) .leaf)) (nat_lit 862021679579392) (nat_lit 99) (.node (.node (.node .leaf (nat_lit
  862021679583232) (nat_lit 99) .leaf) (nat_lit 862021680631808) (nat_lit 99) .leaf) (nat_lit
  862021948018688) (nat_lit 59) (.node (.node .leaf (nat_lit 862025706111232) (nat_lit 67) .leaf)
  (nat_lit 862025706111488) (nat_lit 19) .leaf))))) (nat_lit 862025707225344) (nat_lit 67) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 862025974546688) (nat_lit 67) .leaf) (nat_lit
  863116627804160) (nat_lit 98) (.node .leaf (nat_lit 863116627804176) (nat_lit 99) .leaf))
  (nat_lit 863116627804416) (nat_lit 99) (.node (.node .leaf (nat_lit 863116627804432) (nat_lit
  99) .leaf) (nat_lit 863116628852736) (nat_lit 98) .leaf)) (nat_lit 863116628856832) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 863116628918272) (nat_lit 99) .leaf) (nat_lit
  863116629970944) (nat_lit 43) .leaf) (nat_lit 863116896239616) (nat_lit 98) (.node (.node .leaf
  (nat_lit 863116896239632) (nat_lit 99) .leaf) (nat_lit 863116896243712) (nat_lit 99) .leaf)))
  (nat_lit 863116897292288) (nat_lit 99) (.node (.node (.node (.node .leaf (nat_lit
  863117164679184) (nat_lit 59) .leaf) (nat_lit 863120922771456) (nat_lit 98) (.node .leaf
  (nat_lit 863120922771712) (nat_lit 99) .leaf)) (nat_lit 863120922836992) (nat_lit 99) (.node
  (.node .leaf (nat_lit 863120923885568) (nat_lit 99) .leaf) (nat_lit 863121191206912) (nat_lit
  98) .leaf)) (nat_lit 863121192255760) (nat_lit 99) (.node (.node (.node .leaf (nat_lit
  863121193373696) (nat_lit 43) .leaf) (nat_lit 863121460695056) (nat_lit 59) .leaf) (nat_lit
  863125217804544) (nat_lit 67) (.node (.node .leaf (nat_lit 863125487288576) (nat_lit 67) .leaf)
  (nat_lit 864216139431952) (nat_lit 83) .leaf)))) (nat_lit 864216140546048) (nat_lit 83) (.node
  (.node (.node (.node (.node .leaf (nat_lit 864216407867408) (nat_lit 83) .leaf) (nat_lit
  864220434464768) (nat_lit 83) (.node .leaf (nat_lit 864220703948816) (nat_lit 83) .leaf))
  (nat_lit 879609302221056) (nat_lit 91) (.node (.node .leaf (nat_lit 879609302221312) (nat_lit
  19) .leaf) (nat_lit 879609302224896) (nat_lit 91) .leaf)) (nat_lit 879609303273472) (nat_lit 91)
  (.node (.node (.node .leaf (nat_lit 879609303273728) (nat_lit 91) .leaf) (nat_lit
  879609304326144) (nat_lit 27) .leaf) (nat_lit 879609570660352) (nat_lit 91) (.node (.node .leaf
  (nat_lit 879609570660608) (nat_lit 91) .leaf) (nat_lit 879609571713024) (nat_lit 27) .leaf)))
  (nat_lit 879609839099904) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  879613597188352) (nat_lit 91) .leaf) (nat_lit 879613597188608) (nat_lit 19) (.node .leaf
  (nat_lit 879613598241024) (nat_lit 91) .leaf)) (nat_lit 879613865627904) (nat_lit 91) (.node
  (.node .leaf (nat_lit 879617892155904) (nat_lit 19) .leaf) (nat_lit 880708813848576) (nat_lit
  90) .leaf)) (nat_lit 880708813848832) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  880708814901248) (nat_lit 91) .leaf) (nat_lit 880709082288128) (nat_lit 91) .leaf) (nat_lit
  880713108816128) (nat_lit 91) (.node (.node .leaf (nat_lit 880713378304256) (nat_lit 91) .leaf)
  (nat_lit 881877044953088) (nat_lit 83) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ60 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  20282409603651670423947251286016) (nat_lit 48) .leaf) (nat_lit 20282409603651670423947251286017)
  (nat_lit 49) .leaf) (nat_lit 20282409603651670423947251286032) (nat_lit 49) (.node (.node .leaf
  (nat_lit 20282409603651670423947251286033) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423947251286048) (nat_lit 49) .leaf)) (nat_lit
  20282409603651670423947251286272) (nat_lit 49) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251286273) (nat_lit 50) .leaf) (nat_lit 20282409603651670423947251286528)
  (nat_lit 49) .leaf) (nat_lit 20282409603651670423947251290112) (nat_lit 49) (.node .leaf
  (nat_lit 20282409603651670423947251294208) (nat_lit 49) .leaf))) (nat_lit
  20282409603651670423947251351552) (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251417088) (nat_lit 49) .leaf) (nat_lit 20282409603651670423947252338688)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423947252342784) (nat_lit 50) (.node (.node .leaf
  (nat_lit 20282409603651670423947252400128) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423947252404224) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423947252465664) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947519721488) (nat_lit 50) .leaf) (nat_lit 20282409603651670423947519721504)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423947519725568) (nat_lit 50) (.node .leaf
  (nat_lit 20282409603651670423947519725584) (nat_lit 50) .leaf)))) (nat_lit
  20282409603651670423947519729664) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947536498688) (nat_lit 50) .leaf) (nat_lit 20282409603651670423951546253568)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423951546253824) (nat_lit 50) (.node (.node .leaf
  (nat_lit 20282409603651670423951546318848) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423951546319104) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423951546384384) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  20282409603651670423951563030528) (nat_lit 50) .leaf) (nat_lit 20282409603651670425046762913808)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670425046762913824) (nat_lit 50) (.node .leaf
  (nat_lit 20282409603651670425046762979328) (nat_lit 50) .leaf))) (nat_lit
  20282409603651670425046762979344) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670425046763044864) (nat_lit 50) .leaf) (nat_lit 20282409603651670425115482390528)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670441539437330688) (nat_lit 50) (.node (.node .leaf
  (nat_lit 20282409603651670441539437330944) (nat_lit 50) .leaf) (nat_lit
  20282409603651670441539437334528) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670441539437334784) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  20282409603651670441539437338624) (nat_lit 50) .leaf) (nat_lit 20282409603651670441608156807168)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670705422227996672) (nat_lit 49) (.node .leaf
  (nat_lit 20282409603651670705422227996688) (nat_lit 50) .leaf))))) (nat_lit
  20282409603651670705422227996928) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651670705422227996945) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705422228000768) (nat_lit 50) .leaf) (nat_lit 20282409603651670705422228062208)
  (nat_lit 50) (.node (.node .leaf (nat_lit 20282409603651670705422229049344) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670705422229053440) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705422229110784) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705422229114880) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422229176320)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705422230163456) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670705422230167552) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670705422230228992) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670705422496432144) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422496432160)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705422496436224) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670705422496436240) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705422496440320) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705422497488896) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705422764871712) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422764875792)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705422781648912) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670705426522964224) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651670705426522964480) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670705426523029504) (nat_lit 51) .leaf) (nat_lit 20282409603651670705426523029760)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705426523095040) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670705426524143616) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705426808176640) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705430817997312) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705430818062592) (nat_lit 51) .leaf) (nat_lit 20282409603651670705430834774272)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670706521739624464) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670706521739624480) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670706521739689984) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670706521739690000) (nat_lit 51) .leaf) (nat_lit 20282409603651670706521739755520)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670706521740804096) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670706522008059936) (nat_lit 51) .leaf) (nat_lit
  20282409603651670706526034722816) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670707621251317792) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670707621251383312) (nat_lit 51) .leaf) (nat_lit 20282409603651670707689970794512)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670723014414041344) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670723014414041600) (nat_lit 51) .leaf)))))) (nat_lit
  20282409603651670723014414045184) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 20282409603651670723014414045440) (nat_lit 51) .leaf) (nat_lit
  20282409603651670723014414049280) (nat_lit 51) .leaf) (nat_lit 20282409603651670723014415097856)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670723014682484736) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670723018709008896) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670724182645145600) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670740606600090112) (nat_lit 51) .leaf) (nat_lit 20282409603651670740606600093952)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670740675319566592) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670986897206874112) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670986897474195472) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670986897475313664) (nat_lit 51) .leaf) (nat_lit 20282409603651670986897741582368)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670986897742635024) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670986901500788992) (nat_lit 51) .leaf) (nat_lit
  20282409603651670986901501906944) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670986901768110352) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670986901769228288) (nat_lit 51) .leaf) (nat_lit 20282409603651670986902053326864)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670986905794707968) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670986905795821824) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651670986906079920384) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670987996717449232) (nat_lit 51) .leaf) (nat_lit 20282409603651670987996718567424)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670987996984770592) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670987996985888784) (nat_lit 51) .leaf) (nat_lit
  20282409603651670987997253210144) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670988001011368208) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670988001012482048) (nat_lit 51) .leaf) (nat_lit 20282409603651670988001279803408)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670988005306401024) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670989096228028448) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670989096229142544) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670989096496463904) (nat_lit 51) .leaf) (nat_lit 20282409603651670989100523061264)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671004489391804672) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651671004489392922624) (nat_lit 51) .leaf) (nat_lit
  20282409603651671004489659191568) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671004489660243968) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651671004489927630864) (nat_lit 51) .leaf) (nat_lit 20282409603651671004493685719552)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671004493686837504) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651671004493954158848) (nat_lit 51) .leaf))))) (nat_lit
  20282409603651671004497980752384) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651671005588902379792) (nat_lit 51) .leaf) (nat_lit
  20282409603651671005588903497728) (nat_lit 51) .leaf) (nat_lit 20282409603651671005589170819088)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651671005593197412608) (nat_lit 51) .leaf)
  (nat_lit 20282409603651671005593466900752) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671006757133549584) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651671022081576800768) (nat_lit 51) .leaf) (nat_lit 20282409603651671022081577853184)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671022081845240064) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651671022085871768064) (nat_lit 51) .leaf))) (nat_lit
  20282409603651671023249807905024) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651671287068444659984) (nat_lit 51) .leaf) (nat_lit 20282409603651671287068711981344)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671287068713099280) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651671287072738574864) (nat_lit 51) .leaf) (nat_lit
  20282409603651671287072739692800) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671287073023791376) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651671288167955235104) (nat_lit 51) .leaf) (nat_lit 20282409603651671288167956353040)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671288168223674400) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651671288172250267920) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651671304660629590544) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651671304660630708480) (nat_lit 51) .leaf) (nat_lit 20282409603651671304660898029840)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671304664924623360) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651671305828860760336) (nat_lit 51) .leaf) (nat_lit
  40564819207303341129369748840464) (nat_lit 51) .leaf)) (nat_lit
  40564819207303341129373775433984) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  40564819207303341129374059532560) (nat_lit 51) .leaf) (nat_lit 40564819207303341130468992094224)
  (nat_lit 51) .leaf) (nat_lit 40564819207303341130469259415584) (nat_lit 51) (.node .leaf
  (nat_lit 40564819207303341130473286009104) (nat_lit 51) .leaf))) (nat_lit
  40564819207303341146961666449664) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  40564819207303341146961933771024) (nat_lit 51) .leaf) (nat_lit 40564819207303341146965960364544)
  (nat_lit 51) .leaf) (nat_lit 40564819207303341148129896501520) (nat_lit 51) (.node .leaf
  (nat_lit 40564819207303341429540719304976) (nat_lit 51) .leaf)) (nat_lit
  40564819207303341429541003403552) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  40564819207303341429545029997072) (nat_lit 51) .leaf) (nat_lit 40564819207303341430708949356832)
  (nat_lit 51) .leaf) (nat_lit 40564819207303341447201623712272) (nat_lit 51) (.node .leaf
  (nat_lit 40564819207303341729780693344800) (nat_lit 51) .leaf)))))))
theorem hP60 : tP60.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 16383) As60 tP60) =
  true :=
  by decide +kernel
theorem hQ60 : tQ60.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 143165576) (nat_lit
  80) Et60 tP60 tQ60) = true :=
  by decide +kernel
theorem class60 : PoleClass 3 6 A60 E60 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V60 (nat_lit 80) tP60 tQ60 p l :=
  poleClass_of_checks F60 (As := As60) (nz := (nat_lit 16383)) (Es := Es60)
    (Et := Et60) (C := C60) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP60 hQ60 (by decide +kernel)
theorem codes60 : codesOk 3 6 (nat_lit 71) A60 E60 tE60 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 60. -/
def tL60 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 1) .leaf)
  (nat_lit 1118482) (nat_lit 1) .leaf) (nat_lit 1118497) (nat_lit 0) (.node .leaf (nat_lit
  1118498) (nat_lit 1) .leaf)) (nat_lit 1118513) (nat_lit 0) (.node (.node .leaf (nat_lit 1118737)
  (nat_lit 0) .leaf) (nat_lit 1118738) (nat_lit 1) (.node .leaf (nat_lit 1118753) (nat_lit 0)
  .leaf))) (nat_lit 1118993) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1122577)
  (nat_lit 0) .leaf) (nat_lit 1122578) (nat_lit 1) .leaf) (nat_lit 1122593) (nat_lit 0) (.node
  .leaf (nat_lit 1122833) (nat_lit 0) .leaf)) (nat_lit 1126673) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1184017) (nat_lit 0) .leaf) (nat_lit 1184018) (nat_lit 1) (.node .leaf (nat_lit
  1184033) (nat_lit 0) .leaf)))) (nat_lit 1184273) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1188113) (nat_lit 0) .leaf) (nat_lit 1188369) (nat_lit 0) .leaf) (nat_lit
  1249553) (nat_lit 0) (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf)) (nat_lit 2167058)
  (nat_lit 1) (.node (.node .leaf (nat_lit 2167073) (nat_lit 0) .leaf) (nat_lit 2167313) (nat_lit
  0) (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf))) (nat_lit 2232593) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 2232849) (nat_lit 0) .leaf) (nat_lit 3215633) (nat_lit 0)
  .leaf) (nat_lit 17895697) (nat_lit 3) (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf))
  (nat_lit 17895713) (nat_lit 3) (.node (.node .leaf (nat_lit 17895714) (nat_lit 1) .leaf)
  (nat_lit 17895729) (nat_lit 2) (.node .leaf (nat_lit 17895953) (nat_lit 3) .leaf))))) (nat_lit
  17895954) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895969)
  (nat_lit 1) .leaf) (nat_lit 17896209) (nat_lit 2) .leaf) (nat_lit 17899793) (nat_lit 3) (.node
  .leaf (nat_lit 17899809) (nat_lit 1) .leaf)) (nat_lit 17900049) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17961233) (nat_lit 3) .leaf) (nat_lit 17961249) (nat_lit 1) (.node .leaf (nat_lit
  17961489) (nat_lit 1) .leaf))) (nat_lit 17965329) (nat_lit 1) (.node (.node (.node (.node .leaf
  (nat_lit 17965585) (nat_lit 0) .leaf) (nat_lit 18944273) (nat_lit 3) .leaf) (nat_lit 18944274)
  (nat_lit 2) (.node .leaf (nat_lit 18944289) (nat_lit 1) .leaf)) (nat_lit 18944529) (nat_lit 1)
  (.node (.node .leaf (nat_lit 18948369) (nat_lit 1) .leaf) (nat_lit 18948625) (nat_lit 0) (.node
  .leaf (nat_lit 19009809) (nat_lit 0) .leaf)))) (nat_lit 19010065) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 34672913) (nat_lit 3) .leaf) (nat_lit 34672929) (nat_lit 3)
  .leaf) (nat_lit 34673169) (nat_lit 3) (.node .leaf (nat_lit 34673185) (nat_lit 3) .leaf))
  (nat_lit 34677009) (nat_lit 3) (.node (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf)
  (nat_lit 34677265) (nat_lit 3) (.node .leaf (nat_lit 34738449) (nat_lit 3) .leaf))) (nat_lit
  34738465) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34738705) (nat_lit 3) .leaf) (nat_lit
  34742545) (nat_lit 3) (.node .leaf (nat_lit 35721489) (nat_lit 3) .leaf)) (nat_lit 35721505)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35721745) (nat_lit 3) .leaf) (nat_lit 35725585)
  (nat_lit 3) (.node .leaf (nat_lit 35787025) (nat_lit 3) .leaf))))))
theorem labs60 : tL60.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V60 (nat_lit 80) tP60 tQ60 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 60 with their checks. -/
noncomputable def cert60 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 71), A60, E60, tE60, tL60, _, class60, codes60, labs60⟩

end QED.FourLoop.SetThree.Num.PoleAll
