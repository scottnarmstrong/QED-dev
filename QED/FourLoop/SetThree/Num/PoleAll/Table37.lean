/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone45
public import QED.FourLoop.SetThree.Num.PoleAll.Cone46

/-!
# Classes of faces: tables of the pole orders

For the classes 78 to 79 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP78 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf (nat_lit 4096)
  (nat_lit 25) .leaf)) (nat_lit 4112) (nat_lit 10) (.node (.node .leaf (nat_lit 8192) (nat_lit 25)
  .leaf) (nat_lit 8208) (nat_lit 26) (.node .leaf (nat_lit 12288) (nat_lit 25) .leaf))) (nat_lit
  65536) (nat_lit 33) (.node (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit
  196608) (nat_lit 33) (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf)) (nat_lit 1052672)
  (nat_lit 26) (.node (.node .leaf (nat_lit 1056768) (nat_lit 26) .leaf) (nat_lit 1056784)
  (nat_lit 26) (.node .leaf (nat_lit 1060864) (nat_lit 26) .leaf)))) (nat_lit 1114112) (nat_lit
  34) (.node (.node (.node (.node .leaf (nat_lit 1179648) (nat_lit 34) .leaf) (nat_lit 1245184)
  (nat_lit 34) (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf)) (nat_lit 2101248) (nat_lit 42)
  (.node (.node .leaf (nat_lit 2105344) (nat_lit 26) .leaf) (nat_lit 2109440) (nat_lit 26) (.node
  .leaf (nat_lit 2162688) (nat_lit 42) .leaf))) (nat_lit 2166784) (nat_lit 42) (.node (.node
  (.node .leaf (nat_lit 2228224) (nat_lit 34) .leaf) (nat_lit 2293760) (nat_lit 34) (.node .leaf
  (nat_lit 16777216) (nat_lit 49) .leaf)) (nat_lit 16777232) (nat_lit 10) (.node (.node .leaf
  (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit 536870912) (nat_lit 57) (.node .leaf (nat_lit
  4294967296) (nat_lit 65) .leaf))))) (nat_lit 4295032832) (nat_lit 34) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 4295098368) (nat_lit 34) .leaf) (nat_lit 4295163904)
  (nat_lit 34) .leaf) (nat_lit 4296212480) (nat_lit 34) (.node .leaf (nat_lit 4563402752) (nat_lit
  58) .leaf)) (nat_lit 4831838208) (nat_lit 58) (.node (.node .leaf (nat_lit 8589934592) (nat_lit
  65) .leaf) (nat_lit 8590000128) (nat_lit 66) (.node .leaf (nat_lit 8590065664) (nat_lit 34)
  .leaf))) (nat_lit 8590131200) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 8858370048)
  (nat_lit 66) .leaf) (nat_lit 8858435584) (nat_lit 66) (.node .leaf (nat_lit 9126805504) (nat_lit
  58) .leaf)) (nat_lit 68719476736) (nat_lit 73) (.node (.node .leaf (nat_lit 1099511627776)
  (nat_lit 81) .leaf) (nat_lit 1099511693312) (nat_lit 34) (.node .leaf (nat_lit 1099511758848)
  (nat_lit 34) .leaf)))) (nat_lit 1099511824384) (nat_lit 34) (.node (.node (.node (.node .leaf
  (nat_lit 1099512872960) (nat_lit 34) .leaf) (nat_lit 1099528404992) (nat_lit 50) (.node .leaf
  (nat_lit 1099545182208) (nat_lit 50) .leaf)) (nat_lit 1168231104512) (nat_lit 74) (.node (.node
  .leaf (nat_lit 2199023255552) (nat_lit 81) .leaf) (nat_lit 2199023321088) (nat_lit 82) (.node
  .leaf (nat_lit 2199023386624) (nat_lit 34) .leaf))) (nat_lit 2199023452160) (nat_lit 34) (.node
  (.node (.node .leaf (nat_lit 2199040032768) (nat_lit 82) .leaf) (nat_lit 2199040098304) (nat_lit
  82) (.node .leaf (nat_lit 2199056809984) (nat_lit 50) .leaf)) (nat_lit 2267742732288) (nat_lit
  82) (.node (.node .leaf (nat_lit 17592186044416) (nat_lit 89) .leaf) (nat_lit 17592186048512)
  (nat_lit 26) (.node .leaf (nat_lit 17592186052608) (nat_lit 26) .leaf)))))) (nat_lit
  17592186056704) (nat_lit 26) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17592187105280) (nat_lit 26) .leaf) (nat_lit 17592454479872) (nat_lit 58) .leaf) (nat_lit
  17592722915328) (nat_lit 58) (.node .leaf (nat_lit 17660905521152) (nat_lit 74) .leaf)) (nat_lit
  35184372088832) (nat_lit 89) (.node (.node .leaf (nat_lit 35184372092928) (nat_lit 90) .leaf)
  (nat_lit 35184372097024) (nat_lit 26) (.node .leaf (nat_lit 35184372101120) (nat_lit 26)
  .leaf))) (nat_lit 35184640524288) (nat_lit 90) (.node (.node (.node .leaf (nat_lit
  35184640528384) (nat_lit 90) .leaf) (nat_lit 35184908959744) (nat_lit 58) (.node .leaf (nat_lit
  35253091565568) (nat_lit 90) .leaf)) (nat_lit 281474976710656) (nat_lit 97) (.node (.node .leaf
  (nat_lit 281474976710672) (nat_lit 10) .leaf) (nat_lit 281474976714752) (nat_lit 26) (.node
  .leaf (nat_lit 281474976714768) (nat_lit 11) .leaf)))) (nat_lit 281474976718848) (nat_lit 26)
  (.node (.node (.node (.node .leaf (nat_lit 281474976718864) (nat_lit 27) .leaf) (nat_lit
  281474976722944) (nat_lit 26) (.node .leaf (nat_lit 281474976776192) (nat_lit 34) .leaf))
  (nat_lit 281474976841728) (nat_lit 34) (.node (.node .leaf (nat_lit 281474976907264) (nat_lit
  34) .leaf) (nat_lit 281474977759232) (nat_lit 42) (.node .leaf (nat_lit 281474977763328)
  (nat_lit 27) .leaf))) (nat_lit 281474977767424) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  281474977767440) (nat_lit 27) .leaf) (nat_lit 281474977771520) (nat_lit 27) (.node .leaf
  (nat_lit 281474977824768) (nat_lit 35) .leaf)) (nat_lit 281474977890304) (nat_lit 35) (.node
  (.node .leaf (nat_lit 281474977955840) (nat_lit 35) .leaf) (nat_lit 281474978807808) (nat_lit
  42) (.node .leaf (nat_lit 281474978811904) (nat_lit 43) .leaf))))) (nat_lit 281474978816000)
  (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit 281474978820096) (nat_lit 27)
  .leaf) (nat_lit 281474978873344) (nat_lit 43) (.node .leaf (nat_lit 281474978877440) (nat_lit
  43) .leaf)) (nat_lit 281474978938880) (nat_lit 35) (.node (.node .leaf (nat_lit 281474979004416)
  (nat_lit 35) .leaf) (nat_lit 281474993487872) (nat_lit 50) (.node .leaf (nat_lit
  281474993487888) (nat_lit 11) .leaf))) (nat_lit 281475010265088) (nat_lit 50) (.node (.node
  (.node .leaf (nat_lit 281475245146112) (nat_lit 58) .leaf) (nat_lit 281475513581568) (nat_lit
  58) (.node .leaf (nat_lit 281479271677952) (nat_lit 66) .leaf)) (nat_lit 281479271743488)
  (nat_lit 35) (.node (.node .leaf (nat_lit 281479271809024) (nat_lit 35) .leaf) (nat_lit
  281479271874560) (nat_lit 35) (.node .leaf (nat_lit 281479272857600) (nat_lit 35) .leaf))))
  (nat_lit 281479272923136) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  281479273971712) (nat_lit 35) .leaf) (nat_lit 281479540113408) (nat_lit 59) (.node .leaf
  (nat_lit 281479808548864) (nat_lit 59) .leaf)) (nat_lit 281483566645248) (nat_lit 66) (.node
  (.node .leaf (nat_lit 281483566710784) (nat_lit 67) .leaf) (nat_lit 281483566776320) (nat_lit
  35) (.node .leaf (nat_lit 281483566841856) (nat_lit 35) .leaf))) (nat_lit 281483567890432)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 281483835080704) (nat_lit 67) .leaf) (nat_lit
  281483835146240) (nat_lit 67) (.node .leaf (nat_lit 281484103516160) (nat_lit 59) .leaf))
  (nat_lit 282574488338432) (nat_lit 82) (.node (.node .leaf (nat_lit 282574488403968) (nat_lit
  35) .leaf) (nat_lit 282574488469504) (nat_lit 35) (.node .leaf (nat_lit 282574488535040)
  (nat_lit 35) .leaf))))))) (nat_lit 282574489518080) (nat_lit 35) (.node (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 282574489583616) (nat_lit 35) .leaf) (nat_lit
  282574490632192) (nat_lit 35) .leaf) (nat_lit 282574505115648) (nat_lit 51) (.node .leaf
  (nat_lit 282574521892864) (nat_lit 51) .leaf)) (nat_lit 282578783502336) (nat_lit 35) (.node
  (.node .leaf (nat_lit 283673999966208) (nat_lit 82) .leaf) (nat_lit 283674000031744) (nat_lit
  83) (.node .leaf (nat_lit 283674000097280) (nat_lit 35) .leaf))) (nat_lit 283674000162816)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 283674001211392) (nat_lit 35) .leaf) (nat_lit
  283674016743424) (nat_lit 83) (.node .leaf (nat_lit 283674016808960) (nat_lit 83) .leaf))
  (nat_lit 283674033520640) (nat_lit 51) (.node (.node .leaf (nat_lit 283742719442944) (nat_lit
  82) .leaf) (nat_lit 299067162755072) (nat_lit 90) (.node .leaf (nat_lit 299067162759168)
  (nat_lit 27) .leaf)))) (nat_lit 299067162763264) (nat_lit 27) (.node (.node (.node (.node .leaf
  (nat_lit 299067162767360) (nat_lit 27) .leaf) (nat_lit 299067163811840) (nat_lit 27) (.node
  .leaf (nat_lit 299067163815936) (nat_lit 27) .leaf)) (nat_lit 299067164864512) (nat_lit 27)
  (.node (.node .leaf (nat_lit 299067431190528) (nat_lit 59) .leaf) (nat_lit 299067699625984)
  (nat_lit 59) (.node .leaf (nat_lit 299071994593280) (nat_lit 59) .leaf))) (nat_lit
  300235393859584) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 316659348799488) (nat_lit 90)
  .leaf) (nat_lit 316659348803584) (nat_lit 91) (.node .leaf (nat_lit 316659348807680) (nat_lit
  27) .leaf)) (nat_lit 316659348811776) (nat_lit 27) (.node (.node .leaf (nat_lit 316659349860352)
  (nat_lit 27) .leaf) (nat_lit 316659617234944) (nat_lit 91) (.node .leaf (nat_lit
  316659617239040) (nat_lit 91) .leaf))))) (nat_lit 316659885670400) (nat_lit 59) (.node (.node
  (.node (.node (.node .leaf (nat_lit 316728068276224) (nat_lit 90) .leaf) (nat_lit
  562949953421312) (nat_lit 97) (.node .leaf (nat_lit 562949953425408) (nat_lit 98) .leaf))
  (nat_lit 562949953429504) (nat_lit 26) (.node (.node .leaf (nat_lit 562949953486848) (nat_lit
  98) .leaf) (nat_lit 562949953552384) (nat_lit 34) (.node .leaf (nat_lit 562949954469888)
  (nat_lit 98) .leaf))) (nat_lit 562949954473984) (nat_lit 99) (.node (.node (.node .leaf (nat_lit
  562949954478080) (nat_lit 27) .leaf) (nat_lit 562949954482176) (nat_lit 27) (.node .leaf
  (nat_lit 562949954535424) (nat_lit 99) .leaf)) (nat_lit 562949954600960) (nat_lit 35) (.node
  (.node .leaf (nat_lit 562949955518464) (nat_lit 42) .leaf) (nat_lit 562949955522560) (nat_lit
  43) (.node .leaf (nat_lit 562949955526656) (nat_lit 27) .leaf)))) (nat_lit 562949955530752)
  (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 562949955584000) (nat_lit 43) .leaf)
  (nat_lit 562949955588096) (nat_lit 43) (.node .leaf (nat_lit 562949955649536) (nat_lit 35)
  .leaf)) (nat_lit 562949955715072) (nat_lit 35) (.node (.node .leaf (nat_lit 562949970198528)
  (nat_lit 98) .leaf) (nat_lit 562949986975744) (nat_lit 50) (.node .leaf (nat_lit
  562950221856768) (nat_lit 98) .leaf))) (nat_lit 562950490292224) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 562954248388608) (nat_lit 98) .leaf) (nat_lit 562954248454144) (nat_lit
  99) (.node .leaf (nat_lit 562954248519680) (nat_lit 35) .leaf)) (nat_lit 562954249502720)
  (nat_lit 99) (.node (.node .leaf (nat_lit 562954249568256) (nat_lit 35) .leaf) (nat_lit
  562954249633792) (nat_lit 35) (.node .leaf (nat_lit 562954250616832) (nat_lit 35) .leaf))))))
  (nat_lit 562954250682368) (nat_lit 35) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 562954516824064) (nat_lit 99) .leaf) (nat_lit 562954785259520) (nat_lit 59) .leaf)
  (nat_lit 562958543355904) (nat_lit 66) (.node .leaf (nat_lit 562958543421440) (nat_lit 67)
  .leaf)) (nat_lit 562958543486976) (nat_lit 35) (.node (.node .leaf (nat_lit 562958543552512)
  (nat_lit 35) .leaf) (nat_lit 562958544535552) (nat_lit 35) (.node .leaf (nat_lit
  562958544601088) (nat_lit 35) .leaf))) (nat_lit 562958545649664) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 562958811791360) (nat_lit 67) .leaf) (nat_lit 562958811856896) (nat_lit
  67) (.node .leaf (nat_lit 562959080226816) (nat_lit 59) .leaf)) (nat_lit 564049465049088)
  (nat_lit 98) (.node (.node .leaf (nat_lit 564049465114624) (nat_lit 99) .leaf) (nat_lit
  564049465180160) (nat_lit 35) (.node .leaf (nat_lit 564049466163200) (nat_lit 99) .leaf))))
  (nat_lit 564049466228736) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  564049466294272) (nat_lit 35) .leaf) (nat_lit 564049467277312) (nat_lit 35) (.node .leaf
  (nat_lit 564049467342848) (nat_lit 35) .leaf)) (nat_lit 564049481826304) (nat_lit 99) (.node
  (.node .leaf (nat_lit 564049498603520) (nat_lit 51) .leaf) (nat_lit 564053760147456) (nat_lit
  35) (.node .leaf (nat_lit 564053760212992) (nat_lit 35) .leaf))) (nat_lit 564058055180288)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 565148976676864) (nat_lit 82) .leaf) (nat_lit
  565148976742400) (nat_lit 83) (.node .leaf (nat_lit 565148976807936) (nat_lit 35) .leaf))
  (nat_lit 565148976873472) (nat_lit 35) (.node (.node .leaf (nat_lit 565148977856512) (nat_lit
  35) .leaf) (nat_lit 565148977922048) (nat_lit 35) (.node .leaf (nat_lit 565148978970624)
  (nat_lit 35) .leaf))))) (nat_lit 565148993454080) (nat_lit 83) (.node (.node (.node (.node
  (.node .leaf (nat_lit 565148993519616) (nat_lit 83) .leaf) (nat_lit 565149010231296) (nat_lit
  51) (.node .leaf (nat_lit 565153271840768) (nat_lit 35) .leaf)) (nat_lit 580542139465728)
  (nat_lit 98) (.node (.node .leaf (nat_lit 580542139469824) (nat_lit 99) .leaf) (nat_lit
  580542139473920) (nat_lit 27) (.node .leaf (nat_lit 580542139478016) (nat_lit 27) .leaf)))
  (nat_lit 580542140518400) (nat_lit 99) (.node (.node (.node .leaf (nat_lit 580542140522496)
  (nat_lit 27) .leaf) (nat_lit 580542140526592) (nat_lit 27) (.node .leaf (nat_lit
  580542141571072) (nat_lit 27) .leaf)) (nat_lit 580542141575168) (nat_lit 27) (.node (.node .leaf
  (nat_lit 580542407901184) (nat_lit 99) .leaf) (nat_lit 580542676336640) (nat_lit 59) (.node
  .leaf (nat_lit 580546702868480) (nat_lit 99) .leaf)))) (nat_lit 580546971303936) (nat_lit 59)
  (.node (.node (.node (.node .leaf (nat_lit 580551266271232) (nat_lit 59) .leaf) (nat_lit
  581641651093504) (nat_lit 98) (.node .leaf (nat_lit 582809882198016) (nat_lit 83) .leaf))
  (nat_lit 598134325510144) (nat_lit 90) (.node (.node .leaf (nat_lit 598134325514240) (nat_lit
  91) .leaf) (nat_lit 598134325518336) (nat_lit 27) (.node .leaf (nat_lit 598134325522432)
  (nat_lit 27) .leaf))) (nat_lit 598134326566912) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  598134326571008) (nat_lit 27) .leaf) (nat_lit 598134327619584) (nat_lit 27) (.node .leaf
  (nat_lit 598134593945600) (nat_lit 91) .leaf)) (nat_lit 598134593949696) (nat_lit 91) (.node
  (.node .leaf (nat_lit 598134862381056) (nat_lit 59) .leaf) (nat_lit 598139157348352) (nat_lit
  59) (.node .leaf (nat_lit 599302556614656) (nat_lit 91) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ78 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  5192296858534827628530496329220096) (nat_lit 56) .leaf) (nat_lit
  5192296858534827628530496329220112) (nat_lit 57) (.node .leaf (nat_lit
  5192296858534827628530496329224192) (nat_lit 57) .leaf)) (nat_lit
  5192296858534827628530496329224208) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496329228288) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329228304) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496329232384) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329285632) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329351168) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329416704) (nat_lit 57) (.node (.node .leaf (nat_lit
  5192296858534827628530496330268672) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496330272768) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628530496330276864) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496330276880) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496330280960) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496330334208) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496330338304) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496330399744) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496330465280) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496331321344) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496331325440) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331329536) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331382784) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496331386880) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331390976) (nat_lit 58) .leaf)))) (nat_lit
  5192296858534827628530496331448320) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530496331452416) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331513856) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496345997312) (nat_lit 57) .leaf)) (nat_lit
  5192296858534827628530496345997328) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496597655552) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496866091008) (nat_lit 57) .leaf)) (nat_lit
  5192296858534827628530500624187392) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530500624252928) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500624318464) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500624384000) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530500625432576) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500892622848) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628530500892688384) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530501161058304) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530504919220224) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530504919285760) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530504919351296) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530505187655680) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530505187721216) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530505456091136) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530565048696832) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628531595840847872) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628531595840913408) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628531595840978944) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628531595841044480) (nat_lit 58) .leaf))))) (nat_lit
  5192296858534827628531595842093056) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628531595857625088) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628531595857690624) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628531664560324608) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628532695352606720) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628532695352672256) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628532695369318400) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628532695369383936) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628532695386095616) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628532764072017920) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088515264512) (nat_lit 57) (.node (.node .leaf (nat_lit
  5192296858534827628548088515268608) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088515272704) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628548088515276800) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628548088516325376) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088783699968) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628548088783704064) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628548089052135424) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628548157234741248) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628565680701317120) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628565680701321216) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628565680969748480) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628565680969752576) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628565681238183936) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628565749420789760) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971305930752) (nat_lit 57) .leaf)))) (nat_lit
  5192296858534827628811971305934848) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628811971305934864) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305938944) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628811971305938960) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971305996288) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628811971306061824) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971306979328) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628811971306983424) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971306987520) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306987536) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306991616) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971307044864) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971307048960) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628811971307110400) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971307175936) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308032000) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308036096) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971308040192) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308093440) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971308097536) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971308101632) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308158976) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308163072) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971308224512) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971322707968) (nat_lit 58) .leaf)))))) (nat_lit
  5192296858534827628811971322712080) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 5192296858534827628811971574366208) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971842801664) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628811975600898048) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628811975600963584) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811975601029120) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975601094656) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811975602077696) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811975602143232) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975603191808) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975869333504) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811975869399040) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811976137768960) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628811979895930880) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811979895996416) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811979896061952) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811979897110528) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811980164366336) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811980164431872) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811980432801792) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628813070817558528) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628813070817624064) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070817689600) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070817755136) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628813070818738176) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070818803712) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827628813070819852288) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628813070834335744) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070834401280) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628813070851112960) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628813075112722432) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628814170329317376) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628814170329382912) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628814170330431488) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628814170346029056) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628814170346094592) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628814170362806272) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628814239048728576) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563491975168) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628829563491979264) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628829563491983360) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563491987456) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628829563493031936) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628829563493036032) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628829563494084608) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563760410624) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628829563760414720) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628829564028846080) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829568323813376) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628830731723079680) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628847155678027776) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628847155678031872) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827628847155679080448) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628847155946459136) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628847155946463232) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628847156214894592) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628847224397500416) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093446282641408) (nat_lit 57) .leaf) (nat_lit
  5192296858534827629093446282645504) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827629093446283689984) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093446283694080) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446283698176) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446283755520) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093446283759616) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446284742656) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629093446284746752) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629093446284750848) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446284804096) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093446284808192) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093446284812288) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093446284869632) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446284873728) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093446299418624) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093446299422720) (nat_lit 58) .leaf) (nat_lit
  5192296858534827629093446300467200) (nat_lit 58) .leaf) (nat_lit
  5192296858534827629093446300471296) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093446316195840) (nat_lit 58) .leaf) (nat_lit
  5192296858534827629093446551076864) (nat_lit 58) .leaf)))) (nat_lit
  5192296858534827629093446552125440) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629093450577608704) (nat_lit 58) .leaf) (nat_lit
  5192296858534827629093450577612800) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827629093450577674240) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093450578722816) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093450578726912) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093450578788352) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093450579836928) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093450579841024) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093450579902464) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093450846044160) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093450846109696) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093450847158272) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629093451114479616) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629093454872641536) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093454872707072) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093454873755648) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093454873821184) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093454874869760) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093455141076992) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093455141142528) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093455142191104) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093455409512448) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629094545794334720) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545795383296) (nat_lit 59) .leaf))))))) (nat_lit
  5192296858534827629094545795387392) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 5192296858534827629094545795448832) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545796497408) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629094545796501504) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629094545796562944) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629094545811046400) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545811050496) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629094545811111936) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629094545812160512) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545812164608) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545827823616) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629094550089367552) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094550090416128) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629094550090481664) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629094554384400384) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095645306028032) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629095645307076608) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629095645307142144) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629095645308190720) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095645322739712) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629095645322805248) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629095645323853824) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095645339516928) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095649601060864) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629111038468689920) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038468694016) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827629111038469738496) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629111038469742592) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038469746688) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629111038469804032) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629111038470791168) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629111038470795264) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038470856704) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629111038737121280) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629111038737125376) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038738173952) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111039005556736) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629111043032092672) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111043032154112) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629111043033206784) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629111043300524032) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111047595556864) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629112137980313600) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827629112137980317696) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629112137980379136) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629112137981431808) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629113306211483648) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629128630654738432) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629128630654742528) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629128630655787008) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629128630655791104) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629128630656839680) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827629128630923169792) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629128630923173888) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629128630924222464) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629128631191605248) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629128635486572544) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629129798885838848) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060992658440192) (nat_lit 56) .leaf)) (nat_lit
  10384593717069655257060992658444288) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992658448384) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992658505728) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992658509824) (nat_lit 57) (.node (.node .leaf (nat_lit
  10384593717069655257060992658571264) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992658636800) (nat_lit 57) .leaf))) (nat_lit
  10384593717069655257060992659496960) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992659501056) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992659558400) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257060992659562496) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060992659619840) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257060992659623936) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992659685376) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060992660611072) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992660615168) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992660672512) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992660676608) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257060992660738048) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992926875648) (nat_lit 57) .leaf)))) (nat_lit
  10384593717069655257060992926879744) (nat_lit 57) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257060992926941184) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992926945280) (nat_lit 57) (.node .leaf (nat_lit
  10384593717069655257060993195311104) (nat_lit 57) .leaf)) (nat_lit
  10384593717069655257060996953538560) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257060996953604096) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060996954652672) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060997221908480) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060997221974016) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060997490343936) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257062092170199040) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257062092170264576) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257062092171313152) (nat_lit 58) .leaf))) (nat_lit
  10384593717069655257062092186910720) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257062092186976256) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257062160889610240) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257078584844492800) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257078584844496896) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257078584845545472) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257078585112924160) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  10384593717069655257078585112928256) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257078585381359616) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257078653563965440) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257342467635220480) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257342467636207616) (nat_lit 59) .leaf)))))) (nat_lit
  10384593717069655257342467636269056) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 10384593717069655257342467636273152) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467636330496) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342467636334592) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342467637321728) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342467637325824) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467637383168) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342467637387264) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257342467637448704) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467651932160) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257342467651993600) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257342467653046272) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467653050384) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257342467903590400) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257342467903651840) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257342467904704512) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342471930249216) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342471931301888) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342471931363328) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342471932416000) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342472198623232) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257342472198684672) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342472199733248) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342472199737344) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342472467054592) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342476493651968) (nat_lit 59) .leaf)))) (nat_lit
  10384593717069655257342476493717504) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257342476494766080) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342476762087424) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257343567146909696) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257343567147962368) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257343567148023808) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567149076480) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257343567163621376) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257343567163625472) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567163686912) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567164735488) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257343567164739584) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343571441942528) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257344666675380224) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257344666676428800) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257344666692091904) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257344735394791424) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257360059821203456) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257360059822256128) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360059822317568) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257360059823370240) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257360060089634816) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360060089638912) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360060089700352) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257360060090687488) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360060090753024) (nat_lit 59) .leaf))))) (nat_lit
  10384593717069655257360060358070272) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 10384593717069655257360064653103104) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257361228052369408) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257377652275687424) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257377652276736000) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257377652544118784) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257377720995160064) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257623946909065216) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257623947177496576) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257623947193159680) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257623951471415296) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257623951472529408) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257623951739846656) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257625042142498816) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257625042142502912) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257625042158161920) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257625046420754432) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257625046436417536) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257625046704848896) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257625050983104512) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257626141654192128) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257626141669851136) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257626141669855232) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257626145948106752) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257641534800080896) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257641535068512256) (nat_lit 59) .leaf)))) (nat_lit
  10384593717069655257641535084175360) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257641539362430976) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257641539363545088) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257641539630862336) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257641543925895168) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257642634311770112) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257642634327433216) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257642634595864576) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257642638874120192) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257642638891950080) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257643802558599168) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257659127253446656) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257659127254560768) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257659127521878016) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257659131816910848) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257660295484612608) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885872968530075648) (nat_lit 59) (.node (.node .leaf (nat_lit
  15576890575604482885874063495077888) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885874068057427968) (nat_lit 59) .leaf)) (nat_lit
  15576890575604482885890556421091328) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  15576890575604482885890560983441408) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885891724667920384) (nat_lit 59) .leaf) (nat_lit
  15576890575604482886173139784638464) (nat_lit 59) (.node (.node .leaf (nat_lit
  15576890575604482886174303469117440) (nat_lit 59) .leaf) (nat_lit
  15576890575604482886190796395130880) (nat_lit 59) .leaf))))))))
theorem hP78 : tP78.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 16383) As78 tP78) =
  true :=
  by decide +kernel
theorem hQ78 : tQ78.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 2290649224) (nat_lit
  84) Et78 tP78 tQ78) = true :=
  by decide +kernel
theorem class78 : PoleClass 3 7 A78 E78 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V78 (nat_lit 84) tP78 tQ78 p l
  :=
  poleClass_of_checks F78 (As := As78) (nz := (nat_lit 16383)) (Es := Es78)
    (Et := Et78) (C := C78) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP78 hQ78 (by decide +kernel)
theorem codes78 : codesOk 3 7 (nat_lit 102) A78 E78 tE78 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 78. -/
def tL78 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 0) .leaf) (nat_lit
  17895698) (nat_lit 0) (.node .leaf (nat_lit 17895699) (nat_lit 0) .leaf)) (nat_lit 17895713)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17895714) (nat_lit 0) .leaf) (nat_lit 17895953)
  (nat_lit 1) (.node .leaf (nat_lit 17895954) (nat_lit 1) .leaf))) (nat_lit 17895969) (nat_lit 1)
  (.node (.node (.node .leaf (nat_lit 17899793) (nat_lit 0) .leaf) (nat_lit 17899794) (nat_lit 0)
  (.node .leaf (nat_lit 17899809) (nat_lit 0) .leaf)) (nat_lit 17961233) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17961234) (nat_lit 0) .leaf) (nat_lit 17961249) (nat_lit 0) .leaf))) (nat_lit
  17965329) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 18944273) (nat_lit 0) .leaf)
  (nat_lit 18944274) (nat_lit 0) (.node .leaf (nat_lit 18944289) (nat_lit 0) .leaf)) (nat_lit
  18948369) (nat_lit 0) (.node (.node .leaf (nat_lit 19009809) (nat_lit 0) .leaf) (nat_lit
  34672913) (nat_lit 1) .leaf)) (nat_lit 286331153) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 286331154) (nat_lit 2) .leaf) (nat_lit 286331169) (nat_lit 2) (.node .leaf (nat_lit
  286331409) (nat_lit 2) .leaf)) (nat_lit 286335249) (nat_lit 1) (.node (.node .leaf (nat_lit
  286335265) (nat_lit 1) .leaf) (nat_lit 286396689) (nat_lit 1) .leaf)))) (nat_lit 286396705)
  (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit 286400785) (nat_lit 1) .leaf)
  (nat_lit 287379729) (nat_lit 1) (.node .leaf (nat_lit 287379745) (nat_lit 1) .leaf)) (nat_lit
  287383825) (nat_lit 0) (.node (.node .leaf (nat_lit 287445265) (nat_lit 0) .leaf) (nat_lit
  554766609) (nat_lit 3) .leaf)) (nat_lit 554766610) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 554766625) (nat_lit 3) .leaf) (nat_lit 554766865) (nat_lit 3) (.node .leaf (nat_lit
  554770705) (nat_lit 3) .leaf)) (nat_lit 554770721) (nat_lit 2) (.node (.node .leaf (nat_lit
  554832145) (nat_lit 3) .leaf) (nat_lit 554832161) (nat_lit 2) .leaf))) (nat_lit 554836241)
  (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 555815185) (nat_lit 3) .leaf) (nat_lit
  555815201) (nat_lit 2) (.node .leaf (nat_lit 555819281) (nat_lit 1) .leaf)) (nat_lit 555880721)
  (nat_lit 1) (.node (.node .leaf (nat_lit 823206161) (nat_lit 3) .leaf) (nat_lit 823206177)
  (nat_lit 3) .leaf)) (nat_lit 823267601) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  823267617) (nat_lit 3) .leaf) (nat_lit 823271697) (nat_lit 3) (.node .leaf (nat_lit 824250641)
  (nat_lit 3) .leaf)) (nat_lit 824250657) (nat_lit 3) (.node (.node .leaf (nat_lit 824254737)
  (nat_lit 3) .leaf) (nat_lit 824316177) (nat_lit 3) .leaf)))))
theorem labs78 : tL78.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V78 (nat_lit 84) tP78 tQ78 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 78 with their checks. -/
noncomputable def cert78 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 102), A78, E78, tE78, tL78, _, class78, codes78, labs78⟩

/-- The orders for the states without numerators. -/
def tP79 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 256) (nat_lit 17) (.node
  (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 512) (nat_lit 17) (.node .leaf (nat_lit
  513) (nat_lit 18) .leaf))) (nat_lit 4096) (nat_lit 25) (.node (.node (.node .leaf (nat_lit 4112)
  (nat_lit 10) .leaf) (nat_lit 8192) (nat_lit 25) (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf))
  (nat_lit 65536) (nat_lit 33) (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit
  1048832) (nat_lit 18) (.node .leaf (nat_lit 1049088) (nat_lit 18) .leaf)))) (nat_lit 1049089)
  (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 1052672) (nat_lit 26) .leaf) (nat_lit
  1056768) (nat_lit 26) (.node .leaf (nat_lit 1056784) (nat_lit 26) .leaf)) (nat_lit 1114112)
  (nat_lit 34) (.node (.node .leaf (nat_lit 2097408) (nat_lit 42) .leaf) (nat_lit 2097664)
  (nat_lit 18) (.node .leaf (nat_lit 2101248) (nat_lit 42) .leaf))) (nat_lit 2101504) (nat_lit 42)
  (.node (.node (.node .leaf (nat_lit 2105344) (nat_lit 26) .leaf) (nat_lit 2162688) (nat_lit 42)
  (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf)) (nat_lit 16777217) (nat_lit 2) (.node
  (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit 268435472) (nat_lit 10) .leaf))))
  (nat_lit 68719476736) (nat_lit 73) (.node (.node (.node (.node (.node .leaf (nat_lit
  68719476992) (nat_lit 18) .leaf) (nat_lit 68719477248) (nat_lit 18) (.node .leaf (nat_lit
  68987912192) (nat_lit 58) .leaf)) (nat_lit 1099511627776) (nat_lit 81) (.node (.node .leaf
  (nat_lit 1099511631872) (nat_lit 26) .leaf) (nat_lit 1099511635968) (nat_lit 26) (.node .leaf
  (nat_lit 1099528404992) (nat_lit 50) .leaf))) (nat_lit 17592186044416) (nat_lit 89) (.node
  (.node (.node .leaf (nat_lit 17592186109952) (nat_lit 34) .leaf) (nat_lit 17592202821632)
  (nat_lit 50) (.node .leaf (nat_lit 17592454479872) (nat_lit 58) .leaf)) (nat_lit
  281474976710656) (nat_lit 97) (.node (.node .leaf (nat_lit 281474976710657) (nat_lit 2) .leaf)
  (nat_lit 281474976710672) (nat_lit 10) .leaf))) (nat_lit 281474976710912) (nat_lit 18) (.node
  (.node (.node (.node .leaf (nat_lit 281474976710913) (nat_lit 3) .leaf) (nat_lit
  281474976711168) (nat_lit 18) (.node .leaf (nat_lit 281474976711169) (nat_lit 19) .leaf))
  (nat_lit 281474976714752) (nat_lit 26) (.node (.node .leaf (nat_lit 281474976714768) (nat_lit
  11) .leaf) (nat_lit 281474976718848) (nat_lit 26) (.node .leaf (nat_lit 281474976718864)
  (nat_lit 27) .leaf))) (nat_lit 281474977759232) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  281474977759488) (nat_lit 19) .leaf) (nat_lit 281474977759744) (nat_lit 19) (.node .leaf
  (nat_lit 281474977759745) (nat_lit 19) .leaf)) (nat_lit 281474977763328) (nat_lit 27) (.node
  (.node .leaf (nat_lit 281474977767424) (nat_lit 27) .leaf) (nat_lit 281474977767440) (nat_lit
  27) .leaf))))) (nat_lit 281474978808064) (nat_lit 43) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 281474978808320) (nat_lit 19) .leaf) (nat_lit 281474978811904) (nat_lit 43)
  (.node .leaf (nat_lit 281474978812160) (nat_lit 43) .leaf)) (nat_lit 281474978816000) (nat_lit
  27) (.node (.node .leaf (nat_lit 281474978873344) (nat_lit 42) .leaf) (nat_lit 281474993487872)
  (nat_lit 50) (.node .leaf (nat_lit 281474993487873) (nat_lit 3) .leaf))) (nat_lit
  281475245146112) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 281475245146128) (nat_lit 11)
  .leaf) (nat_lit 281543696187392) (nat_lit 74) (.node .leaf (nat_lit 281543696187648) (nat_lit
  19) .leaf)) (nat_lit 281543696187904) (nat_lit 19) (.node (.node .leaf (nat_lit 281543697236480)
  (nat_lit 19) .leaf) (nat_lit 281543964622848) (nat_lit 59) (.node .leaf (nat_lit
  282574488338432) (nat_lit 82) .leaf)))) (nat_lit 282574488342528) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 282574488346624) (nat_lit 27) .leaf) (nat_lit 282574489395200)
  (nat_lit 27) (.node .leaf (nat_lit 282574505115648) (nat_lit 51) .leaf)) (nat_lit
  299067162755072) (nat_lit 90) (.node (.node .leaf (nat_lit 299067163869184) (nat_lit 35) .leaf)
  (nat_lit 299067179532288) (nat_lit 51) (.node .leaf (nat_lit 299067431190528) (nat_lit 59)
  .leaf))) (nat_lit 562949953421312) (nat_lit 97) (.node (.node (.node .leaf (nat_lit
  562949953421568) (nat_lit 98) .leaf) (nat_lit 562949953425408) (nat_lit 98) (.node .leaf
  (nat_lit 562949954469888) (nat_lit 98) .leaf)) (nat_lit 562949954470144) (nat_lit 99) (.node
  (.node .leaf (nat_lit 562949954470400) (nat_lit 19) .leaf) (nat_lit 562949954473984) (nat_lit
  99) .leaf)))) (nat_lit 562949954478080) (nat_lit 27) (.node (.node (.node (.node (.node .leaf
  (nat_lit 562949955518720) (nat_lit 43) .leaf) (nat_lit 562949955518976) (nat_lit 19) (.node
  .leaf (nat_lit 562949955522560) (nat_lit 43) .leaf)) (nat_lit 562949955522816) (nat_lit 43)
  (.node (.node .leaf (nat_lit 562949955526656) (nat_lit 27) .leaf) (nat_lit 562949970198528)
  (nat_lit 98) (.node .leaf (nat_lit 562950221856768) (nat_lit 98) .leaf))) (nat_lit
  563018672898048) (nat_lit 98) (.node (.node (.node .leaf (nat_lit 563018672898304) (nat_lit 99)
  .leaf) (nat_lit 563018672898560) (nat_lit 19) (.node .leaf (nat_lit 563018673946880) (nat_lit
  99) .leaf)) (nat_lit 563018673947136) (nat_lit 19) (.node (.node .leaf (nat_lit 563018674995712)
  (nat_lit 19) .leaf) (nat_lit 563018941333504) (nat_lit 99) .leaf))) (nat_lit 564049465049088)
  (nat_lit 98) (.node (.node (.node (.node .leaf (nat_lit 564049465053184) (nat_lit 99) .leaf)
  (nat_lit 564049465057280) (nat_lit 27) (.node .leaf (nat_lit 564049466101760) (nat_lit 99)
  .leaf)) (nat_lit 564049466105856) (nat_lit 27) (.node (.node .leaf (nat_lit 564049467154432)
  (nat_lit 27) .leaf) (nat_lit 564049481826304) (nat_lit 99) (.node .leaf (nat_lit
  564118184525824) (nat_lit 98) .leaf))) (nat_lit 580542139465728) (nat_lit 98) (.node (.node
  (.node .leaf (nat_lit 580542140514304) (nat_lit 98) .leaf) (nat_lit 580542141628416) (nat_lit
  43) (.node .leaf (nat_lit 580542156242944) (nat_lit 99) .leaf)) (nat_lit 580542407901184)
  (nat_lit 99) (.node (.node .leaf (nat_lit 580611127377920) (nat_lit 99) .leaf) (nat_lit
  581641667870720) (nat_lit 99) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ79 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329220096) (nat_lit 56) .leaf) (nat_lit
  5192296858534827628530496329220352) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329220353) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496329220608) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329220609) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496329224192) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329224208) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329228288) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329228304) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496329285632) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496330268928) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628530496330269184) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496330269185) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496330272768) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496330273024) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496330276864) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496330276880) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496330334208) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496331321856) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331325696) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331387136) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496345997312) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496345997313) (nat_lit 58) .leaf)))) (nat_lit
  5192296858534827628530496597655552) (nat_lit 57) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530496597655568) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530565048697088) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530565048697344) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530565317132544) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628531595840851968) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628531595840856064) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628531595857629184) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088515330048) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088532041728) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628548088783699968) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971305930752) (nat_lit 57) .leaf))) (nat_lit
  5192296858534827628811971305931008) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971305931009) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305931265) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305934848) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628811971305934864) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305938960) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971306979584) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971306979840) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306979841) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306983424) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971306983680) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306987520) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827628811971306987536) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628811971308032512) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308036352) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971308097792) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971322707968) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971322708225) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971574366208) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971574370320) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812040025407744) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812040025408000) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628812040026456576) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812040293843200) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628813070817562624) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628813070817566720) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070818615296) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070834339840) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628829563493089280) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563508752384) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628829563760410624) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093446283694336) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446284743168) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446284747008) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093515003167232) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093515004219904) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827629093515271606528) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629094545795325952) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545796374784) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545812099328) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629094614514798848) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038470852864) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629111038486511872) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629111038738173952) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111107457646848) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629112137998143488) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257060992658444544) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992659493376) (nat_lit 58) .leaf))) (nat_lit
  10384593717069655257060992659497216) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992659558656) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992675221504) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992926875904) (nat_lit 57) (.node (.node .leaf (nat_lit
  10384593717069655257342467637322240) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467652981249) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342467904643344) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257342536624116224) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567164612864) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360060107526400) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257642703316394496) (nat_lit 59) .leaf))))))
theorem hP79 : tP79.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 16383) As79 tP79) =
  true :=
  by decide +kernel
theorem hQ79 : tQ79.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 2290649224) (nat_lit
  84) Et79 tP79 tQ79) = true :=
  by decide +kernel
theorem class79 : PoleClass 3 7 A79 E79 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V79 (nat_lit 84) tP79 tQ79 p l
  :=
  poleClass_of_checks F79 (As := As79) (nz := (nat_lit 16383)) (Es := Es79)
    (Et := Et79) (C := C79) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP79 hQ79 (by decide +kernel)
theorem codes79 : codesOk 3 7 (nat_lit 107) A79 E79 tE79 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 79. -/
def tL79 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 0) .leaf) (nat_lit
  17895698) (nat_lit 0) .leaf) (nat_lit 17895713) (nat_lit 0) (.node (.node .leaf (nat_lit
  17895729) (nat_lit 0) .leaf) (nat_lit 17895953) (nat_lit 1) .leaf)) (nat_lit 17895954) (nat_lit
  1) (.node (.node (.node .leaf (nat_lit 17899793) (nat_lit 1) .leaf) (nat_lit 17961233) (nat_lit
  0) .leaf) (nat_lit 17961249) (nat_lit 0) (.node .leaf (nat_lit 18944273) (nat_lit 0) .leaf)))
  (nat_lit 18944289) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 19009809) (nat_lit 0)
  .leaf) (nat_lit 34672913) (nat_lit 0) .leaf) (nat_lit 34672929) (nat_lit 0) (.node (.node .leaf
  (nat_lit 34738449) (nat_lit 0) .leaf) (nat_lit 35721489) (nat_lit 0) .leaf)) (nat_lit 286331153)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 286331169) (nat_lit 2) .leaf) (nat_lit
  286331409) (nat_lit 2) .leaf) (nat_lit 286335249) (nat_lit 2) (.node .leaf (nat_lit 286396689)
  (nat_lit 1) .leaf)))) (nat_lit 286396705) (nat_lit 1) (.node (.node (.node (.node (.node .leaf
  (nat_lit 287379729) (nat_lit 1) .leaf) (nat_lit 287379745) (nat_lit 1) .leaf) (nat_lit
  287445265) (nat_lit 0) (.node (.node .leaf (nat_lit 303108369) (nat_lit 0) .leaf) (nat_lit
  303108385) (nat_lit 0) .leaf)) (nat_lit 303173905) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 304156945) (nat_lit 0) .leaf) (nat_lit 554766609) (nat_lit 3) .leaf) (nat_lit
  554766625) (nat_lit 3) (.node .leaf (nat_lit 554766865) (nat_lit 3) .leaf))) (nat_lit 554770705)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 554832145) (nat_lit 3) .leaf) (nat_lit
  554832161) (nat_lit 2) .leaf) (nat_lit 555815185) (nat_lit 3) (.node .leaf (nat_lit 555815201)
  (nat_lit 2) .leaf)) (nat_lit 555880721) (nat_lit 1) (.node (.node (.node .leaf (nat_lit
  571543825) (nat_lit 3) .leaf) (nat_lit 571543841) (nat_lit 2) .leaf) (nat_lit 571609361)
  (nat_lit 1) (.node .leaf (nat_lit 572592401) (nat_lit 1) .leaf)))))
theorem labs79 : tL79.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V79 (nat_lit 84) tP79 tQ79 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 79 with their checks. -/
noncomputable def cert79 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 107), A79, E79, tE79, tL79, _, class79, codes79, labs79⟩

end QED.FourLoop.SetThree.Num.PoleAll
