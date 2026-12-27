/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone25
public import QED.FourLoop.SetThree.Num.PoleAll.Cone26

/-!
# Classes of faces: tables of the pole orders

For the classes 58 to 59 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP58 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16)
  (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17)
  .leaf)) (nat_lit 257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 258) (nat_lit 2) .leaf)
  (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node (.node .leaf (nat_lit 514)
  (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) .leaf))) (nat_lit 4097) (nat_lit 2) (.node (.node
  (.node (.node .leaf (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 8192) (nat_lit 25) .leaf)
  (nat_lit 8193) (nat_lit 26) (.node (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf) (nat_lit
  65536) (nat_lit 33) .leaf)) (nat_lit 65552) (nat_lit 10) (.node (.node (.node .leaf (nat_lit
  131072) (nat_lit 33) .leaf) (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit 1048576) (nat_lit 41)
  (.node (.node .leaf (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 2097152) (nat_lit 41)
  .leaf)))) (nat_lit 2097168) (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit
  268435456) (nat_lit 57) .leaf) (nat_lit 268435712) (nat_lit 18) (.node .leaf (nat_lit 268435968)
  (nat_lit 18) .leaf)) (nat_lit 268435969) (nat_lit 18) (.node (.node .leaf (nat_lit 268500992)
  (nat_lit 34) .leaf) (nat_lit 268566528) (nat_lit 34) .leaf)) (nat_lit 268566544) (nat_lit 34)
  (.node (.node (.node .leaf (nat_lit 285212672) (nat_lit 50) .leaf) (nat_lit 536871168) (nat_lit
  58) .leaf) (nat_lit 536936448) (nat_lit 58) (.node (.node .leaf (nat_lit 4294967296) (nat_lit
  65) .leaf) (nat_lit 4294971392) (nat_lit 26) .leaf))) (nat_lit 4294975488) (nat_lit 26) (.node
  (.node (.node (.node .leaf (nat_lit 4294975489) (nat_lit 26) .leaf) (nat_lit 4296015872)
  (nat_lit 42) .leaf) (nat_lit 4297064448) (nat_lit 42) (.node (.node .leaf (nat_lit 4297064464)
  (nat_lit 42) .leaf) (nat_lit 4311744512) (nat_lit 50) .leaf)) (nat_lit 8589938688) (nat_lit 66)
  (.node (.node (.node .leaf (nat_lit 8589942784) (nat_lit 26) .leaf) (nat_lit 8590983168)
  (nat_lit 66) .leaf) (nat_lit 8590987264) (nat_lit 66) (.node (.node .leaf (nat_lit 8592031744)
  (nat_lit 42) .leaf) (nat_lit 8606711808) (nat_lit 66) .leaf))))) (nat_lit 68719476736) (nat_lit
  73) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf)
  (nat_lit 1099511628032) (nat_lit 18) (.node .leaf (nat_lit 1099511628288) (nat_lit 18) .leaf))
  (nat_lit 1099511628289) (nat_lit 18) (.node (.node .leaf (nat_lit 1099512676352) (nat_lit 42)
  .leaf) (nat_lit 1099513724928) (nat_lit 42) .leaf)) (nat_lit 1099513724944) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 1168231104512) (nat_lit 74) .leaf) (nat_lit 2199023255808) (nat_lit
  82) .leaf) (nat_lit 2199023256064) (nat_lit 18) (.node (.node .leaf (nat_lit 2199024304128)
  (nat_lit 82) .leaf) (nat_lit 2199024304384) (nat_lit 82) .leaf))) (nat_lit 2199025352704)
  (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 2267742732288) (nat_lit 82) .leaf)
  (nat_lit 17592186044416) (nat_lit 89) .leaf) (nat_lit 17592186048512) (nat_lit 26) (.node (.node
  .leaf (nat_lit 17592186052608) (nat_lit 26) .leaf) (nat_lit 17592186052609) (nat_lit 26) .leaf))
  (nat_lit 17592186109952) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 17592186175488)
  (nat_lit 34) .leaf) (nat_lit 17592186175504) (nat_lit 34) .leaf) (nat_lit 17660905521152)
  (nat_lit 74) (.node (.node .leaf (nat_lit 35184372092928) (nat_lit 90) .leaf) (nat_lit
  35184372097024) (nat_lit 26) .leaf)))) (nat_lit 35184372154368) (nat_lit 90) (.node (.node
  (.node (.node (.node .leaf (nat_lit 35184372158464) (nat_lit 90) .leaf) (nat_lit 35184372219904)
  (nat_lit 34) (.node .leaf (nat_lit 35253091565568) (nat_lit 90) .leaf)) (nat_lit
  281474976710656) (nat_lit 97) (.node (.node .leaf (nat_lit 281474976710657) (nat_lit 2) .leaf)
  (nat_lit 281474976710658) (nat_lit 2) .leaf)) (nat_lit 281474976710672) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 281474976710673) (nat_lit 3) .leaf) (nat_lit 281474976710912)
  (nat_lit 18) .leaf) (nat_lit 281474976710913) (nat_lit 3) (.node (.node .leaf (nat_lit
  281474976710914) (nat_lit 3) .leaf) (nat_lit 281474976711168) (nat_lit 18) .leaf))) (nat_lit
  281474976711169) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 281474976711170)
  (nat_lit 3) .leaf) (nat_lit 281474976714752) (nat_lit 26) .leaf) (nat_lit 281474976714753)
  (nat_lit 3) (.node (.node .leaf (nat_lit 281474976714754) (nat_lit 3) .leaf) (nat_lit
  281474976715010) (nat_lit 3) .leaf)) (nat_lit 281474976718848) (nat_lit 26) (.node (.node (.node
  .leaf (nat_lit 281474976718849) (nat_lit 27) .leaf) (nat_lit 281474976718850) (nat_lit 3) .leaf)
  (nat_lit 281474976776192) (nat_lit 34) (.node (.node .leaf (nat_lit 281474976776208) (nat_lit
  11) .leaf) (nat_lit 281474976841728) (nat_lit 34) .leaf)))))) (nat_lit 281474976841744) (nat_lit
  35) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 281474977759232) (nat_lit
  42) .leaf) (nat_lit 281474977759248) (nat_lit 11) (.node .leaf (nat_lit 281474978807808)
  (nat_lit 42) .leaf)) (nat_lit 281474978807824) (nat_lit 43) (.node (.node .leaf (nat_lit
  281475245146112) (nat_lit 58) .leaf) (nat_lit 281475245146368) (nat_lit 19) .leaf)) (nat_lit
  281475245146624) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 281475245146625) (nat_lit 19)
  .leaf) (nat_lit 281475245211648) (nat_lit 35) .leaf) (nat_lit 281475245277184) (nat_lit 35)
  (.node (.node .leaf (nat_lit 281475245277200) (nat_lit 35) .leaf) (nat_lit 281475513581824)
  (nat_lit 59) .leaf))) (nat_lit 281475513582080) (nat_lit 19) (.node (.node (.node (.node .leaf
  (nat_lit 281475513647104) (nat_lit 59) .leaf) (nat_lit 281475513647360) (nat_lit 59) .leaf)
  (nat_lit 281475513712640) (nat_lit 35) (.node (.node .leaf (nat_lit 281475530358784) (nat_lit
  58) .leaf) (nat_lit 281479271677952) (nat_lit 66) .leaf)) (nat_lit 281479271682048) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 281479271686144) (nat_lit 27) .leaf) (nat_lit
  281479271686145) (nat_lit 27) .leaf) (nat_lit 281479272726528) (nat_lit 43) (.node (.node .leaf
  (nat_lit 281479273775104) (nat_lit 43) .leaf) (nat_lit 281479273775120) (nat_lit 43) .leaf))))
  (nat_lit 281479556890624) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  281483566649344) (nat_lit 67) .leaf) (nat_lit 281483566653440) (nat_lit 27) (.node .leaf
  (nat_lit 281483567693824) (nat_lit 67) .leaf)) (nat_lit 281483567697920) (nat_lit 67) (.node
  (.node .leaf (nat_lit 281483568742400) (nat_lit 43) .leaf) (nat_lit 281483583422464) (nat_lit
  66) .leaf)) (nat_lit 282574488338432) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  282574488338688) (nat_lit 19) .leaf) (nat_lit 282574488338944) (nat_lit 19) .leaf) (nat_lit
  282574488338945) (nat_lit 19) (.node (.node .leaf (nat_lit 282574489387008) (nat_lit 43) .leaf)
  (nat_lit 282574490435584) (nat_lit 43) .leaf))) (nat_lit 282574490435600) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 282574756774400) (nat_lit 19) .leaf) (nat_lit
  282578785402880) (nat_lit 43) .leaf) (nat_lit 283673999966464) (nat_lit 83) (.node (.node .leaf
  (nat_lit 283673999966720) (nat_lit 19) .leaf) (nat_lit 283674001014784) (nat_lit 83) .leaf))
  (nat_lit 283674001015040) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 283674002063360)
  (nat_lit 43) .leaf) (nat_lit 283742719442944) (nat_lit 82) .leaf) (nat_lit 299067162755072)
  (nat_lit 90) (.node (.node .leaf (nat_lit 299067162759168) (nat_lit 27) .leaf) (nat_lit
  299067162763264) (nat_lit 27) .leaf))))) (nat_lit 299067162763265) (nat_lit 27) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 299067162820608) (nat_lit 35) .leaf) (nat_lit
  299067162886144) (nat_lit 35) (.node .leaf (nat_lit 299067162886160) (nat_lit 35) .leaf))
  (nat_lit 299067431321600) (nat_lit 35) (.node (.node .leaf (nat_lit 299071457730560) (nat_lit
  27) .leaf) (nat_lit 300235393859584) (nat_lit 75) .leaf)) (nat_lit 316659348803584) (nat_lit 91)
  (.node (.node (.node .leaf (nat_lit 316659348807680) (nat_lit 27) .leaf) (nat_lit
  316659348865024) (nat_lit 91) .leaf) (nat_lit 316659348869120) (nat_lit 91) (.node (.node .leaf
  (nat_lit 316659348930560) (nat_lit 35) .leaf) (nat_lit 316728068276224) (nat_lit 90) .leaf)))
  (nat_lit 562949953421312) (nat_lit 97) (.node (.node (.node (.node .leaf (nat_lit
  562949953421313) (nat_lit 98) .leaf) (nat_lit 562949953421328) (nat_lit 98) .leaf) (nat_lit
  562949953421568) (nat_lit 98) (.node (.node .leaf (nat_lit 562949953421569) (nat_lit 99) .leaf)
  (nat_lit 562949953421825) (nat_lit 19) .leaf)) (nat_lit 562949953425408) (nat_lit 98) (.node
  (.node (.node .leaf (nat_lit 562949953425409) (nat_lit 99) .leaf) (nat_lit 562949953425665)
  (nat_lit 99) .leaf) (nat_lit 562949953429505) (nat_lit 27) (.node (.node .leaf (nat_lit
  562949953486848) (nat_lit 98) .leaf) (nat_lit 562949953486864) (nat_lit 99) .leaf)))) (nat_lit
  562949953552400) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit 562949954469888)
  (nat_lit 98) .leaf) (nat_lit 562949954469904) (nat_lit 99) .leaf) (nat_lit 562949954535440)
  (nat_lit 99) (.node (.node .leaf (nat_lit 562949955518480) (nat_lit 43) .leaf) (nat_lit
  562950221856768) (nat_lit 98) .leaf)) (nat_lit 562950221857024) (nat_lit 99) (.node (.node
  (.node .leaf (nat_lit 562950221857280) (nat_lit 19) .leaf) (nat_lit 562950221857281) (nat_lit
  19) .leaf) (nat_lit 562950221922304) (nat_lit 99) (.node (.node .leaf (nat_lit 562950221987840)
  (nat_lit 35) .leaf) (nat_lit 562950221987856) (nat_lit 35) .leaf))) (nat_lit 562950490292480)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 562950490292736) (nat_lit 19) .leaf)
  (nat_lit 562950490357760) (nat_lit 59) .leaf) (nat_lit 562950490358016) (nat_lit 59) (.node
  (.node .leaf (nat_lit 562950490423296) (nat_lit 35) .leaf) (nat_lit 562954248388608) (nat_lit
  98) .leaf)) (nat_lit 562954248392704) (nat_lit 99) (.node (.node (.node .leaf (nat_lit
  562954248396800) (nat_lit 27) .leaf) (nat_lit 562954248396801) (nat_lit 27) .leaf) (nat_lit
  562954249437184) (nat_lit 99) (.node (.node .leaf (nat_lit 562954250485760) (nat_lit 43) .leaf)
  (nat_lit 562954250485776) (nat_lit 43) .leaf))))))) (nat_lit 562954516824064) (nat_lit 98)
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 562954802036736) (nat_lit
  59) .leaf) (nat_lit 562958543355904) (nat_lit 66) (.node .leaf (nat_lit 562958543360000)
  (nat_lit 67) .leaf)) (nat_lit 562958543364096) (nat_lit 27) (.node (.node .leaf (nat_lit
  562958544404480) (nat_lit 67) .leaf) (nat_lit 562958544408576) (nat_lit 67) .leaf)) (nat_lit
  562958545453056) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 562958828568576) (nat_lit 67)
  .leaf) (nat_lit 564049465049088) (nat_lit 98) .leaf) (nat_lit 564049465049344) (nat_lit 99)
  (.node (.node .leaf (nat_lit 564049465049600) (nat_lit 19) .leaf) (nat_lit 564049465049601)
  (nat_lit 19) .leaf))) (nat_lit 564049466097664) (nat_lit 99) (.node (.node (.node (.node .leaf
  (nat_lit 564049467146240) (nat_lit 43) .leaf) (nat_lit 564049467146256) (nat_lit 43) .leaf)
  (nat_lit 564049733484800) (nat_lit 99) (.node (.node .leaf (nat_lit 564049733485056) (nat_lit
  19) .leaf) (nat_lit 564050001920512) (nat_lit 19) .leaf)) (nat_lit 564053761064960) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 564053762113536) (nat_lit 43) .leaf) (nat_lit
  564058057080832) (nat_lit 43) .leaf) (nat_lit 565148976677120) (nat_lit 83) (.node (.node .leaf
  (nat_lit 565148976677376) (nat_lit 19) .leaf) (nat_lit 565148977725440) (nat_lit 83) .leaf))))
  (nat_lit 565148977725696) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit
  565148978774016) (nat_lit 43) .leaf) (nat_lit 565149245112832) (nat_lit 19) (.node .leaf
  (nat_lit 565153273741312) (nat_lit 43) .leaf)) (nat_lit 580542139465728) (nat_lit 98) (.node
  (.node .leaf (nat_lit 580542139469824) (nat_lit 99) .leaf) (nat_lit 580542139473920) (nat_lit
  27) .leaf)) (nat_lit 580542139473921) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  580542139531264) (nat_lit 99) .leaf) (nat_lit 580542139596800) (nat_lit 35) .leaf) (nat_lit
  580542139596816) (nat_lit 35) (.node (.node .leaf (nat_lit 580542407966720) (nat_lit 99) .leaf)
  (nat_lit 580542408032256) (nat_lit 35) .leaf))) (nat_lit 580542676467712) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 580546434437120) (nat_lit 99) .leaf) (nat_lit
  580546434441216) (nat_lit 27) .leaf) (nat_lit 580550729408512) (nat_lit 27) (.node (.node .leaf
  (nat_lit 581641651093504) (nat_lit 98) .leaf) (nat_lit 582809882198016) (nat_lit 83) .leaf))
  (nat_lit 598134325510144) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 598134325514240)
  (nat_lit 91) .leaf) (nat_lit 598134325518336) (nat_lit 27) .leaf) (nat_lit 598134325575680)
  (nat_lit 91) (.node (.node .leaf (nat_lit 598134325579776) (nat_lit 91) .leaf) (nat_lit
  598134325641216) (nat_lit 35) .leaf))))) (nat_lit 598134594076672) (nat_lit 35) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 598138620485632) (nat_lit 27) .leaf) (nat_lit
  599302556614656) (nat_lit 91) (.node .leaf (nat_lit 844424930131968) (nat_lit 97) .leaf))
  (nat_lit 844424930132224) (nat_lit 98) (.node (.node .leaf (nat_lit 844424930136064) (nat_lit
  98) .leaf) (nat_lit 844424930197504) (nat_lit 98) .leaf)) (nat_lit 844424931180544) (nat_lit 98)
  (.node (.node (.node .leaf (nat_lit 844425198567424) (nat_lit 98) .leaf) (nat_lit
  844425198567680) (nat_lit 99) .leaf) (nat_lit 844425198632960) (nat_lit 99) (.node (.node .leaf
  (nat_lit 844425467003136) (nat_lit 59) .leaf) (nat_lit 844425467003392) (nat_lit 19) .leaf)))
  (nat_lit 844425467068416) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  844425467068672) (nat_lit 59) .leaf) (nat_lit 844425467133952) (nat_lit 35) .leaf) (nat_lit
  844429225099264) (nat_lit 98) (.node (.node .leaf (nat_lit 844429225103360) (nat_lit 99) .leaf)
  (nat_lit 844429226147840) (nat_lit 99) .leaf)) (nat_lit 844429493534720) (nat_lit 98) (.node
  (.node (.node .leaf (nat_lit 844429493534976) (nat_lit 99) .leaf) (nat_lit 844429493538816)
  (nat_lit 99) .leaf) (nat_lit 844429493539072) (nat_lit 99) (.node (.node .leaf (nat_lit
  844429493600256) (nat_lit 99) .leaf) (nat_lit 844429494583296) (nat_lit 99) .leaf)))) (nat_lit
  844429494648832) (nat_lit 99) (.node (.node (.node (.node (.node .leaf (nat_lit 844429761970432)
  (nat_lit 59) .leaf) (nat_lit 844429762035712) (nat_lit 59) (.node .leaf (nat_lit
  844433520070656) (nat_lit 67) .leaf)) (nat_lit 844433520074752) (nat_lit 27) (.node (.node .leaf
  (nat_lit 844433521115136) (nat_lit 67) .leaf) (nat_lit 844433521119232) (nat_lit 67) .leaf))
  (nat_lit 844433522163712) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 844433788502016)
  (nat_lit 66) .leaf) (nat_lit 844433788506112) (nat_lit 67) .leaf) (nat_lit 844433789550592)
  (nat_lit 67) (.node (.node .leaf (nat_lit 844434073714688) (nat_lit 59) .leaf) (nat_lit
  845524441759744) (nat_lit 98) .leaf))) (nat_lit 845524441760000) (nat_lit 99) (.node (.node
  (.node (.node .leaf (nat_lit 845524442808320) (nat_lit 99) .leaf) (nat_lit 845524710195200)
  (nat_lit 98) .leaf) (nat_lit 845524710195456) (nat_lit 99) (.node (.node .leaf (nat_lit
  845524710195712) (nat_lit 19) .leaf) (nat_lit 845524710260736) (nat_lit 99) .leaf)) (nat_lit
  845524711243776) (nat_lit 99) (.node (.node (.node .leaf (nat_lit 845524711309312) (nat_lit 99)
  .leaf) (nat_lit 845524978630912) (nat_lit 59) .leaf) (nat_lit 845524978631168) (nat_lit 19)
  (.node (.node .leaf (nat_lit 845524978696448) (nat_lit 59) .leaf) (nat_lit 845528736727040)
  (nat_lit 98) .leaf)))))) (nat_lit 845528736727296) (nat_lit 99) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 845528736731136) (nat_lit 99) .leaf) (nat_lit
  845528736731392) (nat_lit 99) (.node .leaf (nat_lit 845528737775616) (nat_lit 99) .leaf))
  (nat_lit 845528738824192) (nat_lit 43) (.node (.node .leaf (nat_lit 845529005162496) (nat_lit
  98) .leaf) (nat_lit 845529005162752) (nat_lit 99) .leaf)) (nat_lit 845529006211072) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 845529273598208) (nat_lit 59) .leaf) (nat_lit
  845533032742912) (nat_lit 67) .leaf) (nat_lit 845533032747008) (nat_lit 67) (.node (.node .leaf
  (nat_lit 845533033791488) (nat_lit 43) .leaf) (nat_lit 845533301178368) (nat_lit 67) .leaf)))
  (nat_lit 846623953387776) (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit
  846623953388032) (nat_lit 19) .leaf) (nat_lit 846623954436096) (nat_lit 83) .leaf) (nat_lit
  846623954436352) (nat_lit 83) (.node (.node .leaf (nat_lit 846623955484672) (nat_lit 43) .leaf)
  (nat_lit 846624221823232) (nat_lit 83) .leaf)) (nat_lit 846624221823488) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 846624222871808) (nat_lit 83) .leaf) (nat_lit 846624490258944)
  (nat_lit 19) .leaf) (nat_lit 846628249403392) (nat_lit 83) (.node (.node .leaf (nat_lit
  846628249403648) (nat_lit 83) .leaf) (nat_lit 846628250451968) (nat_lit 43) .leaf)))) (nat_lit
  846628517839104) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit 846632545419264)
  (nat_lit 43) .leaf) (nat_lit 862017116176384) (nat_lit 98) (.node .leaf (nat_lit
  862017116180480) (nat_lit 99) .leaf)) (nat_lit 862017116241920) (nat_lit 99) (.node (.node .leaf
  (nat_lit 862017384611840) (nat_lit 98) .leaf) (nat_lit 862017384612096) (nat_lit 99) .leaf))
  (nat_lit 862017384615936) (nat_lit 99) (.node (.node (.node .leaf (nat_lit 862017384616192)
  (nat_lit 99) .leaf) (nat_lit 862017384677376) (nat_lit 99) .leaf) (nat_lit 862017384742912)
  (nat_lit 35) (.node (.node .leaf (nat_lit 862017653112832) (nat_lit 59) .leaf) (nat_lit
  862017653113088) (nat_lit 59) .leaf))) (nat_lit 862017653178368) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 862021411143680) (nat_lit 98) .leaf) (nat_lit 862021411147776)
  (nat_lit 99) .leaf) (nat_lit 862021411151872) (nat_lit 27) (.node (.node .leaf (nat_lit
  862021411209216) (nat_lit 99) .leaf) (nat_lit 862021412192256) (nat_lit 99) .leaf)) (nat_lit
  862021412257792) (nat_lit 99) (.node (.node (.node .leaf (nat_lit 862021679579136) (nat_lit 98)
  .leaf) (nat_lit 862021679583232) (nat_lit 99) .leaf) (nat_lit 862021679644672) (nat_lit 99)
  (.node (.node .leaf (nat_lit 862021948080128) (nat_lit 59) .leaf) (nat_lit 862025706115072)
  (nat_lit 67) .leaf))))) (nat_lit 862025706119168) (nat_lit 27) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 862025707163648) (nat_lit 67) .leaf) (nat_lit 862025974550528)
  (nat_lit 67) (.node .leaf (nat_lit 863116627804160) (nat_lit 98) .leaf)) (nat_lit
  863116627804416) (nat_lit 99) (.node (.node .leaf (nat_lit 863116627808256) (nat_lit 99) .leaf)
  (nat_lit 863116627808512) (nat_lit 99) .leaf)) (nat_lit 863116627869696) (nat_lit 99) (.node
  (.node (.node .leaf (nat_lit 863116628852736) (nat_lit 99) .leaf) (nat_lit 863116628918272)
  (nat_lit 99) .leaf) (nat_lit 863116896239616) (nat_lit 98) (.node (.node .leaf (nat_lit
  863116896239872) (nat_lit 99) .leaf) (nat_lit 863116896305152) (nat_lit 99) .leaf))) (nat_lit
  863117164740864) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 863120922771456)
  (nat_lit 98) .leaf) (nat_lit 863120922775552) (nat_lit 99) .leaf) (nat_lit 863120923820032)
  (nat_lit 99) (.node (.node .leaf (nat_lit 863121191206912) (nat_lit 98) .leaf) (nat_lit
  863121191211264) (nat_lit 99) .leaf)) (nat_lit 863121192321024) (nat_lit 99) (.node (.node
  (.node .leaf (nat_lit 863121459708160) (nat_lit 59) .leaf) (nat_lit 863125218791424) (nat_lit
  67) .leaf) (nat_lit 863125487226880) (nat_lit 67) (.node (.node .leaf (nat_lit 864216139432192)
  (nat_lit 83) .leaf) (nat_lit 864216140480512) (nat_lit 83) .leaf)))) (nat_lit 864216407867648)
  (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit 864220435447808) (nat_lit 83)
  .leaf) (nat_lit 864220703883520) (nat_lit 83) .leaf) (nat_lit 879609302224896) (nat_lit 91)
  (.node (.node .leaf (nat_lit 879609302228992) (nat_lit 27) .leaf) (nat_lit 879609302286336)
  (nat_lit 91) .leaf)) (nat_lit 879609302290432) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  879609302351872) (nat_lit 35) .leaf) (nat_lit 879609570721792) (nat_lit 91) .leaf) (nat_lit
  879609570725888) (nat_lit 91) (.node (.node .leaf (nat_lit 879609570787328) (nat_lit 35) .leaf)
  (nat_lit 879609839222784) (nat_lit 35) .leaf))) (nat_lit 879613597192192) (nat_lit 91) (.node
  (.node (.node (.node .leaf (nat_lit 879613597196288) (nat_lit 27) .leaf) (nat_lit
  879613597257728) (nat_lit 91) .leaf) (nat_lit 879613865693184) (nat_lit 91) (.node (.node .leaf
  (nat_lit 879617892163584) (nat_lit 27) .leaf) (nat_lit 880708813848576) (nat_lit 90) .leaf))
  (nat_lit 880708813852672) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 880708813914112)
  (nat_lit 91) .leaf) (nat_lit 880709082349568) (nat_lit 91) .leaf) (nat_lit 880713108819968)
  (nat_lit 91) (.node (.node .leaf (nat_lit 880713377320960) (nat_lit 91) .leaf) (nat_lit
  881877044953088) (nat_lit 83) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ58 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  20282409603651670423947251286016) (nat_lit 48) .leaf) (nat_lit 20282409603651670423947251286017)
  (nat_lit 49) .leaf) (nat_lit 20282409603651670423947251286032) (nat_lit 49) (.node (.node .leaf
  (nat_lit 20282409603651670423947251286033) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423947251286272) (nat_lit 49) .leaf)) (nat_lit
  20282409603651670423947251286273) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251286274) (nat_lit 50) .leaf) (nat_lit 20282409603651670423947251286528)
  (nat_lit 49) .leaf) (nat_lit 20282409603651670423947251286529) (nat_lit 50) (.node (.node .leaf
  (nat_lit 20282409603651670423947251286530) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423947251290112) (nat_lit 49) .leaf))) (nat_lit
  20282409603651670423947251290113) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251290114) (nat_lit 50) .leaf) (nat_lit 20282409603651670423947251290370)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423947251294208) (nat_lit 49) (.node (.node .leaf
  (nat_lit 20282409603651670423947251294209) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423947251294210) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423947251351552) (nat_lit 49) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251351568) (nat_lit 50) .leaf) (nat_lit 20282409603651670423947252334592)
  (nat_lit 49) .leaf) (nat_lit 20282409603651670423947252334608) (nat_lit 50) (.node (.node .leaf
  (nat_lit 20282409603651670423947253383168) (nat_lit 49) .leaf) (nat_lit
  20282409603651670423947519721728) (nat_lit 50) .leaf)))) (nat_lit
  20282409603651670423947519721984) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947519721985) (nat_lit 50) .leaf) (nat_lit 20282409603651670423947519787264)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423951546257408) (nat_lit 50) (.node (.node .leaf
  (nat_lit 20282409603651670423951546261504) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423951547301888) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423951547305984) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  20282409603651670423951548350464) (nat_lit 50) .leaf) (nat_lit 20282409603651670425046762914048)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670425046762914304) (nat_lit 50) (.node (.node .leaf
  (nat_lit 20282409603651670425046762914305) (nat_lit 50) .leaf) (nat_lit
  20282409603651670425046763962368) (nat_lit 50) .leaf))) (nat_lit
  20282409603651670425046763962624) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670425046765010944) (nat_lit 50) .leaf) (nat_lit 20282409603651670425115482390528)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670441539437334528) (nat_lit 50) (.node (.node .leaf
  (nat_lit 20282409603651670441539437338624) (nat_lit 50) .leaf) (nat_lit
  20282409603651670441539437395968) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670441539437400064) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  20282409603651670441608156807168) (nat_lit 50) .leaf) (nat_lit 20282409603651670705422227996672)
  (nat_lit 49) .leaf) (nat_lit 20282409603651670705422227996689) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670705422227996928) (nat_lit 50) .leaf))))) (nat_lit
  20282409603651670705422227996929) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651670705422227997185) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705422228000768) (nat_lit 50) .leaf) (nat_lit 20282409603651670705422228000769)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670705422228001025) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670705422228001026) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705422228001282) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705422228004865) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422228005122)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705422228062208) (nat_lit 50) (.node (.node .leaf
  (nat_lit 20282409603651670705422228062224) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705422228127760) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670705422229045248) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670705422229045264) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422229110800)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705422230093840) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670705422496432384) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705422496432640) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705422496432641) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705422496497664) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422496497920)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705422496563200) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670705422496563216) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651670705426522968064) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670705426522972160) (nat_lit 51) .leaf) (nat_lit 20282409603651670705426522972161)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705426524012544) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670705426524016640) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705426525061120) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705426525061136) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705426808176640) (nat_lit 51) .leaf) (nat_lit 20282409603651670705430818988032)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705430820032512) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670705430835761152) (nat_lit 51) .leaf) (nat_lit
  20282409603651670706521739624704) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670706521739624960) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670706521739624961) (nat_lit 51) .leaf) (nat_lit 20282409603651670706521740673024)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670706521740673280) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670706521741721600) (nat_lit 51) .leaf) (nat_lit
  20282409603651670706521741721616) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670706522008060416) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670706526036688896) (nat_lit 51) .leaf) (nat_lit 20282409603651670707621252301312)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670707621253349632) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670707689971777792) (nat_lit 51) .leaf)))))) (nat_lit
  20282409603651670723014414045184) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 20282409603651670723014414049280) (nat_lit 51) .leaf) (nat_lit
  20282409603651670723014414049281) (nat_lit 51) .leaf) (nat_lit 20282409603651670723014414106624)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670723014414110720) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670723014414172160) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670723014414172176) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670723014682607616) (nat_lit 51) .leaf) (nat_lit 20282409603651670723018709016576)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670724182645145600) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670740606600159232) (nat_lit 51) .leaf) (nat_lit
  20282409603651670740606600220672) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670740675319631872) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670986897204711681) (nat_lit 51) .leaf) (nat_lit 20282409603651670986897205821456)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670986897473147393) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670986897473208576) (nat_lit 51) .leaf) (nat_lit
  20282409603651670986897474322448) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670986897741644288) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670986897741709568) (nat_lit 51) .leaf) (nat_lit 20282409603651670986901499683073)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670986901500727296) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670986901501837328) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651670986901768114432) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670986901769224192) (nat_lit 51) .leaf) (nat_lit 20282409603651670986902053388544)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670986905795698688) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670986905796743168) (nat_lit 51) .leaf) (nat_lit
  20282409603651670986906080907264) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670987996716339713) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670987996717383936) (nat_lit 51) .leaf) (nat_lit 20282409603651670987996718497808)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670987996984771072) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670987996985884928) (nat_lit 51) .leaf) (nat_lit
  20282409603651670987997253272064) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670988001012355328) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670988001013399552) (nat_lit 51) .leaf) (nat_lit 20282409603651670988001280786688)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670988005308370944) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670989096229011968) (nat_lit 51) .leaf) (nat_lit
  20282409603651670989096230060288) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670989096497447424) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670989100525027584) (nat_lit 51) .leaf) (nat_lit 20282409603651671004489390760193)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671004489390821376) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651671004489391931408) (nat_lit 51) .leaf))))) (nat_lit
  20282409603651671004489659257088) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651671004489659318272) (nat_lit 51) .leaf) (nat_lit
  20282409603651671004489927753984) (nat_lit 51) .leaf) (nat_lit 20282409603651671004493685727232)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651671004493686837248) (nat_lit 51) .leaf)
  (nat_lit 20282409603651671004493954224128) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671004497981743104) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651671005588902383872) (nat_lit 51) .leaf) (nat_lit 20282409603651671005588903493632)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671005589170880768) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651671005593198399488) (nat_lit 51) .leaf) (nat_lit
  20282409603651671005593466900736) (nat_lit 51) .leaf))) (nat_lit
  20282409603651671006757134532864) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651671022081576869888) (nat_lit 51) .leaf) (nat_lit 20282409603651671022081576931328)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671022081845366784) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651671022085871837184) (nat_lit 51) .leaf) (nat_lit
  20282409603651671023249807970304) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671287068443611392) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651671287068710998528) (nat_lit 51) .leaf) (nat_lit 20282409603651671287068712108288)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671287072738517248) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651671287072739627008) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651671287073023791360) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651671288167955173888) (nat_lit 51) .leaf) (nat_lit 20282409603651671288167956283648)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671288168223670784) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651671288172251189504) (nat_lit 51) .leaf) (nat_lit
  20282409603651671304660628611328) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671304660629721088) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651671304660897108224) (nat_lit 51) .leaf) (nat_lit 20282409603651671304664924626944)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671305828860760320) (nat_lit 51) (.node (.node .leaf
  (nat_lit 40564819207303341129369479291394) (nat_lit 51) .leaf) (nat_lit
  40564819207303341129369480401169) (nat_lit 51) .leaf))) (nat_lit
  40564819207303341129369747788289) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  40564819207303341130468991963649) (nat_lit 51) .leaf) (nat_lit 40564819207303341130473287979264)
  (nat_lit 51) .leaf) (nat_lit 40564819207303341146965961416704) (nat_lit 51) (.node (.node .leaf
  (nat_lit 40564819207303341148129897550080) (nat_lit 51) .leaf) (nat_lit
  40564819207303341429540718191105) (nat_lit 51) .leaf)) (nat_lit
  40564819207303341429540719300880) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  40564819207303341429545030983936) (nat_lit 51) .leaf) (nat_lit 40564819207303341430708950340096)
  (nat_lit 51) .leaf) (nat_lit 40564819207303341447201623777536) (nat_lit 51) (.node .leaf
  (nat_lit 40564819207303341729780693344768) (nat_lit 51) .leaf)))))))
theorem hP58 : tP58.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 16383) As58 tP58) =
  true :=
  by decide +kernel
theorem hQ58 : tQ58.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 143165576) (nat_lit
  80) Et58 tP58 tQ58) = true :=
  by decide +kernel
theorem class58 : PoleClass 3 6 A58 E58 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V58 (nat_lit 80) tP58 tQ58 p l :=
  poleClass_of_checks F58 (As := As58) (nz := (nat_lit 16383)) (Es := Es58)
    (Et := Et58) (C := C58) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP58 hQ58 (by decide +kernel)
theorem codes58 : codesOk 3 6 (nat_lit 63) A58 E58 tE58 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 58. -/
def tL58 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 1) .leaf) (nat_lit
  1118482) (nat_lit 1) (.node .leaf (nat_lit 1118483) (nat_lit 1) .leaf)) (nat_lit 1118497)
  (nat_lit 1) (.node (.node .leaf (nat_lit 1118498) (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit
  0) (.node .leaf (nat_lit 1118738) (nat_lit 1) .leaf))) (nat_lit 1118753) (nat_lit 1) (.node
  (.node (.node .leaf (nat_lit 1118993) (nat_lit 0) .leaf) (nat_lit 1122577) (nat_lit 0) (.node
  .leaf (nat_lit 1122578) (nat_lit 1) .leaf)) (nat_lit 1122593) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1122833) (nat_lit 0) .leaf) (nat_lit 1184017) (nat_lit 0) .leaf))) (nat_lit 1184018)
  (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 1184033) (nat_lit 1) .leaf) (nat_lit
  1184273) (nat_lit 0) (.node .leaf (nat_lit 1188113) (nat_lit 0) .leaf)) (nat_lit 1249553)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf) (nat_lit 2167058) (nat_lit
  1) .leaf)) (nat_lit 2167313) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2171153) (nat_lit
  0) .leaf) (nat_lit 2171409) (nat_lit 0) (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf))
  (nat_lit 17895697) (nat_lit 3) (.node (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf)
  (nat_lit 17895699) (nat_lit 2) .leaf)))) (nat_lit 17895713) (nat_lit 3) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17895714) (nat_lit 2) .leaf) (nat_lit 17895953) (nat_lit 3) (.node
  .leaf (nat_lit 17895954) (nat_lit 2) .leaf)) (nat_lit 17896209) (nat_lit 2) (.node (.node .leaf
  (nat_lit 17899793) (nat_lit 3) .leaf) (nat_lit 17900049) (nat_lit 0) .leaf)) (nat_lit 17961233)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17961234) (nat_lit 2) .leaf) (nat_lit 17961489)
  (nat_lit 1) (.node .leaf (nat_lit 17965329) (nat_lit 1) .leaf)) (nat_lit 18944273) (nat_lit 3)
  (.node (.node .leaf (nat_lit 18944529) (nat_lit 1) .leaf) (nat_lit 18948369) (nat_lit 1)
  .leaf))) (nat_lit 19009809) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 34672913)
  (nat_lit 3) .leaf) (nat_lit 34672914) (nat_lit 3) (.node .leaf (nat_lit 34672915) (nat_lit 3)
  .leaf)) (nat_lit 34672929) (nat_lit 3) (.node (.node .leaf (nat_lit 34672930) (nat_lit 3) .leaf)
  (nat_lit 34673170) (nat_lit 3) .leaf)) (nat_lit 34677009) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 34738449) (nat_lit 3) .leaf) (nat_lit 34738450) (nat_lit 3) (.node .leaf (nat_lit
  34742545) (nat_lit 3) .leaf)) (nat_lit 35721489) (nat_lit 3) (.node (.node .leaf (nat_lit
  35725585) (nat_lit 3) .leaf) (nat_lit 35787025) (nat_lit 3) .leaf)))))
theorem labs58 : tL58.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V58 (nat_lit 80) tP58 tQ58 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 58 with their checks. -/
noncomputable def cert58 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 63), A58, E58, tE58, tL58, _, class58, codes58, labs58⟩

/-- The orders for the states without numerators. -/
def tP59 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 3) (nat_lit 1)
  (.node (.node .leaf (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit
  4096) (nat_lit 25) (.node (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 4098)
  (nat_lit 2) .leaf) (nat_lit 4099) (nat_lit 2) (.node (.node .leaf (nat_lit 4112) (nat_lit 10)
  .leaf) (nat_lit 4128) (nat_lit 10) .leaf))) (nat_lit 4352) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 4608) (nat_lit 18) .leaf) (nat_lit 8193) (nat_lit 26) (.node .leaf
  (nat_lit 8194) (nat_lit 2) .leaf)) (nat_lit 8195) (nat_lit 2) (.node (.node .leaf (nat_lit 8208)
  (nat_lit 26) .leaf) (nat_lit 8209) (nat_lit 26) .leaf)) (nat_lit 8224) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 8448) (nat_lit 26) .leaf) (nat_lit 8449) (nat_lit 26) .leaf)
  (nat_lit 8704) (nat_lit 18) (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit
  65537) (nat_lit 2) .leaf)))) (nat_lit 65538) (nat_lit 2) (.node (.node (.node (.node (.node
  .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131073) (nat_lit 34) (.node .leaf (nat_lit
  1048576) (nat_lit 41) .leaf)) (nat_lit 16777216) (nat_lit 49) (.node (.node .leaf (nat_lit
  268435456) (nat_lit 57) .leaf) (nat_lit 268435457) (nat_lit 2) .leaf)) (nat_lit 268435458)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 268435459) (nat_lit 2) .leaf) (nat_lit
  268439555) (nat_lit 2) .leaf) (nat_lit 269484032) (nat_lit 42) (.node (.node .leaf (nat_lit
  285212672) (nat_lit 50) .leaf) (nat_lit 536870913) (nat_lit 58) .leaf))) (nat_lit 536870914)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 536870915) (nat_lit 2) .leaf) (nat_lit
  537919489) (nat_lit 58) .leaf) (nat_lit 553648129) (nat_lit 58) (.node (.node .leaf (nat_lit
  4294967296) (nat_lit 65) .leaf) (nat_lit 4294967312) (nat_lit 10) .leaf)) (nat_lit 4294967328)
  (nat_lit 10) (.node (.node (.node .leaf (nat_lit 4294971424) (nat_lit 10) .leaf) (nat_lit
  4295032832) (nat_lit 34) .leaf) (nat_lit 4295098368) (nat_lit 34) (.node (.node .leaf (nat_lit
  4296015872) (nat_lit 42) .leaf) (nat_lit 8589934608) (nat_lit 66) .leaf))))) (nat_lit
  8589934624) (nat_lit 10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 8590000128)
  (nat_lit 66) .leaf) (nat_lit 8590000144) (nat_lit 66) (.node .leaf (nat_lit 8590065664) (nat_lit
  34) .leaf)) (nat_lit 8590983168) (nat_lit 66) (.node (.node .leaf (nat_lit 68719476736) (nat_lit
  73) .leaf) (nat_lit 68719476992) (nat_lit 18) .leaf)) (nat_lit 68719477248) (nat_lit 18) (.node
  (.node (.node .leaf (nat_lit 68719481344) (nat_lit 18) .leaf) (nat_lit 68719542272) (nat_lit 34)
  .leaf) (nat_lit 68719607808) (nat_lit 34) (.node (.node .leaf (nat_lit 68736253952) (nat_lit 50)
  .leaf) (nat_lit 137438953728) (nat_lit 74) .leaf))) (nat_lit 137438953984) (nat_lit 18) (.node
  (.node (.node (.node .leaf (nat_lit 137439019008) (nat_lit 74) .leaf) (nat_lit 137439019264)
  (nat_lit 74) (.node .leaf (nat_lit 137439084544) (nat_lit 34) .leaf)) (nat_lit 137455730688)
  (nat_lit 74) (.node (.node .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf) (nat_lit
  1099511627777) (nat_lit 2) .leaf)) (nat_lit 1099511627778) (nat_lit 2) (.node (.node (.node
  .leaf (nat_lit 1099511627779) (nat_lit 2) .leaf) (nat_lit 1099511631872) (nat_lit 26) .leaf)
  (nat_lit 1099511631873) (nat_lit 3) (.node (.node .leaf (nat_lit 1099511631874) (nat_lit 3)
  .leaf) (nat_lit 1099511631875) (nat_lit 3) .leaf)))) (nat_lit 1099511635969) (nat_lit 27) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1099511635970) (nat_lit 3) .leaf) (nat_lit
  1099511635971) (nat_lit 3) (.node .leaf (nat_lit 1099511635984) (nat_lit 26) .leaf)) (nat_lit
  1099511635985) (nat_lit 27) (.node (.node .leaf (nat_lit 1099511636224) (nat_lit 26) .leaf)
  (nat_lit 1099511636225) (nat_lit 27) .leaf)) (nat_lit 1099511693312) (nat_lit 34) (.node (.node
  (.node .leaf (nat_lit 1099511693313) (nat_lit 3) .leaf) (nat_lit 1099511693314) (nat_lit 3)
  .leaf) (nat_lit 1099511758848) (nat_lit 34) (.node (.node .leaf (nat_lit 1099511758849) (nat_lit
  35) .leaf) (nat_lit 1099780063232) (nat_lit 58) .leaf))) (nat_lit 1099780063233) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 1099780063234) (nat_lit 3) .leaf) (nat_lit
  1099780063235) (nat_lit 3) .leaf) (nat_lit 1099780067330) (nat_lit 3) (.node (.node .leaf
  (nat_lit 1099780067331) (nat_lit 3) .leaf) (nat_lit 1099780071427) (nat_lit 3) .leaf)) (nat_lit
  1100048498689) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 1100048498690) (nat_lit 3)
  .leaf) (nat_lit 1100048498691) (nat_lit 3) .leaf) (nat_lit 1100048502787) (nat_lit 3) (.node
  (.node .leaf (nat_lit 1100049547265) (nat_lit 59) .leaf) (nat_lit 1100065275905) (nat_lit 59)
  .leaf)))))) (nat_lit 1103806595072) (nat_lit 66) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1103806599184) (nat_lit 11) .leaf) (nat_lit 1103806603296) (nat_lit 11)
  (.node .leaf (nat_lit 1103806660608) (nat_lit 35) .leaf)) (nat_lit 1103806726144) (nat_lit 35)
  (.node (.node .leaf (nat_lit 1104076079104) (nat_lit 43) .leaf) (nat_lit 1108101562384) (nat_lit
  66) .leaf)) (nat_lit 1108101566496) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  1108101627904) (nat_lit 67) .leaf) (nat_lit 1108101627920) (nat_lit 67) .leaf) (nat_lit
  1108101693440) (nat_lit 35) (.node (.node .leaf (nat_lit 1108102610944) (nat_lit 66) .leaf)
  (nat_lit 1168231104512) (nat_lit 74) .leaf))) (nat_lit 1168231108864) (nat_lit 19) (.node (.node
  (.node (.node .leaf (nat_lit 1168231113216) (nat_lit 19) .leaf) (nat_lit 1168231170048) (nat_lit
  35) (.node .leaf (nat_lit 1168231235584) (nat_lit 35) .leaf)) (nat_lit 1168516317184) (nat_lit
  51) (.node (.node .leaf (nat_lit 1172526202880) (nat_lit 35) .leaf) (nat_lit 1236950581504)
  (nat_lit 74) .leaf)) (nat_lit 1236950585856) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  1236950646784) (nat_lit 75) .leaf) (nat_lit 1236950647040) (nat_lit 75) .leaf) (nat_lit
  1236950712320) (nat_lit 35) (.node (.node .leaf (nat_lit 1236967358464) (nat_lit 74) .leaf)
  (nat_lit 2199023255553) (nat_lit 82) .leaf)))) (nat_lit 2199023255554) (nat_lit 2) (.node (.node
  (.node (.node (.node .leaf (nat_lit 2199023259648) (nat_lit 82) .leaf) (nat_lit 2199023259649)
  (nat_lit 83) (.node .leaf (nat_lit 2199023259650) (nat_lit 3) .leaf)) (nat_lit 2199023259651)
  (nat_lit 3) (.node (.node .leaf (nat_lit 2199023263745) (nat_lit 27) .leaf) (nat_lit
  2199023263746) (nat_lit 3) .leaf)) (nat_lit 2199023263747) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 2199023321088) (nat_lit 82) .leaf) (nat_lit 2199023321089) (nat_lit 83) .leaf)
  (nat_lit 2199023321090) (nat_lit 3) (.node (.node .leaf (nat_lit 2199023325185) (nat_lit 83)
  .leaf) (nat_lit 2199023325186) (nat_lit 3) .leaf))) (nat_lit 2199023386625) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 2199291691008) (nat_lit 82) .leaf) (nat_lit 2199291691009)
  (nat_lit 83) .leaf) (nat_lit 2199291691010) (nat_lit 3) (.node (.node .leaf (nat_lit
  2199291691011) (nat_lit 3) .leaf) (nat_lit 2199291695105) (nat_lit 83) .leaf)) (nat_lit
  2199291695106) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2199291695107) (nat_lit 3) .leaf)
  (nat_lit 2199291699202) (nat_lit 3) .leaf) (nat_lit 2199291699203) (nat_lit 3) (.node (.node
  .leaf (nat_lit 2199560126465) (nat_lit 59) .leaf) (nat_lit 2199560126466) (nat_lit 3) .leaf)))))
  (nat_lit 2199560126467) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  2199560130562) (nat_lit 3) .leaf) (nat_lit 2199560130563) (nat_lit 3) (.node .leaf (nat_lit
  2199560134659) (nat_lit 3) .leaf)) (nat_lit 2203318222848) (nat_lit 82) (.node (.node .leaf
  (nat_lit 2203318226944) (nat_lit 82) .leaf) (nat_lit 2203318226945) (nat_lit 83) .leaf))
  (nat_lit 2203318231056) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 2203318231057) (nat_lit
  27) .leaf) (nat_lit 2203318288384) (nat_lit 83) .leaf) (nat_lit 2203318288385) (nat_lit 83)
  (.node (.node .leaf (nat_lit 2203318292480) (nat_lit 83) .leaf) (nat_lit 2203318292481) (nat_lit
  83) .leaf))) (nat_lit 2203318353920) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  2203318353921) (nat_lit 35) .leaf) (nat_lit 2203586658304) (nat_lit 82) (.node .leaf (nat_lit
  2203586658305) (nat_lit 83) .leaf)) (nat_lit 2203586662401) (nat_lit 83) (.node (.node .leaf
  (nat_lit 2203856142337) (nat_lit 59) .leaf) (nat_lit 2207613194256) (nat_lit 67) .leaf))
  (nat_lit 2207613198368) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 2207613255680) (nat_lit
  67) .leaf) (nat_lit 2207613259792) (nat_lit 67) .leaf) (nat_lit 2207613321216) (nat_lit 35)
  (.node (.node .leaf (nat_lit 2207882674176) (nat_lit 67) .leaf) (nat_lit 2267742732288) (nat_lit
  82) .leaf)))) (nat_lit 2267742736384) (nat_lit 82) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2267742736385) (nat_lit 83) .leaf) (nat_lit 2267742740736) (nat_lit 27) (.node .leaf
  (nat_lit 2267742740737) (nat_lit 27) .leaf)) (nat_lit 2267742797824) (nat_lit 83) (.node (.node
  .leaf (nat_lit 2267742797825) (nat_lit 83) .leaf) (nat_lit 2267742801920) (nat_lit 83) .leaf))
  (nat_lit 2267742801921) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 2267742863360) (nat_lit
  35) .leaf) (nat_lit 2267742863361) (nat_lit 35) .leaf) (nat_lit 2268011167744) (nat_lit 82)
  (.node (.node .leaf (nat_lit 2268011167745) (nat_lit 83) .leaf) (nat_lit 2268011171841) (nat_lit
  83) .leaf))) (nat_lit 2268296380417) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2272037765120) (nat_lit 83) .leaf) (nat_lit 2272037769216) (nat_lit 83) .leaf) (nat_lit
  2272037830656) (nat_lit 35) (.node (.node .leaf (nat_lit 2276332797952) (nat_lit 35) .leaf)
  (nat_lit 2336462213376) (nat_lit 75) .leaf)) (nat_lit 2336462217728) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 2336462274560) (nat_lit 75) .leaf) (nat_lit 2336462278912) (nat_lit 75)
  .leaf) (nat_lit 2336462340096) (nat_lit 35) (.node (.node .leaf (nat_lit 2336747421696) (nat_lit
  75) .leaf) (nat_lit 2340757307392) (nat_lit 35) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ59 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  79228162514264337593543950336) (nat_lit 48) .leaf) (nat_lit 79228162514264337593543950337)
  (nat_lit 49) .leaf) (nat_lit 79228162514264337593543950338) (nat_lit 49) (.node .leaf (nat_lit
  79228162514264337593543950339) (nat_lit 49) .leaf)) (nat_lit 79228162514264337593543954433)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337593543954434) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337593543954435) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264337593543954448) (nat_lit 50) .leaf))) (nat_lit 79228162514264337593543954449)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 79228162514264337593543954688) (nat_lit 50)
  .leaf) (nat_lit 79228162514264337593543954689) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264337593543958531) (nat_lit 50) .leaf)) (nat_lit 79228162514264337593543958546)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337593543958561) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337593543958786) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264337593543958801) (nat_lit 50) .leaf)))) (nat_lit 79228162514264337593543958802)
  (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit 79228162514264337593543959041)
  (nat_lit 50) .leaf) (nat_lit 79228162514264337593544015872) (nat_lit 49) .leaf) (nat_lit
  79228162514264337593544015873) (nat_lit 49) (.node .leaf (nat_lit 79228162514264337593544015874)
  (nat_lit 50) .leaf)) (nat_lit 79228162514264337593544081408) (nat_lit 49) (.node (.node .leaf
  (nat_lit 79228162514264337593544081409) (nat_lit 50) .leaf) (nat_lit
  79228162514264337593812385793) (nat_lit 50) (.node .leaf (nat_lit 79228162514264337593812385794)
  (nat_lit 50) .leaf))) (nat_lit 79228162514264337593812385795) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 79228162514264337593812389891) (nat_lit 50) .leaf) (nat_lit
  79228162514264337593813434369) (nat_lit 50) (.node .leaf (nat_lit 79228162514264337593829163009)
  (nat_lit 50) .leaf)) (nat_lit 79228162514264337597838917648) (nat_lit 50) (.node (.node .leaf
  (nat_lit 79228162514264337597838921760) (nat_lit 50) .leaf) (nat_lit
  79228162514264337597838983168) (nat_lit 50) (.node .leaf (nat_lit 79228162514264337597838983184)
  (nat_lit 50) .leaf))))) (nat_lit 79228162514264337597839048704) (nat_lit 50) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 79228162514264337597839966208) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337662263427328) (nat_lit 50) .leaf) (nat_lit
  79228162514264337662263431680) (nat_lit 50) (.node .leaf (nat_lit 79228162514264337662263492608)
  (nat_lit 50) .leaf)) (nat_lit 79228162514264337662263492864) (nat_lit 50) (.node (.node .leaf
  (nat_lit 79228162514264337662263558144) (nat_lit 50) .leaf) (nat_lit
  79228162514264337662280204288) (nat_lit 50) (.node .leaf (nat_lit 79228162514264338693055582209)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264338693055582210) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338693055582211) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693055586307) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693055586322)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693055586562) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338693055586577) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693055586578) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693055643649)
  (nat_lit 50) .leaf)))) (nat_lit 79228162514264338693055643650) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264338693055643651) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693055647745) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693055647746)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693055647747) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338693055709185) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693055709186) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693324013569)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264338693324013570) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338693324013571) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693324017666) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693324017667)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693324021763) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338693592449027) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693592453123) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693593497602)
  (nat_lit 51) .leaf)))))) (nat_lit 79228162514264338693609226242) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 79228162514264338697350549521) (nat_lit 51)
  .leaf) (nat_lit 79228162514264338697350553633) (nat_lit 51) .leaf) (nat_lit
  79228162514264338697350610944) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338697350610945)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338697350615056) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338697350615057) (nat_lit 51) .leaf) (nat_lit
  79228162514264338697350676480) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338697350676481)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264338697620029441) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338701645582368) (nat_lit 51) .leaf) (nat_lit
  79228162514264338701645643792) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338701646626832)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338761775059201) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338761775063553) (nat_lit 51) .leaf) (nat_lit
  79228162514264338761775120384) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338761775120385)
  (nat_lit 51) .leaf)))) (nat_lit 79228162514264338761775124736) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 79228162514264338761775124737) (nat_lit 51) .leaf) (nat_lit
  79228162514264338761775185920) (nat_lit 51) .leaf) (nat_lit 79228162514264338761775185921)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338762060267521) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338766070153216) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338830494601728) (nat_lit 51) .leaf) (nat_lit 79228162514264338830494662912)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338830511374592) (nat_lit 51) .leaf))) (nat_lit
  79228162514264339792567279619) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264339792835649539) (nat_lit 51) .leaf) (nat_lit 79228162514264339792835710979)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339793104080899) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339793104084995) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264339796862246930) (nat_lit 51) .leaf) (nat_lit 79228162514264339796862308354)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339797130616850) (nat_lit 51) .leaf)))))
  (nat_lit 79228162514264339797130678274) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 79228162514264339797400096770) (nat_lit 51) .leaf) (nat_lit
  79228162514264339801157214241) (nat_lit 51) .leaf) (nat_lit 79228162514264339801157275665)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339801426694161) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339861286756610) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264339861286817794) (nat_lit 51) .leaf) (nat_lit 79228162514264339861555126530)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339861555187714) (nat_lit 51) .leaf))) (nat_lit
  79228162514264339861840334850) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264339865581723921) (nat_lit 51) .leaf) (nat_lit 79228162514264339865581785089)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339865850155009) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339865850159378) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264339869876752400) (nat_lit 51) .leaf) (nat_lit 79228162514264339930006233601)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339930006294785) (nat_lit 51) .leaf))))
  (nat_lit 79228162514264339930291441921) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  79228162514264339934301262080) (nat_lit 51) .leaf) (nat_lit 158456325028528676286599602451)
  (nat_lit 51) (.node .leaf (nat_lit 158456325028528676286867972371) (nat_lit 51) .leaf)) (nat_lit
  158456325028528676286868033539) (nat_lit 51) (.node (.node .leaf (nat_lit
  158456325028528676290894569762) (nat_lit 51) .leaf) (nat_lit 158456325028528676290894630930)
  (nat_lit 51) (.node .leaf (nat_lit 158456325028528676291164049426) (nat_lit 51) .leaf)))
  (nat_lit 158456325028528676355319079442) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  158456325028528676355319140610) (nat_lit 51) .leaf) (nat_lit 158456325028528676355604287746)
  (nat_lit 51) (.node .leaf (nat_lit 158456325028528676359614107921) (nat_lit 51) .leaf)) (nat_lit
  158456325028528677459394175251) (nat_lit 51) (.node (.node .leaf (nat_lit
  158456325028528677459680370963) (nat_lit 51) .leaf) (nat_lit 158456325028528677463690191138)
  (nat_lit 51) (.node .leaf (nat_lit 158456325028528677528130429458) (nat_lit 51) .leaf)))))))
theorem hP59 : tP59.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As59 tP59) = true
  :=
  by decide +kernel
theorem hQ59 : tQ59.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et59 tP59 tQ59) = true :=
  by decide +kernel
theorem class59 : PoleClass 3 6 A59 E59 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V59 (nat_lit 72) tP59 tQ59 p l :=
  poleClass_of_checks F59 (As := As59) (nz := (nat_lit 4095)) (Es := Es59)
    (Et := Et59) (C := C59) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP59 hQ59 (by decide +kernel)
theorem codes59 : codesOk 3 6 (nat_lit 66) A59 E59 tE59 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 59. -/
def tL59 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 2) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118497) (nat_lit 2) .leaf)) (nat_lit 1118498) (nat_lit 2) (.node (.node .leaf (nat_lit 1118513)
  (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 1) (.node .leaf (nat_lit 1118738) (nat_lit 1)
  .leaf))) (nat_lit 1118753) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 1118993)
  (nat_lit 1) .leaf) (nat_lit 1122577) (nat_lit 1) .leaf) (nat_lit 1122578) (nat_lit 1) (.node
  .leaf (nat_lit 1122593) (nat_lit 1) .leaf)) (nat_lit 1122833) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1126673) (nat_lit 1) .leaf) (nat_lit 1184017) (nat_lit 0) (.node .leaf (nat_lit
  1184018) (nat_lit 0) .leaf)))) (nat_lit 1184033) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1184273) (nat_lit 0) .leaf) (nat_lit 1188113) (nat_lit 0) .leaf) (nat_lit
  1249553) (nat_lit 0) (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf)) (nat_lit 2167058)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2167073) (nat_lit 0) .leaf) (nat_lit 2167313) (nat_lit
  0) (.node .leaf (nat_lit 2167314) (nat_lit 0) .leaf))) (nat_lit 2171153) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf) (nat_lit 2232594) (nat_lit 0) (.node
  .leaf (nat_lit 3215633) (nat_lit 0) .leaf)) (nat_lit 3215634) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) (.node .leaf (nat_lit
  17895699) (nat_lit 2) .leaf))))) (nat_lit 17895713) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 17895714) (nat_lit 2) .leaf) (nat_lit 17895729) (nat_lit 2) .leaf)
  (nat_lit 17895953) (nat_lit 3) (.node .leaf (nat_lit 17895954) (nat_lit 2) .leaf)) (nat_lit
  17895969) (nat_lit 2) (.node (.node .leaf (nat_lit 17896209) (nat_lit 2) .leaf) (nat_lit
  17899793) (nat_lit 3) (.node .leaf (nat_lit 17899794) (nat_lit 2) .leaf))) (nat_lit 17899809)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 17900049) (nat_lit 1) .leaf) (nat_lit
  17961233) (nat_lit 3) .leaf) (nat_lit 17961234) (nat_lit 2) (.node .leaf (nat_lit 17961249)
  (nat_lit 2) .leaf)) (nat_lit 17961489) (nat_lit 1) (.node (.node .leaf (nat_lit 17965329)
  (nat_lit 1) .leaf) (nat_lit 18944273) (nat_lit 3) (.node .leaf (nat_lit 18944289) (nat_lit 2)
  .leaf)))) (nat_lit 18944529) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit
  18948369) (nat_lit 1) .leaf) (nat_lit 19009809) (nat_lit 1) .leaf) (nat_lit 34673169) (nat_lit
  3) (.node .leaf (nat_lit 34673185) (nat_lit 3) .leaf)) (nat_lit 34677009) (nat_lit 3) (.node
  (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf) (nat_lit 34677265) (nat_lit 3) (.node .leaf
  (nat_lit 34738449) (nat_lit 3) .leaf))) (nat_lit 34738465) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 34738705) (nat_lit 3) .leaf) (nat_lit 34742545) (nat_lit 3) (.node .leaf (nat_lit
  35721489) (nat_lit 3) .leaf)) (nat_lit 35721505) (nat_lit 3) (.node (.node .leaf (nat_lit
  35721745) (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) (.node .leaf (nat_lit 35787025)
  (nat_lit 3) .leaf))))))
theorem labs59 : tL59.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V59 (nat_lit 72) tP59 tQ59 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 59 with their checks. -/
noncomputable def cert59 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 66), A59, E59, tE59, tL59, _, class59, codes59, labs59⟩

end QED.FourLoop.SetThree.Num.PoleAll
