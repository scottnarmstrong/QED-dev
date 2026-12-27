/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone23
public import QED.FourLoop.SetThree.Num.PoleAll.Cone24

/-!
# Classes of faces: tables of the pole orders

For the classes 56 to 57 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP56 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17)
  (nat_lit 2) (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10)
  .leaf)) (nat_lit 34) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf)
  (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 274) (nat_lit 2) (.node (.node .leaf (nat_lit 512)
  (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) .leaf))) (nat_lit 514) (nat_lit 2) (.node (.node
  (.node (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097) (nat_lit 2) (.node .leaf
  (nat_lit 4112) (nat_lit 10) .leaf)) (nat_lit 4113) (nat_lit 3) (.node (.node .leaf (nat_lit
  4114) (nat_lit 3) .leaf) (nat_lit 4128) (nat_lit 10) .leaf)) (nat_lit 4129) (nat_lit 11) (.node
  (.node (.node .leaf (nat_lit 4130) (nat_lit 3) .leaf) (nat_lit 4352) (nat_lit 18) .leaf)
  (nat_lit 4353) (nat_lit 3) (.node (.node .leaf (nat_lit 4354) (nat_lit 3) .leaf) (nat_lit 4370)
  (nat_lit 3) .leaf)))) (nat_lit 4609) (nat_lit 19) (.node (.node (.node (.node (.node .leaf
  (nat_lit 4610) (nat_lit 3) .leaf) (nat_lit 8193) (nat_lit 26) (.node .leaf (nat_lit 8194)
  (nat_lit 2) .leaf)) (nat_lit 8208) (nat_lit 26) (.node (.node .leaf (nat_lit 8209) (nat_lit 27)
  .leaf) (nat_lit 8210) (nat_lit 3) .leaf)) (nat_lit 8225) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 8226) (nat_lit 3) .leaf) (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65552) (nat_lit
  10) (.node (.node .leaf (nat_lit 65568) (nat_lit 10) .leaf) (nat_lit 131072) (nat_lit 33)
  .leaf))) (nat_lit 131088) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 131104)
  (nat_lit 10) .leaf) (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048832) (nat_lit 18) (.node
  (.node .leaf (nat_lit 1049088) (nat_lit 18) .leaf) (nat_lit 2097152) (nat_lit 41) .leaf))
  (nat_lit 2097408) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf)
  (nat_lit 33554432) (nat_lit 49) .leaf) (nat_lit 268435456) (nat_lit 57) (.node (.node .leaf
  (nat_lit 268435472) (nat_lit 10) .leaf) (nat_lit 269484032) (nat_lit 42) .leaf))))) (nat_lit
  270532608) (nat_lit 42) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 270532864)
  (nat_lit 42) .leaf) (nat_lit 285212672) (nat_lit 50) (.node .leaf (nat_lit 301989888) (nat_lit
  50) .leaf)) (nat_lit 536870912) (nat_lit 57) (.node (.node .leaf (nat_lit 537919488) (nat_lit
  58) .leaf) (nat_lit 538968064) (nat_lit 42) .leaf)) (nat_lit 553648128) (nat_lit 58) (.node
  (.node (.node .leaf (nat_lit 554696704) (nat_lit 58) .leaf) (nat_lit 570425344) (nat_lit 50)
  .leaf) (nat_lit 4294967296) (nat_lit 65) (.node (.node .leaf (nat_lit 4294967552) (nat_lit 18)
  .leaf) (nat_lit 4295032832) (nat_lit 34) .leaf))) (nat_lit 4295098368) (nat_lit 34) (.node
  (.node (.node (.node .leaf (nat_lit 4295098384) (nat_lit 34) .leaf) (nat_lit 4311744512)
  (nat_lit 50) (.node .leaf (nat_lit 4328521728) (nat_lit 50) .leaf)) (nat_lit 8589934592)
  (nat_lit 65) (.node (.node .leaf (nat_lit 8590000128) (nat_lit 66) .leaf) (nat_lit 8590065664)
  (nat_lit 34) .leaf)) (nat_lit 8606711808) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  8606777344) (nat_lit 66) .leaf) (nat_lit 8623489024) (nat_lit 50) .leaf) (nat_lit 68719476736)
  (nat_lit 73) (.node (.node .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf) (nat_lit
  1099511631872) (nat_lit 26) .leaf)))) (nat_lit 1099511635968) (nat_lit 26) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1099511635969) (nat_lit 26) .leaf) (nat_lit 1099511635984) (nat_lit
  26) (.node .leaf (nat_lit 1099511635985) (nat_lit 27) .leaf)) (nat_lit 1099511636224) (nat_lit
  26) (.node (.node .leaf (nat_lit 1099528404992) (nat_lit 50) .leaf) (nat_lit 1099545182208)
  (nat_lit 50) .leaf)) (nat_lit 1168231104512) (nat_lit 74) (.node (.node (.node .leaf (nat_lit
  2199023259648) (nat_lit 82) .leaf) (nat_lit 2199023263744) (nat_lit 26) .leaf) (nat_lit
  2199040032768) (nat_lit 82) (.node (.node .leaf (nat_lit 2199040036864) (nat_lit 82) .leaf)
  (nat_lit 2199056809984) (nat_lit 50) .leaf))) (nat_lit 2267742732288) (nat_lit 82) (.node (.node
  (.node (.node .leaf (nat_lit 17592186044416) (nat_lit 89) .leaf) (nat_lit 17592186109952)
  (nat_lit 34) .leaf) (nat_lit 17592186175488) (nat_lit 34) (.node (.node .leaf (nat_lit
  17592186175504) (nat_lit 34) .leaf) (nat_lit 17592187092992) (nat_lit 42) .leaf)) (nat_lit
  17592188141568) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 17592188141824) (nat_lit 42)
  .leaf) (nat_lit 17660905521152) (nat_lit 74) .leaf) (nat_lit 35184372154368) (nat_lit 90) (.node
  (.node .leaf (nat_lit 35184372219904) (nat_lit 34) .leaf) (nat_lit 35184373137408) (nat_lit 90)
  .leaf)))))) (nat_lit 35184373202944) (nat_lit 90) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 35184374185984) (nat_lit 42) .leaf) (nat_lit 35253091565568) (nat_lit 90)
  (.node .leaf (nat_lit 281474976710656) (nat_lit 97) .leaf)) (nat_lit 281474976710672) (nat_lit
  10) (.node (.node .leaf (nat_lit 281474976710688) (nat_lit 10) .leaf) (nat_lit 281474976710912)
  (nat_lit 18) .leaf)) (nat_lit 281474976714752) (nat_lit 26) (.node (.node (.node .leaf (nat_lit
  281474976714768) (nat_lit 11) .leaf) (nat_lit 281474976714784) (nat_lit 11) .leaf) (nat_lit
  281474976715008) (nat_lit 19) (.node (.node .leaf (nat_lit 281474976718848) (nat_lit 26) .leaf)
  (nat_lit 281474976718864) (nat_lit 27) .leaf))) (nat_lit 281474976718865) (nat_lit 27) (.node
  (.node (.node (.node .leaf (nat_lit 281474976718880) (nat_lit 11) .leaf) (nat_lit
  281474976718881) (nat_lit 11) (.node .leaf (nat_lit 281474976718882) (nat_lit 3) .leaf))
  (nat_lit 281474976719104) (nat_lit 27) (.node (.node .leaf (nat_lit 281474976776192) (nat_lit
  34) .leaf) (nat_lit 281474976776208) (nat_lit 11) .leaf)) (nat_lit 281474976776224) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 281474976780320) (nat_lit 11) .leaf) (nat_lit
  281474976841728) (nat_lit 34) .leaf) (nat_lit 281474976841744) (nat_lit 35) (.node (.node .leaf
  (nat_lit 281474976841760) (nat_lit 11) .leaf) (nat_lit 281474977759232) (nat_lit 42) .leaf))))
  (nat_lit 281474977759488) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  281474978807808) (nat_lit 42) .leaf) (nat_lit 281474978808064) (nat_lit 43) (.node .leaf
  (nat_lit 281474993487872) (nat_lit 50) .leaf)) (nat_lit 281475010265088) (nat_lit 50) (.node
  (.node .leaf (nat_lit 281475245146112) (nat_lit 58) .leaf) (nat_lit 281475245146128) (nat_lit
  11) .leaf)) (nat_lit 281475246194688) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  281475247243264) (nat_lit 43) .leaf) (nat_lit 281475247243520) (nat_lit 43) .leaf) (nat_lit
  281475261923328) (nat_lit 51) (.node (.node .leaf (nat_lit 281475278700544) (nat_lit 51) .leaf)
  (nat_lit 281475513581568) (nat_lit 58) .leaf))) (nat_lit 281475514630144) (nat_lit 59) (.node
  (.node (.node (.node .leaf (nat_lit 281475515678720) (nat_lit 43) .leaf) (nat_lit
  281475530358784) (nat_lit 59) .leaf) (nat_lit 281475531407360) (nat_lit 59) (.node (.node .leaf
  (nat_lit 281475547136000) (nat_lit 51) .leaf) (nat_lit 281479271677952) (nat_lit 66) .leaf))
  (nat_lit 281479271678208) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 281479271743488)
  (nat_lit 35) .leaf) (nat_lit 281479271809024) (nat_lit 35) .leaf) (nat_lit 281479271809040)
  (nat_lit 35) (.node (.node .leaf (nat_lit 281479288455168) (nat_lit 51) .leaf) (nat_lit
  281479305232384) (nat_lit 51) .leaf))))) (nat_lit 281479573667840) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 281483566645248) (nat_lit 66) .leaf) (nat_lit
  281483566710784) (nat_lit 67) (.node .leaf (nat_lit 281483566776320) (nat_lit 35) .leaf))
  (nat_lit 281483583422464) (nat_lit 67) (.node (.node .leaf (nat_lit 281483583488000) (nat_lit
  67) .leaf) (nat_lit 281483600199680) (nat_lit 51) .leaf)) (nat_lit 282574488338432) (nat_lit 82)
  (.node (.node (.node .leaf (nat_lit 282574488342528) (nat_lit 27) .leaf) (nat_lit
  282574488346624) (nat_lit 27) .leaf) (nat_lit 282574488346640) (nat_lit 27) (.node (.node .leaf
  (nat_lit 282574488346880) (nat_lit 27) .leaf) (nat_lit 282574505115648) (nat_lit 51) .leaf)))
  (nat_lit 282574521892864) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  282574790328320) (nat_lit 51) .leaf) (nat_lit 282578816860160) (nat_lit 51) (.node .leaf
  (nat_lit 283673999970304) (nat_lit 83) .leaf)) (nat_lit 283673999974400) (nat_lit 27) (.node
  (.node .leaf (nat_lit 283674016743424) (nat_lit 83) .leaf) (nat_lit 283674016747520) (nat_lit
  83) .leaf)) (nat_lit 283674033520640) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  283742719442944) (nat_lit 82) .leaf) (nat_lit 299067162755072) (nat_lit 90) .leaf) (nat_lit
  299067162820608) (nat_lit 35) (.node (.node .leaf (nat_lit 299067162886144) (nat_lit 35) .leaf)
  (nat_lit 299067162886160) (nat_lit 35) .leaf)))) (nat_lit 299067163803648) (nat_lit 43) (.node
  (.node (.node (.node (.node .leaf (nat_lit 299067164852224) (nat_lit 43) .leaf) (nat_lit
  299067164852480) (nat_lit 43) (.node .leaf (nat_lit 299067433287680) (nat_lit 43) .leaf))
  (nat_lit 299071457853440) (nat_lit 35) (.node (.node .leaf (nat_lit 300235393859584) (nat_lit
  75) .leaf) (nat_lit 316659348865024) (nat_lit 91) .leaf)) (nat_lit 316659348930560) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 316659349848064) (nat_lit 91) .leaf) (nat_lit
  316659349913600) (nat_lit 91) .leaf) (nat_lit 316659350896640) (nat_lit 43) (.node (.node .leaf
  (nat_lit 316728068276224) (nat_lit 90) .leaf) (nat_lit 562949953421312) (nat_lit 97) .leaf)))
  (nat_lit 562949953425408) (nat_lit 98) (.node (.node (.node (.node .leaf (nat_lit
  562949953425424) (nat_lit 99) .leaf) (nat_lit 562949953425664) (nat_lit 99) .leaf) (nat_lit
  562949953429504) (nat_lit 26) (.node (.node .leaf (nat_lit 562949953429520) (nat_lit 27) .leaf)
  (nat_lit 562949953429760) (nat_lit 27) .leaf)) (nat_lit 562949953486848) (nat_lit 98) (.node
  (.node (.node .leaf (nat_lit 562949953486864) (nat_lit 99) .leaf) (nat_lit 562949953490960)
  (nat_lit 99) .leaf) (nat_lit 562949953552400) (nat_lit 35) (.node (.node .leaf (nat_lit
  562949954469888) (nat_lit 98) .leaf) (nat_lit 562949954470144) (nat_lit 99) .leaf)))))))
  (nat_lit 562949954474240) (nat_lit 99) (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 562949955518720) (nat_lit 43) .leaf) (nat_lit 562949970198528) (nat_lit 98)
  (.node .leaf (nat_lit 562950221856768) (nat_lit 98) .leaf)) (nat_lit 562950221856784) (nat_lit
  99) (.node (.node .leaf (nat_lit 562950222905344) (nat_lit 99) .leaf) (nat_lit 562950223953920)
  (nat_lit 43) .leaf)) (nat_lit 562950223954176) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  562950238633984) (nat_lit 99) .leaf) (nat_lit 562950490292224) (nat_lit 58) .leaf) (nat_lit
  562950491340800) (nat_lit 59) (.node (.node .leaf (nat_lit 562950492389376) (nat_lit 43) .leaf)
  (nat_lit 562950507069440) (nat_lit 59) .leaf))) (nat_lit 562950508118016) (nat_lit 59) (.node
  (.node (.node (.node .leaf (nat_lit 562950523846656) (nat_lit 51) .leaf) (nat_lit
  562954248388608) (nat_lit 98) (.node .leaf (nat_lit 562954248388864) (nat_lit 99) .leaf))
  (nat_lit 562954248454144) (nat_lit 99) (.node (.node .leaf (nat_lit 562954248519680) (nat_lit
  35) .leaf) (nat_lit 562954248519696) (nat_lit 35) .leaf)) (nat_lit 562954265165824) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 562954533601280) (nat_lit 99) .leaf) (nat_lit
  562954550378496) (nat_lit 51) .leaf) (nat_lit 562954818813952) (nat_lit 51) (.node (.node .leaf
  (nat_lit 562958543355904) (nat_lit 66) .leaf) (nat_lit 562958543421440) (nat_lit 67) .leaf))))
  (nat_lit 562958543486976) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  562958560133120) (nat_lit 67) .leaf) (nat_lit 562958560198656) (nat_lit 67) (.node .leaf
  (nat_lit 562958576910336) (nat_lit 51) .leaf)) (nat_lit 562958845345792) (nat_lit 51) (.node
  (.node .leaf (nat_lit 564049465049088) (nat_lit 98) .leaf) (nat_lit 564049465053184) (nat_lit
  99) .leaf)) (nat_lit 564049465057280) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  564049465057296) (nat_lit 27) .leaf) (nat_lit 564049465057536) (nat_lit 27) .leaf) (nat_lit
  564049481826304) (nat_lit 99) (.node (.node .leaf (nat_lit 564049750261760) (nat_lit 99) .leaf)
  (nat_lit 564049767038976) (nat_lit 51) .leaf))) (nat_lit 564050035474432) (nat_lit 51) (.node
  (.node (.node (.node .leaf (nat_lit 564053776793600) (nat_lit 99) .leaf) (nat_lit
  564053793570816) (nat_lit 51) .leaf) (nat_lit 564058088538112) (nat_lit 51) (.node (.node .leaf
  (nat_lit 565148976680960) (nat_lit 83) .leaf) (nat_lit 565148976685056) (nat_lit 27) .leaf))
  (nat_lit 565148993454080) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 565148993458176)
  (nat_lit 83) .leaf) (nat_lit 565149010231296) (nat_lit 51) .leaf) (nat_lit 565149278666752)
  (nat_lit 51) (.node (.node .leaf (nat_lit 565153305198592) (nat_lit 51) .leaf) (nat_lit
  580542139465728) (nat_lit 98) .leaf))))) (nat_lit 580542139531264) (nat_lit 99) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 580542139596800) (nat_lit 35) .leaf) (nat_lit
  580542139596816) (nat_lit 35) (.node .leaf (nat_lit 580542140514304) (nat_lit 99) .leaf))
  (nat_lit 580542141562880) (nat_lit 43) (.node (.node .leaf (nat_lit 580542141563136) (nat_lit
  43) .leaf) (nat_lit 580542408949760) (nat_lit 99) .leaf)) (nat_lit 580542409998336) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 580542678433792) (nat_lit 43) .leaf) (nat_lit
  580546434498560) (nat_lit 99) .leaf) (nat_lit 580546434564096) (nat_lit 35) (.node (.node .leaf
  (nat_lit 580550729531392) (nat_lit 35) .leaf) (nat_lit 581641651093504) (nat_lit 98) .leaf)))
  (nat_lit 582809882198016) (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit
  598134325510144) (nat_lit 90) .leaf) (nat_lit 598134325575680) (nat_lit 91) (.node .leaf
  (nat_lit 598134325641216) (nat_lit 35) .leaf)) (nat_lit 598134326558720) (nat_lit 91) (.node
  (.node .leaf (nat_lit 598134326624256) (nat_lit 91) .leaf) (nat_lit 598134327607296) (nat_lit
  43) .leaf)) (nat_lit 598134596042752) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  598138620608512) (nat_lit 35) .leaf) (nat_lit 599302556614656) (nat_lit 91) .leaf) (nat_lit
  844424930131968) (nat_lit 97) (.node (.node .leaf (nat_lit 844424930136064) (nat_lit 98) .leaf)
  (nat_lit 844424930140160) (nat_lit 26) .leaf)))) (nat_lit 844424930197504) (nat_lit 98) (.node
  (.node (.node (.node (.node .leaf (nat_lit 844424931180544) (nat_lit 98) .leaf) (nat_lit
  844425198567424) (nat_lit 98) (.node .leaf (nat_lit 844425198571520) (nat_lit 98) .leaf))
  (nat_lit 844425199616000) (nat_lit 99) (.node (.node .leaf (nat_lit 844425199620096) (nat_lit
  99) .leaf) (nat_lit 844425215344640) (nat_lit 99) .leaf)) (nat_lit 844425467002880) (nat_lit 58)
  (.node (.node (.node .leaf (nat_lit 844425468051456) (nat_lit 59) .leaf) (nat_lit
  844425469100032) (nat_lit 43) .leaf) (nat_lit 844425483780096) (nat_lit 59) (.node (.node .leaf
  (nat_lit 844429225099264) (nat_lit 98) .leaf) (nat_lit 844429225103360) (nat_lit 98) .leaf)))
  (nat_lit 844429225164800) (nat_lit 99) (.node (.node (.node (.node .leaf (nat_lit
  844429225168896) (nat_lit 99) .leaf) (nat_lit 844429241876480) (nat_lit 99) .leaf) (nat_lit
  844429493534720) (nat_lit 98) (.node (.node .leaf (nat_lit 844429493600256) (nat_lit 99) .leaf)
  (nat_lit 844429494583296) (nat_lit 99) .leaf)) (nat_lit 844429510311936) (nat_lit 99) (.node
  (.node (.node .leaf (nat_lit 844429778747392) (nat_lit 59) .leaf) (nat_lit 844429779795968)
  (nat_lit 59) .leaf) (nat_lit 844433520066560) (nat_lit 66) (.node (.node .leaf (nat_lit
  844433520132096) (nat_lit 67) .leaf) (nat_lit 844433520197632) (nat_lit 35) .leaf)))))) (nat_lit
  844433536843776) (nat_lit 67) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  844433805279232) (nat_lit 67) .leaf) (nat_lit 844433805344768) (nat_lit 67) (.node .leaf
  (nat_lit 844434090491904) (nat_lit 51) .leaf)) (nat_lit 845524441759744) (nat_lit 98) (.node
  (.node .leaf (nat_lit 845524441763840) (nat_lit 99) .leaf) (nat_lit 845524441767936) (nat_lit
  27) .leaf)) (nat_lit 845524458536960) (nat_lit 99) (.node (.node (.node .leaf (nat_lit
  845524710195200) (nat_lit 98) .leaf) (nat_lit 845524710199296) (nat_lit 99) .leaf) (nat_lit
  845524711243776) (nat_lit 99) (.node (.node .leaf (nat_lit 845524711247872) (nat_lit 99) .leaf)
  (nat_lit 845524726972416) (nat_lit 99) .leaf))) (nat_lit 845524995407872) (nat_lit 59) (.node
  (.node (.node (.node .leaf (nat_lit 845524996456448) (nat_lit 59) .leaf) (nat_lit
  845528736727040) (nat_lit 98) (.node .leaf (nat_lit 845528736731136) (nat_lit 99) .leaf))
  (nat_lit 845528736792576) (nat_lit 99) (.node (.node .leaf (nat_lit 845528736796672) (nat_lit
  99) .leaf) (nat_lit 845528753504256) (nat_lit 99) .leaf)) (nat_lit 845529021939712) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 845529307152384) (nat_lit 51) .leaf) (nat_lit
  845533048471552) (nat_lit 67) .leaf) (nat_lit 845533048537088) (nat_lit 67) (.node (.node .leaf
  (nat_lit 845533333684224) (nat_lit 51) .leaf) (nat_lit 846623953391616) (nat_lit 83) .leaf))))
  (nat_lit 846623953395712) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit
  846623970164736) (nat_lit 83) .leaf) (nat_lit 846624238600192) (nat_lit 83) (.node .leaf
  (nat_lit 846624238604288) (nat_lit 83) .leaf)) (nat_lit 846624523812864) (nat_lit 51) (.node
  (.node .leaf (nat_lit 846628265132032) (nat_lit 83) .leaf) (nat_lit 846628265136128) (nat_lit
  83) .leaf)) (nat_lit 846628550344704) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  846632576876544) (nat_lit 51) .leaf) (nat_lit 862017116176384) (nat_lit 98) .leaf) (nat_lit
  862017116241920) (nat_lit 99) (.node (.node .leaf (nat_lit 862017116246016) (nat_lit 99) .leaf)
  (nat_lit 862017117224960) (nat_lit 99) .leaf))) (nat_lit 862017117229056) (nat_lit 99) (.node
  (.node (.node (.node .leaf (nat_lit 862017384611840) (nat_lit 98) .leaf) (nat_lit
  862017384677376) (nat_lit 99) .leaf) (nat_lit 862017385660416) (nat_lit 99) (.node (.node .leaf
  (nat_lit 862017386708992) (nat_lit 43) .leaf) (nat_lit 862017654095872) (nat_lit 59) .leaf))
  (nat_lit 862017655144448) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 862021411143680)
  (nat_lit 98) .leaf) (nat_lit 862021411209216) (nat_lit 99) .leaf) (nat_lit 862021411274752)
  (nat_lit 35) (.node (.node .leaf (nat_lit 862021412192256) (nat_lit 99) .leaf) (nat_lit
  862021679644672) (nat_lit 99) .leaf))))) (nat_lit 862021680627712) (nat_lit 99) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 862021696356352) (nat_lit 99) .leaf) (nat_lit
  862021965840384) (nat_lit 59) (.node .leaf (nat_lit 862025706176512) (nat_lit 67) .leaf))
  (nat_lit 862025706242048) (nat_lit 35) (.node (.node .leaf (nat_lit 862025991389184) (nat_lit
  67) .leaf) (nat_lit 863116627804160) (nat_lit 98) .leaf)) (nat_lit 863116627808256) (nat_lit 99)
  (.node (.node (.node .leaf (nat_lit 863116627869696) (nat_lit 99) .leaf) (nat_lit
  863116627873792) (nat_lit 99) .leaf) (nat_lit 863116628852736) (nat_lit 99) (.node (.node .leaf
  (nat_lit 863116628856832) (nat_lit 99) .leaf) (nat_lit 863116896239616) (nat_lit 98) .leaf)))
  (nat_lit 863116897288192) (nat_lit 99) (.node (.node (.node (.node .leaf (nat_lit
  863116913016832) (nat_lit 99) .leaf) (nat_lit 863117182500864) (nat_lit 59) .leaf) (nat_lit
  863120922771456) (nat_lit 98) (.node (.node .leaf (nat_lit 863120922836992) (nat_lit 99) .leaf)
  (nat_lit 863120939548672) (nat_lit 99) .leaf)) (nat_lit 863121191276544) (nat_lit 99) (.node
  (.node (.node .leaf (nat_lit 863121192259584) (nat_lit 99) .leaf) (nat_lit 863121207984128)
  (nat_lit 99) .leaf) (nat_lit 863121477468160) (nat_lit 59) (.node (.node .leaf (nat_lit
  863125234581504) (nat_lit 67) .leaf) (nat_lit 863125503016960) (nat_lit 67) .leaf)))) (nat_lit
  864216139436032) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit 864216424644608)
  (nat_lit 83) .leaf) (nat_lit 864220451176448) (nat_lit 83) (.node .leaf (nat_lit
  864220719616000) (nat_lit 83) .leaf)) (nat_lit 879609302286336) (nat_lit 91) (.node (.node .leaf
  (nat_lit 879609302351872) (nat_lit 35) .leaf) (nat_lit 879609303269376) (nat_lit 91) .leaf))
  (nat_lit 879609303334912) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 879609304317952)
  (nat_lit 43) .leaf) (nat_lit 879609571704832) (nat_lit 91) .leaf) (nat_lit 879609571770368)
  (nat_lit 91) (.node (.node .leaf (nat_lit 879609572753408) (nat_lit 43) .leaf) (nat_lit
  879609841188864) (nat_lit 43) .leaf))) (nat_lit 879613597253632) (nat_lit 91) (.node (.node
  (.node (.node .leaf (nat_lit 879613597319168) (nat_lit 35) .leaf) (nat_lit 879613598302208)
  (nat_lit 91) .leaf) (nat_lit 879613866737664) (nat_lit 91) (.node (.node .leaf (nat_lit
  879617892286464) (nat_lit 35) .leaf) (nat_lit 880708813848576) (nat_lit 90) .leaf)) (nat_lit
  880708813914112) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 880708814897152) (nat_lit 91)
  .leaf) (nat_lit 880709083332608) (nat_lit 91) .leaf) (nat_lit 880713108881408) (nat_lit 91)
  (.node (.node .leaf (nat_lit 880713378365440) (nat_lit 91) .leaf) (nat_lit 881877044953088)
  (nat_lit 83) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ56 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  20282409603651670423947251286016) (nat_lit 48) .leaf) (nat_lit 20282409603651670423947251286032)
  (nat_lit 49) (.node .leaf (nat_lit 20282409603651670423947251286048) (nat_lit 49) .leaf))
  (nat_lit 20282409603651670423947251286272) (nat_lit 49) (.node (.node .leaf (nat_lit
  20282409603651670423947251290112) (nat_lit 49) .leaf) (nat_lit 20282409603651670423947251290128)
  (nat_lit 50) .leaf)) (nat_lit 20282409603651670423947251290129) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423947251290145) (nat_lit 51) .leaf) (nat_lit
  20282409603651670423947251290146) (nat_lit 51) (.node .leaf (nat_lit
  20282409603651670423947251290368) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423947251290386) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670423947251294226) (nat_lit 51) .leaf) (nat_lit 20282409603651670423947251294242)
  (nat_lit 51) .leaf))) (nat_lit 20282409603651670423947251351552) (nat_lit 49) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651670423947251351568) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423947251351584) (nat_lit 50) (.node .leaf (nat_lit
  20282409603651670423947251355681) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670423947251355682) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670423947251417088) (nat_lit 49) .leaf) (nat_lit 20282409603651670423947251417104)
  (nat_lit 50) .leaf)) (nat_lit 20282409603651670423947251417120) (nat_lit 50) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423947252334592) (nat_lit 49) .leaf) (nat_lit
  20282409603651670423947252334848) (nat_lit 50) .leaf) (nat_lit 20282409603651670423947252339202)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670423947253383168) (nat_lit 49) .leaf)
  (nat_lit 20282409603651670423947268063232) (nat_lit 49) .leaf)))) (nat_lit
  20282409603651670423947284840448) (nat_lit 49) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947519721488) (nat_lit 50) .leaf) (nat_lit 20282409603651670423947520770048)
  (nat_lit 50) (.node .leaf (nat_lit 20282409603651670423947521818624) (nat_lit 50) .leaf))
  (nat_lit 20282409603651670423947536498688) (nat_lit 50) (.node (.node .leaf (nat_lit
  20282409603651670423947537547264) (nat_lit 50) .leaf) (nat_lit 20282409603651670423947553275904)
  (nat_lit 50) .leaf)) (nat_lit 20282409603651670423947805982720) (nat_lit 50) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423947807031296) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423947822759936) (nat_lit 50) (.node .leaf (nat_lit
  20282409603651670423951546253568) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423951546318848) (nat_lit 50) (.node (.node .leaf (nat_lit
  20282409603651670423951546384384) (nat_lit 50) .leaf) (nat_lit 20282409603651670423951546384400)
  (nat_lit 50) .leaf))) (nat_lit 20282409603651670423951563030528) (nat_lit 50) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651670423951563096064) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423951579807744) (nat_lit 50) (.node .leaf (nat_lit
  20282409603651670423955858063360) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423955858128896) (nat_lit 50) (.node (.node .leaf (nat_lit
  20282409603651670423955874840576) (nat_lit 50) .leaf) (nat_lit 20282409603651670425046762917888)
  (nat_lit 50) .leaf)) (nat_lit 20282409603651670425046762921985) (nat_lit 50) (.node (.node
  (.node .leaf (nat_lit 20282409603651670425046762922001) (nat_lit 51) .leaf) (nat_lit
  20282409603651670425046779691008) (nat_lit 50) .leaf) (nat_lit 20282409603651670425046779695104)
  (nat_lit 50) (.node (.node .leaf (nat_lit 20282409603651670425046796468224) (nat_lit 50) .leaf)
  (nat_lit 20282409603651670425115482390528) (nat_lit 50) .leaf))))) (nat_lit
  20282409603651670426146291326976) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651670426146308100096) (nat_lit 50) .leaf) (nat_lit
  20282409603651670426215010799616) (nat_lit 50) (.node .leaf (nat_lit
  20282409603651670441539437395968) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670441539437461504) (nat_lit 50) (.node (.node .leaf (nat_lit
  20282409603651670441539438379008) (nat_lit 50) .leaf) (nat_lit 20282409603651670441539438444544)
  (nat_lit 50) .leaf)) (nat_lit 20282409603651670441539439427584) (nat_lit 50) (.node (.node
  (.node .leaf (nat_lit 20282409603651670441608156807168) (nat_lit 50) .leaf) (nat_lit
  20282409603651670705422227996672) (nat_lit 49) (.node .leaf (nat_lit
  20282409603651670705422228000768) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670705422228000784) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670705422228001024) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422228004881)
  (nat_lit 51) .leaf))) (nat_lit 20282409603651670705422228062208) (nat_lit 50) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651670705422228062224) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705422228066320) (nat_lit 51) (.node .leaf (nat_lit
  20282409603651670705422228066336) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705422228070433) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670705422228070434) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422228127760)
  (nat_lit 51) .leaf)) (nat_lit 20282409603651670705422228131872) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651670705422229045248) (nat_lit 50) .leaf) (nat_lit
  20282409603651670705422229045504) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422229049600)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670705422230094080) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670705422244773888) (nat_lit 50) .leaf)))) (nat_lit
  20282409603651670705422496432144) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670705422497480704) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422498529280)
  (nat_lit 51) (.node .leaf (nat_lit 20282409603651670705422498529536) (nat_lit 51) .leaf))
  (nat_lit 20282409603651670705422513209344) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670705422514257920) (nat_lit 51) .leaf) (nat_lit 20282409603651670705422529986560)
  (nat_lit 51) .leaf)) (nat_lit 20282409603651670705422782693376) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651670705422783741952) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705422799470592) (nat_lit 51) .leaf) (nat_lit 20282409603651670705426522964224)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670705426523029504) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670705426523095040) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670705426523095056) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670705426539741184) (nat_lit 51) .leaf) (nat_lit 20282409603651670705426539806720)
  (nat_lit 51) (.node .leaf (nat_lit 20282409603651670705426556518400) (nat_lit 51) .leaf))
  (nat_lit 20282409603651670705426824953856) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670705430834774016) (nat_lit 51) .leaf) (nat_lit 20282409603651670705430834839552)
  (nat_lit 51) .leaf)) (nat_lit 20282409603651670705430851551232) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651670706521739628544) (nat_lit 51) .leaf) (nat_lit
  20282409603651670706521739632640) (nat_lit 51) .leaf) (nat_lit 20282409603651670706521739632656)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670706521739632896) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670706521756401664) (nat_lit 51) .leaf)))))) (nat_lit
  20282409603651670706521756405760) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 20282409603651670706521773178880) (nat_lit 51) .leaf) (nat_lit
  20282409603651670706522041614336) (nat_lit 51) (.node .leaf (nat_lit
  20282409603651670706526068146176) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670707621268037632) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670707621284810752) (nat_lit 51) .leaf) (nat_lit 20282409603651670707689987510272)
  (nat_lit 51) .leaf)) (nat_lit 20282409603651670723014414106624) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651670723014414172160) (nat_lit 51) .leaf) (nat_lit
  20282409603651670723014414172176) (nat_lit 51) (.node .leaf (nat_lit
  20282409603651670723014415089664) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670723014415155200) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670723014416138240) (nat_lit 51) .leaf) (nat_lit 20282409603651670723014416138496)
  (nat_lit 51) .leaf))) (nat_lit 20282409603651670723014684573696) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651670723018709139456) (nat_lit 51) .leaf) (nat_lit
  20282409603651670724182645145600) (nat_lit 51) (.node .leaf (nat_lit
  20282409603651670740606601265152) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670740606602248192) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670740675320676352) (nat_lit 51) .leaf) (nat_lit 20282409603651670986897204781072)
  (nat_lit 51) .leaf)) (nat_lit 20282409603651670986897205764352) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651670986897473212432) (nat_lit 51) .leaf) (nat_lit
  20282409603651670986897474195456) (nat_lit 51) .leaf) (nat_lit 20282409603651670986897475244288)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670986897759404032) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670986897760452608) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651670986901499744256) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670986901499809808) (nat_lit 51) .leaf) (nat_lit 20282409603651670986901500727552)
  (nat_lit 51) (.node .leaf (nat_lit 20282409603651670986901784952832) (nat_lit 51) .leaf))
  (nat_lit 20282409603651670986901785935872) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670986902071148544) (nat_lit 51) .leaf) (nat_lit 20282409603651670986905811484672)
  (nat_lit 51) .leaf)) (nat_lit 20282409603651670986905811550208) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651670986906096697344) (nat_lit 51) .leaf) (nat_lit
  20282409603651670987996716343296) (nat_lit 51) .leaf) (nat_lit 20282409603651670987996716408848)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670987996717392128) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670987997001551872) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670987997002600448) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670987997287809024) (nat_lit 51) .leaf) (nat_lit 20282409603651670988001028083712)
  (nat_lit 51) (.node .leaf (nat_lit 20282409603651670988001028149248) (nat_lit 51) .leaf))
  (nat_lit 20282409603651670988001313292288) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651670988005339889664) (nat_lit 51) .leaf) (nat_lit 20282409603651670989096244748288)
  (nat_lit 51) .leaf)) (nat_lit 20282409603651670989096529956864) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651670989100556488704) (nat_lit 51) .leaf) (nat_lit
  20282409603651671004489390886928) (nat_lit 51) .leaf) (nat_lit 20282409603651671004489391869952)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651671004489392853248) (nat_lit 51) .leaf)
  (nat_lit 20282409603651671004489660301312) (nat_lit 51) .leaf))))) (nat_lit
  20282409603651671004489661284352) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651671004489946497024) (nat_lit 51) .leaf) (nat_lit
  20282409603651671004493685850112) (nat_lit 51) (.node .leaf (nat_lit
  20282409603651671004493686833152) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671004493972045824) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651671004497997594624) (nat_lit 51) .leaf) (nat_lit 20282409603651671005588902449152)
  (nat_lit 51) .leaf)) (nat_lit 20282409603651671005588903432192) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651671005589188640768) (nat_lit 51) .leaf) (nat_lit
  20282409603651671005593214189568) (nat_lit 51) (.node .leaf (nat_lit
  20282409603651671005593483677696) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671006757150265344) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651671022081577975808) (nat_lit 51) .leaf) (nat_lit 20282409603651671022081578958848)
  (nat_lit 51) .leaf))) (nat_lit 20282409603651671022081847394304) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651671022085872943104) (nat_lit 51) .leaf) (nat_lit
  20282409603651671023249809014784) (nat_lit 51) (.node .leaf (nat_lit
  20282409603651671287068443615232) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671287068728823808) (nat_lit 51) (.node (.node .leaf (nat_lit
  20282409603651671287068729806848) (nat_lit 51) .leaf) (nat_lit 20282409603651671287072754372608)
  (nat_lit 51) .leaf)) (nat_lit 20282409603651671287072755355648) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 20282409603651671287073040564224) (nat_lit 51) .leaf) (nat_lit
  20282409603651671288167970971648) (nat_lit 51) .leaf) (nat_lit 20282409603651671288167971954688)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651671288168257163264) (nat_lit 51) .leaf)
  (nat_lit 20282409603651671288172282712064) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651671304660629721088) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651671304660630704128) (nat_lit 51) .leaf) (nat_lit 20282409603651671304660915912704)
  (nat_lit 51) (.node .leaf (nat_lit 20282409603651671304664941461504) (nat_lit 51) .leaf))
  (nat_lit 20282409603651671305828877537280) (nat_lit 51) (.node (.node .leaf (nat_lit
  40564819207303341129369479421986) (nat_lit 51) .leaf) (nat_lit 40564819207303341129369765613584)
  (nat_lit 51) .leaf)) (nat_lit 40564819207303341129370051805184) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 40564819207303341129373791162384) (nat_lit 51) .leaf) (nat_lit
  40564819207303341129373792145664) (nat_lit 51) .leaf) (nat_lit 40564819207303341129374077353984)
  (nat_lit 51) (.node (.node .leaf (nat_lit 40564819207303341129378102902784) (nat_lit 51) .leaf)
  (nat_lit 40564819207303341130469007761425) (nat_lit 51) .leaf))) (nat_lit
  40564819207303341130469293953024) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  40564819207303341130473319501824) (nat_lit 51) .leaf) (nat_lit 40564819207303341131637255577600)
  (nat_lit 51) (.node .leaf (nat_lit 40564819207303341146961952702464) (nat_lit 51) .leaf))
  (nat_lit 40564819207303341146965978251264) (nat_lit 51) (.node (.node .leaf (nat_lit
  40564819207303341148129914327040) (nat_lit 51) .leaf) (nat_lit 40564819207303341429540735033360)
  (nat_lit 51) .leaf)) (nat_lit 40564819207303341429540736016640) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 40564819207303341429541021224960) (nat_lit 51) .leaf) (nat_lit
  40564819207303341429545046773760) (nat_lit 51) .leaf) (nat_lit 40564819207303341430708982849536)
  (nat_lit 51) (.node (.node .leaf (nat_lit 40564819207303341447201641598976) (nat_lit 51) .leaf)
  (nat_lit 40564819207303341729780710121472) (nat_lit 51) .leaf)))))))
theorem hP56 : tP56.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 16383) As56 tP56) =
  true :=
  by decide +kernel
theorem hQ56 : tQ56.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 143165576) (nat_lit
  80) Et56 tP56 tQ56) = true :=
  by decide +kernel
theorem class56 : PoleClass 3 6 A56 E56 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V56 (nat_lit 80) tP56 tQ56 p l :=
  poleClass_of_checks F56 (As := As56) (nz := (nat_lit 16383)) (Es := Es56)
    (Et := Et56) (C := C56) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP56 hQ56 (by decide +kernel)
theorem codes56 : codesOk 3 6 (nat_lit 60) A56 E56 tE56 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 56. -/
def tL56 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 1) .leaf)
  (nat_lit 1118482) (nat_lit 1) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118497) (nat_lit 1) .leaf)) (nat_lit 1118498) (nat_lit 2) (.node (.node .leaf (nat_lit 1118513)
  (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 0) (.node .leaf (nat_lit 1118738) (nat_lit 1)
  .leaf))) (nat_lit 1118753) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 1118993)
  (nat_lit 0) .leaf) (nat_lit 1122577) (nat_lit 0) .leaf) (nat_lit 1122578) (nat_lit 1) (.node
  .leaf (nat_lit 1122593) (nat_lit 1) .leaf)) (nat_lit 1122833) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1126673) (nat_lit 0) .leaf) (nat_lit 1184017) (nat_lit 0) (.node .leaf (nat_lit
  1184018) (nat_lit 2) .leaf)))) (nat_lit 1184033) (nat_lit 2) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1184273) (nat_lit 0) .leaf) (nat_lit 1188113) (nat_lit 0) .leaf) (nat_lit
  1249553) (nat_lit 0) (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf)) (nat_lit 2167058)
  (nat_lit 1) (.node (.node .leaf (nat_lit 2167073) (nat_lit 1) .leaf) (nat_lit 2167313) (nat_lit
  0) (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf))) (nat_lit 2232593) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3)
  .leaf) (nat_lit 17895699) (nat_lit 3) (.node .leaf (nat_lit 17895713) (nat_lit 3) .leaf))
  (nat_lit 17895714) (nat_lit 3) (.node (.node .leaf (nat_lit 17895729) (nat_lit 3) .leaf)
  (nat_lit 17895953) (nat_lit 3) (.node .leaf (nat_lit 17895954) (nat_lit 1) .leaf))))) (nat_lit
  17895969) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17899793)
  (nat_lit 3) .leaf) (nat_lit 17899794) (nat_lit 2) .leaf) (nat_lit 17899809) (nat_lit 1) (.node
  .leaf (nat_lit 17900049) (nat_lit 1) .leaf)) (nat_lit 17903889) (nat_lit 2) (.node (.node .leaf
  (nat_lit 17961233) (nat_lit 3) .leaf) (nat_lit 17961234) (nat_lit 3) (.node .leaf (nat_lit
  17961489) (nat_lit 1) .leaf))) (nat_lit 17965329) (nat_lit 1) (.node (.node (.node (.node .leaf
  (nat_lit 18026769) (nat_lit 2) .leaf) (nat_lit 18944273) (nat_lit 3) .leaf) (nat_lit 18944529)
  (nat_lit 1) (.node .leaf (nat_lit 18948369) (nat_lit 1) .leaf)) (nat_lit 19009809) (nat_lit 0)
  (.node (.node .leaf (nat_lit 34672913) (nat_lit 3) .leaf) (nat_lit 34672914) (nat_lit 3) (.node
  .leaf (nat_lit 34672915) (nat_lit 3) .leaf)))) (nat_lit 34672929) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 34673169) (nat_lit 3) .leaf) (nat_lit 34673170) (nat_lit 3)
  .leaf) (nat_lit 34673425) (nat_lit 3) (.node .leaf (nat_lit 34677009) (nat_lit 3) .leaf))
  (nat_lit 34677010) (nat_lit 3) (.node (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf)
  (nat_lit 34677265) (nat_lit 3) (.node .leaf (nat_lit 34681105) (nat_lit 3) .leaf))) (nat_lit
  34738449) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 34738450) (nat_lit 3) .leaf)
  (nat_lit 34738705) (nat_lit 3) .leaf) (nat_lit 34742545) (nat_lit 3) (.node .leaf (nat_lit
  34803985) (nat_lit 3) .leaf)) (nat_lit 35721489) (nat_lit 3) (.node (.node .leaf (nat_lit
  35721745) (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) (.node .leaf (nat_lit 35787025)
  (nat_lit 3) .leaf))))))
theorem labs56 : tL56.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V56 (nat_lit 80) tP56 tQ56 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 56 with their checks. -/
noncomputable def cert56 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 60), A56, E56, tE56, tL56, _, class56, codes56, labs56⟩

/-- The orders for the states without numerators. -/
def tP57 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit 3)
  (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 19) (nat_lit 2) .leaf) (nat_lit 32)
  (nat_lit 9) (.node .leaf (nat_lit 33) (nat_lit 10) .leaf))) (nat_lit 34) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 48) (nat_lit 9) .leaf) (nat_lit 49) (nat_lit 10) .leaf)
  (nat_lit 65536) (nat_lit 33) (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit
  65538) (nat_lit 2) .leaf)) (nat_lit 65539) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  65792) (nat_lit 18) .leaf) (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 131073) (nat_lit 34)
  (.node .leaf (nat_lit 131074) (nat_lit 2) .leaf)))) (nat_lit 131075) (nat_lit 2) (.node (.node
  (.node (.node (.node .leaf (nat_lit 131329) (nat_lit 34) .leaf) (nat_lit 135169) (nat_lit 34)
  .leaf) (nat_lit 16777216) (nat_lit 49) (.node (.node .leaf (nat_lit 16777232) (nat_lit 10)
  .leaf) (nat_lit 16777248) (nat_lit 10) .leaf)) (nat_lit 16777264) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 16777472) (nat_lit 18) .leaf) (nat_lit 17825792) (nat_lit 42) .leaf)
  (nat_lit 33554448) (nat_lit 50) (.node .leaf (nat_lit 33554464) (nat_lit 10) .leaf))) (nat_lit
  33554480) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 33554704) (nat_lit 50) .leaf)
  (nat_lit 34603024) (nat_lit 50) .leaf) (nat_lit 4294967296) (nat_lit 65) (.node .leaf (nat_lit
  4294967312) (nat_lit 10) .leaf)) (nat_lit 4294967328) (nat_lit 10) (.node (.node (.node .leaf
  (nat_lit 4294967344) (nat_lit 10) .leaf) (nat_lit 4294971392) (nat_lit 26) .leaf) (nat_lit
  4563402752) (nat_lit 58) (.node .leaf (nat_lit 8589934608) (nat_lit 66) .leaf))))) (nat_lit
  8589934624) (nat_lit 10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 8589934640)
  (nat_lit 10) .leaf) (nat_lit 8589938704) (nat_lit 66) .leaf) (nat_lit 8858370064) (nat_lit 66)
  (.node (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit 68719476737) (nat_lit 2)
  .leaf)) (nat_lit 68719476738) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 68719476739)
  (nat_lit 2) .leaf) (nat_lit 68720525312) (nat_lit 42) .leaf) (nat_lit 68987912192) (nat_lit 58)
  (.node .leaf (nat_lit 137438953473) (nat_lit 74) .leaf))) (nat_lit 137438953474) (nat_lit 2)
  (.node (.node (.node (.node .leaf (nat_lit 137438953475) (nat_lit 2) .leaf) (nat_lit
  137440002049) (nat_lit 74) .leaf) (nat_lit 137707388929) (nat_lit 74) (.node .leaf (nat_lit
  1099511627776) (nat_lit 81) .leaf)) (nat_lit 1099511627777) (nat_lit 2) (.node (.node (.node
  .leaf (nat_lit 1099511627778) (nat_lit 2) .leaf) (nat_lit 1099511627779) (nat_lit 2) .leaf)
  (nat_lit 1099511627792) (nat_lit 10) (.node .leaf (nat_lit 1099511627793) (nat_lit 3) .leaf))))
  (nat_lit 1099511627794) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  1099511627795) (nat_lit 3) .leaf) (nat_lit 1099511627808) (nat_lit 10) .leaf) (nat_lit
  1099511627809) (nat_lit 11) (.node (.node .leaf (nat_lit 1099511627810) (nat_lit 3) .leaf)
  (nat_lit 1099511627824) (nat_lit 10) .leaf)) (nat_lit 1099511627825) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 1099511693312) (nat_lit 34) .leaf) (nat_lit 1099511693313) (nat_lit 3)
  .leaf) (nat_lit 1099511693314) (nat_lit 3) (.node .leaf (nat_lit 1099511693315) (nat_lit 3)
  .leaf))) (nat_lit 1099511758849) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  1099511758850) (nat_lit 3) .leaf) (nat_lit 1099511758851) (nat_lit 3) .leaf) (nat_lit
  1099511759105) (nat_lit 35) (.node .leaf (nat_lit 1099511762945) (nat_lit 35) .leaf)) (nat_lit
  1099528404992) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1099528405008) (nat_lit 11)
  .leaf) (nat_lit 1099528405024) (nat_lit 11) .leaf) (nat_lit 1099528405040) (nat_lit 11) (.node
  .leaf (nat_lit 1099528470784) (nat_lit 19) .leaf)))))) (nat_lit 1099545182224) (nat_lit 51)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1099545182240) (nat_lit 11)
  .leaf) (nat_lit 1099545182256) (nat_lit 11) .leaf) (nat_lit 1099545182480) (nat_lit 51) (.node
  (.node .leaf (nat_lit 1099546230800) (nat_lit 51) .leaf) (nat_lit 1103806595072) (nat_lit 66)
  .leaf)) (nat_lit 1103806595088) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 1103806595104)
  (nat_lit 11) .leaf) (nat_lit 1103806595120) (nat_lit 11) .leaf) (nat_lit 1103806664704) (nat_lit
  27) (.node .leaf (nat_lit 1103823372336) (nat_lit 11) .leaf))) (nat_lit 1108101562384) (nat_lit
  67) (.node (.node (.node (.node .leaf (nat_lit 1108101562400) (nat_lit 11) .leaf) (nat_lit
  1108101562416) (nat_lit 11) .leaf) (nat_lit 1108101566480) (nat_lit 67) (.node .leaf (nat_lit
  1108369997840) (nat_lit 67) .leaf)) (nat_lit 1168231104512) (nat_lit 74) (.node (.node (.node
  .leaf (nat_lit 1168231104513) (nat_lit 3) .leaf) (nat_lit 1168231104514) (nat_lit 3) .leaf)
  (nat_lit 1168231104515) (nat_lit 3) (.node .leaf (nat_lit 1168231170051) (nat_lit 3) .leaf))))
  (nat_lit 1168248930304) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  1172794507264) (nat_lit 59) .leaf) (nat_lit 1236950581249) (nat_lit 75) .leaf) (nat_lit
  1236950581250) (nat_lit 3) (.node (.node .leaf (nat_lit 1236950581251) (nat_lit 3) .leaf)
  (nat_lit 1236951629825) (nat_lit 75) .leaf)) (nat_lit 1237219016705) (nat_lit 75) (.node (.node
  (.node .leaf (nat_lit 2199023255552) (nat_lit 81) .leaf) (nat_lit 2199023255553) (nat_lit 82)
  .leaf) (nat_lit 2199023255554) (nat_lit 2) (.node .leaf (nat_lit 2199023255568) (nat_lit 82)
  .leaf))) (nat_lit 2199023255569) (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit
  2199023255570) (nat_lit 3) .leaf) (nat_lit 2199023255571) (nat_lit 3) .leaf) (nat_lit
  2199023255584) (nat_lit 10) (.node .leaf (nat_lit 2199023255585) (nat_lit 11) .leaf)) (nat_lit
  2199023255586) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2199023255601) (nat_lit 11)
  .leaf) (nat_lit 2199023321088) (nat_lit 82) .leaf) (nat_lit 2199023321089) (nat_lit 83) (.node
  .leaf (nat_lit 2199023321090) (nat_lit 3) .leaf))))) (nat_lit 2199023321091) (nat_lit 3) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 2199023321104) (nat_lit 82) .leaf) (nat_lit
  2199023321105) (nat_lit 83) .leaf) (nat_lit 2199023321106) (nat_lit 3) (.node (.node .leaf
  (nat_lit 2199023321107) (nat_lit 3) .leaf) (nat_lit 2199023386625) (nat_lit 35) .leaf)) (nat_lit
  2199023386626) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2199023386627) (nat_lit 3) .leaf)
  (nat_lit 2199040032768) (nat_lit 82) .leaf) (nat_lit 2199040032769) (nat_lit 82) (.node .leaf
  (nat_lit 2199040032784) (nat_lit 83) .leaf))) (nat_lit 2199040032785) (nat_lit 83) (.node (.node
  (.node (.node .leaf (nat_lit 2199040032800) (nat_lit 11) .leaf) (nat_lit 2199040032801) (nat_lit
  11) .leaf) (nat_lit 2199040032816) (nat_lit 11) (.node .leaf (nat_lit 2199040032817) (nat_lit
  11) .leaf)) (nat_lit 2199040098304) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  2199040098305) (nat_lit 83) .leaf) (nat_lit 2199040098320) (nat_lit 83) .leaf) (nat_lit
  2199040098321) (nat_lit 83) (.node .leaf (nat_lit 2199040164097) (nat_lit 35) .leaf)))) (nat_lit
  2199056810000) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit 2199056810016)
  (nat_lit 11) .leaf) (nat_lit 2199056810032) (nat_lit 11) .leaf) (nat_lit 2199056875776) (nat_lit
  51) (.node (.node .leaf (nat_lit 2199056875792) (nat_lit 51) .leaf) (nat_lit 2203318222848)
  (nat_lit 82) .leaf)) (nat_lit 2203318222849) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  2203318222864) (nat_lit 83) .leaf) (nat_lit 2203318222865) (nat_lit 83) .leaf) (nat_lit
  2203318222880) (nat_lit 11) (.node .leaf (nat_lit 2203318222881) (nat_lit 11) .leaf))) (nat_lit
  2203318222896) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 2203318222897) (nat_lit
  11) .leaf) (nat_lit 2203318288384) (nat_lit 82) .leaf) (nat_lit 2203318288385) (nat_lit 83)
  (.node .leaf (nat_lit 2203318288400) (nat_lit 83) .leaf)) (nat_lit 2203318288401) (nat_lit 83)
  (.node (.node (.node .leaf (nat_lit 2203318358017) (nat_lit 35) .leaf) (nat_lit 2203335000096)
  (nat_lit 11) .leaf) (nat_lit 2203335000112) (nat_lit 11) (.node .leaf (nat_lit 2203351777328)
  (nat_lit 11) .leaf))))))) (nat_lit 2207613190160) (nat_lit 67) (.node (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 2207613190176) (nat_lit 11) .leaf) (nat_lit
  2207613190192) (nat_lit 11) .leaf) (nat_lit 2207613259776) (nat_lit 67) (.node (.node .leaf
  (nat_lit 2207613259792) (nat_lit 67) .leaf) (nat_lit 2207629967408) (nat_lit 11) .leaf))
  (nat_lit 2267742732288) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 2267742732289) (nat_lit
  83) .leaf) (nat_lit 2267742732290) (nat_lit 3) .leaf) (nat_lit 2267742732291) (nat_lit 3) (.node
  .leaf (nat_lit 2267742732304) (nat_lit 82) .leaf))) (nat_lit 2267742732305) (nat_lit 83) (.node
  (.node (.node (.node .leaf (nat_lit 2267742732306) (nat_lit 3) .leaf) (nat_lit 2267742732307)
  (nat_lit 3) .leaf) (nat_lit 2267742797826) (nat_lit 3) (.node (.node .leaf (nat_lit
  2267742797827) (nat_lit 3) .leaf) (nat_lit 2267742863363) (nat_lit 3) .leaf)) (nat_lit
  2267759509504) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 2267759509505) (nat_lit 83)
  .leaf) (nat_lit 2267759509520) (nat_lit 83) .leaf) (nat_lit 2267759509521) (nat_lit 83) (.node
  .leaf (nat_lit 2267777335312) (nat_lit 51) .leaf)))) (nat_lit 2272037699584) (nat_lit 82) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2272037699585) (nat_lit 83) .leaf) (nat_lit
  2272037699600) (nat_lit 83) .leaf) (nat_lit 2272037699601) (nat_lit 83) (.node (.node .leaf
  (nat_lit 2276601102352) (nat_lit 67) .leaf) (nat_lit 2336462209025) (nat_lit 75) .leaf))
  (nat_lit 2336462209026) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2336462209027) (nat_lit
  3) .leaf) (nat_lit 2336462274563) (nat_lit 3) .leaf) (nat_lit 2336480034816) (nat_lit 75) (.node
  .leaf (nat_lit 2336480034817) (nat_lit 75) .leaf))) (nat_lit 2341025611776) (nat_lit 75) (.node
  (.node (.node (.node .leaf (nat_lit 2341025611777) (nat_lit 75) .leaf) (nat_lit 3298534883345)
  (nat_lit 83) .leaf) (nat_lit 3298534948864) (nat_lit 82) (.node .leaf (nat_lit 3298534948865)
  (nat_lit 83) .leaf)) (nat_lit 3298534948880) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  3298534948881) (nat_lit 83) .leaf) (nat_lit 3298534948882) (nat_lit 3) .leaf) (nat_lit
  3298535014401) (nat_lit 35) (.node .leaf (nat_lit 3298535014402) (nat_lit 3) .leaf))))) (nat_lit
  3298535014417) (nat_lit 35) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  3298535014418) (nat_lit 3) .leaf) (nat_lit 3298535014419) (nat_lit 3) .leaf) (nat_lit
  3298551660544) (nat_lit 82) (.node (.node .leaf (nat_lit 3298551660545) (nat_lit 82) .leaf)
  (nat_lit 3298551660560) (nat_lit 83) .leaf)) (nat_lit 3298551660561) (nat_lit 83) (.node (.node
  (.node .leaf (nat_lit 3298551660577) (nat_lit 11) .leaf) (nat_lit 3298551726080) (nat_lit 82)
  .leaf) (nat_lit 3298551726081) (nat_lit 83) (.node .leaf (nat_lit 3298551726096) (nat_lit 83)
  .leaf))) (nat_lit 3298551726097) (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit
  3298551726113) (nat_lit 11) .leaf) (nat_lit 3298551726114) (nat_lit 3) .leaf) (nat_lit
  3298551791617) (nat_lit 35) (.node .leaf (nat_lit 3298551791633) (nat_lit 35) .leaf)) (nat_lit
  3298551791634) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 3298568437776) (nat_lit 51)
  .leaf) (nat_lit 3298568437777) (nat_lit 51) .leaf) (nat_lit 3298568437792) (nat_lit 11) (.node
  .leaf (nat_lit 3298568437793) (nat_lit 11) .leaf)))) (nat_lit 3298568437809) (nat_lit 11) (.node
  (.node (.node (.node (.node .leaf (nat_lit 3298568503312) (nat_lit 51) .leaf) (nat_lit
  3298568503313) (nat_lit 51) .leaf) (nat_lit 3298568503329) (nat_lit 11) (.node (.node .leaf
  (nat_lit 3298568569105) (nat_lit 35) .leaf) (nat_lit 3302829850624) (nat_lit 82) .leaf))
  (nat_lit 3302829850625) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 3302829850640) (nat_lit
  83) .leaf) (nat_lit 3302829850641) (nat_lit 83) .leaf) (nat_lit 3302829850657) (nat_lit 11)
  (.node .leaf (nat_lit 3302829916160) (nat_lit 82) .leaf))) (nat_lit 3302829916161) (nat_lit 83)
  (.node (.node (.node (.node .leaf (nat_lit 3302829916176) (nat_lit 83) .leaf) (nat_lit
  3302829916177) (nat_lit 83) .leaf) (nat_lit 3302829916193) (nat_lit 11) (.node .leaf (nat_lit
  3302829916194) (nat_lit 3) .leaf)) (nat_lit 3302829981697) (nat_lit 35) (.node (.node (.node
  .leaf (nat_lit 3302829981713) (nat_lit 35) .leaf) (nat_lit 3302829981714) (nat_lit 3) .leaf)
  (nat_lit 3302846627856) (nat_lit 83) (.node .leaf (nat_lit 3302846627872) (nat_lit 11)
  .leaf)))))) (nat_lit 3302846627889) (nat_lit 11) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 3302846693392) (nat_lit 83) .leaf) (nat_lit 3302846693409) (nat_lit 11)
  .leaf) (nat_lit 3302846758929) (nat_lit 35) (.node (.node .leaf (nat_lit 3302863405088) (nat_lit
  11) .leaf) (nat_lit 3302863405104) (nat_lit 11) .leaf)) (nat_lit 3302863470624) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 3307124817936) (nat_lit 67) .leaf) (nat_lit 3307124817937)
  (nat_lit 67) .leaf) (nat_lit 3307124817952) (nat_lit 11) (.node .leaf (nat_lit 3307124817953)
  (nat_lit 11) .leaf))) (nat_lit 3307124817969) (nat_lit 11) (.node (.node (.node (.node .leaf
  (nat_lit 3307124883472) (nat_lit 67) .leaf) (nat_lit 3307124883473) (nat_lit 67) .leaf) (nat_lit
  3307124883489) (nat_lit 11) (.node .leaf (nat_lit 3307124953105) (nat_lit 35) .leaf)) (nat_lit
  3307141595168) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 3307141595184) (nat_lit 11)
  .leaf) (nat_lit 3307141660704) (nat_lit 11) .leaf) (nat_lit 3307158372400) (nat_lit 11) (.node
  .leaf (nat_lit 3367254360064) (nat_lit 82) .leaf)))) (nat_lit 3367254360065) (nat_lit 83) (.node
  (.node (.node (.node (.node .leaf (nat_lit 3367254360080) (nat_lit 82) .leaf) (nat_lit
  3367254360081) (nat_lit 83) .leaf) (nat_lit 3367254360082) (nat_lit 3) (.node (.node .leaf
  (nat_lit 3367254425601) (nat_lit 83) .leaf) (nat_lit 3367254425602) (nat_lit 3) .leaf)) (nat_lit
  3367254425619) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 3367254491138) (nat_lit 3) .leaf)
  (nat_lit 3367254491139) (nat_lit 3) .leaf) (nat_lit 3367271137280) (nat_lit 82) (.node .leaf
  (nat_lit 3367271137281) (nat_lit 83) .leaf))) (nat_lit 3367271137296) (nat_lit 83) (.node (.node
  (.node (.node .leaf (nat_lit 3367271137297) (nat_lit 83) .leaf) (nat_lit 3367271137313) (nat_lit
  11) .leaf) (nat_lit 3367271137314) (nat_lit 3) (.node .leaf (nat_lit 3367271202817) (nat_lit 83)
  .leaf)) (nat_lit 3367271202834) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 3367271268354)
  (nat_lit 3) .leaf) (nat_lit 3367287914512) (nat_lit 51) .leaf) (nat_lit 3367287914513) (nat_lit
  51) (.node .leaf (nat_lit 3367287914529) (nat_lit 11) .leaf))))) (nat_lit 3367287980049)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 3371549327360) (nat_lit
  82) .leaf) (nat_lit 3371549327361) (nat_lit 83) .leaf) (nat_lit 3371549327376) (nat_lit 83)
  (.node (.node .leaf (nat_lit 3371549327377) (nat_lit 83) .leaf) (nat_lit 3371549327393) (nat_lit
  11) .leaf)) (nat_lit 3371549327394) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  3371549392897) (nat_lit 83) .leaf) (nat_lit 3371549392914) (nat_lit 3) .leaf) (nat_lit
  3371549458434) (nat_lit 3) (.node .leaf (nat_lit 3371566104592) (nat_lit 83) .leaf))) (nat_lit
  3371566104609) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 3371566170129) (nat_lit
  83) .leaf) (nat_lit 3371566170146) (nat_lit 3) .leaf) (nat_lit 3371566235666) (nat_lit 3) (.node
  .leaf (nat_lit 3371582881824) (nat_lit 11) .leaf)) (nat_lit 3371582947361) (nat_lit 11) (.node
  (.node (.node .leaf (nat_lit 3375844294672) (nat_lit 67) .leaf) (nat_lit 3375844294673) (nat_lit
  67) .leaf) (nat_lit 3375844294689) (nat_lit 11) (.node .leaf (nat_lit 3375844360209) (nat_lit
  67) .leaf)))) (nat_lit 3375861071904) (nat_lit 11) (.node (.node (.node (.node (.node .leaf
  (nat_lit 3435973836801) (nat_lit 75) .leaf) (nat_lit 3435973836802) (nat_lit 3) .leaf) (nat_lit
  3435973836817) (nat_lit 75) (.node (.node .leaf (nat_lit 3435973836818) (nat_lit 3) .leaf)
  (nat_lit 3435973836819) (nat_lit 3) .leaf)) (nat_lit 3435973902338) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 3435973902339) (nat_lit 3) .leaf) (nat_lit 3435973967875) (nat_lit 3)
  .leaf) (nat_lit 3435990614017) (nat_lit 75) (.node .leaf (nat_lit 3435990614033) (nat_lit 75)
  .leaf))) (nat_lit 3435990614034) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  3435990679554) (nat_lit 3) .leaf) (nat_lit 3436008439825) (nat_lit 51) .leaf) (nat_lit
  3440268804097) (nat_lit 75) (.node .leaf (nat_lit 3440268804113) (nat_lit 75) .leaf)) (nat_lit
  3440268804114) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 3440268869634) (nat_lit 3) .leaf)
  (nat_lit 3440285581329) (nat_lit 75) .leaf) (nat_lit 3440285646866) (nat_lit 3) (.node .leaf
  (nat_lit 3444832206865) (nat_lit 67) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ57 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264337593543950338)
  (nat_lit 49) .leaf) (nat_lit 79228162514264337593543950353) (nat_lit 49) (.node .leaf (nat_lit
  79228162514264337593543950354) (nat_lit 50) .leaf)) (nat_lit 79228162514264337593543950368)
  (nat_lit 49) (.node (.node .leaf (nat_lit 79228162514264337593543950369) (nat_lit 50) .leaf)
  (nat_lit 79228162514264338693055578129) (nat_lit 50) .leaf)) (nat_lit
  79228162514264338693055578130) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264338693055578131) (nat_lit 51) .leaf) (nat_lit 79228162514264338693055578145)
  (nat_lit 51) .leaf) (nat_lit 79228162514264338693055578146) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338693055578147) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693055578161) (nat_lit 51) .leaf))) (nat_lit 79228162514264338693055578162)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264338693055643650) (nat_lit
  51) .leaf) (nat_lit 79228162514264338693055643651) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693055643665) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338693055643666) (nat_lit 51) .leaf) (nat_lit 79228162514264338693055643667)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693055709187) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338693055709442) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693055713282) (nat_lit 51) .leaf) (nat_lit 79228162514264338693072355345)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338693072355360) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338693072355361) (nat_lit 51) .leaf)))) (nat_lit
  79228162514264338693072355376) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264338693072355377) (nat_lit 51) .leaf) (nat_lit 79228162514264338693072421137)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693089132592) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338693089132832) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338693090181152) (nat_lit 51) .leaf) (nat_lit 79228162514264338697350545425)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338697350545440) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338697350545441) (nat_lit 51) .leaf) (nat_lit
  79228162514264338697350545456) (nat_lit 51) .leaf) (nat_lit 79228162514264338697350545457)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338697350615057) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338697367322672) (nat_lit 51) .leaf))) (nat_lit
  79228162514264338701645512752) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  79228162514264338701645516832) (nat_lit 51) .leaf) (nat_lit 79228162514264338701913948192)
  (nat_lit 51) .leaf) (nat_lit 79228162514264338761775054850) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338761775054851) (nat_lit 51) .leaf) (nat_lit
  79228162514264338761775054865) (nat_lit 51) .leaf)) (nat_lit 79228162514264338761775054866)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264338761775054867) (nat_lit 51)
  .leaf) (nat_lit 79228162514264338761775120387) (nat_lit 51) .leaf) (nat_lit
  79228162514264338761792880657) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338766338457617) (nat_lit 51) .leaf) (nat_lit 79228162514264338830494531587)
  (nat_lit 51) .leaf))))) (nat_lit 79228162514264338830495580162) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 79228162514264338830762967042) (nat_lit 51) .leaf)
  (nat_lit 79228162514264339792567271459) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264339792567336979) (nat_lit 51) .leaf)) (nat_lit 79228162514264339792583983154)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264339792584048674) (nat_lit 51) .leaf)
  (nat_lit 79228162514264339792584114450) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339792600760369) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264339792600826145) (nat_lit 51) .leaf) (nat_lit 79228162514264339796862173234)
  (nat_lit 51) .leaf) (nat_lit 79228162514264339796862238754) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264339796862308370) (nat_lit 51) .leaf) (nat_lit
  79228162514264339796878950449) (nat_lit 51) .leaf))) (nat_lit 79228162514264339796879015969)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264339796895727664) (nat_lit
  51) .leaf) (nat_lit 79228162514264339801157140529) (nat_lit 51) .leaf) (nat_lit
  79228162514264339801157210145) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264339801173917744) (nat_lit 51) .leaf) (nat_lit 79228162514264339861286682659)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264339861286748179) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264339861286813699) (nat_lit 51) .leaf) (nat_lit
  79228162514264339861303459874) (nat_lit 51) .leaf) (nat_lit 79228162514264339861303525394)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264339861321285665) (nat_lit 51) .leaf)
  (nat_lit 79228162514264339865581649954) (nat_lit 51) .leaf)))) (nat_lit
  79228162514264339865581715474) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264339865598427169) (nat_lit 51) .leaf) (nat_lit 79228162514264339865598492706)
  (nat_lit 51) .leaf) (nat_lit 79228162514264339870145052705) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264339930006159379) (nat_lit 51) .leaf) (nat_lit
  79228162514264339930006224899) (nat_lit 51) .leaf)) (nat_lit 79228162514264339930023985170)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264339934569562130) (nat_lit 51)
  .leaf) (nat_lit 79228162514264340965110186019) (nat_lit 51) .leaf) (nat_lit
  79228162514264340965126897714) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264340965126963490) (nat_lit 51) .leaf) (nat_lit 79228162514264340969405087794)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264340969405157410) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264340969421865009) (nat_lit 51) .leaf) (nat_lit
  79228162514264341033829597219) (nat_lit 51) .leaf) (nat_lit 79228162514264341033829662739)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264341033847423010) (nat_lit 51) .leaf)
  (nat_lit 79228162514264341038392999970) (nat_lit 51) .leaf)) (nat_lit
  158456325028528677459142443059) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  158456325028528677459142512931) (nat_lit 51) .leaf) (nat_lit 158456325028528677459160269106)
  (nat_lit 51) .leaf) (nat_lit 158456325028528677463705849906) (nat_lit 51) (.node (.node .leaf
  (nat_lit 158456325028528677528131403811) (nat_lit 51) .leaf) (nat_lit
  158456325028528678631954846003) (nat_lit 51) .leaf))))))
theorem hP57 : tP57.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As57 tP57) = true
  :=
  by decide +kernel
theorem hQ57 : tQ57.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et57 tP57 tQ57) = true :=
  by decide +kernel
theorem class57 : PoleClass 3 6 A57 E57 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V57 (nat_lit 72) tP57 tQ57 p l :=
  poleClass_of_checks F57 (As := As57) (nz := (nat_lit 4095)) (Es := Es57)
    (Et := Et57) (C := C57) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP57 hQ57 (by decide +kernel)
theorem codes57 : codesOk 3 6 (nat_lit 61) A57 E57 tE57 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 57. -/
def tL57 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) (.node .leaf (nat_lit 1118483) (nat_lit 2) .leaf)) (nat_lit 1118497)
  (nat_lit 2) (.node (.node .leaf (nat_lit 1118498) (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit
  2) .leaf)) (nat_lit 1118737) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 1118738) (nat_lit
  1) .leaf) (nat_lit 1118753) (nat_lit 1) .leaf) (nat_lit 1118993) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1122577) (nat_lit 1) .leaf) (nat_lit 1122593) (nat_lit 1) .leaf))) (nat_lit 1122833)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1184017) (nat_lit 1) .leaf) (nat_lit
  1184033) (nat_lit 1) .leaf) (nat_lit 1184273) (nat_lit 0) (.node (.node .leaf (nat_lit 1188113)
  (nat_lit 1) .leaf) (nat_lit 2167057) (nat_lit 1) .leaf)) (nat_lit 2167058) (nat_lit 1) (.node
  (.node (.node .leaf (nat_lit 2167073) (nat_lit 1) .leaf) (nat_lit 2167313) (nat_lit 1) .leaf)
  (nat_lit 2171153) (nat_lit 0) (.node (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf) (nat_lit
  2232594) (nat_lit 0) .leaf)))) (nat_lit 3215633) (nat_lit 1) (.node (.node (.node (.node (.node
  .leaf (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) .leaf) (nat_lit
  17895713) (nat_lit 3) (.node (.node .leaf (nat_lit 17895953) (nat_lit 3) .leaf) (nat_lit
  17895969) (nat_lit 2) .leaf)) (nat_lit 17899793) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  17899809) (nat_lit 2) .leaf) (nat_lit 17900049) (nat_lit 1) .leaf) (nat_lit 17961233) (nat_lit
  3) (.node (.node .leaf (nat_lit 17961249) (nat_lit 2) .leaf) (nat_lit 17961489) (nat_lit 1)
  .leaf))) (nat_lit 17965329) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 18944273)
  (nat_lit 3) .leaf) (nat_lit 18944289) (nat_lit 2) .leaf) (nat_lit 18944529) (nat_lit 1) (.node
  (.node .leaf (nat_lit 18948369) (nat_lit 1) .leaf) (nat_lit 19009809) (nat_lit 1) .leaf))
  (nat_lit 34672913) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34672914) (nat_lit 3) .leaf)
  (nat_lit 34673169) (nat_lit 3) .leaf) (nat_lit 34677009) (nat_lit 3) (.node (.node .leaf
  (nat_lit 34738449) (nat_lit 3) .leaf) (nat_lit 35721489) (nat_lit 3) .leaf)))))
theorem labs57 : tL57.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V57 (nat_lit 72) tP57 tQ57 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 57 with their checks. -/
noncomputable def cert57 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 61), A57, E57, tE57, tL57, _, class57, codes57, labs57⟩

end QED.FourLoop.SetThree.Num.PoleAll
