/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone15
public import QED.FourLoop.SetThree.Num.PoleAll.Cone16

/-!
# Classes of faces: tables of the pole orders

For the classes 41 to 43 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP41 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf)) (nat_lit 18) (nat_lit 2) (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit
  33) (nat_lit 10) (.node .leaf (nat_lit 49) (nat_lit 10) .leaf))) (nat_lit 256) (nat_lit 17)
  (.node (.node (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) (.node
  .leaf (nat_lit 272) (nat_lit 10) .leaf)) (nat_lit 273) (nat_lit 3) (.node (.node .leaf (nat_lit
  274) (nat_lit 3) .leaf) (nat_lit 288) (nat_lit 10) (.node .leaf (nat_lit 289) (nat_lit 11)
  .leaf)))) (nat_lit 290) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 305) (nat_lit 11)
  .leaf) (nat_lit 306) (nat_lit 3) (.node .leaf (nat_lit 512) (nat_lit 17) .leaf)) (nat_lit 513)
  (nat_lit 18) (.node (.node .leaf (nat_lit 514) (nat_lit 2) .leaf) (nat_lit 528) (nat_lit 18)
  (.node .leaf (nat_lit 529) (nat_lit 19) .leaf))) (nat_lit 530) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 544) (nat_lit 10) .leaf) (nat_lit 545) (nat_lit 11) (.node .leaf (nat_lit 546)
  (nat_lit 3) .leaf)) (nat_lit 768) (nat_lit 17) (.node (.node .leaf (nat_lit 769) (nat_lit 18)
  .leaf) (nat_lit 770) (nat_lit 2) (.node .leaf (nat_lit 784) (nat_lit 18) .leaf))))) (nat_lit
  785) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 786) (nat_lit 3) .leaf)
  (nat_lit 4096) (nat_lit 25) (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf)) (nat_lit 4608)
  (nat_lit 18) (.node (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8448) (nat_lit 26)
  (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf))) (nat_lit 65792) (nat_lit 18) (.node (.node
  (.node .leaf (nat_lit 66048) (nat_lit 18) .leaf) (nat_lit 131072) (nat_lit 33) (.node .leaf
  (nat_lit 131328) (nat_lit 34) .leaf)) (nat_lit 1048576) (nat_lit 41) (.node (.node .leaf
  (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 1048608) (nat_lit 10) (.node .leaf (nat_lit
  1048609) (nat_lit 10) .leaf)))) (nat_lit 1048610) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 1048624) (nat_lit 10) .leaf) (nat_lit 1048625) (nat_lit 10) (.node .leaf (nat_lit
  1048626) (nat_lit 2) .leaf)) (nat_lit 1048832) (nat_lit 18) (.node (.node .leaf (nat_lit
  1048848) (nat_lit 11) .leaf) (nat_lit 1048864) (nat_lit 11) (.node .leaf (nat_lit 1048865)
  (nat_lit 11) .leaf))) (nat_lit 1048866) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1048880)
  (nat_lit 11) .leaf) (nat_lit 1048881) (nat_lit 11) (.node .leaf (nat_lit 1048882) (nat_lit 3)
  .leaf)) (nat_lit 1049088) (nat_lit 18) (.node (.node .leaf (nat_lit 1049104) (nat_lit 19) .leaf)
  (nat_lit 1049120) (nat_lit 11) (.node .leaf (nat_lit 1049121) (nat_lit 11) .leaf)))))) (nat_lit
  1049122) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1049344)
  (nat_lit 18) .leaf) (nat_lit 1049360) (nat_lit 19) .leaf) (nat_lit 1052672) (nat_lit 26) (.node
  .leaf (nat_lit 1052928) (nat_lit 19) .leaf)) (nat_lit 1053184) (nat_lit 19) (.node (.node .leaf
  (nat_lit 1056768) (nat_lit 26) .leaf) (nat_lit 1057024) (nat_lit 27) (.node .leaf (nat_lit
  1114112) (nat_lit 34) .leaf))) (nat_lit 1114368) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 1114624) (nat_lit 19) .leaf) (nat_lit 1179648) (nat_lit 34) (.node .leaf (nat_lit
  1179904) (nat_lit 35) .leaf)) (nat_lit 2097152) (nat_lit 41) (.node (.node .leaf (nat_lit
  2097168) (nat_lit 42) .leaf) (nat_lit 2097184) (nat_lit 10) (.node .leaf (nat_lit 2097200)
  (nat_lit 10) .leaf)))) (nat_lit 2097201) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit
  2097202) (nat_lit 2) .leaf) (nat_lit 2097408) (nat_lit 42) (.node .leaf (nat_lit 2097424)
  (nat_lit 43) .leaf)) (nat_lit 2097440) (nat_lit 11) (.node (.node .leaf (nat_lit 2097456)
  (nat_lit 11) .leaf) (nat_lit 2097457) (nat_lit 11) (.node .leaf (nat_lit 2097458) (nat_lit 3)
  .leaf))) (nat_lit 2097680) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 2097696) (nat_lit
  11) .leaf) (nat_lit 2101248) (nat_lit 42) (.node .leaf (nat_lit 2101264) (nat_lit 42) .leaf))
  (nat_lit 2101504) (nat_lit 43) (.node (.node .leaf (nat_lit 2101520) (nat_lit 43) .leaf)
  (nat_lit 2101760) (nat_lit 19) (.node .leaf (nat_lit 2101776) (nat_lit 19) .leaf))))) (nat_lit
  2105344) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 2105600) (nat_lit 27)
  .leaf) (nat_lit 2162688) (nat_lit 42) (.node .leaf (nat_lit 2162704) (nat_lit 42) .leaf))
  (nat_lit 2162944) (nat_lit 43) (.node (.node .leaf (nat_lit 2162960) (nat_lit 43) .leaf)
  (nat_lit 2163200) (nat_lit 19) (.node .leaf (nat_lit 2163216) (nat_lit 19) .leaf))) (nat_lit
  2228224) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 2228480) (nat_lit 35) .leaf) (nat_lit
  3145744) (nat_lit 42) (.node .leaf (nat_lit 3145760) (nat_lit 10) .leaf)) (nat_lit 3145776)
  (nat_lit 10) (.node (.node .leaf (nat_lit 3146000) (nat_lit 43) .leaf) (nat_lit 3146016)
  (nat_lit 11) (.node .leaf (nat_lit 3146032) (nat_lit 11) .leaf)))) (nat_lit 3149840) (nat_lit
  42) (.node (.node (.node (.node .leaf (nat_lit 3149856) (nat_lit 10) .leaf) (nat_lit 3150096)
  (nat_lit 43) (.node .leaf (nat_lit 3150112) (nat_lit 11) .leaf)) (nat_lit 3153936) (nat_lit 26)
  (.node (.node .leaf (nat_lit 3154192) (nat_lit 27) .leaf) (nat_lit 3211280) (nat_lit 42) (.node
  .leaf (nat_lit 3211296) (nat_lit 10) .leaf))) (nat_lit 3211536) (nat_lit 43) (.node (.node
  (.node .leaf (nat_lit 3211552) (nat_lit 11) .leaf) (nat_lit 3215376) (nat_lit 42) (.node .leaf
  (nat_lit 3215392) (nat_lit 10) .leaf)) (nat_lit 3215632) (nat_lit 43) (.node (.node .leaf
  (nat_lit 3215648) (nat_lit 11) .leaf) (nat_lit 3276816) (nat_lit 34) (.node .leaf (nat_lit
  3277072) (nat_lit 35) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ41 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914323419648)
  (nat_lit 49) .leaf) (nat_lit 75557863725914323419664) (nat_lit 50) .leaf) (nat_lit
  75557863725914323419665) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914323419681)
  (nat_lit 51) .leaf) (nat_lit 75557863725914323419904) (nat_lit 49) .leaf)) (nat_lit
  75557863725914323419905) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  75557863725914323419920) (nat_lit 50) .leaf) (nat_lit 75557863725914323419921) (nat_lit 51)
  .leaf) (nat_lit 75557863725914323419922) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914323419937) (nat_lit 51) .leaf) (nat_lit 75557863725914323419938) (nat_lit 51)
  .leaf))) (nat_lit 75557863725914323423744) (nat_lit 50) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914323424000) (nat_lit 50) .leaf) (nat_lit 75557863725914323485184) (nat_lit
  50) .leaf) (nat_lit 75557863725914323485440) (nat_lit 50) (.node (.node .leaf (nat_lit
  75557863725914324467984) (nat_lit 50) .leaf) (nat_lit 75557863725914324468000) (nat_lit 50)
  .leaf)) (nat_lit 75557863725914324468001) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914324468017) (nat_lit 51) .leaf) (nat_lit 75557863725914324468240) (nat_lit 51)
  .leaf) (nat_lit 75557863725914324468256) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914324468257) (nat_lit 51) .leaf) (nat_lit 75557863725914324468258) (nat_lit 51)
  .leaf)))) (nat_lit 75557863725914324468273) (nat_lit 51) (.node (.node (.node (.node (.node
  .leaf (nat_lit 75557863725914324468274) (nat_lit 51) .leaf) (nat_lit 75557863725914324468496)
  (nat_lit 51) .leaf) (nat_lit 75557863725914324468512) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914324468513) (nat_lit 51) .leaf) (nat_lit 75557863725914324468514) (nat_lit 51)
  .leaf)) (nat_lit 75557863725914324472064) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  75557863725914324472080) (nat_lit 50) .leaf) (nat_lit 75557863725914324472320) (nat_lit 51)
  .leaf) (nat_lit 75557863725914324472336) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914324472576) (nat_lit 51) .leaf) (nat_lit 75557863725914324472592) (nat_lit 51)
  .leaf))) (nat_lit 75557863725914324476160) (nat_lit 50) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914324476416) (nat_lit 51) .leaf) (nat_lit 75557863725914324533504) (nat_lit
  50) .leaf) (nat_lit 75557863725914324533520) (nat_lit 50) (.node (.node .leaf (nat_lit
  75557863725914324533760) (nat_lit 51) .leaf) (nat_lit 75557863725914324533776) (nat_lit 51)
  .leaf)) (nat_lit 75557863725914324534016) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914324534032) (nat_lit 51) .leaf) (nat_lit 75557863725914324599040) (nat_lit 50)
  .leaf) (nat_lit 75557863725914324599296) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914325516336) (nat_lit 50) .leaf) (nat_lit 75557863725914325516337) (nat_lit 50)
  .leaf))))) (nat_lit 75557863725914325516592) (nat_lit 51) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 75557863725914325516593) (nat_lit 51) .leaf) (nat_lit
  75557863725914325516594) (nat_lit 51) .leaf) (nat_lit 75557863725914325516848) (nat_lit 51)
  (.node (.node .leaf (nat_lit 75557863725914325516849) (nat_lit 51) .leaf) (nat_lit
  75557863725914325516850) (nat_lit 51) .leaf)) (nat_lit 75557863725914325520416) (nat_lit 50)
  (.node (.node (.node .leaf (nat_lit 75557863725914325520672) (nat_lit 51) .leaf) (nat_lit
  75557863725914325520928) (nat_lit 51) .leaf) (nat_lit 75557863725914325521184) (nat_lit 51)
  (.node (.node .leaf (nat_lit 75557863725914325524496) (nat_lit 50) .leaf) (nat_lit
  75557863725914325524752) (nat_lit 51) .leaf))) (nat_lit 75557863725914325525008) (nat_lit 51)
  (.node (.node (.node (.node .leaf (nat_lit 75557863725914325581856) (nat_lit 50) .leaf) (nat_lit
  75557863725914325582112) (nat_lit 51) .leaf) (nat_lit 75557863725914325582368) (nat_lit 51)
  (.node (.node .leaf (nat_lit 75557863725914325582624) (nat_lit 51) .leaf) (nat_lit
  75557863725914325585936) (nat_lit 50) .leaf)) (nat_lit 75557863725914325586192) (nat_lit 50)
  (.node (.node (.node .leaf (nat_lit 75557863725914325586208) (nat_lit 51) .leaf) (nat_lit
  75557863725914325586448) (nat_lit 51) .leaf) (nat_lit 75557863725914325586464) (nat_lit 51)
  (.node (.node .leaf (nat_lit 75557863725914325586704) (nat_lit 51) .leaf) (nat_lit
  75557863725914325647376) (nat_lit 50) .leaf)))) (nat_lit 75557863725914325647632) (nat_lit 51)
  (.node (.node (.node (.node (.node .leaf (nat_lit 75557863725914325647888) (nat_lit 51) .leaf)
  (nat_lit 75557863725914326634544) (nat_lit 50) .leaf) (nat_lit 75557863725914326634800) (nat_lit
  51) (.node (.node .leaf (nat_lit 75557863725914326635056) (nat_lit 51) .leaf) (nat_lit
  75557863725914326638624) (nat_lit 50) .leaf)) (nat_lit 75557863725914326638880) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 75557863725914326639136) (nat_lit 51) .leaf) (nat_lit
  75557863725914326700064) (nat_lit 50) .leaf) (nat_lit 75557863725914326700320) (nat_lit 51)
  (.node (.node .leaf (nat_lit 75557863725914326700576) (nat_lit 51) .leaf) (nat_lit
  151115727451828647891745) (nat_lit 51) .leaf))) (nat_lit 151115727451828647953185) (nat_lit 51)
  (.node (.node (.node (.node .leaf (nat_lit 151115727451828647957264) (nat_lit 51) .leaf)
  (nat_lit 151115727451828649005617) (nat_lit 51) .leaf) (nat_lit 151115727451828649005873)
  (nat_lit 51) (.node (.node .leaf (nat_lit 151115727451828649005874) (nat_lit 51) .leaf) (nat_lit
  151115727451828649009696) (nat_lit 51) .leaf)) (nat_lit 151115727451828649009952) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 151115727451828649071136) (nat_lit 51) .leaf) (nat_lit
  151115727451828649071392) (nat_lit 51) .leaf) (nat_lit 151115727451828650123824) (nat_lit 51)
  (.node .leaf (nat_lit 151115727451828650124080) (nat_lit 51) .leaf))))))
theorem hP41 : tP41.all (stepPk (nat_lit 2401919801264264) (nat_lit 127) As41 tP41) = true :=
  by decide +kernel
theorem hQ41 : tQ41.all (stepQk (nat_lit 2401919801264264) (nat_lit 143165576) (nat_lit 52) Et41
  tP41 tQ41) = true :=
  by decide +kernel
theorem class41 : PoleClass 3 6 A41 E41 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V41 (nat_lit 52) tP41 tQ41 p l :=
  poleClass_of_checks F41 (As := As41) (nz := (nat_lit 127)) (Es := Es41)
    (Et := Et41) (C := C41) (mk := (nat_lit 1351815776311528754169261392573515162616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP41 hQ41 (by decide +kernel)
theorem codes41 : codesOk 3 6 (nat_lit 45) A41 E41 tE41 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 41. -/
def tL41 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit 1118737)
  (nat_lit 2) .leaf)) (nat_lit 1118738) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1122577)
  (nat_lit 2) .leaf) (nat_lit 1122578) (nat_lit 2) .leaf) (nat_lit 1122593) (nat_lit 2) (.node
  .leaf (nat_lit 1184017) (nat_lit 1) .leaf))) (nat_lit 1184018) (nat_lit 2) (.node (.node (.node
  (.node .leaf (nat_lit 1188113) (nat_lit 0) .leaf) (nat_lit 2167057) (nat_lit 1) .leaf) (nat_lit
  2171153) (nat_lit 0) (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf)) (nat_lit 17895698)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17895713) (nat_lit 3) .leaf) (nat_lit 17895953)
  (nat_lit 3) .leaf) (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit 17899809) (nat_lit 3)
  .leaf)))) (nat_lit 17961233) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  17961249) (nat_lit 3) .leaf) (nat_lit 17965329) (nat_lit 2) .leaf) (nat_lit 18944273) (nat_lit
  3) (.node .leaf (nat_lit 18944289) (nat_lit 3) .leaf)) (nat_lit 18948369) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 19009809) (nat_lit 1) .leaf) (nat_lit 34672913) (nat_lit 3) .leaf)
  (nat_lit 34672914) (nat_lit 3) (.node .leaf (nat_lit 34672929) (nat_lit 3) .leaf))) (nat_lit
  34673169) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf)
  (nat_lit 34738449) (nat_lit 3) .leaf) (nat_lit 34738465) (nat_lit 3) (.node .leaf (nat_lit
  34742545) (nat_lit 3) .leaf)) (nat_lit 35721489) (nat_lit 3) (.node (.node .leaf (nat_lit
  35721505) (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) (.node .leaf (nat_lit 35787025)
  (nat_lit 3) .leaf)))))
theorem labs41 : tL41.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V41 (nat_lit 52) tP41 tQ41 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 41 with their checks. -/
noncomputable def cert41 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 45), A41, E41, tE41, tL41, _, class41, codes41, labs41⟩

/-- The orders for the states without numerators. -/
def tP42 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9)
  (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit
  257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 512)
  (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node (.node .leaf (nat_lit 514) (nat_lit 2)
  .leaf) (nat_lit 768) (nat_lit 17) .leaf))) (nat_lit 769) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 770) (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4112)
  (nat_lit 10) (.node (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf) (nat_lit 4608) (nat_lit 18)
  .leaf)) (nat_lit 4864) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 8192) (nat_lit 25)
  .leaf) (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8448) (nat_lit 26) (.node (.node .leaf
  (nat_lit 8704) (nat_lit 18) .leaf) (nat_lit 12288) (nat_lit 25) .leaf)))) (nat_lit 12544)
  (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)
  (nat_lit 1048576) (nat_lit 41) (.node .leaf (nat_lit 1048577) (nat_lit 2) .leaf)) (nat_lit
  1052672) (nat_lit 26) (.node (.node .leaf (nat_lit 1056768) (nat_lit 26) .leaf) (nat_lit
  1060864) (nat_lit 26) .leaf)) (nat_lit 1114112) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  2101248) (nat_lit 42) .leaf) (nat_lit 2105344) (nat_lit 26) .leaf) (nat_lit 2109440) (nat_lit
  26) (.node (.node .leaf (nat_lit 2166784) (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit 49)
  .leaf))) (nat_lit 16777472) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 16777728)
  (nat_lit 18) .leaf) (nat_lit 16777984) (nat_lit 18) .leaf) (nat_lit 16777985) (nat_lit 18)
  (.node (.node .leaf (nat_lit 16842752) (nat_lit 34) .leaf) (nat_lit 33554688) (nat_lit 50)
  .leaf)) (nat_lit 33554944) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 33555200) (nat_lit
  18) .leaf) (nat_lit 33620224) (nat_lit 50) .leaf) (nat_lit 268435456) (nat_lit 57) (.node (.node
  .leaf (nat_lit 268435457) (nat_lit 2) .leaf) (nat_lit 268435472) (nat_lit 10) .leaf)))))
  (nat_lit 268435473) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  268435712) (nat_lit 18) .leaf) (nat_lit 268435713) (nat_lit 3) (.node .leaf (nat_lit 268435714)
  (nat_lit 3) .leaf)) (nat_lit 268435968) (nat_lit 18) (.node (.node .leaf (nat_lit 268435969)
  (nat_lit 19) .leaf) (nat_lit 268435970) (nat_lit 3) .leaf)) (nat_lit 268436224) (nat_lit 18)
  (.node (.node (.node .leaf (nat_lit 268436225) (nat_lit 19) .leaf) (nat_lit 268436226) (nat_lit
  3) .leaf) (nat_lit 268439552) (nat_lit 26) (.node (.node .leaf (nat_lit 268439568) (nat_lit 11)
  .leaf) (nat_lit 268439808) (nat_lit 19) .leaf))) (nat_lit 268440064) (nat_lit 19) (.node (.node
  (.node (.node .leaf (nat_lit 268440320) (nat_lit 19) .leaf) (nat_lit 268443648) (nat_lit 26)
  .leaf) (nat_lit 268443664) (nat_lit 27) (.node (.node .leaf (nat_lit 268443904) (nat_lit 27)
  .leaf) (nat_lit 268444160) (nat_lit 19) .leaf)) (nat_lit 268447744) (nat_lit 26) (.node (.node
  (.node .leaf (nat_lit 268448000) (nat_lit 27) .leaf) (nat_lit 269484032) (nat_lit 42) .leaf)
  (nat_lit 269484033) (nat_lit 3) (.node (.node .leaf (nat_lit 269488128) (nat_lit 27) .leaf)
  (nat_lit 269492224) (nat_lit 27) .leaf)))) (nat_lit 269496320) (nat_lit 27) (.node (.node (.node
  (.node (.node .leaf (nat_lit 270536704) (nat_lit 43) .leaf) (nat_lit 270540800) (nat_lit 27)
  .leaf) (nat_lit 270544896) (nat_lit 27) (.node (.node .leaf (nat_lit 270602240) (nat_lit 43)
  .leaf) (nat_lit 285212672) (nat_lit 50) .leaf)) (nat_lit 285212928) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 285213184) (nat_lit 19) .leaf) (nat_lit 285213440) (nat_lit 19) .leaf)
  (nat_lit 285213441) (nat_lit 19) (.node (.node .leaf (nat_lit 286326784) (nat_lit 35) .leaf)
  (nat_lit 301990144) (nat_lit 51) .leaf))) (nat_lit 301990400) (nat_lit 19) (.node (.node (.node
  (.node .leaf (nat_lit 301990656) (nat_lit 19) .leaf) (nat_lit 302055680) (nat_lit 51) .leaf)
  (nat_lit 536870912) (nat_lit 57) (.node (.node .leaf (nat_lit 536871168) (nat_lit 58) .leaf)
  (nat_lit 536871169) (nat_lit 59) .leaf)) (nat_lit 536871424) (nat_lit 18) (.node (.node (.node
  .leaf (nat_lit 536871425) (nat_lit 19) .leaf) (nat_lit 536871680) (nat_lit 18) .leaf) (nat_lit
  536871681) (nat_lit 19) (.node (.node .leaf (nat_lit 536875008) (nat_lit 58) .leaf) (nat_lit
  536875264) (nat_lit 59) .leaf)))))) (nat_lit 536875520) (nat_lit 19) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 536875776) (nat_lit 19) .leaf) (nat_lit 536879104) (nat_lit
  26) (.node .leaf (nat_lit 536879360) (nat_lit 27) .leaf)) (nat_lit 536879616) (nat_lit 19)
  (.node (.node .leaf (nat_lit 536883200) (nat_lit 26) .leaf) (nat_lit 536883456) (nat_lit 27)
  .leaf)) (nat_lit 537919488) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 537919744) (nat_lit
  58) .leaf) (nat_lit 537919745) (nat_lit 59) .leaf) (nat_lit 537923584) (nat_lit 59) (.node
  (.node .leaf (nat_lit 537923840) (nat_lit 59) .leaf) (nat_lit 537927680) (nat_lit 27) .leaf)))
  (nat_lit 537927936) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 537931776) (nat_lit
  27) .leaf) (nat_lit 537932032) (nat_lit 27) .leaf) (nat_lit 538972160) (nat_lit 43) (.node
  (.node .leaf (nat_lit 538976256) (nat_lit 27) .leaf) (nat_lit 538980352) (nat_lit 27) .leaf))
  (nat_lit 553648128) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 553648384) (nat_lit 59)
  .leaf) (nat_lit 553648640) (nat_lit 19) .leaf) (nat_lit 553648896) (nat_lit 19) (.node (.node
  .leaf (nat_lit 553648897) (nat_lit 19) .leaf) (nat_lit 553652224) (nat_lit 58) .leaf))))
  (nat_lit 553652480) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit 553652736)
  (nat_lit 19) .leaf) (nat_lit 553652992) (nat_lit 19) .leaf) (nat_lit 554696704) (nat_lit 58)
  (.node (.node .leaf (nat_lit 554696960) (nat_lit 59) .leaf) (nat_lit 554700800) (nat_lit 59)
  .leaf)) (nat_lit 554701056) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 555814912) (nat_lit
  43) .leaf) (nat_lit 570425600) (nat_lit 51) .leaf) (nat_lit 570425856) (nat_lit 19) (.node
  (.node .leaf (nat_lit 570426112) (nat_lit 19) .leaf) (nat_lit 571539456) (nat_lit 51) .leaf)))
  (nat_lit 571539712) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 805306624) (nat_lit
  58) .leaf) (nat_lit 805306880) (nat_lit 18) .leaf) (nat_lit 805310464) (nat_lit 58) (.node
  (.node .leaf (nat_lit 805310720) (nat_lit 59) .leaf) (nat_lit 805310976) (nat_lit 19) .leaf))
  (nat_lit 805311232) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 805314560) (nat_lit 26)
  .leaf) (nat_lit 805314816) (nat_lit 27) .leaf) (nat_lit 805315072) (nat_lit 19) (.node (.node
  .leaf (nat_lit 805318912) (nat_lit 27) .leaf) (nat_lit 806354944) (nat_lit 58) .leaf)))))
  (nat_lit 806355200) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  806359040) (nat_lit 59) .leaf) (nat_lit 806359296) (nat_lit 59) (.node .leaf (nat_lit 806359552)
  (nat_lit 19) .leaf)) (nat_lit 806363136) (nat_lit 27) (.node (.node .leaf (nat_lit 806363392)
  (nat_lit 27) .leaf) (nat_lit 806363648) (nat_lit 19) .leaf)) (nat_lit 806367232) (nat_lit 27)
  (.node (.node (.node .leaf (nat_lit 806367488) (nat_lit 27) .leaf) (nat_lit 807407616) (nat_lit
  43) .leaf) (nat_lit 807407872) (nat_lit 43) (.node (.node .leaf (nat_lit 807411712) (nat_lit 27)
  .leaf) (nat_lit 807411968) (nat_lit 27) .leaf))) (nat_lit 807415808) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 807416064) (nat_lit 27) .leaf) (nat_lit 822083584) (nat_lit 58)
  .leaf) (nat_lit 822083840) (nat_lit 59) (.node (.node .leaf (nat_lit 822084096) (nat_lit 19)
  .leaf) (nat_lit 822084352) (nat_lit 19) .leaf)) (nat_lit 822087680) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 822087936) (nat_lit 59) .leaf) (nat_lit 822088192) (nat_lit 19) .leaf)
  (nat_lit 822088448) (nat_lit 19) (.node (.node .leaf (nat_lit 822092032) (nat_lit 27) .leaf)
  (nat_lit 822092288) (nat_lit 19) .leaf)))) (nat_lit 823132160) (nat_lit 58) (.node (.node (.node
  (.node (.node .leaf (nat_lit 823132416) (nat_lit 59) .leaf) (nat_lit 823132672) (nat_lit 19)
  .leaf) (nat_lit 823136256) (nat_lit 59) (.node (.node .leaf (nat_lit 823136512) (nat_lit 59)
  .leaf) (nat_lit 823136768) (nat_lit 19) .leaf)) (nat_lit 823140352) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 823140608) (nat_lit 27) .leaf) (nat_lit 823140864) (nat_lit 19) .leaf)
  (nat_lit 824184832) (nat_lit 43) (.node (.node .leaf (nat_lit 824185088) (nat_lit 43) .leaf)
  (nat_lit 824188928) (nat_lit 27) .leaf))) (nat_lit 824189184) (nat_lit 27) (.node (.node (.node
  (.node .leaf (nat_lit 838861056) (nat_lit 51) .leaf) (nat_lit 838861312) (nat_lit 19) .leaf)
  (nat_lit 838861568) (nat_lit 19) (.node (.node .leaf (nat_lit 838865152) (nat_lit 51) .leaf)
  (nat_lit 838865408) (nat_lit 19) .leaf)) (nat_lit 838865664) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 839909632) (nat_lit 51) .leaf) (nat_lit 839909888) (nat_lit 19) .leaf) (nat_lit
  839913728) (nat_lit 51) (.node (.node .leaf (nat_lit 839913984) (nat_lit 19) .leaf) (nat_lit
  841027840) (nat_lit 43) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ42 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  19342813113834066795298816) (nat_lit 48) .leaf) (nat_lit 19342813113834066795299072) (nat_lit
  49) .leaf) (nat_lit 19342813113834066795299073) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066795299074) (nat_lit 50) .leaf)) (nat_lit 19342813113834066795299088) (nat_lit
  49) (.node (.node (.node .leaf (nat_lit 19342813113834066795299089) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795299328) (nat_lit 49) .leaf) (nat_lit 19342813113834066795299329) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066795299330) (nat_lit 50) .leaf))) (nat_lit
  19342813113834066795299584) (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066795299585) (nat_lit 50) .leaf) (nat_lit 19342813113834066795299586) (nat_lit
  50) .leaf) (nat_lit 19342813113834066795302912) (nat_lit 49) (.node .leaf (nat_lit
  19342813113834066795302913) (nat_lit 49) .leaf)) (nat_lit 19342813113834066795302928) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 19342813113834066795302929) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795303168) (nat_lit 49) .leaf) (nat_lit 19342813113834066795303169) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066795303184) (nat_lit 50) .leaf)))) (nat_lit
  19342813113834066795303185) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066795303424) (nat_lit 50) .leaf) (nat_lit 19342813113834066795303425) (nat_lit
  50) .leaf) (nat_lit 19342813113834066795303680) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066795303681) (nat_lit 50) .leaf)) (nat_lit 19342813113834066795307008) (nat_lit
  49) (.node (.node (.node .leaf (nat_lit 19342813113834066795307024) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795307264) (nat_lit 50) .leaf) (nat_lit 19342813113834066795307280) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066795307520) (nat_lit 50) .leaf))) (nat_lit
  19342813113834066795311104) (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066795311360) (nat_lit 50) .leaf) (nat_lit 19342813113834066795364352) (nat_lit
  49) .leaf) (nat_lit 19342813113834066796351488) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066796355584) (nat_lit 50) .leaf)) (nat_lit 19342813113834066796359680) (nat_lit
  50) (.node (.node .leaf (nat_lit 19342813113834066796417024) (nat_lit 50) .leaf) (nat_lit
  19342813113834066812076288) (nat_lit 50) (.node .leaf (nat_lit 19342813113834066812076544)
  (nat_lit 50) .leaf))))) (nat_lit 19342813113834066812076800) (nat_lit 50) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 19342813113834066812076801) (nat_lit 50) .leaf) (nat_lit
  19342813113834066812141824) (nat_lit 50) .leaf) (nat_lit 19342813113834067063734784) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834067063734785) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067063734786) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  19342813113834067063735040) (nat_lit 50) .leaf) (nat_lit 19342813113834067063735041) (nat_lit
  51) .leaf) (nat_lit 19342813113834067063735042) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067063738624) (nat_lit 50) .leaf))) (nat_lit 19342813113834067063738625) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 19342813113834067063738640) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067063738641) (nat_lit 51) .leaf) (nat_lit 19342813113834067063738880)
  (nat_lit 51) (.node .leaf (nat_lit 19342813113834067063738881) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067063739136) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  19342813113834067063739137) (nat_lit 51) .leaf) (nat_lit 19342813113834067063742464) (nat_lit
  50) .leaf) (nat_lit 19342813113834067063742480) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067063742720) (nat_lit 51) .leaf)))) (nat_lit 19342813113834067063742736) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 19342813113834067063742976) (nat_lit 51)
  .leaf) (nat_lit 19342813113834067063743232) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063746560) (nat_lit 50) (.node .leaf (nat_lit 19342813113834067063746816)
  (nat_lit 51) .leaf)) (nat_lit 19342813113834067063747072) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 19342813113834067064787200) (nat_lit 51) .leaf) (nat_lit
  19342813113834067064787201) (nat_lit 51) .leaf) (nat_lit 19342813113834067064791040) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067064791296) (nat_lit 51) .leaf))) (nat_lit
  19342813113834067064795136) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067064795392) (nat_lit 51) .leaf) (nat_lit 19342813113834067065839616) (nat_lit
  51) .leaf) (nat_lit 19342813113834067065843712) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067065905152) (nat_lit 51) .leaf)) (nat_lit 19342813113834067080512000) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067080512256) (nat_lit 51) .leaf) (nat_lit
  19342813113834067080512257) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067080515840)
  (nat_lit 51) .leaf)))))) (nat_lit 19342813113834067080516096) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 19342813113834067080516352) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067081629952) (nat_lit 51) .leaf) (nat_lit 19342813113834067097289216)
  (nat_lit 51) (.node .leaf (nat_lit 19342813113834067097289472) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067097354752) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  19342813113834067332174337) (nat_lit 51) .leaf) (nat_lit 19342813113834067332174593) (nat_lit
  51) .leaf) (nat_lit 19342813113834067332178432) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067332178688) (nat_lit 51) .leaf))) (nat_lit 19342813113834067332182528) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 19342813113834067333222913) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067333226752) (nat_lit 51) .leaf) (nat_lit 19342813113834067333227008)
  (nat_lit 51) (.node .leaf (nat_lit 19342813113834067333230848) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067333231104) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  19342813113834067334275328) (nat_lit 51) .leaf) (nat_lit 19342813113834067334279168) (nat_lit
  51) .leaf) (nat_lit 19342813113834067334279424) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067348947713) (nat_lit 51) .leaf)))) (nat_lit 19342813113834067348951552) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 19342813113834067348951808) (nat_lit 51)
  .leaf) (nat_lit 19342813113834067348955648) (nat_lit 51) .leaf) (nat_lit
  19342813113834067348955904) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067350000128)
  (nat_lit 51) .leaf)) (nat_lit 19342813113834067350003968) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 19342813113834067350004224) (nat_lit 51) .leaf) (nat_lit
  19342813113834067351118080) (nat_lit 51) .leaf) (nat_lit 19342813113834067365724928) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067365728768) (nat_lit 51) .leaf))) (nat_lit
  19342813113834067365729024) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067366842880) (nat_lit 51) .leaf) (nat_lit 19342813113834067618439680) (nat_lit
  51) .leaf) (nat_lit 19342813113834067618439936) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067618443776) (nat_lit 51) .leaf)) (nat_lit 19342813113834067619488256) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067619492096) (nat_lit 51) .leaf) (nat_lit
  19342813113834067619492352) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067635213056)
  (nat_lit 51) .leaf))))) (nat_lit 19342813113834067635216896) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 19342813113834067635217152) (nat_lit 51) .leaf) (nat_lit
  19342813113834067636331008) (nat_lit 51) .leaf) (nat_lit 38685626227668133590602240) (nat_lit
  49) (.node .leaf (nat_lit 38685626227668133590602496) (nat_lit 50) .leaf)) (nat_lit
  38685626227668133590606080) (nat_lit 49) (.node (.node (.node .leaf (nat_lit
  38685626227668133590606336) (nat_lit 50) .leaf) (nat_lit 38685626227668133590606592) (nat_lit
  50) .leaf) (nat_lit 38685626227668133590610176) (nat_lit 50) (.node .leaf (nat_lit
  38685626227668133590610432) (nat_lit 50) .leaf))) (nat_lit 38685626227668133591654656) (nat_lit
  50) (.node (.node (.node (.node .leaf (nat_lit 38685626227668133591658496) (nat_lit 50) .leaf)
  (nat_lit 38685626227668133591658752) (nat_lit 50) .leaf) (nat_lit 38685626227668133591720192)
  (nat_lit 50) (.node .leaf (nat_lit 38685626227668133607375616) (nat_lit 50) .leaf)) (nat_lit
  38685626227668133607379456) (nat_lit 50) (.node (.node .leaf (nat_lit
  38685626227668133607379712) (nat_lit 50) .leaf) (nat_lit 38685626227668133607444992) (nat_lit
  50) (.node .leaf (nat_lit 38685626227668133859037954) (nat_lit 51) .leaf)))) (nat_lit
  38685626227668133859041792) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  38685626227668133859041809) (nat_lit 51) .leaf) (nat_lit 38685626227668133859042048) (nat_lit
  51) .leaf) (nat_lit 38685626227668133859042049) (nat_lit 51) (.node .leaf (nat_lit
  38685626227668133859045888) (nat_lit 51) .leaf)) (nat_lit 38685626227668133860090368) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 38685626227668133860094208) (nat_lit 51) .leaf) (nat_lit
  38685626227668133860094464) (nat_lit 51) .leaf) (nat_lit 38685626227668133875815168) (nat_lit
  51) (.node .leaf (nat_lit 38685626227668133875815169) (nat_lit 51) .leaf))) (nat_lit
  38685626227668133875819008) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  38685626227668133875819264) (nat_lit 51) .leaf) (nat_lit 38685626227668133876933120) (nat_lit
  51) .leaf) (nat_lit 38685626227668134145303297) (nat_lit 51) (.node .leaf (nat_lit
  38685626227668134145307392) (nat_lit 51) .leaf)) (nat_lit 38685626227668134146421248) (nat_lit
  51) (.node (.node .leaf (nat_lit 38685626227668134162146048) (nat_lit 51) .leaf) (nat_lit
  38685626227668134431634176) (nat_lit 51) (.node .leaf (nat_lit 58028439341502200672236288)
  (nat_lit 51) .leaf)))))))
theorem hP42 : tP42.all (stepPk (nat_lit 614891469123651720) (nat_lit 511) As42 tP42) = true :=
  by decide +kernel
theorem hQ42 : tQ42.all (stepQk (nat_lit 614891469123651720) (nat_lit 143165576) (nat_lit 60) Et42
  tP42 tQ42) = true :=
  by decide +kernel
theorem class42 : PoleClass 3 6 A42 E42 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V42 (nat_lit 60) tP42 tQ42 p l :=
  poleClass_of_checks F42 (As := As42) (nz := (nat_lit 511)) (Es := Es42)
    (Et := Et42) (C := C42) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP42 hQ42 (by decide +kernel)
theorem codes42 : codesOk 3 6 (nat_lit 47) A42 E42 tE42 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 42. -/
def tL42 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 2) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118484) (nat_lit 2) .leaf)) (nat_lit 1118497) (nat_lit 2) (.node (.node .leaf (nat_lit 1118498)
  (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit 2) (.node .leaf (nat_lit 1118529) (nat_lit 2)
  .leaf))) (nat_lit 1118737) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 1118738)
  (nat_lit 2) .leaf) (nat_lit 1118753) (nat_lit 2) .leaf) (nat_lit 1118993) (nat_lit 2) (.node
  .leaf (nat_lit 1118994) (nat_lit 2) .leaf)) (nat_lit 1122577) (nat_lit 2) (.node (.node .leaf
  (nat_lit 1122578) (nat_lit 2) .leaf) (nat_lit 1122593) (nat_lit 2) (.node .leaf (nat_lit
  1122833) (nat_lit 2) .leaf)))) (nat_lit 1184017) (nat_lit 1) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1184018) (nat_lit 1) .leaf) (nat_lit 1184033) (nat_lit 1) .leaf) (nat_lit
  1184049) (nat_lit 1) (.node .leaf (nat_lit 1184273) (nat_lit 1) .leaf)) (nat_lit 2167057)
  (nat_lit 1) (.node (.node .leaf (nat_lit 2167058) (nat_lit 1) .leaf) (nat_lit 2167073) (nat_lit
  1) (.node .leaf (nat_lit 2167089) (nat_lit 1) .leaf))) (nat_lit 2167313) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 2171153) (nat_lit 1) .leaf) (nat_lit 2232593) (nat_lit 0)
  .leaf) (nat_lit 2232609) (nat_lit 0) (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf))
  (nat_lit 17895698) (nat_lit 3) (.node (.node .leaf (nat_lit 17895699) (nat_lit 2) .leaf)
  (nat_lit 17895700) (nat_lit 2) (.node .leaf (nat_lit 17895713) (nat_lit 3) .leaf))))) (nat_lit
  17895714) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895729)
  (nat_lit 2) .leaf) (nat_lit 17895953) (nat_lit 3) .leaf) (nat_lit 17895954) (nat_lit 2) (.node
  .leaf (nat_lit 17895969) (nat_lit 2) .leaf)) (nat_lit 17896209) (nat_lit 2) (.node (.node .leaf
  (nat_lit 17899793) (nat_lit 3) .leaf) (nat_lit 17899794) (nat_lit 2) (.node .leaf (nat_lit
  17899809) (nat_lit 2) .leaf))) (nat_lit 17900049) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 17961233) (nat_lit 3) .leaf) (nat_lit 17961249) (nat_lit 2) .leaf) (nat_lit 17961265)
  (nat_lit 2) (.node .leaf (nat_lit 17961489) (nat_lit 2) .leaf)) (nat_lit 18944273) (nat_lit 3)
  (.node (.node .leaf (nat_lit 18944289) (nat_lit 2) .leaf) (nat_lit 18944305) (nat_lit 2) (.node
  .leaf (nat_lit 19009809) (nat_lit 1) .leaf)))) (nat_lit 19009825) (nat_lit 1) (.node (.node
  (.node (.node (.node .leaf (nat_lit 34672913) (nat_lit 3) .leaf) (nat_lit 34672929) (nat_lit 3)
  .leaf) (nat_lit 34673169) (nat_lit 3) (.node .leaf (nat_lit 34673185) (nat_lit 3) .leaf))
  (nat_lit 34673425) (nat_lit 3) (.node (.node .leaf (nat_lit 34677265) (nat_lit 3) .leaf)
  (nat_lit 34738449) (nat_lit 3) (.node .leaf (nat_lit 34738465) (nat_lit 3) .leaf))) (nat_lit
  34738481) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit
  35721505) (nat_lit 3) (.node .leaf (nat_lit 35721521) (nat_lit 2) .leaf)) (nat_lit 35721745)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35787025) (nat_lit 3) .leaf) (nat_lit 35787041)
  (nat_lit 2) (.node .leaf (nat_lit 52564257) (nat_lit 3) .leaf))))))
theorem labs42 : tL42.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V42 (nat_lit 60) tP42 tQ42 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 42 with their checks. -/
noncomputable def cert42 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 47), A42, E42, tE42, tL42, _, class42, codes42, labs42⟩

/-- The orders for the states without numerators. -/
def tP43 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) (.node (.node .leaf (nat_lit 32) (nat_lit 9)
  .leaf) (nat_lit 33) (nat_lit 10) .leaf)) (nat_lit 34) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 274) (nat_lit 2)
  (.node (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 8192) (nat_lit 25) .leaf)))
  (nat_lit 12288) (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 65536) (nat_lit 33)
  .leaf) (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 69632) (nat_lit 26) (.node (.node .leaf
  (nat_lit 73728) (nat_lit 26) .leaf) (nat_lit 77824) (nat_lit 26) .leaf)) (nat_lit 135168)
  (nat_lit 34) (.node (.node (.node .leaf (nat_lit 139264) (nat_lit 26) .leaf) (nat_lit 143360)
  (nat_lit 26) .leaf) (nat_lit 1048576) (nat_lit 41) (.node (.node .leaf (nat_lit 1048592)
  (nat_lit 10) .leaf) (nat_lit 1052672) (nat_lit 26) .leaf)))) (nat_lit 1056768) (nat_lit 26)
  (.node (.node (.node (.node (.node .leaf (nat_lit 2101248) (nat_lit 42) .leaf) (nat_lit
  16777216) (nat_lit 49) .leaf) (nat_lit 16781312) (nat_lit 26) (.node (.node .leaf (nat_lit
  16785408) (nat_lit 26) .leaf) (nat_lit 16789504) (nat_lit 26) .leaf)) (nat_lit 16855040)
  (nat_lit 26) (.node (.node (.node .leaf (nat_lit 33558528) (nat_lit 50) .leaf) (nat_lit
  33562624) (nat_lit 26) .leaf) (nat_lit 33566720) (nat_lit 26) (.node (.node .leaf (nat_lit
  268435456) (nat_lit 57) .leaf) (nat_lit 268435472) (nat_lit 10) .leaf))) (nat_lit 268439552)
  (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 268443648) (nat_lit 26) .leaf) (nat_lit
  268447744) (nat_lit 26) .leaf) (nat_lit 268500992) (nat_lit 34) (.node (.node .leaf (nat_lit
  268501008) (nat_lit 11) .leaf) (nat_lit 268505088) (nat_lit 27) .leaf)) (nat_lit 268509184)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 268513280) (nat_lit 27) .leaf) (nat_lit
  268570624) (nat_lit 35) .leaf) (nat_lit 268574720) (nat_lit 27) (.node (.node .leaf (nat_lit
  268578816) (nat_lit 27) .leaf) (nat_lit 269484032) (nat_lit 42) .leaf))))) (nat_lit 269484048)
  (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 269488128) (nat_lit 27)
  .leaf) (nat_lit 269492224) (nat_lit 27) .leaf) (nat_lit 270532608) (nat_lit 42) (.node (.node
  .leaf (nat_lit 270536704) (nat_lit 43) .leaf) (nat_lit 285212672) (nat_lit 50) .leaf)) (nat_lit
  285216768) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 285220864) (nat_lit 27) .leaf)
  (nat_lit 285224960) (nat_lit 27) .leaf) (nat_lit 285286400) (nat_lit 27) (.node (.node .leaf
  (nat_lit 285290496) (nat_lit 27) .leaf) (nat_lit 285356032) (nat_lit 27) .leaf))) (nat_lit
  301993984) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 301998080) (nat_lit 27)
  .leaf) (nat_lit 302002176) (nat_lit 27) .leaf) (nat_lit 302067712) (nat_lit 27) (.node (.node
  .leaf (nat_lit 536875008) (nat_lit 58) .leaf) (nat_lit 536879104) (nat_lit 26) .leaf)) (nat_lit
  536936448) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 536940544) (nat_lit 59) .leaf)
  (nat_lit 536944640) (nat_lit 27) .leaf) (nat_lit 536948736) (nat_lit 27) (.node (.node .leaf
  (nat_lit 537006080) (nat_lit 35) .leaf) (nat_lit 537010176) (nat_lit 27) .leaf)))) (nat_lit
  537014272) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit 537919488) (nat_lit
  58) .leaf) (nat_lit 537923584) (nat_lit 59) .leaf) (nat_lit 537927680) (nat_lit 27) (.node
  (.node .leaf (nat_lit 537985024) (nat_lit 58) .leaf) (nat_lit 537989120) (nat_lit 59) .leaf))
  (nat_lit 537993216) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 538968064) (nat_lit 42)
  .leaf) (nat_lit 538972160) (nat_lit 43) .leaf) (nat_lit 553648128) (nat_lit 58) (.node (.node
  .leaf (nat_lit 553652224) (nat_lit 59) .leaf) (nat_lit 553656320) (nat_lit 27) .leaf))) (nat_lit
  553660416) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 553717760) (nat_lit 59)
  .leaf) (nat_lit 553721856) (nat_lit 27) .leaf) (nat_lit 553725952) (nat_lit 27) (.node (.node
  .leaf (nat_lit 553787392) (nat_lit 27) .leaf) (nat_lit 553791488) (nat_lit 27) .leaf)) (nat_lit
  570429440) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 570433536) (nat_lit 27) .leaf)
  (nat_lit 570437632) (nat_lit 27) .leaf) (nat_lit 570499072) (nat_lit 27) (.node (.node .leaf
  (nat_lit 570503168) (nat_lit 27) .leaf) (nat_lit 570568704) (nat_lit 27) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ43 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066795302912) (nat_lit
  49) .leaf) (nat_lit 19342813113834066795307008) (nat_lit 49) (.node .leaf (nat_lit
  19342813113834066795311104) (nat_lit 49) .leaf)) (nat_lit 19342813113834066795368448) (nat_lit
  50) (.node (.node .leaf (nat_lit 19342813113834066795372544) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795376640) (nat_lit 50) .leaf)) (nat_lit 19342813113834066795438080) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 19342813113834066795442176) (nat_lit 50) .leaf) (nat_lit
  19342813113834066796355584) (nat_lit 50) (.node .leaf (nat_lit 19342813113834066812084224)
  (nat_lit 50) .leaf)) (nat_lit 19342813113834066812088320) (nat_lit 50) (.node (.node .leaf
  (nat_lit 19342813113834066812153856) (nat_lit 50) .leaf) (nat_lit 19342813113834067063803904)
  (nat_lit 51) .leaf))) (nat_lit 19342813113834067063808000) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 19342813113834067063812096) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063873536) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067063877632)
  (nat_lit 51) .leaf)) (nat_lit 19342813113834067064786944) (nat_lit 50) (.node (.node .leaf
  (nat_lit 19342813113834067064791040) (nat_lit 51) .leaf) (nat_lit 19342813113834067064795136)
  (nat_lit 51) .leaf)) (nat_lit 19342813113834067064852480) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 19342813113834067064852496) (nat_lit 51) .leaf) (nat_lit
  19342813113834067064856576) (nat_lit 51) .leaf) (nat_lit 19342813113834067064860672) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067065839616) (nat_lit 51) .leaf) (nat_lit
  19342813113834067080515584) (nat_lit 51) .leaf)))) (nat_lit 19342813113834067080519680) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 19342813113834067080523776) (nat_lit 51)
  .leaf) (nat_lit 19342813113834067080585216) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067080589312) (nat_lit 51) .leaf)) (nat_lit 19342813113834067080654848) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067097296896) (nat_lit 51) .leaf) (nat_lit
  19342813113834067097300992) (nat_lit 51) .leaf)) (nat_lit 19342813113834067097366528) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067333357568) (nat_lit 51) .leaf) (nat_lit
  19342813113834067333361664) (nat_lit 51) .leaf) (nat_lit 19342813113834067334336512) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067334340608) (nat_lit 51) .leaf) (nat_lit
  19342813113834067349086208) (nat_lit 51) .leaf))) (nat_lit 19342813113834067349090304) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 19342813113834067350065152) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067350069248) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067350073344) (nat_lit 51) .leaf)) (nat_lit 19342813113834067350134784) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067365797888) (nat_lit 51) .leaf) (nat_lit
  19342813113834067365801984) (nat_lit 51) .leaf)) (nat_lit 19342813113834067365867520) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 38685626227668133860225024) (nat_lit 51) .leaf) (nat_lit
  38685626227668133875953664) (nat_lit 51) .leaf) (nat_lit 38685626227668133876936704) (nat_lit
  51) (.node (.node .leaf (nat_lit 38685626227668134146486272) (nat_lit 51) .leaf) (nat_lit
  38685626227668134162214912) (nat_lit 51) .leaf)))))
theorem hP43 : tP43.all (stepPk (nat_lit 614891469123651720) (nat_lit 511) As43 tP43) = true :=
  by decide +kernel
theorem hQ43 : tQ43.all (stepQk (nat_lit 614891469123651720) (nat_lit 143165576) (nat_lit 60) Et43
  tP43 tQ43) = true :=
  by decide +kernel
theorem class43 : PoleClass 3 6 A43 E43 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V43 (nat_lit 60) tP43 tQ43 p l :=
  poleClass_of_checks F43 (As := As43) (nz := (nat_lit 511)) (Es := Es43)
    (Et := Et43) (C := C43) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP43 hQ43 (by decide +kernel)
theorem codes43 : codesOk 3 6 (nat_lit 47) A43 E43 tE43 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 43. -/
def tL43 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) .leaf) (nat_lit 1118497) (nat_lit 2) (.node .leaf (nat_lit 1118498)
  (nat_lit 2) .leaf)) (nat_lit 1118513) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1118737)
  (nat_lit 1) .leaf) (nat_lit 1118738) (nat_lit 1) .leaf) (nat_lit 1118753) (nat_lit 1) (.node
  .leaf (nat_lit 1122577) (nat_lit 1) .leaf))) (nat_lit 1122578) (nat_lit 1) (.node (.node (.node
  (.node .leaf (nat_lit 1122593) (nat_lit 1) .leaf) (nat_lit 1122833) (nat_lit 1) .leaf) (nat_lit
  1126673) (nat_lit 1) (.node .leaf (nat_lit 1184017) (nat_lit 1) .leaf)) (nat_lit 1184018)
  (nat_lit 1) (.node (.node (.node .leaf (nat_lit 1184033) (nat_lit 1) .leaf) (nat_lit 1184273)
  (nat_lit 2) .leaf) (nat_lit 1188113) (nat_lit 1) (.node .leaf (nat_lit 1249553) (nat_lit 2)
  .leaf)))) (nat_lit 2167057) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit
  2167058) (nat_lit 1) .leaf) (nat_lit 2167073) (nat_lit 1) .leaf) (nat_lit 2167313) (nat_lit 2)
  (.node .leaf (nat_lit 2171153) (nat_lit 1) .leaf)) (nat_lit 2232593) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) .leaf)
  (nat_lit 17895713) (nat_lit 3) (.node .leaf (nat_lit 17895953) (nat_lit 3) .leaf))) (nat_lit
  17895969) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 17899793) (nat_lit 3) .leaf)
  (nat_lit 17899809) (nat_lit 2) .leaf) (nat_lit 17900049) (nat_lit 1) (.node .leaf (nat_lit
  17961233) (nat_lit 3) .leaf)) (nat_lit 34673169) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  34673185) (nat_lit 3) .leaf) (nat_lit 34677009) (nat_lit 3) .leaf) (nat_lit 34677025) (nat_lit
  3) (.node .leaf (nat_lit 34677265) (nat_lit 3) .leaf)))))
theorem labs43 : tL43.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V43 (nat_lit 60) tP43 tQ43 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 43 with their checks. -/
noncomputable def cert43 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 47), A43, E43, tE43, tL43, _, class43, codes43, labs43⟩

end QED.FourLoop.SetThree.Num.PoleAll
