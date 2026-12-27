/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone36
public import QED.FourLoop.SetThree.Num.PoleAll.Cone37

/-!
# Classes of faces: tables of the pole orders

For the classes 69 to 70 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP69 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node
  .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit 256) (nat_lit
  17) (.node (.node (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) .leaf)
  (nat_lit 512) (nat_lit 17) (.node (.node .leaf (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514)
  (nat_lit 2) .leaf))) (nat_lit 4096) (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit
  4097) (nat_lit 2) .leaf) (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) (.node
  (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 65793) (nat_lit 3) .leaf)) (nat_lit
  65794) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 66048) (nat_lit 18) .leaf) (nat_lit
  66049) (nat_lit 19) .leaf) (nat_lit 66050) (nat_lit 3) (.node (.node .leaf (nat_lit 69632)
  (nat_lit 26) .leaf) (nat_lit 69633) (nat_lit 3) .leaf)))) (nat_lit 1048576) (nat_lit 41) (.node
  (.node (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777472)
  (nat_lit 18) (.node .leaf (nat_lit 16777728) (nat_lit 18) .leaf)) (nat_lit 17825792) (nat_lit
  42) (.node (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit 4294967296) (nat_lit
  65) .leaf)) (nat_lit 4294971392) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 4296015872)
  (nat_lit 42) .leaf) (nat_lit 4563402752) (nat_lit 58) .leaf) (nat_lit 68719476736) (nat_lit 73)
  (.node (.node .leaf (nat_lit 68719476992) (nat_lit 18) .leaf) (nat_lit 68719477248) (nat_lit 18)
  .leaf))) (nat_lit 68719542272) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit
  68719542528) (nat_lit 19) .leaf) (nat_lit 68719542784) (nat_lit 19) .leaf) (nat_lit 68736253952)
  (nat_lit 50) (.node (.node .leaf (nat_lit 68736254208) (nat_lit 19) .leaf) (nat_lit 68736254464)
  (nat_lit 19) .leaf)) (nat_lit 68736320000) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  68987912192) (nat_lit 58) .leaf) (nat_lit 73014444032) (nat_lit 66) .leaf) (nat_lit 73014513664)
  (nat_lit 27) (.node (.node .leaf (nat_lit 73032269824) (nat_lit 43) .leaf) (nat_lit 73282879488)
  (nat_lit 59) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ69 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703205376)
  (nat_lit 56) .leaf) (nat_lit 1267650600228229401496703205377) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496703205632) (nat_lit 57) (.node .leaf (nat_lit
  1267650600228229401496703205633) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401496703205888)
  (nat_lit 57) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703205889) (nat_lit 58)
  .leaf) (nat_lit 1267650600228229401496703209472) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496703209473) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496703271168) (nat_lit 58) .leaf))) (nat_lit 1267650600228229401496703271169)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401496703271424)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401496703271425) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401496703271426) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401496703275264) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401496703275265)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 1267650600228229401496704253952) (nat_lit 57)
  .leaf) (nat_lit 1267650600228229401496719982848) (nat_lit 58) .leaf) (nat_lit
  1267650600228229401496719983104) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496721031424) (nat_lit 58) .leaf)))) (nat_lit
  1267650600228229401496971640832) (nat_lit 57) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496971641088) (nat_lit 57) .leaf) (nat_lit 1267650600228229401500998176768)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401500999221248) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401501266608128) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401565422747904)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 1267650600228229401565422748160) (nat_lit 59)
  .leaf) (nat_lit 1267650600228229401565439459584) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401565439459840) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401565439525376) (nat_lit 59) .leaf))) (nat_lit 1267650600228229401565691117824)
  (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401569717719296)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401569735475456) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401569986084864) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401569986085120) (nat_lit 59) .leaf)) (nat_lit 2535301200456458802993406480897)
  (nat_lit 59) (.node (.node .leaf (nat_lit 2535301200456458802993424237056) (nat_lit 58) .leaf)
  (nat_lit 2535301200456458802993674846720) (nat_lit 57) (.node .leaf (nat_lit
  2535301200456458803066707186176) (nat_lit 59) .leaf)))))
theorem hP69 : tP69.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 2047) As69 tP69) = true
  :=
  by decide +kernel
theorem hQ69 : tQ69.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 2290649224) (nat_lit 72)
  Et69 tP69 tQ69) = true :=
  by decide +kernel
theorem class69 : PoleClass 3 7 A69 E69 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V69 (nat_lit 72) tP69 tQ69 p l
  :=
  poleClass_of_checks F69 (As := As69) (nz := (nat_lit 2047)) (Es := Es69)
    (Et := Et69) (C := C69) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP69 hQ69 (by decide +kernel)
theorem codes69 : codesOk 3 7 (nat_lit 84) A69 E69 tE69 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 69. -/
def tL69 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 2) (.node .leaf (nat_lit 17895713) (nat_lit 1) .leaf)) (nat_lit 17895953)
  (nat_lit 1) (.node (.node .leaf (nat_lit 17899793) (nat_lit 2) .leaf) (nat_lit 17961233)
  (nat_lit 1) (.node .leaf (nat_lit 17961489) (nat_lit 1) .leaf))) (nat_lit 18026769) (nat_lit 1)
  (.node (.node (.node .leaf (nat_lit 18944273) (nat_lit 1) .leaf) (nat_lit 18944274) (nat_lit 2)
  (.node .leaf (nat_lit 34672913) (nat_lit 0) .leaf)) (nat_lit 34673169) (nat_lit 0) (.node (.node
  .leaf (nat_lit 34738449) (nat_lit 0) .leaf) (nat_lit 286331153) (nat_lit 3) (.node .leaf
  (nat_lit 286331154) (nat_lit 3) .leaf)))) (nat_lit 286331169) (nat_lit 2) (.node (.node (.node
  (.node .leaf (nat_lit 286331409) (nat_lit 2) .leaf) (nat_lit 286335249) (nat_lit 3) (.node .leaf
  (nat_lit 286335505) (nat_lit 2) .leaf)) (nat_lit 286396689) (nat_lit 1) (.node (.node .leaf
  (nat_lit 286396945) (nat_lit 1) .leaf) (nat_lit 286400785) (nat_lit 2) (.node .leaf (nat_lit
  303108369) (nat_lit 1) .leaf))) (nat_lit 303108625) (nat_lit 1) (.node (.node (.node .leaf
  (nat_lit 303112465) (nat_lit 2) .leaf) (nat_lit 303173905) (nat_lit 1) (.node .leaf (nat_lit
  303174161) (nat_lit 1) .leaf)) (nat_lit 571543825) (nat_lit 3) (.node (.node .leaf (nat_lit
  571544081) (nat_lit 2) .leaf) (nat_lit 571547921) (nat_lit 3) (.node .leaf (nat_lit 571609361)
  (nat_lit 1) .leaf)))))
theorem labs69 : tL69.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V69 (nat_lit 72) tP69 tQ69 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 69 with their checks. -/
noncomputable def cert69 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 84), A69, E69, tE69, tL69, _, class69, codes69, labs69⟩

/-- The orders for the states without numerators. -/
def tP70 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17)
  (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node .leaf (nat_lit 33) (nat_lit 10)
  .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 4096)
  (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128)
  (nat_lit 10) .leaf) (nat_lit 8192) (nat_lit 25) (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf))
  (nat_lit 65536) (nat_lit 33) (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit
  65552) (nat_lit 10) (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf)))) (nat_lit 65568) (nat_lit
  10) (.node (.node (.node (.node (.node .leaf (nat_lit 65569) (nat_lit 11) .leaf) (nat_lit 65792)
  (nat_lit 18) .leaf) (nat_lit 65793) (nat_lit 3) (.node .leaf (nat_lit 131072) (nat_lit 33)
  .leaf)) (nat_lit 131073) (nat_lit 34) (.node (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf)
  (nat_lit 131089) (nat_lit 35) (.node .leaf (nat_lit 131105) (nat_lit 11) .leaf))) (nat_lit
  196608) (nat_lit 33) (.node (.node (.node .leaf (nat_lit 196609) (nat_lit 34) .leaf) (nat_lit
  196624) (nat_lit 34) (.node .leaf (nat_lit 196625) (nat_lit 35) .leaf)) (nat_lit 1048576)
  (nat_lit 41) (.node (.node .leaf (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 1048608)
  (nat_lit 10) (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf))))) (nat_lit 2097168) (nat_lit
  42) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf)
  (nat_lit 16777232) (nat_lit 10) .leaf) (nat_lit 16777248) (nat_lit 10) (.node .leaf (nat_lit
  16781312) (nat_lit 26) .leaf)) (nat_lit 16781328) (nat_lit 11) (.node (.node .leaf (nat_lit
  16781344) (nat_lit 11) .leaf) (nat_lit 16785408) (nat_lit 26) (.node .leaf (nat_lit 16785424)
  (nat_lit 27) .leaf))) (nat_lit 16785440) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  16789504) (nat_lit 26) .leaf) (nat_lit 16789520) (nat_lit 27) .leaf) (nat_lit 16842752) (nat_lit
  34) (.node .leaf (nat_lit 16842768) (nat_lit 11) .leaf)) (nat_lit 16842784) (nat_lit 11) (.node
  (.node .leaf (nat_lit 16842785) (nat_lit 11) .leaf) (nat_lit 16908288) (nat_lit 34) (.node .leaf
  (nat_lit 16908304) (nat_lit 35) .leaf)))) (nat_lit 16908305) (nat_lit 35) (.node (.node (.node
  (.node (.node .leaf (nat_lit 16908320) (nat_lit 11) .leaf) (nat_lit 16908321) (nat_lit 11)
  .leaf) (nat_lit 16973824) (nat_lit 34) (.node .leaf (nat_lit 16973825) (nat_lit 34) .leaf))
  (nat_lit 16973840) (nat_lit 35) (.node (.node .leaf (nat_lit 16973841) (nat_lit 35) .leaf)
  (nat_lit 17825792) (nat_lit 42) (.node .leaf (nat_lit 17825808) (nat_lit 11) .leaf))) (nat_lit
  17825824) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 18874368) (nat_lit 42) .leaf)
  (nat_lit 18874384) (nat_lit 43) (.node .leaf (nat_lit 33554432) (nat_lit 49) .leaf)) (nat_lit
  33554448) (nat_lit 50) (.node (.node .leaf (nat_lit 33558528) (nat_lit 50) .leaf) (nat_lit
  33558544) (nat_lit 51) (.node .leaf (nat_lit 33558560) (nat_lit 11) .leaf)))))) (nat_lit
  33562624) (nat_lit 26) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 33562640)
  (nat_lit 27) .leaf) (nat_lit 33562656) (nat_lit 11) .leaf) (nat_lit 33566720) (nat_lit 26)
  (.node .leaf (nat_lit 33566736) (nat_lit 27) .leaf)) (nat_lit 33619968) (nat_lit 50) (.node
  (.node .leaf (nat_lit 33619984) (nat_lit 51) .leaf) (nat_lit 33620000) (nat_lit 11) (.node .leaf
  (nat_lit 33624064) (nat_lit 50) .leaf))) (nat_lit 33624080) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 33624096) (nat_lit 11) .leaf) (nat_lit 33685504) (nat_lit 34) .leaf)
  (nat_lit 33685520) (nat_lit 35) (.node .leaf (nat_lit 33685536) (nat_lit 11) .leaf)) (nat_lit
  33685537) (nat_lit 11) (.node (.node .leaf (nat_lit 33751040) (nat_lit 34) .leaf) (nat_lit
  33751056) (nat_lit 35) (.node .leaf (nat_lit 33751057) (nat_lit 35) .leaf)))) (nat_lit 34603008)
  (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit 34603024) (nat_lit 51) .leaf)
  (nat_lit 34603040) (nat_lit 11) .leaf) (nat_lit 35651584) (nat_lit 42) (.node .leaf (nat_lit
  35651600) (nat_lit 43) .leaf)) (nat_lit 268435456) (nat_lit 57) (.node (.node .leaf (nat_lit
  268500992) (nat_lit 34) .leaf) (nat_lit 268566528) (nat_lit 34) (.node .leaf (nat_lit 536870912)
  (nat_lit 57) .leaf))) (nat_lit 536936448) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  805306368) (nat_lit 57) .leaf) (nat_lit 4294967296) (nat_lit 65) (.node .leaf (nat_lit
  4294971392) (nat_lit 26) .leaf)) (nat_lit 4294975488) (nat_lit 26) (.node (.node .leaf (nat_lit
  4294975504) (nat_lit 26) .leaf) (nat_lit 4294975520) (nat_lit 10) (.node .leaf (nat_lit
  4294979584) (nat_lit 26) .leaf))))) (nat_lit 4294979600) (nat_lit 26) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 4311752704) (nat_lit 26) .leaf) (nat_lit 4311752720)
  (nat_lit 27) .leaf) (nat_lit 4311752736) (nat_lit 11) (.node .leaf (nat_lit 4311756800) (nat_lit
  26) .leaf)) (nat_lit 4311756816) (nat_lit 27) (.node (.node .leaf (nat_lit 4328534016) (nat_lit
  26) .leaf) (nat_lit 4328534032) (nat_lit 27) (.node .leaf (nat_lit 4563402752) (nat_lit 58)
  .leaf))) (nat_lit 4831838208) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 5100273664)
  (nat_lit 58) .leaf) (nat_lit 8589934592) (nat_lit 65) (.node .leaf (nat_lit 8589938688) (nat_lit
  66) .leaf)) (nat_lit 8589942784) (nat_lit 26) (.node (.node .leaf (nat_lit 8589946880) (nat_lit
  26) .leaf) (nat_lit 8589946896) (nat_lit 26) (.node .leaf (nat_lit 8606724096) (nat_lit 26)
  .leaf)))) (nat_lit 8606724112) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit
  8858370048) (nat_lit 66) .leaf) (nat_lit 8858374144) (nat_lit 66) .leaf) (nat_lit 9126805504)
  (nat_lit 58) (.node .leaf (nat_lit 9395240960) (nat_lit 58) .leaf)) (nat_lit 68719476736)
  (nat_lit 73) (.node (.node .leaf (nat_lit 68720525312) (nat_lit 42) .leaf) (nat_lit 68721573888)
  (nat_lit 42) (.node .leaf (nat_lit 68721573904) (nat_lit 42) .leaf))) (nat_lit 68738351104)
  (nat_lit 42) (.node (.node (.node .leaf (nat_lit 68738351120) (nat_lit 43) .leaf) (nat_lit
  68987912192) (nat_lit 58) (.node .leaf (nat_lit 69256347648) (nat_lit 58) .leaf)) (nat_lit
  69524783104) (nat_lit 58) (.node (.node .leaf (nat_lit 73819750400) (nat_lit 58) .leaf) (nat_lit
  137438953472) (nat_lit 73) (.node .leaf (nat_lit 137440002048) (nat_lit 74) .leaf)))))))
  (nat_lit 137441050624) (nat_lit 42) (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 137707388928) (nat_lit 74) .leaf) (nat_lit 137708437504) (nat_lit 74) .leaf)
  (nat_lit 137975824384) (nat_lit 58) (.node .leaf (nat_lit 138244259840) (nat_lit 58) .leaf))
  (nat_lit 1099511627776) (nat_lit 81) (.node (.node .leaf (nat_lit 1099511693312) (nat_lit 34)
  .leaf) (nat_lit 1099511758848) (nat_lit 34) (.node .leaf (nat_lit 1099511824384) (nat_lit 34)
  .leaf))) (nat_lit 1099528404992) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  1099528470528) (nat_lit 35) .leaf) (nat_lit 1099528536064) (nat_lit 35) .leaf) (nat_lit
  1099528601600) (nat_lit 35) (.node .leaf (nat_lit 1099545182208) (nat_lit 50) .leaf)) (nat_lit
  1099545182224) (nat_lit 50) (.node (.node .leaf (nat_lit 1099545186304) (nat_lit 50) .leaf)
  (nat_lit 1099545186320) (nat_lit 51) (.node .leaf (nat_lit 1099545186336) (nat_lit 11) .leaf))))
  (nat_lit 1099545247744) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1099545247760) (nat_lit 51) .leaf) (nat_lit 1099545247776) (nat_lit 11) .leaf) (nat_lit
  1099545251840) (nat_lit 51) (.node .leaf (nat_lit 1099545251856) (nat_lit 51) .leaf)) (nat_lit
  1099545251872) (nat_lit 11) (.node (.node .leaf (nat_lit 1099545313280) (nat_lit 35) .leaf)
  (nat_lit 1099545313296) (nat_lit 35) (.node .leaf (nat_lit 1099545313312) (nat_lit 11) .leaf)))
  (nat_lit 1099545313313) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 1099545378816) (nat_lit
  35) .leaf) (nat_lit 1099545378832) (nat_lit 35) (.node .leaf (nat_lit 1099545378833) (nat_lit
  35) .leaf)) (nat_lit 1099546230784) (nat_lit 50) (.node (.node .leaf (nat_lit 1099546230800)
  (nat_lit 51) .leaf) (nat_lit 1099546230816) (nat_lit 11) (.node .leaf (nat_lit 1099780063232)
  (nat_lit 58) .leaf))))) (nat_lit 1099780128768) (nat_lit 35) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1099780194304) (nat_lit 35) .leaf) (nat_lit 1100048498688) (nat_lit 58)
  .leaf) (nat_lit 1100048564224) (nat_lit 59) (.node .leaf (nat_lit 1100316934144) (nat_lit 58)
  .leaf)) (nat_lit 1103806595072) (nat_lit 66) (.node (.node .leaf (nat_lit 1103823376384)
  (nat_lit 27) .leaf) (nat_lit 1103840157696) (nat_lit 27) (.node .leaf (nat_lit 1103840157712)
  (nat_lit 27) .leaf))) (nat_lit 1103840157728) (nat_lit 11) (.node (.node (.node (.node .leaf
  (nat_lit 1104075030528) (nat_lit 59) .leaf) (nat_lit 1104343465984) (nat_lit 59) .leaf) (nat_lit
  1104611901440) (nat_lit 59) (.node .leaf (nat_lit 1108101562368) (nat_lit 66) .leaf)) (nat_lit
  1108101566464) (nat_lit 66) (.node (.node .leaf (nat_lit 1108118347776) (nat_lit 27) .leaf)
  (nat_lit 1108135129088) (nat_lit 27) (.node .leaf (nat_lit 1108135129104) (nat_lit 27) .leaf))))
  (nat_lit 1108369997824) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit
  1108370001920) (nat_lit 67) .leaf) (nat_lit 1108638433280) (nat_lit 59) .leaf) (nat_lit
  1108906868736) (nat_lit 59) (.node .leaf (nat_lit 1168231104512) (nat_lit 74) .leaf)) (nat_lit
  1168248930304) (nat_lit 43) (.node (.node .leaf (nat_lit 1168266756096) (nat_lit 43) .leaf)
  (nat_lit 1168266756112) (nat_lit 43) (.node .leaf (nat_lit 1168499539968) (nat_lit 59) .leaf)))
  (nat_lit 1168767975424) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 1169036410880) (nat_lit
  59) .leaf) (nat_lit 1173062942720) (nat_lit 59) (.node .leaf (nat_lit 1173331378176) (nat_lit
  59) .leaf)) (nat_lit 1177626345472) (nat_lit 59) (.node (.node .leaf (nat_lit 1236950581248)
  (nat_lit 74) .leaf) (nat_lit 1236951629824) (nat_lit 74) (.node .leaf (nat_lit 1236969455616)
  (nat_lit 43) .leaf)))))) (nat_lit 1237219016704) (nat_lit 75) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 1237220065280) (nat_lit 75) .leaf) (nat_lit 1237487452160) (nat_lit
  59) .leaf) (nat_lit 1237755887616) (nat_lit 59) (.node .leaf (nat_lit 1242050854912) (nat_lit
  59) .leaf)) (nat_lit 2199023255552) (nat_lit 81) (.node (.node .leaf (nat_lit 2199023321088)
  (nat_lit 82) .leaf) (nat_lit 2199023386624) (nat_lit 34) (.node .leaf (nat_lit 2199023452160)
  (nat_lit 34) .leaf))) (nat_lit 2199040032768) (nat_lit 82) (.node (.node (.node (.node .leaf
  (nat_lit 2199040098304) (nat_lit 83) .leaf) (nat_lit 2199040163840) (nat_lit 35) .leaf) (nat_lit
  2199040229376) (nat_lit 35) (.node .leaf (nat_lit 2199056809984) (nat_lit 50) .leaf)) (nat_lit
  2199056875520) (nat_lit 51) (.node (.node .leaf (nat_lit 2199056941056) (nat_lit 35) .leaf)
  (nat_lit 2199057006592) (nat_lit 35) (.node .leaf (nat_lit 2199291691008) (nat_lit 82) .leaf))))
  (nat_lit 2199291756544) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit
  2199291822080) (nat_lit 35) .leaf) (nat_lit 2199308468224) (nat_lit 82) .leaf) (nat_lit
  2199308533760) (nat_lit 83) (.node .leaf (nat_lit 2199308599296) (nat_lit 35) .leaf)) (nat_lit
  2199560126464) (nat_lit 58) (.node (.node .leaf (nat_lit 2199560192000) (nat_lit 59) .leaf)
  (nat_lit 2199828561920) (nat_lit 58) (.node .leaf (nat_lit 2203318222848) (nat_lit 82) .leaf)))
  (nat_lit 2203318288384) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 2203335000064) (nat_lit
  82) .leaf) (nat_lit 2203335065600) (nat_lit 83) (.node .leaf (nat_lit 2203351781376) (nat_lit
  51) .leaf)) (nat_lit 2203351846912) (nat_lit 51) (.node (.node .leaf (nat_lit 2203586658304)
  (nat_lit 83) .leaf) (nat_lit 2203586723840) (nat_lit 83) (.node .leaf (nat_lit 2203603435520)
  (nat_lit 83) .leaf))))) (nat_lit 2203603501056) (nat_lit 83) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 2203855093760) (nat_lit 59) .leaf) (nat_lit 2203855159296) (nat_lit 59)
  .leaf) (nat_lit 2204123529216) (nat_lit 59) (.node .leaf (nat_lit 2207613190144) (nat_lit 66)
  .leaf)) (nat_lit 2207629971456) (nat_lit 67) (.node (.node .leaf (nat_lit 2207646752768)
  (nat_lit 27) .leaf) (nat_lit 2207881625600) (nat_lit 67) (.node .leaf (nat_lit 2207898406912)
  (nat_lit 67) .leaf))) (nat_lit 2208150061056) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2208418496512) (nat_lit 59) .leaf) (nat_lit 2267742732288) (nat_lit 82) (.node .leaf (nat_lit
  2267759509504) (nat_lit 82) .leaf)) (nat_lit 2267777335296) (nat_lit 51) (.node (.node .leaf
  (nat_lit 2268011167744) (nat_lit 83) .leaf) (nat_lit 2268027944960) (nat_lit 83) (.node .leaf
  (nat_lit 2268279603200) (nat_lit 59) .leaf)))) (nat_lit 2268548038656) (nat_lit 59) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2272306135040) (nat_lit 83) .leaf) (nat_lit
  2272322912256) (nat_lit 83) .leaf) (nat_lit 2272574570496) (nat_lit 59) (.node .leaf (nat_lit
  2272843005952) (nat_lit 59) .leaf)) (nat_lit 2276869537792) (nat_lit 59) (.node (.node .leaf
  (nat_lit 2277137973248) (nat_lit 59) .leaf) (nat_lit 2336462209024) (nat_lit 74) (.node .leaf
  (nat_lit 2336480034816) (nat_lit 75) .leaf))) (nat_lit 2336497860608) (nat_lit 43) (.node (.node
  (.node .leaf (nat_lit 2336730644480) (nat_lit 75) .leaf) (nat_lit 2336748470272) (nat_lit 75)
  (.node .leaf (nat_lit 2336999079936) (nat_lit 59) .leaf)) (nat_lit 2337267515392) (nat_lit 59)
  (.node (.node .leaf (nat_lit 2341294047232) (nat_lit 59) .leaf) (nat_lit 2341562482688) (nat_lit
  59) (.node .leaf (nat_lit 2345857449984) (nat_lit 59) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ70 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  20282409603651670423947251286016) (nat_lit 56) .leaf) (nat_lit 20282409603651670423947251286032)
  (nat_lit 57) (.node .leaf (nat_lit 20282409603651670423947251290112) (nat_lit 57) .leaf))
  (nat_lit 20282409603651670423947251290128) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670423947251351552) (nat_lit 57) .leaf) (nat_lit 20282409603651670423947251351568)
  (nat_lit 58) .leaf)) (nat_lit 20282409603651670423947251351569) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423947251351809) (nat_lit 59) .leaf) (nat_lit
  20282409603651670423947251417088) (nat_lit 57) (.node .leaf (nat_lit
  20282409603651670423947251417089) (nat_lit 58) .leaf)) (nat_lit
  20282409603651670423947251417104) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670423947251417105) (nat_lit 59) .leaf) (nat_lit 20282409603651670423947251482624)
  (nat_lit 57) .leaf))) (nat_lit 20282409603651670423947251482625) (nat_lit 58) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651670423947251482641) (nat_lit 59) .leaf) (nat_lit
  20282409603651670423947252334592) (nat_lit 57) (.node .leaf (nat_lit
  20282409603651670423947252334608) (nat_lit 58) .leaf)) (nat_lit
  20282409603651670423947268063232) (nat_lit 57) (.node (.node .leaf (nat_lit
  20282409603651670423947268063248) (nat_lit 58) .leaf) (nat_lit 20282409603651670423947268067328)
  (nat_lit 58) .leaf)) (nat_lit 20282409603651670423947268067344) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423947268067360) (nat_lit 59) .leaf) (nat_lit
  20282409603651670423947268071424) (nat_lit 58) .leaf) (nat_lit 20282409603651670423947268071440)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670423947268128768) (nat_lit 58) .leaf)
  (nat_lit 20282409603651670423947268128784) (nat_lit 59) .leaf)))) (nat_lit
  20282409603651670423947268128800) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947268128801) (nat_lit 59) .leaf) (nat_lit 20282409603651670423947268132864)
  (nat_lit 58) (.node .leaf (nat_lit 20282409603651670423947268132880) (nat_lit 59) .leaf))
  (nat_lit 20282409603651670423947268132896) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670423947268132897) (nat_lit 59) .leaf) (nat_lit 20282409603651670423947268194304)
  (nat_lit 58) .leaf)) (nat_lit 20282409603651670423947268194320) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423947268194321) (nat_lit 59) .leaf) (nat_lit
  20282409603651670423947268194337) (nat_lit 59) .leaf) (nat_lit 20282409603651670423947268259840)
  (nat_lit 58) (.node (.node .leaf (nat_lit 20282409603651670423947268259841) (nat_lit 58) .leaf)
  (nat_lit 20282409603651670423947268259856) (nat_lit 59) .leaf))) (nat_lit
  20282409603651670423947268259857) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947269111808) (nat_lit 58) .leaf) (nat_lit 20282409603651670423947269111824)
  (nat_lit 59) (.node .leaf (nat_lit 20282409603651670423947269111840) (nat_lit 59) .leaf))
  (nat_lit 20282409603651670423947270160384) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670423947270160400) (nat_lit 59) .leaf) (nat_lit 20282409603651670423947284848640)
  (nat_lit 58) .leaf)) (nat_lit 20282409603651670423947284848656) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423947284852752) (nat_lit 59) .leaf) (nat_lit
  20282409603651670423947284910080) (nat_lit 58) .leaf) (nat_lit 20282409603651670423947284910096)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670423947284914176) (nat_lit 58) .leaf)
  (nat_lit 20282409603651670423947284914192) (nat_lit 59) .leaf))))) (nat_lit
  20282409603651670423947284914208) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651670423947284971520) (nat_lit 58) .leaf) (nat_lit
  20282409603651670423947284971536) (nat_lit 59) (.node .leaf (nat_lit
  20282409603651670423947284975616) (nat_lit 58) .leaf)) (nat_lit
  20282409603651670423947284975632) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670423947284975648) (nat_lit 59) .leaf) (nat_lit 20282409603651670423947284975649)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670423947285037056) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423947285037072) (nat_lit 59) .leaf) (nat_lit
  20282409603651670423947285037073) (nat_lit 59) (.node .leaf (nat_lit
  20282409603651670423947285893120) (nat_lit 58) .leaf)) (nat_lit
  20282409603651670423947285893136) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670423947285954560) (nat_lit 58) .leaf) (nat_lit 20282409603651670423947285954576)
  (nat_lit 59) .leaf))) (nat_lit 20282409603651670423947285958672) (nat_lit 59) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651670423947285958688) (nat_lit 59) .leaf) (nat_lit
  20282409603651670423947286937600) (nat_lit 58) (.node .leaf (nat_lit
  20282409603651670423947286937616) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670423947519721472) (nat_lit 57) (.node (.node .leaf (nat_lit
  20282409603651670423947519787008) (nat_lit 57) .leaf) (nat_lit 20282409603651670423947519852544)
  (nat_lit 58) .leaf)) (nat_lit 20282409603651670423947519918080) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423947788156928) (nat_lit 57) .leaf) (nat_lit
  20282409603651670423947788222464) (nat_lit 58) .leaf) (nat_lit 20282409603651670423947788288000)
  (nat_lit 58) (.node (.node .leaf (nat_lit 20282409603651670423948056592384) (nat_lit 57) .leaf)
  (nat_lit 20282409603651670423948056657920) (nat_lit 58) .leaf)))) (nat_lit
  20282409603651670423951546253312) (nat_lit 57) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423951546257408) (nat_lit 58) .leaf) (nat_lit 20282409603651670423951546261504)
  (nat_lit 58) (.node .leaf (nat_lit 20282409603651670423951546261520) (nat_lit 58) .leaf))
  (nat_lit 20282409603651670423951563038720) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670423951563038736) (nat_lit 59) .leaf) (nat_lit 20282409603651670423951563038752)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670423951563042816) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423951563042832) (nat_lit 59) .leaf) (nat_lit
  20282409603651670423951579820032) (nat_lit 58) .leaf) (nat_lit 20282409603651670423951579820048)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670423951814688768) (nat_lit 58) .leaf)
  (nat_lit 20282409603651670423951814692864) (nat_lit 58) .leaf))) (nat_lit
  20282409603651670423952083124224) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423952351559680) (nat_lit 58) .leaf) (nat_lit 20282409603651670423955841224704)
  (nat_lit 58) (.node .leaf (nat_lit 20282409603651670423955841228800) (nat_lit 58) .leaf))
  (nat_lit 20282409603651670423955841232896) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670423955841232912) (nat_lit 58) .leaf) (nat_lit 20282409603651670423955858010112)
  (nat_lit 58) .leaf)) (nat_lit 20282409603651670423955858010128) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670423956109656064) (nat_lit 58) .leaf) (nat_lit
  20282409603651670423956109660160) (nat_lit 58) .leaf) (nat_lit 20282409603651670423956109664256)
  (nat_lit 58) (.node (.node .leaf (nat_lit 20282409603651670423956378091520) (nat_lit 58) .leaf)
  (nat_lit 20282409603651670423956378095616) (nat_lit 58) .leaf)))))) (nat_lit
  20282409603651670423956646526976) (nat_lit 58) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 20282409603651670424015970762752) (nat_lit 57) .leaf) (nat_lit
  20282409603651670424015971811328) (nat_lit 58) (.node .leaf (nat_lit
  20282409603651670424015972859904) (nat_lit 58) .leaf)) (nat_lit
  20282409603651670424015972859920) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670424015989637120) (nat_lit 58) .leaf) (nat_lit 20282409603651670424015989637136)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670424016239198208) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 20282409603651670424016240246784) (nat_lit 58) .leaf) (nat_lit
  20282409603651670424016507633664) (nat_lit 58) (.node .leaf (nat_lit
  20282409603651670424016776069120) (nat_lit 58) .leaf)) (nat_lit
  20282409603651670424021071036416) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670424084958674944) (nat_lit 58) .leaf) (nat_lit 20282409603651670424084959723520)
  (nat_lit 58) .leaf))) (nat_lit 20282409603651670424084960772096) (nat_lit 58) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651670424085227110400) (nat_lit 58) .leaf) (nat_lit
  20282409603651670424085228158976) (nat_lit 58) (.node .leaf (nat_lit
  20282409603651670424085495545856) (nat_lit 58) .leaf)) (nat_lit
  20282409603651670425046762913792) (nat_lit 57) (.node (.node .leaf (nat_lit
  20282409603651670425046762979328) (nat_lit 58) .leaf) (nat_lit 20282409603651670425046763044864)
  (nat_lit 58) .leaf)) (nat_lit 20282409603651670425046763110400) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 20282409603651670425046779691008) (nat_lit 58) .leaf) (nat_lit
  20282409603651670425046779756544) (nat_lit 59) .leaf) (nat_lit 20282409603651670425046779822080)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670425046779887616) (nat_lit 59) .leaf)
  (nat_lit 20282409603651670425046796537856) (nat_lit 59) .leaf)))) (nat_lit
  20282409603651670425046796537872) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670425046796599296) (nat_lit 59) .leaf) (nat_lit 20282409603651670425046796599312)
  (nat_lit 59) (.node .leaf (nat_lit 20282409603651670425046796603392) (nat_lit 59) .leaf))
  (nat_lit 20282409603651670425046796603408) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670425046796603424) (nat_lit 59) .leaf) (nat_lit 20282409603651670425046796603425)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670425046796664832) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670425046796664848) (nat_lit 59) .leaf) (nat_lit
  20282409603651670425046796664849) (nat_lit 59) .leaf) (nat_lit 20282409603651670425046797520896)
  (nat_lit 58) (.node (.node .leaf (nat_lit 20282409603651670425046797520912) (nat_lit 59) .leaf)
  (nat_lit 20282409603651670425046797582336) (nat_lit 59) .leaf))) (nat_lit
  20282409603651670425046797582352) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670425046797586432) (nat_lit 59) .leaf) (nat_lit 20282409603651670425046797586448)
  (nat_lit 59) (.node .leaf (nat_lit 20282409603651670425046797586464) (nat_lit 59) .leaf))
  (nat_lit 20282409603651670425047031349248) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670425047031414784) (nat_lit 58) .leaf) (nat_lit 20282409603651670425047031480320)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670425047031545856) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670425047048126464) (nat_lit 58) .leaf) (nat_lit
  20282409603651670425047048192000) (nat_lit 59) .leaf) (nat_lit 20282409603651670425047048257536)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670425047048323072) (nat_lit 59) .leaf)
  (nat_lit 20282409603651670425047299784704) (nat_lit 58) .leaf))))) (nat_lit
  20282409603651670425047299850240) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651670425047299915776) (nat_lit 59) .leaf) (nat_lit
  20282409603651670425047568220160) (nat_lit 58) (.node .leaf (nat_lit
  20282409603651670425047568285696) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670425051057881088) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670425051057946624) (nat_lit 58) .leaf) (nat_lit 20282409603651670425051074662400)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670425051074727936) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670425051091443712) (nat_lit 59) .leaf) (nat_lit
  20282409603651670425051091443728) (nat_lit 59) (.node .leaf (nat_lit
  20282409603651670425051091509248) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670425051091509264) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670425051091509280) (nat_lit 59) .leaf) (nat_lit 20282409603651670425051326316544)
  (nat_lit 59) .leaf))) (nat_lit 20282409603651670425051326382080) (nat_lit 59) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651670425051343097856) (nat_lit 59) .leaf) (nat_lit
  20282409603651670425051343163392) (nat_lit 59) (.node .leaf (nat_lit
  20282409603651670425051594752000) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670425051594817536) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670425051863187456) (nat_lit 59) .leaf) (nat_lit 20282409603651670425051863252992)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670425055352852480) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 20282409603651670425055369633792) (nat_lit 59) .leaf) (nat_lit
  20282409603651670425055386415104) (nat_lit 59) .leaf) (nat_lit 20282409603651670425055386415120)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670425055621283840) (nat_lit 59) .leaf)
  (nat_lit 20282409603651670425055621287936) (nat_lit 59) .leaf)))) (nat_lit
  20282409603651670425055638069248) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670425055889719296) (nat_lit 59) .leaf) (nat_lit 20282409603651670425055889723392)
  (nat_lit 59) (.node .leaf (nat_lit 20282409603651670425056158154752) (nat_lit 59) .leaf))
  (nat_lit 20282409603651670425115482390528) (nat_lit 58) (.node (.node .leaf (nat_lit
  20282409603651670425115500216320) (nat_lit 59) .leaf) (nat_lit 20282409603651670425115518042112)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670425115518042128) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670425115750825984) (nat_lit 59) .leaf) (nat_lit
  20282409603651670425115768651776) (nat_lit 59) .leaf) (nat_lit 20282409603651670425116019261440)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670425116287696896) (nat_lit 59) .leaf)
  (nat_lit 20282409603651670425120314228736) (nat_lit 59) .leaf))) (nat_lit
  20282409603651670425120582664192) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670425124877631488) (nat_lit 59) .leaf) (nat_lit 20282409603651670425184470302720)
  (nat_lit 59) (.node .leaf (nat_lit 20282409603651670425184471351296) (nat_lit 59) .leaf))
  (nat_lit 20282409603651670425184489177088) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670425184738738176) (nat_lit 59) .leaf) (nat_lit 20282409603651670425184739786752)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670425185007173632) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670425189302140928) (nat_lit 59) .leaf) (nat_lit
  20282409603651670426146291449856) (nat_lit 59) .leaf) (nat_lit 20282409603651670426146291515392)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670426146308227072) (nat_lit 59) .leaf)
  (nat_lit 20282409603651670426146308292608) (nat_lit 59) .leaf))))))) (nat_lit
  20282409603651670426146543108096) (nat_lit 59) (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 20282409603651670426146543173632) (nat_lit 59) .leaf) (nat_lit
  20282409603651670426146559885312) (nat_lit 59) (.node .leaf (nat_lit
  20282409603651670426146559950848) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670426146576662528) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670426146576728064) (nat_lit 59) .leaf) (nat_lit 20282409603651670426146811543552)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670426146828320768) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670426150586351616) (nat_lit 59) .leaf) (nat_lit
  20282409603651670426150586417152) (nat_lit 59) (.node .leaf (nat_lit
  20282409603651670426150603132928) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670426150603198464) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670426150838009856) (nat_lit 59) .leaf) (nat_lit 20282409603651670426150838075392)
  (nat_lit 59) .leaf))) (nat_lit 20282409603651670426150854787072) (nat_lit 59) (.node (.node
  (.node (.node .leaf (nat_lit 20282409603651670426150854852608) (nat_lit 59) .leaf) (nat_lit
  20282409603651670426150871568384) (nat_lit 59) (.node .leaf (nat_lit
  20282409603651670426150871633920) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670426151106445312) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670426151106510848) (nat_lit 59) .leaf) (nat_lit 20282409603651670426151123222528)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670426151123288064) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670426151374880768) (nat_lit 59) .leaf) (nat_lit
  20282409603651670426155132911616) (nat_lit 59) .leaf) (nat_lit 20282409603651670426155132977152)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670426155149692928) (nat_lit 59) .leaf)
  (nat_lit 20282409603651670426155149758464) (nat_lit 59) .leaf)))) (nat_lit
  20282409603651670426155166474240) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670426155166539776) (nat_lit 59) .leaf) (nat_lit 20282409603651670426155401347072)
  (nat_lit 59) (.node .leaf (nat_lit 20282409603651670426155401412608) (nat_lit 59) .leaf))
  (nat_lit 20282409603651670426155418128384) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670426155418193920) (nat_lit 59) .leaf) (nat_lit 20282409603651670426155669782528)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670426155669848064) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670426215010861056) (nat_lit 59) .leaf) (nat_lit
  20282409603651670426215028686848) (nat_lit 59) .leaf) (nat_lit 20282409603651670426215262519296)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670426215279296512) (nat_lit 59) .leaf)
  (nat_lit 20282409603651670426215297122304) (nat_lit 59) .leaf))) (nat_lit
  20282409603651670426215530954752) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670426215547731968) (nat_lit 59) .leaf) (nat_lit 20282409603651670426215799390208)
  (nat_lit 59) (.node .leaf (nat_lit 20282409603651670426219557421056) (nat_lit 59) .leaf))
  (nat_lit 20282409603651670426219574198272) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670426219574263808) (nat_lit 59) .leaf) (nat_lit 20282409603651670426219592028160)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670426219592093696) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670426219825856512) (nat_lit 59) .leaf) (nat_lit
  20282409603651670426219842633728) (nat_lit 59) .leaf) (nat_lit 20282409603651670426219842699264)
  (nat_lit 59) (.node (.node .leaf (nat_lit 20282409603651670426220094291968) (nat_lit 59) .leaf)
  (nat_lit 20282409603651670426224120823808) (nat_lit 59) .leaf))))) (nat_lit
  20282409603651670426224137605120) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651670426224389259264) (nat_lit 59) .leaf) (nat_lit
  20282409603651670426283981930496) (nat_lit 59) (.node .leaf (nat_lit
  20282409603651670426283999756288) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670426284017582080) (nat_lit 59) (.node (.node .leaf (nat_lit
  20282409603651670426284250365952) (nat_lit 59) .leaf) (nat_lit 20282409603651670426284268191744)
  (nat_lit 59) .leaf)) (nat_lit 20282409603651670426284518801408) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 20282409603651670426288545333248) (nat_lit 59) .leaf) (nat_lit
  20282409603651670426288563159040) (nat_lit 59) (.node .leaf (nat_lit
  20282409603651670426288813768704) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670426293108736000) (nat_lit 59) (.node (.node .leaf (nat_lit
  40564819207303340847894519418880) (nat_lit 58) .leaf) (nat_lit 40564819207303340847894519418896)
  (nat_lit 59) .leaf))) (nat_lit 40564819207303340847894519480320) (nat_lit 58) (.node (.node
  (.node (.node .leaf (nat_lit 40564819207303340847894519480337) (nat_lit 59) .leaf) (nat_lit
  40564819207303340847894519484416) (nat_lit 58) (.node .leaf (nat_lit
  40564819207303340847894519484433) (nat_lit 59) .leaf)) (nat_lit
  40564819207303340847894519545857) (nat_lit 58) (.node (.node .leaf (nat_lit
  40564819207303340847894520463360) (nat_lit 58) .leaf) (nat_lit 40564819207303340847894520463376)
  (nat_lit 59) .leaf)) (nat_lit 40564819207303340847894536265744) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 40564819207303340847894536327184) (nat_lit 59) .leaf) (nat_lit
  40564819207303340847894536327185) (nat_lit 59) .leaf) (nat_lit 40564819207303340847894537248784)
  (nat_lit 59) (.node (.node .leaf (nat_lit 40564819207303340847894537310224) (nat_lit 59) .leaf)
  (nat_lit 40564819207303340847894538293264) (nat_lit 59) .leaf)))) (nat_lit
  40564819207303340847894771007488) (nat_lit 57) (.node (.node (.node (.node (.node .leaf (nat_lit
  40564819207303340847894771073024) (nat_lit 57) .leaf) (nat_lit 40564819207303340847894771138560)
  (nat_lit 57) (.node .leaf (nat_lit 40564819207303340847894771204097) (nat_lit 58) .leaf))
  (nat_lit 40564819207303340847894787854336) (nat_lit 58) (.node (.node .leaf (nat_lit
  40564819207303340847894787854352) (nat_lit 59) .leaf) (nat_lit 40564819207303340847894787915776)
  (nat_lit 58) .leaf)) (nat_lit 40564819207303340847894787915792) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 40564819207303340847894787919872) (nat_lit 58) .leaf) (nat_lit
  40564819207303340847894787919888) (nat_lit 59) .leaf) (nat_lit 40564819207303340847894787919889)
  (nat_lit 59) (.node (.node .leaf (nat_lit 40564819207303340847894787981312) (nat_lit 58) .leaf)
  (nat_lit 40564819207303340847894787981329) (nat_lit 59) .leaf))) (nat_lit
  40564819207303340847894788837376) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  40564819207303340847894788837392) (nat_lit 59) .leaf) (nat_lit 40564819207303340847894788898816)
  (nat_lit 58) (.node .leaf (nat_lit 40564819207303340847894788898832) (nat_lit 59) .leaf))
  (nat_lit 40564819207303340847894788902928) (nat_lit 59) (.node (.node .leaf (nat_lit
  40564819207303340847895039442944) (nat_lit 57) .leaf) (nat_lit 40564819207303340847895039508480)
  (nat_lit 57) .leaf)) (nat_lit 40564819207303340847895039574016) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 40564819207303340847895307878400) (nat_lit 57) .leaf) (nat_lit
  40564819207303340847895307943936) (nat_lit 58) .leaf) (nat_lit 40564819207303340847898814390272)
  (nat_lit 58) (.node (.node .leaf (nat_lit 40564819207303340847898814390288) (nat_lit 59) .leaf)
  (nat_lit 40564819207303340847898831171600) (nat_lit 59) .leaf)))))) (nat_lit
  40564819207303340847899065978880) (nat_lit 58) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 40564819207303340847899066044416) (nat_lit 58) .leaf) (nat_lit
  40564819207303340847899082760192) (nat_lit 58) (.node .leaf (nat_lit
  40564819207303340847899082760208) (nat_lit 59) .leaf)) (nat_lit
  40564819207303340847899082825728) (nat_lit 58) (.node (.node .leaf (nat_lit
  40564819207303340847899082825744) (nat_lit 59) .leaf) (nat_lit 40564819207303340847899334410240)
  (nat_lit 58) .leaf)) (nat_lit 40564819207303340847899334414336) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 40564819207303340847899334475776) (nat_lit 58) .leaf) (nat_lit
  40564819207303340847899334479872) (nat_lit 58) (.node .leaf (nat_lit
  40564819207303340847899602845696) (nat_lit 58) .leaf)) (nat_lit
  40564819207303340847899602911232) (nat_lit 58) (.node (.node .leaf (nat_lit
  40564819207303340847903360950272) (nat_lit 58) .leaf) (nat_lit 40564819207303340847903377731584)
  (nat_lit 58) .leaf))) (nat_lit 40564819207303340847903377731600) (nat_lit 59) (.node (.node
  (.node (.node .leaf (nat_lit 40564819207303340847903629381632) (nat_lit 58) .leaf) (nat_lit
  40564819207303340847903629385728) (nat_lit 58) (.node .leaf (nat_lit
  40564819207303340847903897817088) (nat_lit 58) .leaf)) (nat_lit
  40564819207303340847963491532800) (nat_lit 58) (.node (.node .leaf (nat_lit
  40564819207303340847963509358592) (nat_lit 58) .leaf) (nat_lit 40564819207303340847963509358608)
  (nat_lit 59) .leaf)) (nat_lit 40564819207303340847963758919680) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 40564819207303340847963759968256) (nat_lit 58) .leaf) (nat_lit
  40564819207303340847964027355136) (nat_lit 58) .leaf) (nat_lit 40564819207303340847968322322432)
  (nat_lit 58) (.node (.node .leaf (nat_lit 40564819207303340848994047954944) (nat_lit 59) .leaf)
  (nat_lit 40564819207303340848994047954961) (nat_lit 59) .leaf)))) (nat_lit
  40564819207303340848994048937984) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  40564819207303340848994048938000) (nat_lit 59) .leaf) (nat_lit 40564819207303340848994299543552)
  (nat_lit 59) (.node .leaf (nat_lit 40564819207303340848994299609088) (nat_lit 59) .leaf))
  (nat_lit 40564819207303340848994316390400) (nat_lit 59) (.node (.node .leaf (nat_lit
  40564819207303340848994316390416) (nat_lit 59) .leaf) (nat_lit 40564819207303340848994317373440)
  (nat_lit 59) .leaf)) (nat_lit 40564819207303340848994317373456) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 40564819207303340848994551201792) (nat_lit 59) .leaf) (nat_lit
  40564819207303340848994551267328) (nat_lit 59) .leaf) (nat_lit 40564819207303340848994567979008)
  (nat_lit 59) (.node (.node .leaf (nat_lit 40564819207303340848994568044544) (nat_lit 59) .leaf)
  (nat_lit 40564819207303340848994819637248) (nat_lit 59) .leaf))) (nat_lit
  40564819207303340848998342860800) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  40564819207303340848998342860816) (nat_lit 59) .leaf) (nat_lit 40564819207303340848998594449408)
  (nat_lit 59) (.node .leaf (nat_lit 40564819207303340848998594514944) (nat_lit 59) .leaf))
  (nat_lit 40564819207303340848998611296256) (nat_lit 59) (.node (.node .leaf (nat_lit
  40564819207303340848998611296272) (nat_lit 59) .leaf) (nat_lit 40564819207303340848998612279296)
  (nat_lit 59) .leaf)) (nat_lit 40564819207303340848998612279312) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 40564819207303340848998612344848) (nat_lit 59) .leaf) (nat_lit
  40564819207303340848998612344865) (nat_lit 59) .leaf) (nat_lit 40564819207303340848998846103552)
  (nat_lit 59) (.node (.node .leaf (nat_lit 40564819207303340848998846169088) (nat_lit 59) .leaf)
  (nat_lit 40564819207303340848998862884864) (nat_lit 59) .leaf))))) (nat_lit
  40564819207303340848998862950400) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 40564819207303340848999114539008) (nat_lit 59) .leaf) (nat_lit
  40564819207303340848999114604544) (nat_lit 59) (.node .leaf (nat_lit
  40564819207303340849002889420800) (nat_lit 59) .leaf)) (nat_lit
  40564819207303340849002906202112) (nat_lit 59) (.node (.node .leaf (nat_lit
  40564819207303340849002906202128) (nat_lit 59) .leaf) (nat_lit 40564819207303340849003141009408)
  (nat_lit 59) .leaf)) (nat_lit 40564819207303340849003141074944) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 40564819207303340849003157790720) (nat_lit 59) .leaf) (nat_lit
  40564819207303340849003157856256) (nat_lit 59) (.node .leaf (nat_lit
  40564819207303340849003409444864) (nat_lit 59) .leaf)) (nat_lit
  40564819207303340849003409510400) (nat_lit 59) (.node (.node .leaf (nat_lit
  40564819207303340849063020003328) (nat_lit 59) .leaf) (nat_lit 40564819207303340849063037833216)
  (nat_lit 59) .leaf))) (nat_lit 40564819207303340849063037833232) (nat_lit 59) (.node (.node
  (.node (.node .leaf (nat_lit 40564819207303340849063270612992) (nat_lit 59) .leaf) (nat_lit
  40564819207303340849063288438784) (nat_lit 59) (.node .leaf (nat_lit
  40564819207303340849063539048448) (nat_lit 59) .leaf)) (nat_lit
  40564819207303340849067565514752) (nat_lit 59) (.node (.node .leaf (nat_lit
  40564819207303340849067583344640) (nat_lit 59) .leaf) (nat_lit 40564819207303340849067583410176)
  (nat_lit 59) .leaf)) (nat_lit 40564819207303340849067833950208) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 40564819207303340849072128921600) (nat_lit 59) .leaf) (nat_lit
  40564819207303340849131991072768) (nat_lit 59) .leaf) (nat_lit 40564819207303340849132008898560)
  (nat_lit 59) (.node (.node .leaf (nat_lit 40564819207303340849132259508224) (nat_lit 59) .leaf)
  (nat_lit 40564819207303340849136554475520) (nat_lit 59) .leaf)))) (nat_lit
  40564819207303340850098122985472) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  40564819207303340850098374639616) (nat_lit 59) .leaf) (nat_lit 40564819207303340850098391420928)
  (nat_lit 59) (.node .leaf (nat_lit 40564819207303340850102669545472) (nat_lit 59) .leaf))
  (nat_lit 40564819207303340850102686326784) (nat_lit 59) (.node (.node .leaf (nat_lit
  40564819207303340850102937980928) (nat_lit 59) .leaf) (nat_lit 40564819207303340850166843445248)
  (nat_lit 59) .leaf)) (nat_lit 40564819207303340850167094050816) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 40564819207303340850167111880704) (nat_lit 59) .leaf) (nat_lit
  40564819207303340850167362486272) (nat_lit 59) .leaf) (nat_lit 40564819207303340850171388956672)
  (nat_lit 59) (.node (.node .leaf (nat_lit 40564819207303340850171406786560) (nat_lit 59) .leaf)
  (nat_lit 40564819207303340850171406852096) (nat_lit 59) .leaf))) (nat_lit
  40564819207303340850171657392128) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  40564819207303340850235814510592) (nat_lit 59) .leaf) (nat_lit 40564819207303340850235832340480)
  (nat_lit 59) (.node .leaf (nat_lit 40564819207303340850236082946048) (nat_lit 59) .leaf))
  (nat_lit 40564819207303340850240377851904) (nat_lit 59) (.node (.node .leaf (nat_lit
  60847228810955011272946132131857) (nat_lit 59) .leaf) (nat_lit 60847228810955011272950427037712)
  (nat_lit 59) .leaf)) (nat_lit 60847228810955011272950677643264) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 60847228810955011273014852591632) (nat_lit 59) .leaf) (nat_lit
  60847228810955011273015103197184) (nat_lit 59) .leaf) (nat_lit 60847228810955011273019398103040)
  (nat_lit 59) (.node (.node .leaf (nat_lit 60847228810955011274118926639104) (nat_lit 59) .leaf)
  (nat_lit 60847228810955011274187647098880) (nat_lit 59) .leaf))))))))
theorem hP70 : tP70.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 4095) As70 tP70) = true
  :=
  by decide +kernel
theorem hQ70 : tQ70.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 2290649224) (nat_lit
  76) Et70 tP70 tQ70) = true :=
  by decide +kernel
theorem class70 : PoleClass 3 7 A70 E70 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V70 (nat_lit 76) tP70 tQ70 p l
  :=
  poleClass_of_checks F70 (As := As70) (nz := (nat_lit 4095)) (Es := Es70)
    (Et := Et70) (C := C70) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP70 hQ70 (by decide +kernel)
theorem codes70 : codesOk 3 7 (nat_lit 86) A70 E70 tE70 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 70. -/
def tL70 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 0) .leaf) (nat_lit
  17895698) (nat_lit 2) (.node .leaf (nat_lit 17895713) (nat_lit 0) .leaf)) (nat_lit 17895729)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17895953) (nat_lit 0) .leaf) (nat_lit 17895969)
  (nat_lit 0) (.node .leaf (nat_lit 17899793) (nat_lit 1) .leaf))) (nat_lit 17900049) (nat_lit 1)
  (.node (.node (.node .leaf (nat_lit 17961233) (nat_lit 0) .leaf) (nat_lit 17961249) (nat_lit 0)
  (.node .leaf (nat_lit 17961265) (nat_lit 0) .leaf)) (nat_lit 17961489) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17965329) (nat_lit 2) .leaf) (nat_lit 18944273) (nat_lit 2) .leaf))) (nat_lit
  18944529) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 34672913) (nat_lit 0) .leaf)
  (nat_lit 34672929) (nat_lit 0) (.node .leaf (nat_lit 34673169) (nat_lit 0) .leaf)) (nat_lit
  34677009) (nat_lit 1) (.node (.node .leaf (nat_lit 34738449) (nat_lit 0) .leaf) (nat_lit
  35721489) (nat_lit 2) .leaf)) (nat_lit 286331153) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 286331154) (nat_lit 3) .leaf) (nat_lit 286331169) (nat_lit 2) (.node .leaf (nat_lit
  286331409) (nat_lit 2) .leaf)) (nat_lit 286335249) (nat_lit 3) (.node (.node .leaf (nat_lit
  286335505) (nat_lit 2) .leaf) (nat_lit 286396689) (nat_lit 1) .leaf)))) (nat_lit 286396945)
  (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit 286400785) (nat_lit 3) .leaf)
  (nat_lit 287379729) (nat_lit 3) (.node .leaf (nat_lit 303108369) (nat_lit 1) .leaf)) (nat_lit
  303108625) (nat_lit 1) (.node (.node .leaf (nat_lit 303112465) (nat_lit 1) .leaf) (nat_lit
  303173905) (nat_lit 1) .leaf)) (nat_lit 554766609) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 554766610) (nat_lit 3) .leaf) (nat_lit 554766625) (nat_lit 3) (.node .leaf (nat_lit
  554766865) (nat_lit 3) .leaf)) (nat_lit 554770705) (nat_lit 3) (.node (.node .leaf (nat_lit
  554770961) (nat_lit 3) .leaf) (nat_lit 554832145) (nat_lit 3) .leaf))) (nat_lit 554832401)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 554836241) (nat_lit 3) .leaf) (nat_lit
  571543825) (nat_lit 3) (.node .leaf (nat_lit 571544081) (nat_lit 2) .leaf)) (nat_lit 571547921)
  (nat_lit 3) (.node (.node .leaf (nat_lit 571609361) (nat_lit 1) .leaf) (nat_lit 823206417)
  (nat_lit 3) .leaf)) (nat_lit 823267601) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  823267857) (nat_lit 3) .leaf) (nat_lit 823271697) (nat_lit 3) (.node .leaf (nat_lit 839979281)
  (nat_lit 3) .leaf)) (nat_lit 839979537) (nat_lit 3) (.node (.node .leaf (nat_lit 839983377)
  (nat_lit 3) .leaf) (nat_lit 840044817) (nat_lit 3) .leaf)))))
theorem labs70 : tL70.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V70 (nat_lit 76) tP70 tQ70 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 70 with their checks. -/
noncomputable def cert70 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 86), A70, E70, tE70, tL70, _, class70, codes70, labs70⟩

end QED.FourLoop.SetThree.Num.PoleAll
