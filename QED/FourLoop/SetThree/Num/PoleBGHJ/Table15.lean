/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone20
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone21
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone22
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone23

/-!
# Classes of faces: tables of the pole orders

For the classes 48 to 51 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP48 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf)
  (nat_lit 4096) (nat_lit 25) .leaf)) (nat_lit 4112) (nat_lit 10) (.node (.node (.node .leaf
  (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit 4129) (nat_lit 10) .leaf) (nat_lit 8192) (nat_lit
  25) (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8224) (nat_lit 10) .leaf)))
  (nat_lit 65536) (nat_lit 33) (.node (.node (.node (.node .leaf (nat_lit 65537) (nat_lit 2)
  .leaf) (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 65553) (nat_lit 3) (.node (.node .leaf
  (nat_lit 65569) (nat_lit 11) .leaf) (nat_lit 69632) (nat_lit 26) .leaf)) (nat_lit 69648)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 69664) (nat_lit 11) .leaf) (nat_lit 69665)
  (nat_lit 11) .leaf) (nat_lit 131072) (nat_lit 33) (.node (.node .leaf (nat_lit 131073) (nat_lit
  34) .leaf) (nat_lit 131088) (nat_lit 34) .leaf)))) (nat_lit 131089) (nat_lit 35) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 16777216) (nat_lit 49)
  .leaf) (nat_lit 16781312) (nat_lit 26) (.node (.node .leaf (nat_lit 16785408) (nat_lit 26)
  .leaf) (nat_lit 17825792) (nat_lit 42) .leaf)) (nat_lit 68719476736) (nat_lit 73) (.node (.node
  (.node .leaf (nat_lit 68719542272) (nat_lit 34) .leaf) (nat_lit 68719607808) (nat_lit 34) .leaf)
  (nat_lit 68720525312) (nat_lit 42) (.node (.node .leaf (nat_lit 1099511627776) (nat_lit 81)
  .leaf) (nat_lit 1099511631872) (nat_lit 26) .leaf))) (nat_lit 1099511635968) (nat_lit 26) (.node
  (.node (.node (.node .leaf (nat_lit 1099511693312) (nat_lit 34) .leaf) (nat_lit 1099511697408)
  (nat_lit 27) .leaf) (nat_lit 1099511758848) (nat_lit 34) (.node (.node .leaf (nat_lit
  1099528404992) (nat_lit 50) .leaf) (nat_lit 1099528409088) (nat_lit 27) .leaf)) (nat_lit
  1099528413184) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1168231104512) (nat_lit 74)
  .leaf) (nat_lit 1168231170048) (nat_lit 35) .leaf) (nat_lit 1168231235584) (nat_lit 35) (.node
  .leaf (nat_lit 1168248930304) (nat_lit 43) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ48 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251286016)
  (nat_lit 56) .leaf) (nat_lit 20282409603651670423947251290112) (nat_lit 57) .leaf) (nat_lit
  20282409603651670423947251290129) (nat_lit 58) (.node .leaf (nat_lit
  20282409603651670423947251294208) (nat_lit 57) .leaf)) (nat_lit
  20282409603651670423947251294224) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251351552) (nat_lit 57) .leaf) (nat_lit 20282409603651670423947251355648)
  (nat_lit 57) .leaf) (nat_lit 20282409603651670423947251355664) (nat_lit 58) (.node .leaf
  (nat_lit 20282409603651670423947251355665) (nat_lit 59) .leaf))) (nat_lit
  20282409603651670423947251359744) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251359760) (nat_lit 59) .leaf) (nat_lit 20282409603651670423947251359777)
  (nat_lit 59) .leaf) (nat_lit 20282409603651670423947251417088) (nat_lit 57) (.node .leaf
  (nat_lit 20282409603651670423947251417089) (nat_lit 58) .leaf)) (nat_lit
  20282409603651670423947251417105) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251421184) (nat_lit 58) .leaf) (nat_lit 20282409603651670423947251421200)
  (nat_lit 59) .leaf) (nat_lit 20282409603651670423947251421201) (nat_lit 59) (.node .leaf
  (nat_lit 20282409603651670423947252334592) (nat_lit 57) .leaf)))) (nat_lit
  20282409603651670423947268067328) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947268071424) (nat_lit 58) .leaf) (nat_lit 20282409603651670423947269115904)
  (nat_lit 58) .leaf) (nat_lit 20282409603651670424015970828288) (nat_lit 58) (.node .leaf
  (nat_lit 20282409603651670424015970893824) (nat_lit 58) .leaf)) (nat_lit
  20282409603651670424015971876864) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  20282409603651670425046762983424) (nat_lit 58) .leaf) (nat_lit 20282409603651670425046762987520)
  (nat_lit 59) .leaf) (nat_lit 20282409603651670425046763048960) (nat_lit 59) (.node .leaf
  (nat_lit 20282409603651670425046779699200) (nat_lit 59) .leaf))) (nat_lit
  20282409603651670425046779760640) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670425046779764736) (nat_lit 59) .leaf) (nat_lit 20282409603651670425115482460160)
  (nat_lit 59) .leaf) (nat_lit 20282409603651670425115482521600) (nat_lit 59) (.node .leaf
  (nat_lit 20282409603651670425115482525696) (nat_lit 59) .leaf)) (nat_lit
  20282409603651670425115500285952) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  40564819207303340847894502645760) (nat_lit 57) .leaf) (nat_lit 40564819207303340847894502711313)
  (nat_lit 59) .leaf) (nat_lit 40564819207303340847894520471552) (nat_lit 58) (.node .leaf
  (nat_lit 40564819207303340849062751641600) (nat_lit 59) .leaf)))))
theorem hP48 : tP48.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 4095) As48 tP48) = true
  :=
  by decide +kernel
theorem hQ48 : tQ48.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 2290649224) (nat_lit
  76) Et48 tP48 tQ48) = true :=
  by decide +kernel
theorem class48 : PoleClass 3 7 A48 E48 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V48 (nat_lit 76) tP48 tQ48 p l
  :=
  poleClass_of_checks F48 (As := As48) (nz := (nat_lit 4095)) (Es := Es48)
    (Et := Et48) (C := C48) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP48 hQ48 (by decide +kernel)
theorem codes48 : codesOk 3 7 (nat_lit 79) A48 E48 tE48 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 48. -/
def tL48 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 2) (.node .leaf (nat_lit 17895713) (nat_lit 2) .leaf)) (nat_lit 17895953)
  (nat_lit 1) (.node (.node .leaf (nat_lit 17899793) (nat_lit 1) .leaf) (nat_lit 17899809)
  (nat_lit 2) (.node .leaf (nat_lit 17961233) (nat_lit 1) .leaf))) (nat_lit 17961249) (nat_lit 2)
  (.node (.node (.node .leaf (nat_lit 34672913) (nat_lit 0) .leaf) (nat_lit 34672929) (nat_lit 2)
  (.node .leaf (nat_lit 34677009) (nat_lit 0) .leaf)) (nat_lit 34738449) (nat_lit 0) (.node (.node
  .leaf (nat_lit 286331153) (nat_lit 3) .leaf) (nat_lit 286331154) (nat_lit 3) (.node .leaf
  (nat_lit 286331169) (nat_lit 3) .leaf)))) (nat_lit 286331409) (nat_lit 2) (.node (.node (.node
  (.node .leaf (nat_lit 286335249) (nat_lit 2) .leaf) (nat_lit 286335265) (nat_lit 2) (.node .leaf
  (nat_lit 286396689) (nat_lit 1) .leaf)) (nat_lit 286396705) (nat_lit 2) (.node (.node .leaf
  (nat_lit 286400785) (nat_lit 1) .leaf) (nat_lit 303108369) (nat_lit 1) (.node .leaf (nat_lit
  303108385) (nat_lit 3) .leaf))) (nat_lit 303112465) (nat_lit 1) (.node (.node (.node .leaf
  (nat_lit 303112481) (nat_lit 2) .leaf) (nat_lit 303173905) (nat_lit 1) (.node .leaf (nat_lit
  303173921) (nat_lit 2) .leaf)) (nat_lit 571543825) (nat_lit 3) (.node (.node .leaf (nat_lit
  571543841) (nat_lit 3) .leaf) (nat_lit 571547921) (nat_lit 2) (.node .leaf (nat_lit 571609361)
  (nat_lit 1) .leaf)))))
theorem labs48 : tL48.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V48 (nat_lit 76) tP48 tQ48 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 48 with their checks. -/
noncomputable def cert48 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 79), A48, E48, tE48, tL48, _, class48, codes48, labs48⟩

/-- The orders for the states without numerators. -/
def tP49 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf)
  (nat_lit 257) (nat_lit 2) .leaf)) (nat_lit 258) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514) (nat_lit 2) (.node
  .leaf (nat_lit 4096) (nat_lit 25) .leaf))) (nat_lit 4352) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit
  65537) (nat_lit 2) (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf)) (nat_lit 1048577)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1048832) (nat_lit 18) .leaf) (nat_lit 1048833)
  (nat_lit 3) .leaf) (nat_lit 1048834) (nat_lit 3) (.node .leaf (nat_lit 1049088) (nat_lit 18)
  .leaf)))) (nat_lit 1049089) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  1049090) (nat_lit 3) .leaf) (nat_lit 1114112) (nat_lit 34) .leaf) (nat_lit 1114113) (nat_lit 3)
  (.node (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf) (nat_lit 4294971392) (nat_lit 26)
  .leaf)) (nat_lit 4294975488) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 4295032832)
  (nat_lit 34) .leaf) (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit 68719476992) (nat_lit 18)
  (.node .leaf (nat_lit 68719477248) (nat_lit 18) .leaf))) (nat_lit 68719480832) (nat_lit 26)
  (.node (.node (.node (.node .leaf (nat_lit 68719481088) (nat_lit 19) .leaf) (nat_lit
  68719484928) (nat_lit 26) .leaf) (nat_lit 68720525312) (nat_lit 42) (.node .leaf (nat_lit
  68720525568) (nat_lit 19) .leaf)) (nat_lit 68720525824) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 73014444032) (nat_lit 66) .leaf) (nat_lit 73014448128) (nat_lit 27) .leaf) (nat_lit
  73014452224) (nat_lit 27) (.node .leaf (nat_lit 73015558144) (nat_lit 35) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ49 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703205376)
  (nat_lit 56) .leaf) (nat_lit 1267650600228229401496703205632) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496703205633) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496703205888) (nat_lit 57) .leaf)) (nat_lit 1267650600228229401496703205889)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703209472) (nat_lit 57)
  .leaf) (nat_lit 1267650600228229401496703209728) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496703209984) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496703213568) (nat_lit 57) .leaf))) (nat_lit 1267650600228229401496703213824)
  (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401496703270912)
  (nat_lit 57) .leaf) (nat_lit 1267650600228229401496703270913) (nat_lit 58) .leaf) (nat_lit
  1267650600228229401496704254208) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496704254209) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401496704254464)
  (nat_lit 58) (.node (.node .leaf (nat_lit 1267650600228229401496704254465) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401496704254466) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401496704319744) (nat_lit 58) .leaf)))) (nat_lit
  1267650600228229401496704319745) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401500998176768) (nat_lit 58) .leaf) (nat_lit 1267650600228229401500998180864)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401500998242304) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401565422686464) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401565422686720)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401565422690560) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401565423731200) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401565423735040) (nat_lit 59) .leaf))) (nat_lit 1267650600228229401565423735296)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401569717653760)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401569717657600) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401569717657856) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401569718767872) (nat_lit 59) .leaf)) (nat_lit 2535301200456458802993406415360)
  (nat_lit 57) (.node (.node .leaf (nat_lit 2535301200456458802993406419456) (nat_lit 58) .leaf)
  (nat_lit 2535301200456458802993407529473) (nat_lit 59) (.node .leaf (nat_lit
  2535301200456458803066421977600) (nat_lit 59) .leaf)))))
theorem hP49 : tP49.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 2047) As49 tP49) = true
  :=
  by decide +kernel
theorem hQ49 : tQ49.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 2290649224) (nat_lit 72)
  Et49 tP49 tQ49) = true :=
  by decide +kernel
theorem class49 : PoleClass 3 7 A49 E49 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V49 (nat_lit 72) tP49 tQ49 p l
  :=
  poleClass_of_checks F49 (As := As49) (nz := (nat_lit 2047)) (Es := Es49)
    (Et := Et49) (C := C49) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP49 hQ49 (by decide +kernel)
theorem codes49 : codesOk 3 7 (nat_lit 80) A49 E49 tE49 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 49. -/
def tL49 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 1) (.node .leaf (nat_lit 17895713) (nat_lit 1) .leaf)) (nat_lit 17895729)
  (nat_lit 1) (.node (.node .leaf (nat_lit 17899793) (nat_lit 2) .leaf) (nat_lit 17961233)
  (nat_lit 1) (.node .leaf (nat_lit 17961249) (nat_lit 1) .leaf))) (nat_lit 34672913) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 34672929) (nat_lit 0) .leaf) (nat_lit 34738449) (nat_lit 0)
  (.node .leaf (nat_lit 286331153) (nat_lit 3) .leaf)) (nat_lit 286331154) (nat_lit 2) (.node
  (.node .leaf (nat_lit 286331169) (nat_lit 2) .leaf) (nat_lit 286331409) (nat_lit 3) .leaf)))
  (nat_lit 286335249) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 286335265) (nat_lit
  2) .leaf) (nat_lit 286396689) (nat_lit 1) (.node .leaf (nat_lit 286396705) (nat_lit 1) .leaf))
  (nat_lit 286400785) (nat_lit 2) (.node (.node .leaf (nat_lit 303108369) (nat_lit 1) .leaf)
  (nat_lit 303108385) (nat_lit 1) .leaf)) (nat_lit 303112465) (nat_lit 2) (.node (.node (.node
  .leaf (nat_lit 303173905) (nat_lit 1) .leaf) (nat_lit 303173921) (nat_lit 1) (.node .leaf
  (nat_lit 571543825) (nat_lit 3) .leaf)) (nat_lit 571543841) (nat_lit 2) (.node (.node .leaf
  (nat_lit 571547921) (nat_lit 3) .leaf) (nat_lit 571609361) (nat_lit 1) .leaf))))
theorem labs49 : tL49.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V49 (nat_lit 72) tP49 tQ49 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 49 with their checks. -/
noncomputable def cert49 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 80), A49, E49, tE49, tL49, _, class49, codes49, labs49⟩

/-- The orders for the states without numerators. -/
def tP50 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2) .leaf))
  (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit
  256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node .leaf (nat_lit 4096) (nat_lit 25)
  .leaf))) (nat_lit 4097) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 4112) (nat_lit
  10) .leaf) (nat_lit 4113) (nat_lit 3) .leaf) (nat_lit 4128) (nat_lit 10) (.node .leaf (nat_lit
  4129) (nat_lit 11) .leaf)) (nat_lit 4130) (nat_lit 3) (.node (.node .leaf (nat_lit 4352)
  (nat_lit 18) .leaf) (nat_lit 4353) (nat_lit 3) (.node .leaf (nat_lit 8192) (nat_lit 25)
  .leaf)))) (nat_lit 8193) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 8194)
  (nat_lit 2) .leaf) (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8209) (nat_lit 27) (.node .leaf
  (nat_lit 8210) (nat_lit 3) .leaf)) (nat_lit 8225) (nat_lit 11) (.node (.node .leaf (nat_lit
  8226) (nat_lit 3) .leaf) (nat_lit 8448) (nat_lit 26) (.node .leaf (nat_lit 8449) (nat_lit 27)
  .leaf))) (nat_lit 1048576) (nat_lit 41) (.node (.node (.node (.node .leaf (nat_lit 1048592)
  (nat_lit 10) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777232) (nat_lit 10)
  (.node .leaf (nat_lit 16781312) (nat_lit 26) .leaf)) (nat_lit 16781328) (nat_lit 11) (.node
  (.node .leaf (nat_lit 16781344) (nat_lit 11) .leaf) (nat_lit 16785408) (nat_lit 26) (.node .leaf
  (nat_lit 16785424) (nat_lit 27) .leaf))))) (nat_lit 16785425) (nat_lit 27) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16785441) (nat_lit 11) .leaf) (nat_lit 16785442) (nat_lit 3)
  .leaf) (nat_lit 17825792) (nat_lit 42) (.node .leaf (nat_lit 17825808) (nat_lit 11) .leaf))
  (nat_lit 4294967296) (nat_lit 65) (.node (.node .leaf (nat_lit 4294967552) (nat_lit 18) .leaf)
  (nat_lit 68719476736) (nat_lit 73) (.node .leaf (nat_lit 68719476992) (nat_lit 18) .leaf)))
  (nat_lit 68719480832) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 68719481088)
  (nat_lit 19) .leaf) (nat_lit 68719484928) (nat_lit 26) .leaf) (nat_lit 68719485184) (nat_lit 27)
  (.node .leaf (nat_lit 68719485185) (nat_lit 27) .leaf)) (nat_lit 73014444032) (nat_lit 66)
  (.node (.node .leaf (nat_lit 73014444288) (nat_lit 19) .leaf) (nat_lit 1099511627776) (nat_lit
  81) (.node .leaf (nat_lit 281474976710656) (nat_lit 97) .leaf)))) (nat_lit 281474977759232)
  (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit 281479271677952) (nat_lit 66)
  .leaf) (nat_lit 282574488338432) (nat_lit 82) .leaf) (nat_lit 4503599627370496) (nat_lit 105)
  (.node .leaf (nat_lit 4503599627374592) (nat_lit 26) .leaf)) (nat_lit 4503599627378688) (nat_lit
  26) (.node (.node .leaf (nat_lit 4503599644147712) (nat_lit 50) .leaf) (nat_lit
  4503599644151808) (nat_lit 27) (.node .leaf (nat_lit 4503599644155904) (nat_lit 27) .leaf)))
  (nat_lit 4503668346847232) (nat_lit 74) (.node (.node (.node (.node .leaf (nat_lit
  4503668346851328) (nat_lit 27) .leaf) (nat_lit 4503668346855424) (nat_lit 27) .leaf) (nat_lit
  4503668363632640) (nat_lit 27) (.node .leaf (nat_lit 4504699138998272) (nat_lit 82) .leaf))
  (nat_lit 4785074604081152) (nat_lit 98) (.node (.node .leaf (nat_lit 4785074621906944) (nat_lit
  43) .leaf) (nat_lit 4785147618525184) (nat_lit 67) (.node .leaf (nat_lit 4786174115708928)
  (nat_lit 83) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ50 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267521536)
  (nat_lit 56) .leaf) (nat_lit 83076749736557242056487941267521552) (nat_lit 57) (.node .leaf
  (nat_lit 83076749736557242056487941267521792) (nat_lit 57) .leaf)) (nat_lit
  83076749736557242056487941267525632) (nat_lit 57) (.node (.node .leaf (nat_lit
  83076749736557242056487941267525633) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267525648) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941267525649) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267525888) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267525889) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267529728) (nat_lit 57) (.node (.node .leaf (nat_lit
  83076749736557242056487941267529729) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267529745) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242056487941267529985) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941268570112) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487941268570128) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941284302848) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941284302864) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941284306944) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941284306960) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941284306961) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941284306978) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941285351424) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941285351440) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487945562488832) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487945562489088) (nat_lit 58) .leaf)))) (nat_lit
  83076749736557242056488009987002368) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242056488009987002624) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056488009987006464) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056488009987006720) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056488009987006721) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056488014281969664) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056488014281969920) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056489040779149312) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  83076749736557242056489040779153408) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056769416245280768) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769420539199488) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056770515755859968) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991540911673344) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242060991540911677440) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242060991609614372864) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991609614376960) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242060991609631154176) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060992640406523904) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242061273015889432576) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061273088886050816) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061274115383230464) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242061274115383234560) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882552877073) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975955549495553) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484112976982046679041) (nat_lit 58) .leaf) (nat_lit
  166153499473114484117762129683030016) (nat_lit 59) .leaf)))))
theorem hP50 : tP50.all (stepPk (nat_lit 165058671904717369986549896) (nat_lit 32767) As50 tP50) =
  true :=
  by decide +kernel
theorem hQ50 : tQ50.all (stepQk (nat_lit 165058671904717369986549896) (nat_lit 2290649224)
  (nat_lit 88) Et50 tP50 tQ50) = true :=
  by decide +kernel
theorem class50 : PoleClass 3 7 A50 E50 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V50 (nat_lit 88) tP50 tQ50 p l
  :=
  poleClass_of_checks F50 (As := As50) (nz := (nat_lit 32767)) (Es := Es50)
    (Et := Et50) (C := C50) (mk := (nat_lit
      1673466875233690739942673957014415002713547087811658213636441105400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP50 hQ50 (by decide +kernel)
theorem codes50 : codesOk 3 7 (nat_lit 80) A50 E50 tE50 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 50. -/
def tL50 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 3) .leaf) (nat_lit 17895953) (nat_lit 3) (.node (.node .leaf (nat_lit
  17899793) (nat_lit 3) .leaf) (nat_lit 17961233) (nat_lit 2) .leaf)) (nat_lit 18944273) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 34672913) (nat_lit 0) .leaf) (nat_lit 34673169) (nat_lit
  2) .leaf) (nat_lit 34677009) (nat_lit 2) (.node (.node .leaf (nat_lit 34738449) (nat_lit 1)
  .leaf) (nat_lit 286331153) (nat_lit 3) .leaf))) (nat_lit 286331154) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 286331409) (nat_lit 3) .leaf) (nat_lit 286335249) (nat_lit 3)
  .leaf) (nat_lit 286396689) (nat_lit 2) (.node (.node .leaf (nat_lit 303108369) (nat_lit 1)
  .leaf) (nat_lit 303108625) (nat_lit 3) .leaf)) (nat_lit 303112465) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 303173905) (nat_lit 2) .leaf) (nat_lit 571543825) (nat_lit 3) .leaf)
  (nat_lit 571544081) (nat_lit 3) (.node (.node .leaf (nat_lit 571547921) (nat_lit 3) .leaf)
  (nat_lit 571609361) (nat_lit 2) .leaf))))
theorem labs50 : tL50.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V50 (nat_lit 88) tP50 tQ50 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 50 with their checks. -/
noncomputable def cert50 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 80), A50, E50, tE50, tL50, _, class50, codes50, labs50⟩

/-- The orders for the states without numerators. -/
def tP51 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 256) (nat_lit 17) (.node (.node .leaf (nat_lit 257) (nat_lit 2)
  .leaf) (nat_lit 512) (nat_lit 17) .leaf)) (nat_lit 513) (nat_lit 18) (.node (.node (.node .leaf
  (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 65536) (nat_lit
  33) (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf))) (nat_lit 65792) (nat_lit 18) (.node (.node
  (.node (.node .leaf (nat_lit 65793) (nat_lit 3) .leaf) (nat_lit 66048) (nat_lit 18) .leaf)
  (nat_lit 66049) (nat_lit 19) (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf)) (nat_lit 69633)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 16777216)
  (nat_lit 49) .leaf) (nat_lit 16777472) (nat_lit 18) (.node .leaf (nat_lit 16777728) (nat_lit 18)
  .leaf)))) (nat_lit 17825792) (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit
  268435456) (nat_lit 57) .leaf) (nat_lit 4294967296) (nat_lit 65) .leaf) (nat_lit 4294971392)
  (nat_lit 26) (.node (.node .leaf (nat_lit 4296015872) (nat_lit 42) .leaf) (nat_lit 4563402752)
  (nat_lit 58) .leaf)) (nat_lit 68719476736) (nat_lit 73) (.node (.node (.node .leaf (nat_lit
  68719476992) (nat_lit 18) .leaf) (nat_lit 68719477248) (nat_lit 18) .leaf) (nat_lit 68719542272)
  (nat_lit 34) (.node .leaf (nat_lit 68719542528) (nat_lit 19) .leaf))) (nat_lit 68719542784)
  (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 68736253952) (nat_lit 50) .leaf)
  (nat_lit 68736254208) (nat_lit 19) .leaf) (nat_lit 68736254464) (nat_lit 19) (.node .leaf
  (nat_lit 68736320000) (nat_lit 19) .leaf)) (nat_lit 68987912192) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 73014444032) (nat_lit 66) .leaf) (nat_lit 73014513664) (nat_lit 27) .leaf)
  (nat_lit 73032269824) (nat_lit 43) (.node .leaf (nat_lit 73282879488) (nat_lit 59) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ51 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703205376)
  (nat_lit 56) .leaf) (nat_lit 1267650600228229401496703205632) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496703205633) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496703205888) (nat_lit 57) .leaf)) (nat_lit 1267650600228229401496703205889)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703209472) (nat_lit 57)
  .leaf) (nat_lit 1267650600228229401496703209473) (nat_lit 58) .leaf) (nat_lit
  1267650600228229401496703271168) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496703271169) (nat_lit 59) .leaf))) (nat_lit 1267650600228229401496703271424)
  (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401496703271425)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401496703275264) (nat_lit 58) .leaf) (nat_lit
  1267650600228229401496703275265) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401496704253952) (nat_lit 57) .leaf)) (nat_lit 1267650600228229401496719982848)
  (nat_lit 58) (.node (.node .leaf (nat_lit 1267650600228229401496719983104) (nat_lit 58) .leaf)
  (nat_lit 1267650600228229401496721031424) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496971640832) (nat_lit 57) .leaf)))) (nat_lit
  1267650600228229401496971641088) (nat_lit 57) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401500998176768) (nat_lit 58) .leaf) (nat_lit 1267650600228229401500999221248)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401501266608128) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401565422747904) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401565422748160)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401565439459584) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401565439459840) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401565439525376) (nat_lit 59) .leaf))) (nat_lit 1267650600228229401565691117824)
  (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401569717719296)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401569735475456) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401569986084864) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401569986085120) (nat_lit 59) .leaf)) (nat_lit 2535301200456458802993406480897)
  (nat_lit 59) (.node (.node .leaf (nat_lit 2535301200456458802993424237056) (nat_lit 58) .leaf)
  (nat_lit 2535301200456458802993674846720) (nat_lit 57) (.node .leaf (nat_lit
  2535301200456458803066707186176) (nat_lit 59) .leaf)))))
theorem hP51 : tP51.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 2047) As51 tP51) = true
  :=
  by decide +kernel
theorem hQ51 : tQ51.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 2290649224) (nat_lit 72)
  Et51 tP51 tQ51) = true :=
  by decide +kernel
theorem class51 : PoleClass 3 7 A51 E51 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V51 (nat_lit 72) tP51 tQ51 p l
  :=
  poleClass_of_checks F51 (As := As51) (nz := (nat_lit 2047)) (Es := Es51)
    (Et := Et51) (C := C51) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP51 hQ51 (by decide +kernel)
theorem codes51 : codesOk 3 7 (nat_lit 84) A51 E51 tE51 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 51. -/
def tL51 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895713) (nat_lit 1) (.node .leaf (nat_lit 17895953) (nat_lit 1) .leaf)) (nat_lit 17899793)
  (nat_lit 2) (.node (.node .leaf (nat_lit 17961233) (nat_lit 1) .leaf) (nat_lit 17961489)
  (nat_lit 1) .leaf)) (nat_lit 18026769) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 34672913)
  (nat_lit 0) .leaf) (nat_lit 34673169) (nat_lit 0) (.node .leaf (nat_lit 34738449) (nat_lit 0)
  .leaf)) (nat_lit 286331153) (nat_lit 3) (.node (.node .leaf (nat_lit 286331169) (nat_lit 2)
  .leaf) (nat_lit 286331409) (nat_lit 2) .leaf))) (nat_lit 286335249) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 286335505) (nat_lit 2) .leaf) (nat_lit 286396689) (nat_lit 1)
  (.node .leaf (nat_lit 286396945) (nat_lit 1) .leaf)) (nat_lit 286400785) (nat_lit 2) (.node
  (.node .leaf (nat_lit 303108369) (nat_lit 1) .leaf) (nat_lit 303108625) (nat_lit 1) .leaf))
  (nat_lit 303112465) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 303173905) (nat_lit 1)
  .leaf) (nat_lit 303174161) (nat_lit 1) (.node .leaf (nat_lit 571543825) (nat_lit 3) .leaf))
  (nat_lit 571544081) (nat_lit 2) (.node (.node .leaf (nat_lit 571547921) (nat_lit 3) .leaf)
  (nat_lit 571609361) (nat_lit 1) .leaf))))
theorem labs51 : tL51.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V51 (nat_lit 72) tP51 tQ51 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 51 with their checks. -/
noncomputable def cert51 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 84), A51, E51, tE51, tL51, _, class51, codes51, labs51⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
