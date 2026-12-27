/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone31
public import QED.FourLoop.SetThree.Num.PoleAll.Cone32
public import QED.FourLoop.SetThree.Num.PoleAll.Cone33
public import QED.FourLoop.SetThree.Num.PoleAll.Cone34

/-!
# Classes of faces: tables of the pole orders

For the classes 64 to 67 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP64 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf) (nat_lit 33) (nat_lit 10) .leaf)) (nat_lit 256) (nat_lit 17) (.node (.node (.node .leaf
  (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18)
  (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf))) (nat_lit 4097) (nat_lit 2) (.node (.node
  (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4113) (nat_lit 3) .leaf)
  (nat_lit 4129) (nat_lit 11) (.node .leaf (nat_lit 4130) (nat_lit 3) .leaf)) (nat_lit 4352)
  (nat_lit 18) (.node (.node (.node .leaf (nat_lit 4353) (nat_lit 3) .leaf) (nat_lit 4608)
  (nat_lit 18) .leaf) (nat_lit 4609) (nat_lit 19) (.node .leaf (nat_lit 4610) (nat_lit 3)
  .leaf)))) (nat_lit 8192) (nat_lit 25) (.node (.node (.node (.node (.node .leaf (nat_lit 8193)
  (nat_lit 26) .leaf) (nat_lit 8194) (nat_lit 2) .leaf) (nat_lit 8208) (nat_lit 26) (.node (.node
  .leaf (nat_lit 8209) (nat_lit 27) .leaf) (nat_lit 8210) (nat_lit 3) .leaf)) (nat_lit 8225)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 8226) (nat_lit 3) .leaf) (nat_lit 8448)
  (nat_lit 26) .leaf) (nat_lit 8449) (nat_lit 27) (.node .leaf (nat_lit 8450) (nat_lit 3) .leaf)))
  (nat_lit 8705) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 8706) (nat_lit 3) .leaf)
  (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65552) (nat_lit 10) (.node .leaf (nat_lit 65568)
  (nat_lit 10) .leaf)) (nat_lit 69632) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 69648)
  (nat_lit 11) .leaf) (nat_lit 69664) (nat_lit 11) .leaf) (nat_lit 131072) (nat_lit 33) (.node
  .leaf (nat_lit 131088) (nat_lit 34) .leaf))))) (nat_lit 1048576) (nat_lit 41) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777472)
  (nat_lit 18) .leaf) (nat_lit 268435456) (nat_lit 57) (.node (.node .leaf (nat_lit 268435712)
  (nat_lit 18) .leaf) (nat_lit 268439552) (nat_lit 26) .leaf)) (nat_lit 268439808) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 268440064) (nat_lit 19) .leaf) (nat_lit 268443648) (nat_lit
  26) .leaf) (nat_lit 268443904) (nat_lit 27) (.node .leaf (nat_lit 268443905) (nat_lit 27)
  .leaf))) (nat_lit 268444161) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 268444162)
  (nat_lit 3) .leaf) (nat_lit 269484032) (nat_lit 42) .leaf) (nat_lit 285212672) (nat_lit 50)
  (.node .leaf (nat_lit 285212928) (nat_lit 19) .leaf)) (nat_lit 17592186044416) (nat_lit 89)
  (.node (.node (.node .leaf (nat_lit 17592186109952) (nat_lit 34) .leaf) (nat_lit 17592186175488)
  (nat_lit 34) .leaf) (nat_lit 17592187092992) (nat_lit 42) (.node .leaf (nat_lit 281474976710656)
  (nat_lit 97) .leaf)))) (nat_lit 281474976776192) (nat_lit 34) (.node (.node (.node (.node (.node
  .leaf (nat_lit 281474976841728) (nat_lit 34) .leaf) (nat_lit 281474993487872) (nat_lit 50)
  .leaf) (nat_lit 4503599627370496) (nat_lit 105) (.node .leaf (nat_lit 4503599627374592) (nat_lit
  26) .leaf)) (nat_lit 4503599627378688) (nat_lit 26) (.node (.node (.node .leaf (nat_lit
  4503599627436032) (nat_lit 34) .leaf) (nat_lit 4503599627440128) (nat_lit 27) .leaf) (nat_lit
  4503599627501568) (nat_lit 34) (.node .leaf (nat_lit 4503599895805952) (nat_lit 58) .leaf)))
  (nat_lit 4503599895810048) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  4503599895814144) (nat_lit 27) .leaf) (nat_lit 4521191813414912) (nat_lit 90) .leaf) (nat_lit
  4521191813480448) (nat_lit 35) (.node .leaf (nat_lit 4521191813545984) (nat_lit 35) .leaf))
  (nat_lit 4521192082898944) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4785074604081152)
  (nat_lit 98) .leaf) (nat_lit 4785074604146688) (nat_lit 35) .leaf) (nat_lit 4785074604212224)
  (nat_lit 35) (.node .leaf (nat_lit 4785074889293824) (nat_lit 51) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ64 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267521536)
  (nat_lit 56) .leaf) (nat_lit 83076749736557242056487941267521792) (nat_lit 57) (.node .leaf
  (nat_lit 83076749736557242056487941267525632) (nat_lit 57) .leaf)) (nat_lit
  83076749736557242056487941267525633) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941267525888) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267525889) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267529728) (nat_lit 57) .leaf))) (nat_lit
  83076749736557242056487941267529729) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267529745) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267529985) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267587072) (nat_lit 57) .leaf)) (nat_lit
  83076749736557242056487941267591168) (nat_lit 57) (.node (.node .leaf (nat_lit
  83076749736557242056487941267591184) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267591185) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242056487941267595264) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267595280) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267595281) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242056487941267595298) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941267652608) (nat_lit 57) (.node (.node .leaf (nat_lit
  83076749736557242056487941267652624) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267656704) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941267656720) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242056487941284298752) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941284299008) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941535961088) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941535961344) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941535965184) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941535965440) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941535965441) (nat_lit 59) .leaf)))) (nat_lit
  83076749736557242056487941535965698) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242056487941537009664) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941552738304) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941552738560) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056505533453631488) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056505533453697024) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056505533454680064) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056769416244297728) (nat_lit 58) .leaf))) (nat_lit
  83076749736557242056769416244363264) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  83076749736557242056769416261074944) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991540894961664) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242060991540894965760) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242060991540895027200) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242060991541163335680) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991541163397120) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242060991541163401216) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242061009133081006080) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061009133081067520) (nat_lit 59) (.node .leaf (nat_lit
  83076749736557242061009133081071616) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061009133350490112) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061273015871672320) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061273015871733760) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061273015871737856) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242061273016156884992) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882535116801) (nat_lit 58) (.node .leaf (nat_lit
  166153499473114484112975882535182353) (nat_lit 59) .leaf)) (nat_lit
  166153499473114484112975882820329729) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484117497074618081280) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117760957424476160) (nat_lit 59) .leaf)))))
theorem hP64 : tP64.all (stepPk (nat_lit 165058671904717369986549896) (nat_lit 32767) As64 tP64) =
  true :=
  by decide +kernel
theorem hQ64 : tQ64.all (stepQk (nat_lit 165058671904717369986549896) (nat_lit 2290649224)
  (nat_lit 88) Et64 tP64 tQ64) = true :=
  by decide +kernel
theorem class64 : PoleClass 3 7 A64 E64 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V64 (nat_lit 88) tP64 tQ64 p l
  :=
  poleClass_of_checks F64 (As := As64) (nz := (nat_lit 32767)) (Es := Es64)
    (Et := Et64) (C := C64) (mk := (nat_lit
      1673466875233690739942673957014415002713547087811658213636441105400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP64 hQ64 (by decide +kernel)
theorem codes64 : codesOk 3 7 (nat_lit 77) A64 E64 tE64 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 64. -/
def tL64 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 3) (.node .leaf (nat_lit 17895713) (nat_lit 3) .leaf)) (nat_lit 17895953)
  (nat_lit 3) (.node (.node .leaf (nat_lit 17899793) (nat_lit 3) .leaf) (nat_lit 17961233)
  (nat_lit 2) .leaf)) (nat_lit 18944273) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34672913)
  (nat_lit 0) .leaf) (nat_lit 34672929) (nat_lit 2) (.node .leaf (nat_lit 34677009) (nat_lit 2)
  .leaf)) (nat_lit 34738449) (nat_lit 1) (.node (.node .leaf (nat_lit 286331153) (nat_lit 3)
  .leaf) (nat_lit 286331154) (nat_lit 3) .leaf))) (nat_lit 286331169) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 286331409) (nat_lit 3) .leaf) (nat_lit 286335249) (nat_lit 3)
  (.node .leaf (nat_lit 286396689) (nat_lit 2) .leaf)) (nat_lit 287379729) (nat_lit 1) (.node
  (.node .leaf (nat_lit 303108369) (nat_lit 1) .leaf) (nat_lit 303108385) (nat_lit 3) .leaf))
  (nat_lit 303112465) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 303173905) (nat_lit 2)
  .leaf) (nat_lit 555815185) (nat_lit 3) (.node .leaf (nat_lit 571543825) (nat_lit 3) .leaf))
  (nat_lit 571543841) (nat_lit 3) (.node (.node .leaf (nat_lit 571547921) (nat_lit 3) .leaf)
  (nat_lit 571609361) (nat_lit 2) .leaf))))
theorem labs64 : tL64.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V64 (nat_lit 88) tP64 tQ64 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 64 with their checks. -/
noncomputable def cert64 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 77), A64, E64, tE64, tL64, _, class64, codes64, labs64⟩

/-- The orders for the states without numerators. -/
def tP65 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2) (.node (.node
  .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) .leaf)) (nat_lit 4096)
  (nat_lit 25) (.node (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128)
  (nat_lit 10) .leaf) (nat_lit 4129) (nat_lit 10) (.node (.node .leaf (nat_lit 8192) (nat_lit 25)
  .leaf) (nat_lit 8208) (nat_lit 26) .leaf))) (nat_lit 8224) (nat_lit 10) (.node (.node (.node
  (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit
  65552) (nat_lit 10) (.node (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf) (nat_lit 65569)
  (nat_lit 11) .leaf)) (nat_lit 69632) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 69648)
  (nat_lit 11) .leaf) (nat_lit 69664) (nat_lit 11) .leaf) (nat_lit 69665) (nat_lit 11) (.node
  (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131073) (nat_lit 34) .leaf))))
  (nat_lit 131088) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit 131089) (nat_lit
  35) .leaf) (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 16777216) (nat_lit 49) (.node (.node
  .leaf (nat_lit 16781312) (nat_lit 26) .leaf) (nat_lit 16785408) (nat_lit 26) .leaf)) (nat_lit
  17825792) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf)
  (nat_lit 68719542272) (nat_lit 34) .leaf) (nat_lit 68719607808) (nat_lit 34) (.node (.node .leaf
  (nat_lit 68720525312) (nat_lit 42) .leaf) (nat_lit 1099511627776) (nat_lit 81) .leaf))) (nat_lit
  1099511631872) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 1099511635968) (nat_lit
  26) .leaf) (nat_lit 1099511693312) (nat_lit 34) .leaf) (nat_lit 1099511697408) (nat_lit 27)
  (.node (.node .leaf (nat_lit 1099511758848) (nat_lit 34) .leaf) (nat_lit 1099528404992) (nat_lit
  50) .leaf)) (nat_lit 1099528409088) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  1099528413184) (nat_lit 27) .leaf) (nat_lit 1168231104512) (nat_lit 74) .leaf) (nat_lit
  1168231170048) (nat_lit 35) (.node (.node .leaf (nat_lit 1168231235584) (nat_lit 35) .leaf)
  (nat_lit 1168248930304) (nat_lit 43) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ65 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
theorem hP65 : tP65.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 4095) As65 tP65) = true
  :=
  by decide +kernel
theorem hQ65 : tQ65.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 2290649224) (nat_lit
  76) Et65 tP65 tQ65) = true :=
  by decide +kernel
theorem class65 : PoleClass 3 7 A65 E65 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V65 (nat_lit 76) tP65 tQ65 p l
  :=
  poleClass_of_checks F65 (As := As65) (nz := (nat_lit 4095)) (Es := Es65)
    (Et := Et65) (C := C65) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP65 hQ65 (by decide +kernel)
theorem codes65 : codesOk 3 7 (nat_lit 79) A65 E65 tE65 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 65. -/
def tL65 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 2) .leaf) (nat_lit 17895713) (nat_lit 2) (.node .leaf (nat_lit 17895953)
  (nat_lit 1) .leaf)) (nat_lit 17899793) (nat_lit 1) (.node (.node .leaf (nat_lit 17899809)
  (nat_lit 2) .leaf) (nat_lit 17961233) (nat_lit 1) (.node .leaf (nat_lit 17961249) (nat_lit 2)
  .leaf))) (nat_lit 18944273) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 34672913) (nat_lit
  0) .leaf) (nat_lit 34672929) (nat_lit 2) (.node .leaf (nat_lit 34677009) (nat_lit 0) .leaf))
  (nat_lit 34738449) (nat_lit 0) (.node (.node .leaf (nat_lit 286331153) (nat_lit 3) .leaf)
  (nat_lit 286331154) (nat_lit 3) (.node .leaf (nat_lit 286331169) (nat_lit 3) .leaf)))) (nat_lit
  286331409) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 286335249) (nat_lit 2) .leaf)
  (nat_lit 286335265) (nat_lit 2) (.node .leaf (nat_lit 286396689) (nat_lit 1) .leaf)) (nat_lit
  286396705) (nat_lit 2) (.node (.node .leaf (nat_lit 286400785) (nat_lit 1) .leaf) (nat_lit
  303108369) (nat_lit 1) (.node .leaf (nat_lit 303108385) (nat_lit 3) .leaf))) (nat_lit 303112465)
  (nat_lit 1) (.node (.node (.node .leaf (nat_lit 303112481) (nat_lit 2) .leaf) (nat_lit
  303173905) (nat_lit 1) (.node .leaf (nat_lit 303173921) (nat_lit 2) .leaf)) (nat_lit 571543825)
  (nat_lit 3) (.node (.node .leaf (nat_lit 571543841) (nat_lit 3) .leaf) (nat_lit 571547921)
  (nat_lit 2) (.node .leaf (nat_lit 571609361) (nat_lit 1) .leaf)))))
theorem labs65 : tL65.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V65 (nat_lit 76) tP65 tQ65 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 65 with their checks. -/
noncomputable def cert65 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 79), A65, E65, tE65, tL65, _, class65, codes65, labs65⟩

/-- The orders for the states without numerators. -/
def tP66 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)
  (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit 257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  258) (nat_lit 2) .leaf) (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node
  .leaf (nat_lit 514) (nat_lit 2) .leaf))) (nat_lit 4096) (nat_lit 25) (.node (.node (.node (.node
  .leaf (nat_lit 4352) (nat_lit 18) .leaf) (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 65536)
  (nat_lit 33) (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 1048576) (nat_lit
  41) .leaf)) (nat_lit 1048577) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1048832) (nat_lit
  18) .leaf) (nat_lit 1048833) (nat_lit 3) .leaf) (nat_lit 1048834) (nat_lit 3) (.node .leaf
  (nat_lit 1049088) (nat_lit 18) .leaf)))) (nat_lit 1049089) (nat_lit 19) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1049090) (nat_lit 3) .leaf) (nat_lit 1114112) (nat_lit 34) .leaf)
  (nat_lit 1114113) (nat_lit 3) (.node (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf)
  (nat_lit 4294971392) (nat_lit 26) .leaf)) (nat_lit 4294975488) (nat_lit 26) (.node (.node (.node
  .leaf (nat_lit 4295032832) (nat_lit 34) .leaf) (nat_lit 68719476736) (nat_lit 73) .leaf)
  (nat_lit 68719476992) (nat_lit 18) (.node .leaf (nat_lit 68719477248) (nat_lit 18) .leaf)))
  (nat_lit 68719480832) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 68719481088)
  (nat_lit 19) .leaf) (nat_lit 68719484928) (nat_lit 26) .leaf) (nat_lit 68720525312) (nat_lit 42)
  (.node .leaf (nat_lit 68720525568) (nat_lit 19) .leaf)) (nat_lit 68720525824) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 73014444032) (nat_lit 66) .leaf) (nat_lit 73014448128)
  (nat_lit 27) .leaf) (nat_lit 73014452224) (nat_lit 27) (.node .leaf (nat_lit 73015558144)
  (nat_lit 35) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ66 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703205376)
  (nat_lit 56) .leaf) (nat_lit 1267650600228229401496703205377) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496703205632) (nat_lit 57) (.node .leaf (nat_lit
  1267650600228229401496703205633) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401496703205888)
  (nat_lit 57) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703205889) (nat_lit 58)
  .leaf) (nat_lit 1267650600228229401496703209472) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496703209728) (nat_lit 57) (.node .leaf (nat_lit
  1267650600228229401496703209984) (nat_lit 58) .leaf))) (nat_lit 1267650600228229401496703213568)
  (nat_lit 57) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401496703213824)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401496703270912) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496703270913) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496704254208) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401496704254209)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401496704254464) (nat_lit 58) .leaf)
  (nat_lit 1267650600228229401496704254465) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401496704254466) (nat_lit 59) .leaf)))) (nat_lit
  1267650600228229401496704319744) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496704319745) (nat_lit 59) .leaf) (nat_lit 1267650600228229401500998176768)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401500998180864) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401500998242304) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401565422686464)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 1267650600228229401565422686720) (nat_lit 59)
  .leaf) (nat_lit 1267650600228229401565422690560) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401565423731200) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401565423735040) (nat_lit 59) .leaf))) (nat_lit 1267650600228229401565423735296)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401569717653760)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401569717657600) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401569717657856) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401569718767872) (nat_lit 59) .leaf)) (nat_lit 2535301200456458802993406415360)
  (nat_lit 57) (.node (.node .leaf (nat_lit 2535301200456458802993406419456) (nat_lit 58) .leaf)
  (nat_lit 2535301200456458802993407529473) (nat_lit 59) (.node .leaf (nat_lit
  2535301200456458803066421977600) (nat_lit 59) .leaf)))))
theorem hP66 : tP66.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 2047) As66 tP66) = true
  :=
  by decide +kernel
theorem hQ66 : tQ66.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 2290649224) (nat_lit 72)
  Et66 tP66 tQ66) = true :=
  by decide +kernel
theorem class66 : PoleClass 3 7 A66 E66 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V66 (nat_lit 72) tP66 tQ66 p l
  :=
  poleClass_of_checks F66 (As := As66) (nz := (nat_lit 2047)) (Es := Es66)
    (Et := Et66) (C := C66) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP66 hQ66 (by decide +kernel)
theorem codes66 : codesOk 3 7 (nat_lit 80) A66 E66 tE66 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 66. -/
def tL66 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 1) (.node .leaf (nat_lit 17895713) (nat_lit 1) .leaf)) (nat_lit 17895729)
  (nat_lit 1) (.node (.node .leaf (nat_lit 17895953) (nat_lit 2) .leaf) (nat_lit 17895954)
  (nat_lit 2) (.node .leaf (nat_lit 17899793) (nat_lit 2) .leaf))) (nat_lit 17961233) (nat_lit 1)
  (.node (.node (.node .leaf (nat_lit 17961249) (nat_lit 1) .leaf) (nat_lit 18944273) (nat_lit 1)
  (.node .leaf (nat_lit 34672913) (nat_lit 0) .leaf)) (nat_lit 34672929) (nat_lit 0) (.node (.node
  .leaf (nat_lit 34738449) (nat_lit 0) .leaf) (nat_lit 286331153) (nat_lit 3) (.node .leaf
  (nat_lit 286331154) (nat_lit 2) .leaf)))) (nat_lit 286331169) (nat_lit 2) (.node (.node (.node
  (.node .leaf (nat_lit 286331409) (nat_lit 3) .leaf) (nat_lit 286335249) (nat_lit 3) (.node .leaf
  (nat_lit 286335265) (nat_lit 2) .leaf)) (nat_lit 286396689) (nat_lit 1) (.node (.node .leaf
  (nat_lit 286396705) (nat_lit 1) .leaf) (nat_lit 286400785) (nat_lit 2) (.node .leaf (nat_lit
  303108369) (nat_lit 1) .leaf))) (nat_lit 303108385) (nat_lit 1) (.node (.node (.node .leaf
  (nat_lit 303112465) (nat_lit 2) .leaf) (nat_lit 303173905) (nat_lit 1) (.node .leaf (nat_lit
  303173921) (nat_lit 1) .leaf)) (nat_lit 571543825) (nat_lit 3) (.node (.node .leaf (nat_lit
  571543841) (nat_lit 2) .leaf) (nat_lit 571547921) (nat_lit 3) (.node .leaf (nat_lit 571609361)
  (nat_lit 1) .leaf)))))
theorem labs66 : tL66.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V66 (nat_lit 72) tP66 tQ66 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 66 with their checks. -/
noncomputable def cert66 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 80), A66, E66, tE66, tL66, _, class66, codes66, labs66⟩

/-- The orders for the states without numerators. -/
def tP67 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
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
def tQ67 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
theorem hP67 : tP67.all (stepPk (nat_lit 165058671904717369986549896) (nat_lit 32767) As67 tP67) =
  true :=
  by decide +kernel
theorem hQ67 : tQ67.all (stepQk (nat_lit 165058671904717369986549896) (nat_lit 2290649224)
  (nat_lit 88) Et67 tP67 tQ67) = true :=
  by decide +kernel
theorem class67 : PoleClass 3 7 A67 E67 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V67 (nat_lit 88) tP67 tQ67 p l
  :=
  poleClass_of_checks F67 (As := As67) (nz := (nat_lit 32767)) (Es := Es67)
    (Et := Et67) (C := C67) (mk := (nat_lit
      1673466875233690739942673957014415002713547087811658213636441105400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP67 hQ67 (by decide +kernel)
theorem codes67 : codesOk 3 7 (nat_lit 80) A67 E67 tE67 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 67. -/
def tL67 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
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
theorem labs67 : tL67.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V67 (nat_lit 88) tP67 tQ67 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 67 with their checks. -/
noncomputable def cert67 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 80), A67, E67, tE67, tL67, _, class67, codes67, labs67⟩

end QED.FourLoop.SetThree.Num.PoleAll
