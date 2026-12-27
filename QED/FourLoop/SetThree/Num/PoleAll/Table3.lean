/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone3
public import QED.FourLoop.SetThree.Num.PoleAll.Cone4

/-!
# Classes of faces: tables of the pole orders

For the classes 11 to 15 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP11 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf
  (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 35) (nat_lit 2) (.node
  .leaf (nat_lit 48) (nat_lit 9) .leaf))) (nat_lit 49) (nat_lit 10) (.node (.node (.node (.node
  .leaf (nat_lit 50) (nat_lit 2) .leaf) (nat_lit 51) (nat_lit 2) .leaf) (nat_lit 52) (nat_lit 2)
  (.node (.node .leaf (nat_lit 64) (nat_lit 9) .leaf) (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit
  257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 272)
  (nat_lit 10) .leaf) (nat_lit 273) (nat_lit 3) (.node .leaf (nat_lit 274) (nat_lit 3) .leaf))))
  (nat_lit 275) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 288) (nat_lit 10)
  .leaf) (nat_lit 289) (nat_lit 11) .leaf) (nat_lit 290) (nat_lit 3) (.node (.node .leaf (nat_lit
  291) (nat_lit 3) .leaf) (nat_lit 292) (nat_lit 3) .leaf)) (nat_lit 304) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 305) (nat_lit 11) .leaf) (nat_lit 306) (nat_lit 3) .leaf) (nat_lit
  307) (nat_lit 3) (.node .leaf (nat_lit 308) (nat_lit 3) .leaf))) (nat_lit 320) (nat_lit 10)
  (.node (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18)
  .leaf) (nat_lit 514) (nat_lit 2) (.node .leaf (nat_lit 515) (nat_lit 2) .leaf)) (nat_lit 528)
  (nat_lit 18) (.node (.node (.node .leaf (nat_lit 529) (nat_lit 19) .leaf) (nat_lit 530) (nat_lit
  3) .leaf) (nat_lit 531) (nat_lit 3) (.node .leaf (nat_lit 532) (nat_lit 3) .leaf))))) (nat_lit
  544) (nat_lit 10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 545) (nat_lit 11)
  .leaf) (nat_lit 546) (nat_lit 3) .leaf) (nat_lit 547) (nat_lit 3) (.node (.node .leaf (nat_lit
  548) (nat_lit 3) .leaf) (nat_lit 560) (nat_lit 10) .leaf)) (nat_lit 784) (nat_lit 18) (.node
  (.node (.node .leaf (nat_lit 800) (nat_lit 10) .leaf) (nat_lit 4096) (nat_lit 25) .leaf)
  (nat_lit 4112) (nat_lit 10) (.node .leaf (nat_lit 4128) (nat_lit 10) .leaf))) (nat_lit 4144)
  (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 4160) (nat_lit 10) .leaf) (nat_lit 4352)
  (nat_lit 18) .leaf) (nat_lit 4368) (nat_lit 11) (.node .leaf (nat_lit 4384) (nat_lit 11) .leaf))
  (nat_lit 4400) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 4416) (nat_lit 11) .leaf)
  (nat_lit 4608) (nat_lit 18) .leaf) (nat_lit 4624) (nat_lit 19) (.node .leaf (nat_lit 4640)
  (nat_lit 11) .leaf)))) (nat_lit 4656) (nat_lit 11) (.node (.node (.node (.node (.node .leaf
  (nat_lit 4864) (nat_lit 18) .leaf) (nat_lit 4880) (nat_lit 19) .leaf) (nat_lit 4896) (nat_lit
  11) (.node (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8208) (nat_lit 26) .leaf))
  (nat_lit 8224) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 8240) (nat_lit 10) .leaf)
  (nat_lit 8448) (nat_lit 26) .leaf) (nat_lit 8464) (nat_lit 27) (.node .leaf (nat_lit 8480)
  (nat_lit 11) .leaf))) (nat_lit 8496) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  8704) (nat_lit 18) .leaf) (nat_lit 8720) (nat_lit 19) .leaf) (nat_lit 8736) (nat_lit 11) (.node
  .leaf (nat_lit 12288) (nat_lit 25) .leaf)) (nat_lit 12304) (nat_lit 26) (.node (.node (.node
  .leaf (nat_lit 12320) (nat_lit 10) .leaf) (nat_lit 12544) (nat_lit 26) .leaf) (nat_lit 12560)
  (nat_lit 27) (.node .leaf (nat_lit 12576) (nat_lit 11) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ11 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit
  1152921504606847282) (nat_lit 43) .leaf)
  (nat_lit 1152921504606847538) (nat_lit 43) (.node .leaf (nat_lit 1152921504606847540) (nat_lit
  43) .leaf)) (nat_lit 1152921504606851121) (nat_lit 42) (.node (.node .leaf (nat_lit
  1152921504606851361) (nat_lit 43) .leaf) (nat_lit 1152921504606851377) (nat_lit 43) (.node .leaf
  (nat_lit 1152921504606851378) (nat_lit 43) .leaf))) (nat_lit 1152921504606851392) (nat_lit 42)
  (.node (.node (.node .leaf (nat_lit 1152921504606851617) (nat_lit 43) .leaf) (nat_lit
  1152921504606851632) (nat_lit 43) (.node .leaf (nat_lit 1152921504606851633) (nat_lit 43)
  .leaf)) (nat_lit 1152921504606851634) (nat_lit 43) (.node (.node .leaf (nat_lit
  1152921504606851648) (nat_lit 43) .leaf) (nat_lit 1152921504606851888) (nat_lit 43) (.node .leaf
  (nat_lit 1152921504606855216) (nat_lit 42) .leaf)))) (nat_lit 1152921504606855232) (nat_lit 42)
  (.node (.node (.node (.node .leaf (nat_lit 1152921504606855456) (nat_lit 43) .leaf) (nat_lit
  1152921504606855472) (nat_lit 43) (.node .leaf (nat_lit 1152921504606855488) (nat_lit 43)
  .leaf)) (nat_lit 1152921504606855712) (nat_lit 43) (.node (.node .leaf (nat_lit
  1152921504606855728) (nat_lit 43) .leaf) (nat_lit 1152921504606855744) (nat_lit 43) (.node .leaf
  (nat_lit 1152921504606855968) (nat_lit 43) .leaf))) (nat_lit 1152921504606855984) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 1152921504606859312) (nat_lit 42) .leaf) (nat_lit
  1152921504606859552) (nat_lit 43) (.node .leaf (nat_lit 1152921504606859568) (nat_lit 43)
  .leaf)) (nat_lit 1152921504606859808) (nat_lit 43) (.node (.node .leaf (nat_lit
  1152921504606859824) (nat_lit 43) .leaf) (nat_lit 2305843009213706816) (nat_lit 43) (.node .leaf
  (nat_lit 2305843009213707072) (nat_lit 43) .leaf)))))
theorem hP11 : tP11.all (stepPk (nat_lit 586406201480) (nat_lit 31) As11 tP11) = true :=
  by decide +kernel
theorem hQ11 : tQ11.all (stepQk (nat_lit 586406201480) (nat_lit 8947848) (nat_lit 40) Et11 tP11
  tQ11) = true :=
  by decide +kernel
theorem class11 : PoleClass 3 5 A11 E11 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V11 (nat_lit 40) tP11 tQ11 p l :=
  poleClass_of_checks F11 (As := As11) (nz := (nat_lit 31)) (Es := Es11)
    (Et := Et11) (C := C11) (mk := (nat_lit 1258976549200274752610606507000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP11 hQ11 (by decide +kernel)
theorem codes11 : codesOk 3 5 (nat_lit 16) A11 E11 tE11 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 11. -/
def tL11 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node .leaf (nat_lit 69921) (nat_lit 2)
  .leaf)) (nat_lit 69922) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 69937) (nat_lit 2)
  .leaf) (nat_lit 70161) (nat_lit 2) .leaf) (nat_lit 70162) (nat_lit 2) (.node .leaf (nat_lit
  70177) (nat_lit 2) .leaf))) (nat_lit 70417) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit 74002) (nat_lit 3) .leaf) (nat_lit 74017) (nat_lit
  2) (.node .leaf (nat_lit 74257) (nat_lit 2) .leaf)) (nat_lit 78097) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf) (nat_lit 135442) (nat_lit 3) .leaf) (nat_lit
  135697) (nat_lit 2) (.node .leaf (nat_lit 139537) (nat_lit 3) .leaf)))) (nat_lit 139793)
  (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf)) (nat_lit 1118498) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  1118513) (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118993) (nat_lit 2)
  (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf))) (nat_lit 1122833) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 1123089) (nat_lit 2) .leaf) (nat_lit 1126673) (nat_lit 3) .leaf)
  (nat_lit 1126929) (nat_lit 3) (.node .leaf (nat_lit 1184017) (nat_lit 3) .leaf)) (nat_lit
  1184273) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1188113) (nat_lit 3) .leaf) (nat_lit
  1188369) (nat_lit 3) .leaf) (nat_lit 2167057) (nat_lit 3) (.node .leaf (nat_lit 2167073)
  (nat_lit 3) .leaf)))))
theorem labs11 : tL11.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V11
  (nat_lit 40) tP11 tQ11 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 11 with their checks. -/
noncomputable def cert11 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 16), A11, E11, tE11, tL11, _, class11, codes11, labs11⟩

/-- The orders for the states without numerators. -/
def tP12 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 16)
  (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 33) (nat_lit 10) (.node
  (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node .leaf (nat_lit
  65536) (nat_lit 33) .leaf))) (nat_lit 65552) (nat_lit 10) (.node (.node (.node .leaf (nat_lit
  65568) (nat_lit 10) .leaf) (nat_lit 65792) (nat_lit 18) (.node .leaf (nat_lit 69632) (nat_lit
  26) .leaf)) (nat_lit 73728) (nat_lit 26) (.node (.node .leaf (nat_lit 131072) (nat_lit 33)
  .leaf) (nat_lit 131088) (nat_lit 34) .leaf))) (nat_lit 131328) (nat_lit 34) (.node (.node (.node
  (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit 139264) (nat_lit 26) (.node .leaf
  (nat_lit 200704) (nat_lit 34) .leaf)) (nat_lit 204800) (nat_lit 26) (.node (.node .leaf (nat_lit
  1048576) (nat_lit 41) .leaf) (nat_lit 1048577) (nat_lit 2) .leaf)) (nat_lit 1048592) (nat_lit
  10) (.node (.node (.node .leaf (nat_lit 1048593) (nat_lit 3) .leaf) (nat_lit 1048609) (nat_lit
  11) (.node .leaf (nat_lit 1048610) (nat_lit 3) .leaf)) (nat_lit 1048832) (nat_lit 18) (.node
  (.node .leaf (nat_lit 1048833) (nat_lit 3) .leaf) (nat_lit 1048850) (nat_lit 3) .leaf))))
  (nat_lit 1052672) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 1114112)
  (nat_lit 34) .leaf) (nat_lit 1114128) (nat_lit 11) (.node .leaf (nat_lit 1114144) (nat_lit 11)
  .leaf)) (nat_lit 1114368) (nat_lit 19) (.node (.node .leaf (nat_lit 1118208) (nat_lit 27) .leaf)
  (nat_lit 1122304) (nat_lit 27) (.node .leaf (nat_lit 1179648) (nat_lit 34) .leaf))) (nat_lit
  1179664) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 1179904) (nat_lit 35) .leaf) (nat_lit
  1183744) (nat_lit 35) (.node .leaf (nat_lit 1187840) (nat_lit 27) .leaf)) (nat_lit 1249280)
  (nat_lit 35) (.node (.node .leaf (nat_lit 1253376) (nat_lit 27) .leaf) (nat_lit 2097152)
  (nat_lit 41) .leaf))) (nat_lit 2097153) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit
  2097168) (nat_lit 42) .leaf) (nat_lit 2097169) (nat_lit 43) (.node .leaf (nat_lit 2097170)
  (nat_lit 3) .leaf)) (nat_lit 2097185) (nat_lit 11) (.node (.node .leaf (nat_lit 2097186)
  (nat_lit 3) .leaf) (nat_lit 2097408) (nat_lit 42) .leaf)) (nat_lit 2101248) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf) (nat_lit 2162704) (nat_lit 43) (.node
  .leaf (nat_lit 2162944) (nat_lit 43) .leaf)) (nat_lit 2166784) (nat_lit 43) (.node (.node .leaf
  (nat_lit 2228224) (nat_lit 34) .leaf) (nat_lit 2232320) (nat_lit 35) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ12 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 295147905179353030656)
  (nat_lit 42) .leaf) (nat_lit
  295147905179354009616) (nat_lit 43) .leaf) (nat_lit 295147905179354009856) (nat_lit 43) (.node
  (.node .leaf (nat_lit 295147905179354013696) (nat_lit 43) .leaf) (nat_lit 295147905179354079232)
  (nat_lit 43) .leaf)) (nat_lit 295147905179354988578) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 295147905179355058192) (nat_lit 43) .leaf) (nat_lit 295147905179355058432) (nat_lit 43)
  .leaf) (nat_lit 295147905179355062272) (nat_lit 43) (.node .leaf (nat_lit 295147905179355127808)
  (nat_lit 43) .leaf)))
theorem hP12 : tP12.all (stepPk (nat_lit 150119987579016) (nat_lit 127) As12 tP12) = true :=
  by decide +kernel
theorem hQ12 : tQ12.all (stepQk (nat_lit 150119987579016) (nat_lit 8947848) (nat_lit 48) Et12 tP12
  tQ12) = true :=
  by decide +kernel
theorem class12 : PoleClass 3 5 A12 E12 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V12 (nat_lit 48) tP12 tQ12 p l :=
  poleClass_of_checks F12 (As := As12) (nz := (nat_lit 127)) (Es := Es12)
    (Et := Et12) (C := C12) (mk := (nat_lit 1320132594054227298993419328685073400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP12 hQ12 (by decide +kernel)
theorem codes12 : codesOk 3 5 (nat_lit 19) A12 E12 tE12 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 12. -/
def tL12 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 69905) (nat_lit
  3) .leaf) (nat_lit 69906)
  (nat_lit 2) (.node .leaf (nat_lit 69921) (nat_lit 2) .leaf)) (nat_lit 70161) (nat_lit 3) (.node
  (.node .leaf (nat_lit 70162) (nat_lit 2) .leaf) (nat_lit 70177) (nat_lit 2) .leaf)) (nat_lit
  70417) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit 74002)
  (nat_lit 2) (.node .leaf (nat_lit 74017) (nat_lit 2) .leaf)) (nat_lit 74257) (nat_lit 3) (.node
  (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf) (nat_lit 135442) (nat_lit 2) .leaf))) (nat_lit
  135457) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 135697) (nat_lit 3) .leaf)
  (nat_lit 1118481) (nat_lit 3) (.node .leaf (nat_lit 1118482) (nat_lit 3) .leaf)) (nat_lit
  1118483) (nat_lit 2) (.node (.node .leaf (nat_lit 1118497) (nat_lit 3) .leaf) (nat_lit 1118737)
  (nat_lit 3) .leaf)) (nat_lit 1118738) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1118993)
  (nat_lit 3) .leaf) (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit 1122578) (nat_lit 3) (.node
  (.node .leaf (nat_lit 1184017) (nat_lit 3) .leaf) (nat_lit 1184033) (nat_lit 3) .leaf))))
theorem labs12 : tL12.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V12
  (nat_lit 48) tP12 tQ12 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 12 with their checks. -/
noncomputable def cert12 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 19), A12, E12, tE12, tL12, _, class12, codes12, labs12⟩

/-- The orders for the states without numerators. -/
def tP13 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3) (nat_lit 1)
  .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit
  256) (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 258) (nat_lit 2)
  (.node (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18)
  .leaf) (nat_lit 514) (nat_lit 2) (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf)) (nat_lit 4097)
  (nat_lit 2) (.node (.node .leaf (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 4099) (nat_lit 2)
  (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf)))) (nat_lit 8193) (nat_lit 26) (.node (.node
  (.node (.node (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf) (nat_lit 65536) (nat_lit 33) .leaf)
  (nat_lit 65537) (nat_lit 2) (.node .leaf (nat_lit 65538) (nat_lit 2) .leaf)) (nat_lit 65539)
  (nat_lit 2) (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 65553) (nat_lit 3)
  (.node .leaf (nat_lit 65554) (nat_lit 3) .leaf))) (nat_lit 65568) (nat_lit 10) (.node (.node
  (.node (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 65793) (nat_lit 3) .leaf)
  (nat_lit 65794) (nat_lit 3) (.node .leaf (nat_lit 65795) (nat_lit 3) .leaf)) (nat_lit 66048)
  (nat_lit 18) (.node (.node .leaf (nat_lit 66049) (nat_lit 19) .leaf) (nat_lit 66050) (nat_lit 3)
  (.node .leaf (nat_lit 66051) (nat_lit 3) .leaf))))) (nat_lit 69632) (nat_lit 26) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 69633) (nat_lit 3) .leaf) (nat_lit 69634) (nat_lit 3)
  .leaf) (nat_lit 69635) (nat_lit 3) (.node .leaf (nat_lit 69636) (nat_lit 3) .leaf)) (nat_lit
  73728) (nat_lit 26) (.node (.node .leaf (nat_lit 73729) (nat_lit 27) .leaf) (nat_lit 73730)
  (nat_lit 3) (.node .leaf (nat_lit 73731) (nat_lit 3) .leaf))) (nat_lit 131072) (nat_lit 33)
  (.node (.node (.node (.node .leaf (nat_lit 131073) (nat_lit 34) .leaf) (nat_lit 131074) (nat_lit
  2) .leaf) (nat_lit 131075) (nat_lit 2) (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf))
  (nat_lit 131089) (nat_lit 35) (.node (.node .leaf (nat_lit 131090) (nat_lit 3) .leaf) (nat_lit
  131328) (nat_lit 34) (.node .leaf (nat_lit 131329) (nat_lit 35) .leaf)))) (nat_lit 131330)
  (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 131331) (nat_lit 3) .leaf)
  (nat_lit 131332) (nat_lit 3) .leaf) (nat_lit 131584) (nat_lit 18) (.node .leaf (nat_lit 131585)
  (nat_lit 19) .leaf)) (nat_lit 131586) (nat_lit 3) (.node (.node .leaf (nat_lit 131587) (nat_lit
  3) .leaf) (nat_lit 131588) (nat_lit 3) (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf)))
  (nat_lit 135169) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 135170) (nat_lit 3)
  .leaf) (nat_lit 135171) (nat_lit 3) .leaf) (nat_lit 135172) (nat_lit 3) (.node .leaf (nat_lit
  135424) (nat_lit 34) .leaf)) (nat_lit 135425) (nat_lit 35) (.node (.node .leaf (nat_lit 135426)
  (nat_lit 3) .leaf) (nat_lit 135427) (nat_lit 3) (.node .leaf (nat_lit 135428) (nat_lit 3)
  .leaf)))))) (nat_lit 139264) (nat_lit 26) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 139265) (nat_lit 27) .leaf) (nat_lit 139266) (nat_lit 3) .leaf) (nat_lit 139267)
  (nat_lit 3) (.node .leaf (nat_lit 139268) (nat_lit 3) .leaf)) (nat_lit 196609) (nat_lit 34)
  (.node (.node .leaf (nat_lit 196610) (nat_lit 2) .leaf) (nat_lit 196864) (nat_lit 34) (.node
  .leaf (nat_lit 196865) (nat_lit 35) .leaf))) (nat_lit 196866) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 196867) (nat_lit 3) .leaf) (nat_lit 197121) (nat_lit 19) .leaf) (nat_lit
  197122) (nat_lit 3) (.node .leaf (nat_lit 197123) (nat_lit 3) .leaf)) (nat_lit 200704) (nat_lit
  34) (.node (.node .leaf (nat_lit 200705) (nat_lit 35) .leaf) (nat_lit 200706) (nat_lit 3) (.node
  .leaf (nat_lit 200707) (nat_lit 3) .leaf)))) (nat_lit 200960) (nat_lit 34) (.node (.node (.node
  (.node (.node .leaf (nat_lit 200961) (nat_lit 35) .leaf) (nat_lit 200962) (nat_lit 3) .leaf)
  (nat_lit 200963) (nat_lit 3) (.node .leaf (nat_lit 200964) (nat_lit 3) .leaf)) (nat_lit 201216)
  (nat_lit 18) (.node (.node .leaf (nat_lit 201217) (nat_lit 19) .leaf) (nat_lit 201218) (nat_lit
  3) (.node .leaf (nat_lit 201219) (nat_lit 3) .leaf))) (nat_lit 201220) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 204801) (nat_lit 27) .leaf) (nat_lit 204802) (nat_lit 3) .leaf)
  (nat_lit 204803) (nat_lit 3) (.node .leaf (nat_lit 205056) (nat_lit 26) .leaf)) (nat_lit 205057)
  (nat_lit 27) (.node (.node .leaf (nat_lit 205058) (nat_lit 3) .leaf) (nat_lit 205059) (nat_lit
  3) (.node .leaf (nat_lit 205060) (nat_lit 3) .leaf))))) (nat_lit 1048576) (nat_lit 41) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 1048608)
  (nat_lit 10) .leaf) (nat_lit 1048832) (nat_lit 18) (.node .leaf (nat_lit 1049088) (nat_lit 18)
  .leaf)) (nat_lit 1052672) (nat_lit 26) (.node (.node .leaf (nat_lit 1114112) (nat_lit 34) .leaf)
  (nat_lit 1114128) (nat_lit 11) (.node .leaf (nat_lit 1114144) (nat_lit 11) .leaf))) (nat_lit
  1114368) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 1114624) (nat_lit 19) .leaf)
  (nat_lit 1118208) (nat_lit 27) .leaf) (nat_lit 1122304) (nat_lit 27) (.node .leaf (nat_lit
  1179648) (nat_lit 34) .leaf)) (nat_lit 1179664) (nat_lit 35) (.node (.node .leaf (nat_lit
  1179904) (nat_lit 35) .leaf) (nat_lit 1180160) (nat_lit 19) (.node .leaf (nat_lit 1183744)
  (nat_lit 35) .leaf)))) (nat_lit 1184000) (nat_lit 35) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1187840) (nat_lit 27) .leaf) (nat_lit 1249536) (nat_lit 35) .leaf) (nat_lit 1249792)
  (nat_lit 19) (.node .leaf (nat_lit 1253632) (nat_lit 27) .leaf)) (nat_lit 2097152) (nat_lit 41)
  (.node (.node .leaf (nat_lit 2097168) (nat_lit 42) .leaf) (nat_lit 2097184) (nat_lit 10) (.node
  .leaf (nat_lit 2097408) (nat_lit 42) .leaf))) (nat_lit 2101248) (nat_lit 42) (.node (.node
  (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf) (nat_lit 2162704) (nat_lit 43) (.node .leaf
  (nat_lit 2162944) (nat_lit 43) .leaf)) (nat_lit 2166784) (nat_lit 43) (.node (.node .leaf
  (nat_lit 2228480) (nat_lit 35) .leaf) (nat_lit 2232320) (nat_lit 35) (.node .leaf (nat_lit
  2232576) (nat_lit 35) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ13 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  295147905179352961281) (nat_lit 43)
  .leaf) (nat_lit 295147905179352961537) (nat_lit 43) .leaf) (nat_lit 295147905179352965377)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179353031170) (nat_lit 43) .leaf) (nat_lit
  295147905179353031171) (nat_lit 43) .leaf)) (nat_lit 295147905179353031172) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179353940224) (nat_lit 42) .leaf) (nat_lit
  295147905179353940225) (nat_lit 43) .leaf) (nat_lit 295147905179353940480) (nat_lit 42) (.node
  .leaf (nat_lit 295147905179353940481) (nat_lit 43) .leaf))) (nat_lit 295147905179353944064)
  (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 295147905179353944065) (nat_lit 43)
  .leaf) (nat_lit 295147905179353944320) (nat_lit 42) .leaf) (nat_lit 295147905179353944321)
  (nat_lit 43) (.node .leaf (nat_lit 295147905179353948160) (nat_lit 42) .leaf)) (nat_lit
  295147905179353948161) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 295147905179354009856)
  (nat_lit 42) .leaf) (nat_lit 295147905179354009857) (nat_lit 43) .leaf) (nat_lit
  295147905179354009873) (nat_lit 43) (.node .leaf (nat_lit 295147905179354009874) (nat_lit 43)
  .leaf)))) (nat_lit 295147905179354010112) (nat_lit 43) (.node (.node (.node (.node (.node .leaf
  (nat_lit 295147905179354010113) (nat_lit 43) .leaf) (nat_lit 295147905179354010114) (nat_lit 43)
  .leaf) (nat_lit 295147905179354013952) (nat_lit 43) (.node .leaf (nat_lit 295147905179354013953)
  (nat_lit 43) .leaf)) (nat_lit 295147905179354079745) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 295147905179354079746) (nat_lit 43) .leaf) (nat_lit 295147905179354923008) (nat_lit 41)
  .leaf) (nat_lit 295147905179354923264) (nat_lit 42) (.node .leaf (nat_lit 295147905179354927104)
  (nat_lit 42) .leaf))) (nat_lit 295147905179354988576) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 295147905179354988800) (nat_lit 43) .leaf) (nat_lit 295147905179354989056)
  (nat_lit 43) .leaf) (nat_lit 295147905179354992640) (nat_lit 43) (.node .leaf (nat_lit
  295147905179354992896) (nat_lit 43) .leaf)) (nat_lit 295147905179355058448) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179355058688) (nat_lit 43) .leaf) (nat_lit
  295147905179355062528) (nat_lit 43) .leaf) (nat_lit 295147905179355128320) (nat_lit 43) (.node
  .leaf (nat_lit 590295810358707888641) (nat_lit 43) .leaf)))))
theorem hP13 : tP13.all (stepPk (nat_lit 150119987579016) (nat_lit 127) As13 tP13) = true :=
  by decide +kernel
theorem hQ13 : tQ13.all (stepQk (nat_lit 150119987579016) (nat_lit 8947848) (nat_lit 48) Et13 tP13
  tQ13) = true :=
  by decide +kernel
theorem class13 : PoleClass 3 5 A13 E13 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V13 (nat_lit 48) tP13 tQ13 p l :=
  poleClass_of_checks F13 (As := As13) (nz := (nat_lit 127)) (Es := Es13)
    (Et := Et13) (C := C13) (mk := (nat_lit 1320132594054227298993419328685073400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP13 hQ13 (by decide +kernel)
theorem codes13 : codesOk 3 5 (nat_lit 19) A13 E13 tE13 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 13. -/
def tL13 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node (.node .leaf (nat_lit 69921)
  (nat_lit 3) .leaf) (nat_lit 69922) (nat_lit 3) .leaf)) (nat_lit 69937) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit 70162) (nat_lit 3) .leaf) (nat_lit
  70177) (nat_lit 3) (.node .leaf (nat_lit 70417) (nat_lit 2) .leaf))) (nat_lit 74001) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 74002) (nat_lit 3) .leaf) (nat_lit 74017) (nat_lit 3)
  .leaf) (nat_lit 74257) (nat_lit 2) (.node (.node .leaf (nat_lit 78097) (nat_lit 2) .leaf)
  (nat_lit 78113) (nat_lit 2) .leaf)) (nat_lit 135441) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 135442) (nat_lit 3) .leaf) (nat_lit 135443) (nat_lit 3) .leaf) (nat_lit 135457)
  (nat_lit 3) (.node .leaf (nat_lit 135697) (nat_lit 2) .leaf)))) (nat_lit 139537) (nat_lit 1)
  (.node (.node (.node (.node (.node .leaf (nat_lit 139553) (nat_lit 1) .leaf) (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit 1118482) (nat_lit 3) (.node (.node .leaf (nat_lit 1118483) (nat_lit
  3) .leaf) (nat_lit 1118497) (nat_lit 3) .leaf)) (nat_lit 1118498) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 1118513) (nat_lit 3) .leaf) (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit
  1118738) (nat_lit 3) (.node .leaf (nat_lit 1118753) (nat_lit 3) .leaf))) (nat_lit 1118993)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit
  1122578) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3) (.node (.node .leaf (nat_lit 1126673)
  (nat_lit 3) .leaf) (nat_lit 1126689) (nat_lit 3) .leaf)) (nat_lit 1184017) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf) (nat_lit 1188113) (nat_lit 3) .leaf)
  (nat_lit 1188129) (nat_lit 3) (.node .leaf (nat_lit 2236705) (nat_lit 3) .leaf)))))
theorem labs13 : tL13.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V13
  (nat_lit 48) tP13 tQ13 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 13 with their checks. -/
noncomputable def cert13 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 19), A13, E13, tE13, tL13, _, class13, codes13, labs13⟩

/-- The orders for the states without numerators. -/
def tP14 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2)
  (.node (.node .leaf (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit
  33) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 35)
  (nat_lit 2) .leaf) (nat_lit 48) (nat_lit 9) (.node (.node .leaf (nat_lit 49) (nat_lit 10) .leaf)
  (nat_lit 50) (nat_lit 2) .leaf))) (nat_lit 51) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 52) (nat_lit 2) .leaf) (nat_lit 64) (nat_lit 9) .leaf) (nat_lit 65) (nat_lit 10) (.node
  (.node .leaf (nat_lit 66) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit 257)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 272) (nat_lit
  10) .leaf) (nat_lit 273) (nat_lit 3) (.node (.node .leaf (nat_lit 274) (nat_lit 3) .leaf)
  (nat_lit 275) (nat_lit 3) .leaf)))) (nat_lit 288) (nat_lit 10) (.node (.node (.node (.node
  (.node .leaf (nat_lit 289) (nat_lit 11) .leaf) (nat_lit 290) (nat_lit 3) .leaf) (nat_lit 291)
  (nat_lit 3) (.node (.node .leaf (nat_lit 292) (nat_lit 3) .leaf) (nat_lit 304) (nat_lit 10)
  .leaf)) (nat_lit 305) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 306) (nat_lit 3) .leaf)
  (nat_lit 307) (nat_lit 3) .leaf) (nat_lit 308) (nat_lit 3) (.node (.node .leaf (nat_lit 320)
  (nat_lit 10) .leaf) (nat_lit 321) (nat_lit 11) .leaf))) (nat_lit 322) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) .leaf) (nat_lit
  514) (nat_lit 2) (.node (.node .leaf (nat_lit 515) (nat_lit 2) .leaf) (nat_lit 528) (nat_lit 18)
  .leaf)) (nat_lit 529) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 530) (nat_lit 3) .leaf)
  (nat_lit 531) (nat_lit 3) .leaf) (nat_lit 532) (nat_lit 3) (.node (.node .leaf (nat_lit 544)
  (nat_lit 10) .leaf) (nat_lit 545) (nat_lit 11) .leaf))))) (nat_lit 546) (nat_lit 3) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 547) (nat_lit 3) .leaf) (nat_lit 548) (nat_lit
  3) (.node .leaf (nat_lit 560) (nat_lit 10) .leaf)) (nat_lit 561) (nat_lit 11) (.node (.node
  .leaf (nat_lit 562) (nat_lit 3) .leaf) (nat_lit 769) (nat_lit 18) .leaf)) (nat_lit 784) (nat_lit
  18) (.node (.node (.node .leaf (nat_lit 785) (nat_lit 19) .leaf) (nat_lit 786) (nat_lit 3)
  .leaf) (nat_lit 801) (nat_lit 11) (.node (.node .leaf (nat_lit 802) (nat_lit 3) .leaf) (nat_lit
  4096) (nat_lit 25) .leaf))) (nat_lit 4112) (nat_lit 10) (.node (.node (.node (.node .leaf
  (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit 4144) (nat_lit 10) .leaf) (nat_lit 8208) (nat_lit
  26) (.node (.node .leaf (nat_lit 8224) (nat_lit 10) .leaf) (nat_lit 65536) (nat_lit 33) .leaf))
  (nat_lit 65552) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 65568) (nat_lit 10) .leaf)
  (nat_lit 65584) (nat_lit 10) .leaf) (nat_lit 131088) (nat_lit 34) (.node (.node .leaf (nat_lit
  131104) (nat_lit 10) .leaf) (nat_lit 1048576) (nat_lit 41) .leaf)))) (nat_lit 1048592) (nat_lit
  10) (.node (.node (.node (.node (.node .leaf (nat_lit 1048608) (nat_lit 10) .leaf) (nat_lit
  1048624) (nat_lit 10) .leaf) (nat_lit 1048640) (nat_lit 10) (.node (.node .leaf (nat_lit
  1048832) (nat_lit 18) .leaf) (nat_lit 1048848) (nat_lit 11) .leaf)) (nat_lit 1048864) (nat_lit
  11) (.node (.node (.node .leaf (nat_lit 1048880) (nat_lit 11) .leaf) (nat_lit 1048896) (nat_lit
  11) .leaf) (nat_lit 1049088) (nat_lit 18) (.node (.node .leaf (nat_lit 1049089) (nat_lit 18)
  .leaf) (nat_lit 1049090) (nat_lit 2) .leaf))) (nat_lit 1049104) (nat_lit 19) (.node (.node
  (.node (.node .leaf (nat_lit 1049105) (nat_lit 19) .leaf) (nat_lit 1049106) (nat_lit 3) .leaf)
  (nat_lit 1049120) (nat_lit 11) (.node (.node .leaf (nat_lit 1049121) (nat_lit 11) .leaf)
  (nat_lit 1049122) (nat_lit 3) .leaf)) (nat_lit 1049136) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 1049137) (nat_lit 11) .leaf) (nat_lit 1049138) (nat_lit 3) .leaf) (nat_lit 1049344)
  (nat_lit 18) (.node (.node .leaf (nat_lit 1049345) (nat_lit 18) .leaf) (nat_lit 1049346)
  (nat_lit 2) .leaf)))))) (nat_lit 1049360) (nat_lit 19) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1049361) (nat_lit 19) .leaf) (nat_lit 1049362) (nat_lit 3) (.node .leaf
  (nat_lit 1049376) (nat_lit 11) .leaf)) (nat_lit 1049377) (nat_lit 11) (.node (.node .leaf
  (nat_lit 1049378) (nat_lit 3) .leaf) (nat_lit 1052672) (nat_lit 26) .leaf)) (nat_lit 1052688)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 1052704) (nat_lit 11) .leaf) (nat_lit 1052720)
  (nat_lit 11) .leaf) (nat_lit 1056768) (nat_lit 26) (.node (.node .leaf (nat_lit 1056784)
  (nat_lit 27) .leaf) (nat_lit 1056800) (nat_lit 11) .leaf))) (nat_lit 1114112) (nat_lit 34)
  (.node (.node (.node (.node .leaf (nat_lit 1114128) (nat_lit 11) .leaf) (nat_lit 1114144)
  (nat_lit 11) .leaf) (nat_lit 1114160) (nat_lit 11) (.node (.node .leaf (nat_lit 1179648)
  (nat_lit 34) .leaf) (nat_lit 1179664) (nat_lit 35) .leaf)) (nat_lit 1179680) (nat_lit 11) (.node
  (.node (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit 2097168) (nat_lit 42) .leaf)
  (nat_lit 2097184) (nat_lit 10) (.node (.node .leaf (nat_lit 2097408) (nat_lit 42) .leaf)
  (nat_lit 2097424) (nat_lit 43) .leaf)))) (nat_lit 2097440) (nat_lit 11) (.node (.node (.node
  (.node (.node .leaf (nat_lit 2097456) (nat_lit 11) .leaf) (nat_lit 2097664) (nat_lit 18) .leaf)
  (nat_lit 2097680) (nat_lit 19) (.node (.node .leaf (nat_lit 2097696) (nat_lit 11) .leaf)
  (nat_lit 2097712) (nat_lit 11) .leaf)) (nat_lit 2097920) (nat_lit 18) (.node (.node (.node .leaf
  (nat_lit 2097921) (nat_lit 18) .leaf) (nat_lit 2097922) (nat_lit 2) .leaf) (nat_lit 2097936)
  (nat_lit 19) (.node (.node .leaf (nat_lit 2097937) (nat_lit 19) .leaf) (nat_lit 2097938)
  (nat_lit 3) .leaf))) (nat_lit 2097952) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  2097953) (nat_lit 11) .leaf) (nat_lit 2097954) (nat_lit 3) .leaf) (nat_lit 2101248) (nat_lit 42)
  (.node (.node .leaf (nat_lit 2101264) (nat_lit 43) .leaf) (nat_lit 2101280) (nat_lit 11) .leaf))
  (nat_lit 2101296) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 2101504) (nat_lit 42) .leaf)
  (nat_lit 2101520) (nat_lit 43) .leaf) (nat_lit 2101536) (nat_lit 11) (.node (.node .leaf
  (nat_lit 2101552) (nat_lit 11) .leaf) (nat_lit 2105344) (nat_lit 26) .leaf))))) (nat_lit
  2105360) (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2105376) (nat_lit
  11) .leaf) (nat_lit 2162688) (nat_lit 42) (.node .leaf (nat_lit 2162704) (nat_lit 43) .leaf))
  (nat_lit 2162720) (nat_lit 11) (.node (.node .leaf (nat_lit 2162736) (nat_lit 11) .leaf)
  (nat_lit 2162944) (nat_lit 42) .leaf)) (nat_lit 2162960) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 2162976) (nat_lit 11) .leaf) (nat_lit 2162992) (nat_lit 11) .leaf) (nat_lit 2228224)
  (nat_lit 34) (.node (.node .leaf (nat_lit 2228240) (nat_lit 35) .leaf) (nat_lit 2228256)
  (nat_lit 11) .leaf))) (nat_lit 3145984) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit
  3146000) (nat_lit 43) .leaf) (nat_lit 3146240) (nat_lit 18) .leaf) (nat_lit 3146256) (nat_lit
  19) (.node (.node .leaf (nat_lit 3146496) (nat_lit 18) .leaf) (nat_lit 3146512) (nat_lit 19)
  .leaf)) (nat_lit 3146528) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 3149824) (nat_lit 42)
  .leaf) (nat_lit 3149840) (nat_lit 43) .leaf) (nat_lit 3150080) (nat_lit 42) (.node (.node .leaf
  (nat_lit 3150096) (nat_lit 43) .leaf) (nat_lit 3150336) (nat_lit 18) .leaf)))) (nat_lit 3150352)
  (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 3150368) (nat_lit 11) .leaf)
  (nat_lit 3153936) (nat_lit 27) .leaf) (nat_lit 3154176) (nat_lit 26) (.node (.node .leaf
  (nat_lit 3154192) (nat_lit 27) .leaf) (nat_lit 3154208) (nat_lit 11) .leaf)) (nat_lit 3211264)
  (nat_lit 42) (.node (.node (.node .leaf (nat_lit 3211280) (nat_lit 43) .leaf) (nat_lit 3211520)
  (nat_lit 42) .leaf) (nat_lit 3211536) (nat_lit 43) (.node (.node .leaf (nat_lit 3211776)
  (nat_lit 18) .leaf) (nat_lit 3211792) (nat_lit 19) .leaf))) (nat_lit 3211808) (nat_lit 11)
  (.node (.node (.node (.node .leaf (nat_lit 3215376) (nat_lit 43) .leaf) (nat_lit 3215616)
  (nat_lit 42) .leaf) (nat_lit 3215632) (nat_lit 43) (.node (.node .leaf (nat_lit 3215648)
  (nat_lit 11) .leaf) (nat_lit 3215872) (nat_lit 18) .leaf)) (nat_lit 3215888) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 3215904) (nat_lit 11) .leaf) (nat_lit 3276816) (nat_lit 35) .leaf)
  (nat_lit 3277056) (nat_lit 34) (.node (.node .leaf (nat_lit 3277072) (nat_lit 35) .leaf)
  (nat_lit 3277088) (nat_lit 11) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ14 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 295147905179352825888)
  (nat_lit 41) .leaf) (nat_lit 295147905179352825904) (nat_lit 41) .leaf) (nat_lit
  295147905179352825905) (nat_lit 42) (.node .leaf (nat_lit 295147905179352825920) (nat_lit 41)
  .leaf)) (nat_lit 295147905179352825921) (nat_lit 42) (.node (.node .leaf (nat_lit
  295147905179352825922) (nat_lit 42) .leaf) (nat_lit 295147905179352826144) (nat_lit 42) (.node
  .leaf (nat_lit 295147905179352826145) (nat_lit 43) .leaf))) (nat_lit 295147905179352826160)
  (nat_lit 42) (.node (.node (.node .leaf (nat_lit 295147905179352826161) (nat_lit 43) .leaf)
  (nat_lit 295147905179352826162) (nat_lit 43) (.node .leaf (nat_lit 295147905179352826176)
  (nat_lit 42) .leaf)) (nat_lit 295147905179352826177) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179352826178) (nat_lit 43) .leaf) (nat_lit 295147905179352826401) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179352826402) (nat_lit 43) .leaf)))) (nat_lit 295147905179352826417)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 295147905179352826418) (nat_lit 43)
  .leaf) (nat_lit 295147905179352826419) (nat_lit 43) (.node .leaf (nat_lit 295147905179352826420)
  (nat_lit 43) .leaf)) (nat_lit 295147905179352826433) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179352826434) (nat_lit 43) .leaf) (nat_lit 295147905179352826674) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179352829984) (nat_lit 42) .leaf))) (nat_lit 295147905179352830000)
  (nat_lit 42) (.node (.node (.node .leaf (nat_lit 295147905179352830016) (nat_lit 42) .leaf)
  (nat_lit 295147905179352834096) (nat_lit 42) (.node .leaf (nat_lit 295147905179352891424)
  (nat_lit 42) .leaf)) (nat_lit 295147905179352891440) (nat_lit 42) (.node (.node .leaf (nat_lit
  295147905179352891456) (nat_lit 42) .leaf) (nat_lit 295147905179352956976) (nat_lit 42) (.node
  .leaf (nat_lit 295147905179353874704) (nat_lit 42) .leaf))))) (nat_lit 295147905179353874720)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 295147905179353874736) (nat_lit
  43) .leaf) (nat_lit 295147905179353874752) (nat_lit 43) (.node .leaf (nat_lit
  295147905179353874960) (nat_lit 42) .leaf)) (nat_lit 295147905179353874961) (nat_lit 43) (.node
  (.node .leaf (nat_lit 295147905179353874976) (nat_lit 43) .leaf) (nat_lit 295147905179353874977)
  (nat_lit 43) (.node .leaf (nat_lit 295147905179353874978) (nat_lit 43) .leaf))) (nat_lit
  295147905179353874992) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 295147905179353874993)
  (nat_lit 43) .leaf) (nat_lit 295147905179353874994) (nat_lit 43) (.node .leaf (nat_lit
  295147905179353875008) (nat_lit 43) .leaf)) (nat_lit 295147905179353875009) (nat_lit 43) (.node
  (.node .leaf (nat_lit 295147905179353875010) (nat_lit 43) .leaf) (nat_lit 295147905179353875233)
  (nat_lit 43) (.node .leaf (nat_lit 295147905179353875234) (nat_lit 43) .leaf)))) (nat_lit
  295147905179353875249) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  295147905179353875250) (nat_lit 43) .leaf) (nat_lit 295147905179353878544) (nat_lit 42) (.node
  .leaf (nat_lit 295147905179353878560) (nat_lit 43) .leaf)) (nat_lit 295147905179353878576)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179353878592) (nat_lit 43) .leaf) (nat_lit
  295147905179353878800) (nat_lit 42) (.node .leaf (nat_lit 295147905179353878816) (nat_lit 43)
  .leaf))) (nat_lit 295147905179353878832) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  295147905179353878848) (nat_lit 43) .leaf) (nat_lit 295147905179353882656) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179353882672) (nat_lit 43) .leaf)) (nat_lit 295147905179353939984)
  (nat_lit 42) (.node (.node .leaf (nat_lit 295147905179353940000) (nat_lit 43) .leaf) (nat_lit
  295147905179353940016) (nat_lit 43) (.node .leaf (nat_lit 295147905179353940032) (nat_lit 43)
  .leaf)))))) (nat_lit 295147905179353940240) (nat_lit 42) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 295147905179353940256) (nat_lit 43) .leaf) (nat_lit 295147905179353940272)
  (nat_lit 43) (.node .leaf (nat_lit 295147905179353940288) (nat_lit 43) .leaf)) (nat_lit
  295147905179354005536) (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179354005552) (nat_lit
  43) .leaf) (nat_lit 295147905179354923792) (nat_lit 43) (.node .leaf (nat_lit
  295147905179354923793) (nat_lit 43) .leaf))) (nat_lit 295147905179354923808) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179354923809) (nat_lit 43) .leaf) (nat_lit
  295147905179354923810) (nat_lit 43) (.node .leaf (nat_lit 295147905179354923824) (nat_lit 43)
  .leaf)) (nat_lit 295147905179354923825) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179354923826) (nat_lit 43) .leaf) (nat_lit 295147905179354927632) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179354927648) (nat_lit 43) .leaf)))) (nat_lit 295147905179354927664)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 295147905179354927680) (nat_lit 43)
  .leaf) (nat_lit 295147905179354931472) (nat_lit 43) (.node .leaf (nat_lit 295147905179354931488)
  (nat_lit 43) .leaf)) (nat_lit 295147905179354931504) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179354989072) (nat_lit 43) .leaf) (nat_lit 295147905179354989088) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179354989104) (nat_lit 43) .leaf))) (nat_lit 295147905179354989120)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 295147905179354992912) (nat_lit 42) .leaf)
  (nat_lit 295147905179354992928) (nat_lit 43) (.node .leaf (nat_lit 295147905179354992944)
  (nat_lit 43) .leaf)) (nat_lit 295147905179354992960) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179354993168) (nat_lit 43) .leaf) (nat_lit 295147905179354993184) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179354993200) (nat_lit 43) .leaf))))) (nat_lit 295147905179355054352)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 295147905179355054368) (nat_lit
  43) .leaf) (nat_lit 295147905179355054384) (nat_lit 43) (.node .leaf (nat_lit
  295147905179356042000) (nat_lit 43) .leaf)) (nat_lit 295147905179356042016) (nat_lit 43) (.node
  (.node .leaf (nat_lit 295147905179356042032) (nat_lit 43) .leaf) (nat_lit 295147905179356045840)
  (nat_lit 43) (.node .leaf (nat_lit 295147905179356045856) (nat_lit 43) .leaf))) (nat_lit
  295147905179356045872) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 295147905179356107280)
  (nat_lit 43) .leaf) (nat_lit 295147905179356107296) (nat_lit 43) (.node .leaf (nat_lit
  295147905179356107312) (nat_lit 43) .leaf)) (nat_lit 590295810358705652290) (nat_lit 43) (.node
  (.node .leaf (nat_lit 590295810358705717569) (nat_lit 43) .leaf) (nat_lit 590295810358706701122)
  (nat_lit 43) (.node .leaf (nat_lit 590295810358706704945) (nat_lit 43) .leaf)))) (nat_lit
  590295810358706704961) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  590295810358706708800) (nat_lit 43) .leaf) (nat_lit 590295810358706766385) (nat_lit 43) (.node
  .leaf (nat_lit 590295810358706766401) (nat_lit 43) .leaf)) (nat_lit 590295810358706770224)
  (nat_lit 43) (.node (.node .leaf (nat_lit 590295810358706770240) (nat_lit 43) .leaf) (nat_lit
  590295810358706831680) (nat_lit 43) (.node .leaf (nat_lit 590295810358707819313) (nat_lit 43)
  .leaf))) (nat_lit 590295810358707819329) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  590295810358707819330) (nat_lit 43) .leaf) (nat_lit 590295810358707823152) (nat_lit 43) (.node
  .leaf (nat_lit 590295810358707823168) (nat_lit 43) .leaf)) (nat_lit 590295810358707884592)
  (nat_lit 43) (.node (.node .leaf (nat_lit 590295810358707884608) (nat_lit 43) .leaf) (nat_lit
  590295810358708937520) (nat_lit 43) (.node .leaf (nat_lit 590295810358708937536) (nat_lit 43)
  .leaf)))))))
theorem hP14 : tP14.all (stepPk (nat_lit 150119987579016) (nat_lit 127) As14 tP14) = true :=
  by decide +kernel
theorem hQ14 : tQ14.all (stepQk (nat_lit 150119987579016) (nat_lit 8947848) (nat_lit 48) Et14 tP14
  tQ14) = true :=
  by decide +kernel
theorem class14 : PoleClass 3 5 A14 E14 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V14 (nat_lit 48) tP14 tQ14 p l :=
  poleClass_of_checks F14 (As := As14) (nz := (nat_lit 127)) (Es := Es14)
    (Et := Et14) (C := C14) (mk := (nat_lit 1320132594054227298993419328685073400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP14 hQ14 (by decide +kernel)
theorem codes14 : codesOk 3 5 (nat_lit 20) A14 E14 tE14 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 14. -/
def tL14 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node .leaf (nat_lit 69921)
  (nat_lit 3) .leaf)) (nat_lit 69922) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 69937)
  (nat_lit 3) .leaf) (nat_lit 70161) (nat_lit 1) .leaf) (nat_lit 70162) (nat_lit 2) (.node .leaf
  (nat_lit 70177) (nat_lit 2) .leaf))) (nat_lit 70417) (nat_lit 1) (.node (.node (.node (.node
  .leaf (nat_lit 74001) (nat_lit 1) .leaf) (nat_lit 74002) (nat_lit 2) .leaf) (nat_lit 74017)
  (nat_lit 2) (.node .leaf (nat_lit 74033) (nat_lit 2) .leaf)) (nat_lit 74257) (nat_lit 1) (.node
  (.node .leaf (nat_lit 78097) (nat_lit 1) .leaf) (nat_lit 78113) (nat_lit 2) (.node .leaf
  (nat_lit 135441) (nat_lit 3) .leaf)))) (nat_lit 135442) (nat_lit 3) (.node (.node (.node (.node
  (.node .leaf (nat_lit 135457) (nat_lit 3) .leaf) (nat_lit 135473) (nat_lit 3) .leaf) (nat_lit
  135697) (nat_lit 1) (.node .leaf (nat_lit 135713) (nat_lit 2) .leaf)) (nat_lit 139537) (nat_lit
  1) (.node (.node (.node .leaf (nat_lit 139553) (nat_lit 2) .leaf) (nat_lit 139793) (nat_lit 1)
  .leaf) (nat_lit 200977) (nat_lit 2) (.node .leaf (nat_lit 1118481) (nat_lit 3) .leaf))) (nat_lit
  1118482) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1118483) (nat_lit 3) .leaf)
  (nat_lit 1118497) (nat_lit 3) .leaf) (nat_lit 1118498) (nat_lit 3) (.node .leaf (nat_lit
  1118513) (nat_lit 3) .leaf)) (nat_lit 1118737) (nat_lit 3) (.node (.node .leaf (nat_lit 1118738)
  (nat_lit 3) .leaf) (nat_lit 1118753) (nat_lit 3) (.node .leaf (nat_lit 1118993) (nat_lit 2)
  .leaf))))) (nat_lit 1122577) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1122578) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3) .leaf) (nat_lit 1122609)
  (nat_lit 3) (.node .leaf (nat_lit 1122833) (nat_lit 1) .leaf)) (nat_lit 1126673) (nat_lit 2)
  (.node (.node (.node .leaf (nat_lit 1126689) (nat_lit 2) .leaf) (nat_lit 1184017) (nat_lit 3)
  .leaf) (nat_lit 1184018) (nat_lit 3) (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf)))
  (nat_lit 1184049) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1184273) (nat_lit 3)
  .leaf) (nat_lit 1184289) (nat_lit 3) .leaf) (nat_lit 1188113) (nat_lit 3) (.node .leaf (nat_lit
  1188129) (nat_lit 3) .leaf)) (nat_lit 1188369) (nat_lit 1) (.node (.node .leaf (nat_lit 1249553)
  (nat_lit 3) .leaf) (nat_lit 2167057) (nat_lit 3) (.node .leaf (nat_lit 2167058) (nat_lit 3)
  .leaf)))) (nat_lit 2167073) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  2167089) (nat_lit 3) .leaf) (nat_lit 2167313) (nat_lit 3) .leaf) (nat_lit 2167329) (nat_lit 3)
  (.node .leaf (nat_lit 2167569) (nat_lit 3) .leaf)) (nat_lit 2171153) (nat_lit 3) (.node (.node
  .leaf (nat_lit 2171169) (nat_lit 3) .leaf) (nat_lit 2171185) (nat_lit 3) (.node .leaf (nat_lit
  2171409) (nat_lit 3) .leaf))) (nat_lit 2175249) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 2175265) (nat_lit 3) .leaf) (nat_lit 2232593) (nat_lit 3) .leaf) (nat_lit 2232609)
  (nat_lit 3) (.node .leaf (nat_lit 2232849) (nat_lit 3) .leaf)) (nat_lit 2232865) (nat_lit 3)
  (.node (.node .leaf (nat_lit 2236689) (nat_lit 3) .leaf) (nat_lit 2236705) (nat_lit 3) (.node
  .leaf (nat_lit 2236945) (nat_lit 3) .leaf))))))
theorem labs14 : tL14.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V14
  (nat_lit 48) tP14 tQ14 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 14 with their checks. -/
noncomputable def cert14 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 20), A14, E14, tE14, tL14, _, class14, codes14, labs14⟩

/-- The orders for the states without numerators. -/
def tP15 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2) (.node
  (.node .leaf (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit 33)
  (nat_lit 10) (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 48) (nat_lit 9)
  (.node .leaf (nat_lit 49) (nat_lit 10) .leaf)) (nat_lit 50) (nat_lit 2) (.node (.node .leaf
  (nat_lit 64) (nat_lit 9) .leaf) (nat_lit 65) (nat_lit 10) .leaf))) (nat_lit 256) (nat_lit 17)
  (.node (.node (.node (.node .leaf (nat_lit 272) (nat_lit 10) .leaf) (nat_lit 288) (nat_lit 10)
  (.node .leaf (nat_lit 304) (nat_lit 10) .leaf)) (nat_lit 320) (nat_lit 10) (.node (.node .leaf
  (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 528) (nat_lit 18) .leaf)) (nat_lit 544) (nat_lit 10)
  (.node (.node (.node .leaf (nat_lit 560) (nat_lit 10) .leaf) (nat_lit 784) (nat_lit 18) (.node
  .leaf (nat_lit 800) (nat_lit 10) .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node .leaf
  (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128) (nat_lit 10) .leaf)))) (nat_lit 4144) (nat_lit
  10) (.node (.node (.node (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8224)
  (nat_lit 10) (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)) (nat_lit 65537) (nat_lit 2)
  (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 65553) (nat_lit 3) .leaf))
  (nat_lit 65568) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 65569) (nat_lit 11) .leaf)
  (nat_lit 65584) (nat_lit 10) (.node .leaf (nat_lit 65585) (nat_lit 11) .leaf)) (nat_lit 65600)
  (nat_lit 10) (.node (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 65808) (nat_lit
  11) .leaf))) (nat_lit 65824) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 65840)
  (nat_lit 11) .leaf) (nat_lit 65856) (nat_lit 11) (.node .leaf (nat_lit 66048) (nat_lit 18)
  .leaf)) (nat_lit 66064) (nat_lit 19) (.node (.node .leaf (nat_lit 66080) (nat_lit 11) .leaf)
  (nat_lit 66096) (nat_lit 11) .leaf)) (nat_lit 66304) (nat_lit 18) (.node (.node (.node .leaf
  (nat_lit 66320) (nat_lit 19) .leaf) (nat_lit 66336) (nat_lit 11) .leaf) (nat_lit 69632) (nat_lit
  26) (.node (.node .leaf (nat_lit 69648) (nat_lit 11) .leaf) (nat_lit 69664) (nat_lit 11)
  .leaf))))) (nat_lit 69680) (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  73728) (nat_lit 26) .leaf) (nat_lit 73744) (nat_lit 27) (.node .leaf (nat_lit 73760) (nat_lit
  11) .leaf)) (nat_lit 131072) (nat_lit 33) (.node (.node .leaf (nat_lit 131073) (nat_lit 34)
  .leaf) (nat_lit 131088) (nat_lit 34) .leaf)) (nat_lit 131089) (nat_lit 35) (.node (.node (.node
  .leaf (nat_lit 131104) (nat_lit 10) .leaf) (nat_lit 131105) (nat_lit 11) (.node .leaf (nat_lit
  131120) (nat_lit 10) .leaf)) (nat_lit 131328) (nat_lit 34) (.node (.node .leaf (nat_lit 131344)
  (nat_lit 35) .leaf) (nat_lit 131360) (nat_lit 11) .leaf))) (nat_lit 131376) (nat_lit 11) (.node
  (.node (.node (.node .leaf (nat_lit 131584) (nat_lit 18) .leaf) (nat_lit 131600) (nat_lit 19)
  (.node .leaf (nat_lit 131616) (nat_lit 11) .leaf)) (nat_lit 131632) (nat_lit 11) (.node (.node
  .leaf (nat_lit 131840) (nat_lit 18) .leaf) (nat_lit 131856) (nat_lit 19) .leaf)) (nat_lit
  131872) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit
  135184) (nat_lit 35) (.node .leaf (nat_lit 135200) (nat_lit 11) .leaf)) (nat_lit 135216)
  (nat_lit 11) (.node (.node .leaf (nat_lit 135424) (nat_lit 34) .leaf) (nat_lit 135440) (nat_lit
  35) .leaf)))) (nat_lit 135456) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  135472) (nat_lit 11) .leaf) (nat_lit 139264) (nat_lit 26) (.node .leaf (nat_lit 139280) (nat_lit
  27) .leaf)) (nat_lit 139296) (nat_lit 11) (.node (.node .leaf (nat_lit 196624) (nat_lit 34)
  .leaf) (nat_lit 196864) (nat_lit 34) .leaf)) (nat_lit 196880) (nat_lit 35) (.node (.node (.node
  .leaf (nat_lit 196896) (nat_lit 11) .leaf) (nat_lit 197120) (nat_lit 18) (.node .leaf (nat_lit
  197136) (nat_lit 19) .leaf)) (nat_lit 197152) (nat_lit 11) (.node (.node .leaf (nat_lit 197376)
  (nat_lit 18) .leaf) (nat_lit 197392) (nat_lit 19) .leaf))) (nat_lit 197408) (nat_lit 11) (.node
  (.node (.node (.node .leaf (nat_lit 200704) (nat_lit 34) .leaf) (nat_lit 200720) (nat_lit 35)
  (.node .leaf (nat_lit 200960) (nat_lit 34) .leaf)) (nat_lit 200976) (nat_lit 35) (.node (.node
  .leaf (nat_lit 200992) (nat_lit 11) .leaf) (nat_lit 201216) (nat_lit 18) .leaf)) (nat_lit
  201232) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 201248) (nat_lit 11) .leaf) (nat_lit
  204816) (nat_lit 27) .leaf) (nat_lit 205056) (nat_lit 26) (.node (.node .leaf (nat_lit 205072)
  (nat_lit 27) .leaf) (nat_lit 205088) (nat_lit 11) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ15 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  18446744073709551648) (nat_lit
  41) .leaf) (nat_lit 18446744073709551664) (nat_lit 41) .leaf) (nat_lit 18446744073709551665)
  (nat_lit 42) (.node (.node .leaf (nat_lit 18446744073709551666) (nat_lit 42) .leaf) (nat_lit
  18446744073709551680) (nat_lit 41) .leaf)) (nat_lit 18446744073709551681) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 18446744073709551904) (nat_lit 42) .leaf) (nat_lit
  18446744073709551920) (nat_lit 42) .leaf) (nat_lit 18446744073709551921) (nat_lit 42) (.node
  .leaf (nat_lit 18446744073709551936) (nat_lit 42) .leaf))) (nat_lit 18446744073709551937)
  (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 18446744073709552160) (nat_lit 42)
  .leaf) (nat_lit 18446744073709552176) (nat_lit 42) .leaf) (nat_lit 18446744073709552192)
  (nat_lit 42) (.node (.node .leaf (nat_lit 18446744073709552432) (nat_lit 42) .leaf) (nat_lit
  18446744073709555744) (nat_lit 42) .leaf)) (nat_lit 18446744073709555760) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 18446744073709555776) (nat_lit 42) .leaf) (nat_lit
  18446744073709559856) (nat_lit 42) .leaf) (nat_lit 18446744073709617201) (nat_lit 43) (.node
  .leaf (nat_lit 18446744073709617217) (nat_lit 43) .leaf)))) (nat_lit 18446744073709617424)
  (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit 18446744073709617440) (nat_lit
  43) .leaf) (nat_lit 18446744073709617441) (nat_lit 43) .leaf) (nat_lit 18446744073709617456)
  (nat_lit 43) (.node (.node .leaf (nat_lit 18446744073709617457) (nat_lit 43) .leaf) (nat_lit
  18446744073709617472) (nat_lit 43) .leaf)) (nat_lit 18446744073709617473) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 18446744073709617680) (nat_lit 42) .leaf) (nat_lit
  18446744073709617696) (nat_lit 43) .leaf) (nat_lit 18446744073709617712) (nat_lit 43) (.node
  .leaf (nat_lit 18446744073709617728) (nat_lit 43) .leaf))) (nat_lit 18446744073709617952)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 18446744073709617968) (nat_lit 43)
  .leaf) (nat_lit 18446744073709621280) (nat_lit 43) .leaf) (nat_lit 18446744073709621296)
  (nat_lit 43) (.node .leaf (nat_lit 18446744073709621312) (nat_lit 43) .leaf)) (nat_lit
  18446744073709621520) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 18446744073709621536)
  (nat_lit 43) .leaf) (nat_lit 18446744073709621552) (nat_lit 43) .leaf) (nat_lit
  18446744073709621568) (nat_lit 43) (.node .leaf (nat_lit 18446744073709625376) (nat_lit 43)
  .leaf))))) (nat_lit 18446744073709625392) (nat_lit 43) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 18446744073709682977) (nat_lit 43) .leaf) (nat_lit 18446744073709682993) (nat_lit
  43) .leaf) (nat_lit 18446744073709683216) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709683232) (nat_lit 43) .leaf) (nat_lit 18446744073709683248) (nat_lit 43) .leaf))
  (nat_lit 18446744073709683264) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  18446744073709683472) (nat_lit 43) .leaf) (nat_lit 18446744073709683488) (nat_lit 43) .leaf)
  (nat_lit 18446744073709683504) (nat_lit 43) (.node .leaf (nat_lit 18446744073709687056) (nat_lit
  42) .leaf))) (nat_lit 18446744073709687072) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 18446744073709687088) (nat_lit 43) .leaf) (nat_lit 18446744073709687104) (nat_lit 43)
  .leaf) (nat_lit 18446744073709687312) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709687328) (nat_lit 43) .leaf) (nat_lit 18446744073709687344) (nat_lit 43) .leaf))
  (nat_lit 18446744073709687360) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  18446744073709691152) (nat_lit 43) .leaf) (nat_lit 18446744073709691168) (nat_lit 43) .leaf)
  (nat_lit 18446744073709691184) (nat_lit 43) (.node .leaf (nat_lit 18446744073709752848) (nat_lit
  43) .leaf)))) (nat_lit 18446744073709752864) (nat_lit 43) (.node (.node (.node (.node (.node
  .leaf (nat_lit 18446744073709752880) (nat_lit 43) .leaf) (nat_lit 18446744073709753104) (nat_lit
  43) .leaf) (nat_lit 18446744073709753120) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709753136) (nat_lit 43) .leaf) (nat_lit 18446744073709756944) (nat_lit 43) .leaf))
  (nat_lit 18446744073709756960) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  18446744073709756976) (nat_lit 43) .leaf) (nat_lit 36893488147419103808) (nat_lit 42) .leaf)
  (nat_lit 36893488147419107648) (nat_lit 42) (.node .leaf (nat_lit 36893488147419169600) (nat_lit
  43) .leaf))) (nat_lit 36893488147419173424) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 36893488147419173440) (nat_lit 43) .leaf) (nat_lit 36893488147419177280) (nat_lit 43)
  .leaf) (nat_lit 36893488147419238977) (nat_lit 43) (.node .leaf (nat_lit 36893488147419239216)
  (nat_lit 43) .leaf)) (nat_lit 36893488147419239232) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 36893488147419243056) (nat_lit 43) .leaf) (nat_lit 36893488147419243072) (nat_lit 43)
  .leaf) (nat_lit 36893488147419308848) (nat_lit 43) (.node .leaf (nat_lit 36893488147419308864)
  (nat_lit 43) .leaf))))))
theorem hP15 : tP15.all (stepPk (nat_lit 9382499223688) (nat_lit 63) As15 tP15) = true :=
  by decide +kernel
theorem hQ15 : tQ15.all (stepQk (nat_lit 9382499223688) (nat_lit 8947848) (nat_lit 44) Et15 tP15
  tQ15) = true :=
  by decide +kernel
theorem class15 : PoleClass 3 5 A15 E15 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V15 (nat_lit 44) tP15 tQ15 p l :=
  poleClass_of_checks F15 (As := As15) (nz := (nat_lit 63)) (Es := Es15)
    (Et := Et15) (C := C15) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP15 hQ15 (by decide +kernel)
theorem codes15 : codesOk 3 5 (nat_lit 21) A15 E15 tE15 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 15. -/
def tL15 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 2) .leaf) (nat_lit 69907) (nat_lit 2) (.node .leaf (nat_lit 69908)
  (nat_lit 2) .leaf)) (nat_lit 69921) (nat_lit 2) (.node (.node .leaf (nat_lit 69922) (nat_lit 2)
  .leaf) (nat_lit 69923) (nat_lit 2) (.node .leaf (nat_lit 69937) (nat_lit 2) .leaf))) (nat_lit
  69953) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 70161) (nat_lit 2) .leaf) (nat_lit
  70162) (nat_lit 2) .leaf) (nat_lit 70163) (nat_lit 2) (.node .leaf (nat_lit 70177) (nat_lit 2)
  .leaf)) (nat_lit 70178) (nat_lit 2) (.node (.node .leaf (nat_lit 70417) (nat_lit 2) .leaf)
  (nat_lit 74001) (nat_lit 1) (.node .leaf (nat_lit 74002) (nat_lit 1) .leaf)))) (nat_lit 74017)
  (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit 74033) (nat_lit 1) .leaf) (nat_lit
  74257) (nat_lit 2) .leaf) (nat_lit 78097) (nat_lit 1) (.node .leaf (nat_lit 78113) (nat_lit 1)
  .leaf)) (nat_lit 135441) (nat_lit 3) (.node (.node .leaf (nat_lit 135442) (nat_lit 2) .leaf)
  (nat_lit 135457) (nat_lit 2) (.node .leaf (nat_lit 135473) (nat_lit 2) .leaf))) (nat_lit 135697)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 139537) (nat_lit 1) .leaf) (nat_lit 139553)
  (nat_lit 1) (.node .leaf (nat_lit 200977) (nat_lit 2) .leaf)) (nat_lit 1118481) (nat_lit 3)
  (.node (.node .leaf (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 2) (.node
  .leaf (nat_lit 1118497) (nat_lit 3) .leaf))))) (nat_lit 1118498) (nat_lit 2) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 1118513) (nat_lit 2) .leaf) (nat_lit 1118737)
  (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 2) (.node .leaf (nat_lit 1118753) (nat_lit 2)
  .leaf)) (nat_lit 1118993) (nat_lit 2) (.node (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf)
  (nat_lit 1122578) (nat_lit 2) (.node .leaf (nat_lit 1122593) (nat_lit 2) .leaf))) (nat_lit
  1122609) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 1122833) (nat_lit 2) .leaf)
  (nat_lit 1126673) (nat_lit 2) .leaf) (nat_lit 1126689) (nat_lit 1) (.node .leaf (nat_lit
  1184017) (nat_lit 3) .leaf)) (nat_lit 1184018) (nat_lit 3) (.node (.node .leaf (nat_lit 1184033)
  (nat_lit 3) .leaf) (nat_lit 1184049) (nat_lit 2) (.node .leaf (nat_lit 1184273) (nat_lit 3)
  .leaf)))) (nat_lit 1188113) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  1188129) (nat_lit 2) .leaf) (nat_lit 2167057) (nat_lit 3) .leaf) (nat_lit 2167058) (nat_lit 3)
  (.node .leaf (nat_lit 2167059) (nat_lit 3) .leaf)) (nat_lit 2167073) (nat_lit 3) (.node (.node
  .leaf (nat_lit 2167089) (nat_lit 3) .leaf) (nat_lit 2167313) (nat_lit 3) (.node .leaf (nat_lit
  2171153) (nat_lit 3) .leaf))) (nat_lit 2171169) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  2171185) (nat_lit 2) .leaf) (nat_lit 2175249) (nat_lit 3) (.node .leaf (nat_lit 2175265)
  (nat_lit 2) .leaf)) (nat_lit 2232593) (nat_lit 3) (.node (.node .leaf (nat_lit 2232609) (nat_lit
  3) .leaf) (nat_lit 2236689) (nat_lit 3) (.node .leaf (nat_lit 2236705) (nat_lit 3) .leaf))))))
theorem labs15 : tL15.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V15
  (nat_lit 44) tP15 tQ15 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 15 with their checks. -/
noncomputable def cert15 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 21), A15, E15, tE15, tL15, _, class15, codes15, labs15⟩

end QED.FourLoop.SetThree.Num.PoleAll
