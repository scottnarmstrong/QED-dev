/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone5
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone6

/-!
# Classes of faces: tables of the pole orders

For the classes 17 to 21 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP17 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9)
  (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit
  33) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 256)
  (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node (.node .leaf (nat_lit 258) (nat_lit 2)
  .leaf) (nat_lit 512) (nat_lit 17) .leaf))) (nat_lit 513) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 514) (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097)
  (nat_lit 2) (.node (.node .leaf (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 8192) (nat_lit 25)
  .leaf)) (nat_lit 8193) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf)
  (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) (.node (.node .leaf (nat_lit
  65538) (nat_lit 2) .leaf) (nat_lit 65539) (nat_lit 2) .leaf)))) (nat_lit 65552) (nat_lit 10)
  (.node (.node (.node (.node (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf) (nat_lit 65554)
  (nat_lit 3) .leaf) (nat_lit 65555) (nat_lit 3) (.node (.node .leaf (nat_lit 65568) (nat_lit 10)
  .leaf) (nat_lit 65569) (nat_lit 11) .leaf)) (nat_lit 65570) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 65571) (nat_lit 3) .leaf) (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 65793)
  (nat_lit 3) (.node (.node .leaf (nat_lit 65794) (nat_lit 3) .leaf) (nat_lit 65795) (nat_lit 3)
  .leaf))) (nat_lit 66048) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 66049) (nat_lit
  19) .leaf) (nat_lit 66050) (nat_lit 3) .leaf) (nat_lit 66051) (nat_lit 3) (.node (.node .leaf
  (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 69633) (nat_lit 3) .leaf)) (nat_lit 69634) (nat_lit
  3) (.node (.node (.node .leaf (nat_lit 69635) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit 26)
  .leaf) (nat_lit 73729) (nat_lit 27) (.node (.node .leaf (nat_lit 73730) (nat_lit 3) .leaf)
  (nat_lit 73731) (nat_lit 3) .leaf))))) (nat_lit 131072) (nat_lit 33) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 131073) (nat_lit 34) .leaf) (nat_lit 131074) (nat_lit 2) .leaf)
  (nat_lit 131088) (nat_lit 34) (.node (.node .leaf (nat_lit 131089) (nat_lit 35) .leaf) (nat_lit
  131090) (nat_lit 3) .leaf)) (nat_lit 131091) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  131104) (nat_lit 10) .leaf) (nat_lit 131105) (nat_lit 11) .leaf) (nat_lit 131106) (nat_lit 3)
  (.node (.node .leaf (nat_lit 131107) (nat_lit 3) .leaf) (nat_lit 131108) (nat_lit 3) .leaf)))
  (nat_lit 131328) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 131329) (nat_lit 35)
  .leaf) (nat_lit 131330) (nat_lit 3) .leaf) (nat_lit 131331) (nat_lit 3) (.node (.node .leaf
  (nat_lit 131344) (nat_lit 34) .leaf) (nat_lit 131345) (nat_lit 35) .leaf)) (nat_lit 131346)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 131347) (nat_lit 3) .leaf) (nat_lit 131348)
  (nat_lit 3) .leaf) (nat_lit 131584) (nat_lit 18) (.node (.node .leaf (nat_lit 131585) (nat_lit
  19) .leaf) (nat_lit 131586) (nat_lit 3) .leaf)))) (nat_lit 131587) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 131588) (nat_lit 3) .leaf) (nat_lit 135168) (nat_lit 34)
  .leaf) (nat_lit 135169) (nat_lit 35) (.node (.node .leaf (nat_lit 135170) (nat_lit 3) .leaf)
  (nat_lit 135171) (nat_lit 3) .leaf)) (nat_lit 135184) (nat_lit 34) (.node (.node (.node .leaf
  (nat_lit 135185) (nat_lit 35) .leaf) (nat_lit 135186) (nat_lit 3) .leaf) (nat_lit 135187)
  (nat_lit 3) (.node (.node .leaf (nat_lit 135188) (nat_lit 3) .leaf) (nat_lit 135424) (nat_lit
  34) .leaf))) (nat_lit 135425) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 135426)
  (nat_lit 3) .leaf) (nat_lit 135427) (nat_lit 3) .leaf) (nat_lit 135428) (nat_lit 3) (.node
  (.node .leaf (nat_lit 135441) (nat_lit 35) .leaf) (nat_lit 135442) (nat_lit 3) .leaf)) (nat_lit
  135443) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 135444) (nat_lit 3) .leaf) (nat_lit
  139264) (nat_lit 26) .leaf) (nat_lit 139265) (nat_lit 27) (.node (.node .leaf (nat_lit 139266)
  (nat_lit 3) .leaf) (nat_lit 139267) (nat_lit 3) .leaf)))))) (nat_lit 139268) (nat_lit 3) (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 196624) (nat_lit 34) .leaf) (nat_lit
  196625) (nat_lit 35) (.node .leaf (nat_lit 196641) (nat_lit 11) .leaf)) (nat_lit 196642)
  (nat_lit 3) (.node (.node .leaf (nat_lit 196864) (nat_lit 34) .leaf) (nat_lit 196865) (nat_lit
  35) .leaf)) (nat_lit 196880) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 196881) (nat_lit
  35) .leaf) (nat_lit 196882) (nat_lit 3) .leaf) (nat_lit 196897) (nat_lit 11) (.node (.node .leaf
  (nat_lit 196898) (nat_lit 3) .leaf) (nat_lit 196899) (nat_lit 3) .leaf))) (nat_lit 197121)
  (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 197122) (nat_lit 3) .leaf) (nat_lit
  197137) (nat_lit 19) .leaf) (nat_lit 197138) (nat_lit 3) (.node (.node .leaf (nat_lit 197139)
  (nat_lit 3) .leaf) (nat_lit 200704) (nat_lit 34) .leaf)) (nat_lit 200705) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 200720) (nat_lit 34) .leaf) (nat_lit 200721) (nat_lit 35) .leaf)
  (nat_lit 200722) (nat_lit 3) (.node (.node .leaf (nat_lit 200737) (nat_lit 11) .leaf) (nat_lit
  200738) (nat_lit 3) .leaf)))) (nat_lit 200739) (nat_lit 3) (.node (.node (.node (.node (.node
  .leaf (nat_lit 200960) (nat_lit 34) .leaf) (nat_lit 200961) (nat_lit 35) .leaf) (nat_lit 200962)
  (nat_lit 3) (.node (.node .leaf (nat_lit 200976) (nat_lit 34) .leaf) (nat_lit 200977) (nat_lit
  35) .leaf)) (nat_lit 200978) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 200979) (nat_lit 3)
  .leaf) (nat_lit 200992) (nat_lit 10) .leaf) (nat_lit 200993) (nat_lit 11) (.node (.node .leaf
  (nat_lit 200994) (nat_lit 3) .leaf) (nat_lit 200995) (nat_lit 3) .leaf))) (nat_lit 200996)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 201217) (nat_lit 19) .leaf) (nat_lit
  201218) (nat_lit 3) .leaf) (nat_lit 201219) (nat_lit 3) (.node (.node .leaf (nat_lit 201232)
  (nat_lit 18) .leaf) (nat_lit 201233) (nat_lit 19) .leaf)) (nat_lit 201234) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 201235) (nat_lit 3) .leaf) (nat_lit 201236) (nat_lit 3) .leaf)
  (nat_lit 204801) (nat_lit 27) (.node (.node .leaf (nat_lit 204802) (nat_lit 3) .leaf) (nat_lit
  204817) (nat_lit 27) .leaf))))) (nat_lit 204818) (nat_lit 3) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 204819) (nat_lit 3) .leaf) (nat_lit 205057) (nat_lit 27) .leaf) (nat_lit
  205058) (nat_lit 3) (.node (.node .leaf (nat_lit 205059) (nat_lit 3) .leaf) (nat_lit 205072)
  (nat_lit 26) .leaf)) (nat_lit 205073) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 205074)
  (nat_lit 3) .leaf) (nat_lit 205075) (nat_lit 3) .leaf) (nat_lit 205076) (nat_lit 3) (.node
  (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10) .leaf)))
  (nat_lit 1048832) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 1049088) (nat_lit 18)
  .leaf) (nat_lit 1052672) (nat_lit 26) .leaf) (nat_lit 1114112) (nat_lit 34) (.node (.node .leaf
  (nat_lit 1114128) (nat_lit 11) .leaf) (nat_lit 1114144) (nat_lit 11) .leaf)) (nat_lit 1114368)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 1114624) (nat_lit 19) .leaf) (nat_lit 1118208)
  (nat_lit 27) .leaf) (nat_lit 1122304) (nat_lit 27) (.node (.node .leaf (nat_lit 1179648)
  (nat_lit 34) .leaf) (nat_lit 1179664) (nat_lit 35) .leaf)))) (nat_lit 1179680) (nat_lit 11)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1179904) (nat_lit 35) .leaf) (nat_lit 1179920)
  (nat_lit 35) .leaf) (nat_lit 1180160) (nat_lit 19) (.node (.node .leaf (nat_lit 1183744)
  (nat_lit 35) .leaf) (nat_lit 1183760) (nat_lit 35) .leaf)) (nat_lit 1184000) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 1184016) (nat_lit 35) .leaf) (nat_lit 1187840) (nat_lit 27) .leaf)
  (nat_lit 1249552) (nat_lit 35) (.node (.node .leaf (nat_lit 1249568) (nat_lit 11) .leaf)
  (nat_lit 1249808) (nat_lit 19) .leaf))) (nat_lit 1253648) (nat_lit 27) (.node (.node (.node
  (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit 2097168) (nat_lit 42) .leaf)
  (nat_lit 2097408) (nat_lit 42) (.node (.node .leaf (nat_lit 2101248) (nat_lit 42) .leaf)
  (nat_lit 2162688) (nat_lit 42) .leaf)) (nat_lit 2162704) (nat_lit 43) (.node (.node (.node .leaf
  (nat_lit 2162944) (nat_lit 43) .leaf) (nat_lit 2166784) (nat_lit 43) .leaf) (nat_lit 2228496)
  (nat_lit 35) (.node (.node .leaf (nat_lit 2232336) (nat_lit 35) .leaf) (nat_lit 2232576)
  (nat_lit 35) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ17 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  295147905179352961297) (nat_lit 43)
  .leaf) (nat_lit 295147905179352961537) (nat_lit 43) .leaf) (nat_lit 295147905179352965377)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179353031202) (nat_lit 43) .leaf) (nat_lit
  295147905179353031203) (nat_lit 43) .leaf)) (nat_lit 295147905179353031204) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179353939984) (nat_lit 42) .leaf) (nat_lit
  295147905179353939985) (nat_lit 43) .leaf) (nat_lit 295147905179353940224) (nat_lit 42) (.node
  .leaf (nat_lit 295147905179353940225) (nat_lit 43) .leaf))) (nat_lit 295147905179353940480)
  (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 295147905179353940481) (nat_lit 43)
  .leaf) (nat_lit 295147905179353944064) (nat_lit 42) .leaf) (nat_lit 295147905179353944065)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179353944320) (nat_lit 42) .leaf) (nat_lit
  295147905179353944321) (nat_lit 43) .leaf)) (nat_lit 295147905179353948160) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 295147905179353948161) (nat_lit 43) .leaf) (nat_lit
  295147905179354009872) (nat_lit 42) .leaf) (nat_lit 295147905179354009873) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179354009889) (nat_lit 43) .leaf)))) (nat_lit 295147905179354009890)
  (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 295147905179354010112) (nat_lit
  43) .leaf) (nat_lit 295147905179354010113) (nat_lit 43) .leaf) (nat_lit 295147905179354010129)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179354010130) (nat_lit 43) .leaf) (nat_lit
  295147905179354013952) (nat_lit 43) .leaf)) (nat_lit 295147905179354013953) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179354013969) (nat_lit 43) .leaf) (nat_lit
  295147905179354079777) (nat_lit 43) .leaf) (nat_lit 295147905179354079778) (nat_lit 43) (.node
  .leaf (nat_lit 295147905179354923008) (nat_lit 41) .leaf))) (nat_lit 295147905179354923264)
  (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 295147905179354927104) (nat_lit 42)
  .leaf) (nat_lit 295147905179354988800) (nat_lit 43) .leaf) (nat_lit 295147905179354989056)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179354992640) (nat_lit 43) .leaf) (nat_lit
  295147905179354992896) (nat_lit 43) .leaf)) (nat_lit 295147905179355058464) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179355058704) (nat_lit 43) .leaf) (nat_lit
  295147905179355062544) (nat_lit 43) .leaf) (nat_lit 295147905179355128352) (nat_lit 43) (.node
  .leaf (nat_lit 590295810358707888657) (nat_lit 43) .leaf)))))
theorem hP17 : tP17.all (stepPk (nat_lit 150119987579016) (nat_lit 127) As17 tP17) = true :=
  by decide +kernel
theorem hQ17 : tQ17.all (stepQk (nat_lit 150119987579016) (nat_lit 8947848) (nat_lit 48) Et17 tP17
  tQ17) = true :=
  by decide +kernel
theorem class17 : PoleClass 3 5 A17 E17 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V17 (nat_lit 48) tP17 tQ17 p l :=
  poleClass_of_checks F17 (As := As17) (nz := (nat_lit 127)) (Es := Es17)
    (Et := Et17) (C := C17) (mk := (nat_lit 1320132594054227298993419328685073400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP17 hQ17 (by decide +kernel)
theorem codes17 : codesOk 3 5 (nat_lit 23) A17 E17 tE17 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 17. -/
def tL17 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node (.node .leaf (nat_lit 69921)
  (nat_lit 3) .leaf) (nat_lit 69922) (nat_lit 3) .leaf)) (nat_lit 69937) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit 70162) (nat_lit 3) .leaf) (nat_lit
  70177) (nat_lit 3) (.node .leaf (nat_lit 70417) (nat_lit 2) .leaf))) (nat_lit 74001) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 74002) (nat_lit 3) .leaf) (nat_lit 74017) (nat_lit 3)
  .leaf) (nat_lit 74257) (nat_lit 1) (.node .leaf (nat_lit 78097) (nat_lit 2) .leaf)) (nat_lit
  78113) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf) (nat_lit
  135442) (nat_lit 3) .leaf) (nat_lit 135457) (nat_lit 3) (.node .leaf (nat_lit 135697) (nat_lit
  1) .leaf)))) (nat_lit 139537) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit
  139553) (nat_lit 1) .leaf) (nat_lit 1118481) (nat_lit 3) .leaf) (nat_lit 1118482) (nat_lit 3)
  (.node (.node .leaf (nat_lit 1118483) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) .leaf))
  (nat_lit 1118498) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1118513) (nat_lit 3) .leaf)
  (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3) (.node .leaf (nat_lit
  1118753) (nat_lit 3) .leaf))) (nat_lit 1122577) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 1122578) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3) .leaf) (nat_lit 1126673)
  (nat_lit 3) (.node .leaf (nat_lit 1126689) (nat_lit 3) .leaf)) (nat_lit 1184017) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf) (nat_lit 1188113) (nat_lit 3)
  .leaf) (nat_lit 1188129) (nat_lit 3) (.node .leaf (nat_lit 2236705) (nat_lit 3) .leaf)))))
theorem labs17 : tL17.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V17
  (nat_lit 48) tP17 tQ17 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 17 with their checks. -/
noncomputable def cert17 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 23), A17, E17, tE17, tL17, _, class17, codes17, labs17⟩

/-- The orders for the states without numerators. -/
def tP18 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9)
  .leaf)) (nat_lit 17) (nat_lit 2) (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit
  4096) (nat_lit 25) (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf))) (nat_lit 4098) (nat_lit 2)
  (.node (.node (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4352) (nat_lit 18)
  .leaf) (nat_lit 8192) (nat_lit 25) (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf)) (nat_lit
  8208) (nat_lit 26) (.node (.node .leaf (nat_lit 8448) (nat_lit 26) .leaf) (nat_lit 8704)
  (nat_lit 18) (.node .leaf (nat_lit 12288) (nat_lit 25) .leaf)))) (nat_lit 12544) (nat_lit 26)
  (.node (.node (.node (.node (.node .leaf (nat_lit 12800) (nat_lit 18) .leaf) (nat_lit 16640)
  (nat_lit 26) .leaf) (nat_lit 16896) (nat_lit 18) (.node .leaf (nat_lit 65536) (nat_lit 33)
  .leaf)) (nat_lit 65537) (nat_lit 2) (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf)
  (nat_lit 65792) (nat_lit 18) (.node .leaf (nat_lit 70144) (nat_lit 18) .leaf))) (nat_lit 131072)
  (nat_lit 33) (.node (.node (.node (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf) (nat_lit
  131584) (nat_lit 18) .leaf) (nat_lit 196864) (nat_lit 34) (.node .leaf (nat_lit 1048576)
  (nat_lit 41) .leaf)) (nat_lit 1048577) (nat_lit 2) (.node (.node .leaf (nat_lit 1048578)
  (nat_lit 2) .leaf) (nat_lit 1048592) (nat_lit 10) (.node .leaf (nat_lit 1052672) (nat_lit 26)
  .leaf))))) (nat_lit 1052673) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1052674) (nat_lit 3) .leaf) (nat_lit 1052688) (nat_lit 11) .leaf) (nat_lit 1056768)
  (nat_lit 26) (.node .leaf (nat_lit 1056769) (nat_lit 27) .leaf)) (nat_lit 1056784) (nat_lit 27)
  (.node (.node .leaf (nat_lit 1057024) (nat_lit 26) .leaf) (nat_lit 1060864) (nat_lit 26) (.node
  .leaf (nat_lit 1060865) (nat_lit 27) .leaf))) (nat_lit 1060880) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 1061120) (nat_lit 26) .leaf) (nat_lit 1061376) (nat_lit 18) .leaf)
  (nat_lit 1065216) (nat_lit 26) (.node .leaf (nat_lit 1065472) (nat_lit 18) .leaf)) (nat_lit
  1065728) (nat_lit 18) (.node (.node .leaf (nat_lit 1114112) (nat_lit 34) .leaf) (nat_lit
  1114113) (nat_lit 3) (.node .leaf (nat_lit 1114128) (nat_lit 11) .leaf)))) (nat_lit 1118464)
  (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 1122816) (nat_lit 19) .leaf)
  (nat_lit 1127168) (nat_lit 19) .leaf) (nat_lit 1179648) (nat_lit 34) (.node .leaf (nat_lit
  1179649) (nat_lit 35) .leaf)) (nat_lit 1179664) (nat_lit 35) (.node (.node .leaf (nat_lit
  1179904) (nat_lit 34) .leaf) (nat_lit 1184256) (nat_lit 19) (.node .leaf (nat_lit 1188608)
  (nat_lit 19) .leaf))) (nat_lit 1245440) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  1245696) (nat_lit 18) .leaf) (nat_lit 2097152) (nat_lit 41) (.node .leaf (nat_lit 2097153)
  (nat_lit 42) .leaf)) (nat_lit 2097168) (nat_lit 42) (.node (.node .leaf (nat_lit 2101248)
  (nat_lit 42) .leaf) (nat_lit 2101249) (nat_lit 43) (.node .leaf (nat_lit 2101264) (nat_lit 43)
  .leaf)))))) (nat_lit 2105344) (nat_lit 26) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2105345) (nat_lit 27) .leaf) (nat_lit 2105360) (nat_lit 27) .leaf) (nat_lit
  2109440) (nat_lit 26) (.node .leaf (nat_lit 2109441) (nat_lit 27) .leaf)) (nat_lit 2109456)
  (nat_lit 27) (.node (.node .leaf (nat_lit 2109696) (nat_lit 26) .leaf) (nat_lit 2113792)
  (nat_lit 26) (.node .leaf (nat_lit 2114048) (nat_lit 18) .leaf))) (nat_lit 2162688) (nat_lit 42)
  (.node (.node (.node (.node .leaf (nat_lit 2162689) (nat_lit 43) .leaf) (nat_lit 2162704)
  (nat_lit 43) .leaf) (nat_lit 2166784) (nat_lit 42) (.node .leaf (nat_lit 2166785) (nat_lit 43)
  .leaf)) (nat_lit 2166800) (nat_lit 43) (.node (.node .leaf (nat_lit 2171136) (nat_lit 27) .leaf)
  (nat_lit 2175488) (nat_lit 19) (.node .leaf (nat_lit 2179840) (nat_lit 19) .leaf)))) (nat_lit
  2228224) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit 2228225) (nat_lit 35)
  .leaf) (nat_lit 2228240) (nat_lit 35) .leaf) (nat_lit 2232576) (nat_lit 35) (.node .leaf
  (nat_lit 2236928) (nat_lit 19) .leaf)) (nat_lit 2241280) (nat_lit 19) (.node (.node .leaf
  (nat_lit 2294016) (nat_lit 34) .leaf) (nat_lit 2298368) (nat_lit 19) (.node .leaf (nat_lit
  2302720) (nat_lit 19) .leaf))) (nat_lit 3145728) (nat_lit 41) (.node (.node (.node .leaf
  (nat_lit 3149824) (nat_lit 42) .leaf) (nat_lit 3149825) (nat_lit 43) (.node .leaf (nat_lit
  3149840) (nat_lit 43) .leaf)) (nat_lit 3153920) (nat_lit 26) (.node (.node .leaf (nat_lit
  3153921) (nat_lit 27) .leaf) (nat_lit 3153936) (nat_lit 27) (.node .leaf (nat_lit 3158016)
  (nat_lit 26) .leaf))))) (nat_lit 3158017) (nat_lit 27) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 3158032) (nat_lit 27) .leaf) (nat_lit 3162368) (nat_lit 26) .leaf) (nat_lit
  3211264) (nat_lit 42) (.node .leaf (nat_lit 3215360) (nat_lit 42) .leaf)) (nat_lit 3215361)
  (nat_lit 43) (.node (.node .leaf (nat_lit 3215376) (nat_lit 43) .leaf) (nat_lit 3219456)
  (nat_lit 26) (.node .leaf (nat_lit 3219457) (nat_lit 27) .leaf))) (nat_lit 3219472) (nat_lit 27)
  (.node (.node (.node (.node .leaf (nat_lit 3223808) (nat_lit 27) .leaf) (nat_lit 3228160)
  (nat_lit 19) .leaf) (nat_lit 3276800) (nat_lit 34) (.node .leaf (nat_lit 3280896) (nat_lit 34)
  .leaf)) (nat_lit 3280897) (nat_lit 35) (.node (.node .leaf (nat_lit 3280912) (nat_lit 35) .leaf)
  (nat_lit 3285248) (nat_lit 27) (.node .leaf (nat_lit 3289600) (nat_lit 19) .leaf)))) (nat_lit
  3293952) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 3342336) (nat_lit 34)
  .leaf) (nat_lit 3346688) (nat_lit 35) .leaf) (nat_lit 3351040) (nat_lit 19) (.node .leaf
  (nat_lit 3355392) (nat_lit 19) .leaf)) (nat_lit 4263936) (nat_lit 42) (.node (.node .leaf
  (nat_lit 4268032) (nat_lit 26) .leaf) (nat_lit 4272128) (nat_lit 26) (.node .leaf (nat_lit
  4276480) (nat_lit 27) .leaf))) (nat_lit 4329472) (nat_lit 34) (.node (.node (.node .leaf
  (nat_lit 4333568) (nat_lit 26) .leaf) (nat_lit 4337920) (nat_lit 27) (.node .leaf (nat_lit
  4342272) (nat_lit 19) .leaf)) (nat_lit 4395008) (nat_lit 34) (.node (.node .leaf (nat_lit
  4399360) (nat_lit 27) .leaf) (nat_lit 4403712) (nat_lit 19) (.node .leaf (nat_lit 4408064)
  (nat_lit 19) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ18 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  295147905179353878530) (nat_lit 43)
  .leaf) (nat_lit 295147905179353882881) (nat_lit 43) .leaf) (nat_lit 295147905179353882896)
  (nat_lit 43) (.node (.node .leaf (nat_lit 295147905179353887232) (nat_lit 42) .leaf) (nat_lit
  295147905179353948672) (nat_lit 43) .leaf)) (nat_lit 295147905179354931201) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 295147905179354931216) (nat_lit 43) .leaf) (nat_lit
  295147905179354935552) (nat_lit 42) .leaf) (nat_lit 295147905179354935553) (nat_lit 43) (.node
  (.node .leaf (nat_lit 295147905179354935568) (nat_lit 43) .leaf) (nat_lit 295147905179354939904)
  (nat_lit 42) .leaf))) (nat_lit 295147905179354992641) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 295147905179354992656) (nat_lit 43) .leaf) (nat_lit 295147905179354996992)
  (nat_lit 43) .leaf) (nat_lit 295147905179354996993) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179354997008) (nat_lit 43) .leaf) (nat_lit 295147905179355001344) (nat_lit 43) .leaf))
  (nat_lit 295147905179355005696) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  295147905179355058432) (nat_lit 43) .leaf) (nat_lit 295147905179355058433) (nat_lit 43) .leaf)
  (nat_lit 295147905179355058448) (nat_lit 43) (.node .leaf (nat_lit 295147905179355062784)
  (nat_lit 43) .leaf)))) (nat_lit 295147905179355067136) (nat_lit 43) (.node (.node (.node (.node
  (.node .leaf (nat_lit 295147905179356045313) (nat_lit 43) .leaf) (nat_lit 295147905179356045328)
  (nat_lit 43) .leaf) (nat_lit 295147905179356049664) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179356049665) (nat_lit 43) .leaf) (nat_lit 295147905179356049680) (nat_lit 43) .leaf))
  (nat_lit 295147905179356054016) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  295147905179356111104) (nat_lit 43) .leaf) (nat_lit 295147905179356111105) (nat_lit 43) .leaf)
  (nat_lit 295147905179356111120) (nat_lit 43) (.node .leaf (nat_lit 295147905179356115456)
  (nat_lit 43) .leaf))) (nat_lit 295147905179356119808) (nat_lit 43) (.node (.node (.node (.node
  .leaf (nat_lit 295147905179356176896) (nat_lit 43) .leaf) (nat_lit 295147905179356181248)
  (nat_lit 43) .leaf) (nat_lit 295147905179357163776) (nat_lit 43) (.node (.node .leaf (nat_lit
  295147905179357168128) (nat_lit 43) .leaf) (nat_lit 295147905179357229568) (nat_lit 43) .leaf))
  (nat_lit 295147905179357233920) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  590295810358708941313) (nat_lit 43) .leaf) (nat_lit 590295810358708941328) (nat_lit 43) .leaf)
  (nat_lit 590295810358708945664) (nat_lit 43) (.node .leaf (nat_lit 590295810358710059776)
  (nat_lit 43) .leaf)))))
theorem hP18 : tP18.all (stepPk (nat_lit 150119987579016) (nat_lit 127) As18 tP18) = true :=
  by decide +kernel
theorem hQ18 : tQ18.all (stepQk (nat_lit 150119987579016) (nat_lit 8947848) (nat_lit 48) Et18 tP18
  tQ18) = true :=
  by decide +kernel
theorem class18 : PoleClass 3 5 A18 E18 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V18 (nat_lit 48) tP18 tQ18 p l :=
  poleClass_of_checks F18 (As := As18) (nz := (nat_lit 127)) (Es := Es18)
    (Et := Et18) (C := C18) (mk := (nat_lit 1320132594054227298993419328685073400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP18 hQ18 (by decide +kernel)
theorem codes18 : codesOk 3 5 (nat_lit 23) A18 E18 tE18 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 18. -/
def tL18 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 2) .leaf) (nat_lit 69907) (nat_lit 2) (.node .leaf (nat_lit 69921) (nat_lit 2)
  .leaf)) (nat_lit 69922) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 69937) (nat_lit 2)
  .leaf) (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit 70162) (nat_lit 2) (.node .leaf (nat_lit
  70177) (nat_lit 2) .leaf))) (nat_lit 70417) (nat_lit 1) (.node (.node (.node (.node .leaf
  (nat_lit 74001) (nat_lit 3) .leaf) (nat_lit 74002) (nat_lit 2) .leaf) (nat_lit 74017) (nat_lit
  2) (.node .leaf (nat_lit 74257) (nat_lit 2) .leaf)) (nat_lit 74258) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf) (nat_lit 135442) (nat_lit 2) .leaf) (nat_lit
  135457) (nat_lit 2) (.node .leaf (nat_lit 135697) (nat_lit 1) .leaf)))) (nat_lit 135698)
  (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit 139537) (nat_lit 1) .leaf)
  (nat_lit 1118481) (nat_lit 3) .leaf) (nat_lit 1118482) (nat_lit 3) (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf)) (nat_lit 1118498) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3) .leaf) (nat_lit 1118753) (nat_lit 3)
  (.node .leaf (nat_lit 1118993) (nat_lit 3) .leaf))) (nat_lit 1122577) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 1122593) (nat_lit 3) .leaf) (nat_lit 1184017) (nat_lit 3) .leaf)
  (nat_lit 1184018) (nat_lit 3) (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf)) (nat_lit
  2167057) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2167058) (nat_lit 3) .leaf) (nat_lit
  2167073) (nat_lit 3) .leaf) (nat_lit 2167313) (nat_lit 3) (.node .leaf (nat_lit 2171153)
  (nat_lit 3) .leaf)))))
theorem labs18 : tL18.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V18
  (nat_lit 48) tP18 tQ18 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 18 with their checks. -/
noncomputable def cert18 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 23), A18, E18, tE18, tL18, _, class18, codes18, labs18⟩

/-- The orders for the states without numerators. -/
def tP19 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3) (nat_lit 1)
  .leaf)) (nat_lit 4) (nat_lit 1) (.node (.node .leaf (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 17)
  (nat_lit 2) (.node .leaf (nat_lit 18) (nat_lit 2) .leaf))) (nat_lit 19) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 20) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) (.node .leaf
  (nat_lit 33) (nat_lit 10) .leaf)) (nat_lit 34) (nat_lit 2) (.node (.node .leaf (nat_lit 35)
  (nat_lit 2) .leaf) (nat_lit 49) (nat_lit 10) (.node .leaf (nat_lit 50) (nat_lit 2) .leaf))))
  (nat_lit 256) (nat_lit 17) (.node (.node (.node (.node .leaf (nat_lit 257) (nat_lit 2) .leaf)
  (nat_lit 258) (nat_lit 2) (.node .leaf (nat_lit 259) (nat_lit 2) .leaf)) (nat_lit 513) (nat_lit
  18) (.node (.node .leaf (nat_lit 514) (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) (.node
  .leaf (nat_lit 4097) (nat_lit 2) .leaf))) (nat_lit 4098) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 4099) (nat_lit 2) .leaf) (nat_lit 8193) (nat_lit 26) (.node .leaf (nat_lit 8194)
  (nat_lit 2) .leaf)) (nat_lit 65536) (nat_lit 33) (.node (.node .leaf (nat_lit 65537) (nat_lit 2)
  .leaf) (nat_lit 65538) (nat_lit 2) (.node .leaf (nat_lit 65539) (nat_lit 2) .leaf))))) (nat_lit
  65540) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 65552) (nat_lit 10)
  .leaf) (nat_lit 65553) (nat_lit 3) .leaf) (nat_lit 65554) (nat_lit 3) (.node .leaf (nat_lit
  65555) (nat_lit 3) .leaf)) (nat_lit 65556) (nat_lit 3) (.node (.node .leaf (nat_lit 65568)
  (nat_lit 10) .leaf) (nat_lit 65569) (nat_lit 11) (.node .leaf (nat_lit 65570) (nat_lit 3)
  .leaf))) (nat_lit 65571) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 65584) (nat_lit 10)
  .leaf) (nat_lit 65585) (nat_lit 11) (.node .leaf (nat_lit 65586) (nat_lit 3) .leaf)) (nat_lit
  65792) (nat_lit 18) (.node (.node .leaf (nat_lit 65793) (nat_lit 3) .leaf) (nat_lit 65794)
  (nat_lit 3) (.node .leaf (nat_lit 65795) (nat_lit 3) .leaf)))) (nat_lit 66048) (nat_lit 18)
  (.node (.node (.node (.node .leaf (nat_lit 66049) (nat_lit 19) .leaf) (nat_lit 66050) (nat_lit
  3) (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf)) (nat_lit 69633) (nat_lit 3) (.node (.node
  .leaf (nat_lit 69634) (nat_lit 3) .leaf) (nat_lit 69635) (nat_lit 3) (.node .leaf (nat_lit
  73728) (nat_lit 26) .leaf))) (nat_lit 73729) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  73730) (nat_lit 3) .leaf) (nat_lit 131072) (nat_lit 33) (.node .leaf (nat_lit 131073) (nat_lit
  34) .leaf)) (nat_lit 131074) (nat_lit 2) (.node (.node .leaf (nat_lit 131088) (nat_lit 34)
  .leaf) (nat_lit 131089) (nat_lit 35) (.node .leaf (nat_lit 131090) (nat_lit 3) .leaf))))))
  (nat_lit 131091) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  131104) (nat_lit 10) .leaf) (nat_lit 131105) (nat_lit 11) .leaf) (nat_lit 131106) (nat_lit 3)
  (.node .leaf (nat_lit 131107) (nat_lit 3) .leaf)) (nat_lit 131120) (nat_lit 10) (.node (.node
  .leaf (nat_lit 131121) (nat_lit 11) .leaf) (nat_lit 131122) (nat_lit 3) (.node .leaf (nat_lit
  131328) (nat_lit 34) .leaf))) (nat_lit 131329) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  131330) (nat_lit 3) .leaf) (nat_lit 131331) (nat_lit 3) (.node .leaf (nat_lit 131344) (nat_lit
  34) .leaf)) (nat_lit 131345) (nat_lit 35) (.node (.node .leaf (nat_lit 131346) (nat_lit 3)
  .leaf) (nat_lit 131347) (nat_lit 3) (.node .leaf (nat_lit 131584) (nat_lit 18) .leaf))))
  (nat_lit 131585) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 131586) (nat_lit 3)
  .leaf) (nat_lit 135168) (nat_lit 34) (.node .leaf (nat_lit 135169) (nat_lit 35) .leaf)) (nat_lit
  135170) (nat_lit 3) (.node (.node .leaf (nat_lit 135171) (nat_lit 3) .leaf) (nat_lit 135184)
  (nat_lit 34) (.node .leaf (nat_lit 135185) (nat_lit 35) .leaf))) (nat_lit 135186) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 135187) (nat_lit 3) .leaf) (nat_lit 139264) (nat_lit 26)
  (.node .leaf (nat_lit 139265) (nat_lit 27) .leaf)) (nat_lit 139266) (nat_lit 3) (.node (.node
  .leaf (nat_lit 196624) (nat_lit 34) .leaf) (nat_lit 196625) (nat_lit 35) (.node .leaf (nat_lit
  196640) (nat_lit 10) .leaf))))) (nat_lit 196641) (nat_lit 11) (.node (.node (.node (.node (.node
  .leaf (nat_lit 196656) (nat_lit 10) .leaf) (nat_lit 196657) (nat_lit 11) (.node .leaf (nat_lit
  196658) (nat_lit 3) .leaf)) (nat_lit 196864) (nat_lit 34) (.node (.node .leaf (nat_lit 196865)
  (nat_lit 35) .leaf) (nat_lit 196880) (nat_lit 34) (.node .leaf (nat_lit 196881) (nat_lit 35)
  .leaf))) (nat_lit 196896) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 196897) (nat_lit 11)
  .leaf) (nat_lit 196898) (nat_lit 3) (.node .leaf (nat_lit 197121) (nat_lit 19) .leaf)) (nat_lit
  197136) (nat_lit 18) (.node (.node .leaf (nat_lit 197137) (nat_lit 19) .leaf) (nat_lit 197138)
  (nat_lit 3) (.node .leaf (nat_lit 200704) (nat_lit 34) .leaf)))) (nat_lit 200705) (nat_lit 35)
  (.node (.node (.node (.node .leaf (nat_lit 200720) (nat_lit 34) .leaf) (nat_lit 200721) (nat_lit
  35) (.node .leaf (nat_lit 200736) (nat_lit 10) .leaf)) (nat_lit 200737) (nat_lit 11) (.node
  (.node .leaf (nat_lit 200738) (nat_lit 3) .leaf) (nat_lit 200961) (nat_lit 35) (.node .leaf
  (nat_lit 200976) (nat_lit 34) .leaf))) (nat_lit 200977) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 200978) (nat_lit 3) .leaf) (nat_lit 200993) (nat_lit 11) (.node .leaf (nat_lit 200994)
  (nat_lit 3) .leaf)) (nat_lit 204801) (nat_lit 27) (.node (.node .leaf (nat_lit 204816) (nat_lit
  26) .leaf) (nat_lit 204817) (nat_lit 27) (.node .leaf (nat_lit 204818) (nat_lit 3) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ19 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  18446744073709551618) (nat_lit
  41) .leaf) (nat_lit 18446744073709551619) (nat_lit 41) .leaf) (nat_lit 18446744073709551620)
  (nat_lit 41) (.node (.node .leaf (nat_lit 18446744073709551634) (nat_lit 42) .leaf) (nat_lit
  18446744073709551635) (nat_lit 42) .leaf)) (nat_lit 18446744073709551636) (nat_lit 42) (.node
  (.node (.node .leaf (nat_lit 18446744073709551650) (nat_lit 42) .leaf) (nat_lit
  18446744073709551651) (nat_lit 42) .leaf) (nat_lit 18446744073709551652) (nat_lit 42) (.node
  (.node .leaf (nat_lit 18446744073709551874) (nat_lit 42) .leaf) (nat_lit 18446744073709551875)
  (nat_lit 42) .leaf))) (nat_lit 18446744073709551876) (nat_lit 42) (.node (.node (.node (.node
  .leaf (nat_lit 18446744073709552131) (nat_lit 42) .leaf) (nat_lit 18446744073709555714) (nat_lit
  42) .leaf) (nat_lit 18446744073709555715) (nat_lit 42) (.node (.node .leaf (nat_lit
  18446744073709555716) (nat_lit 42) .leaf) (nat_lit 18446744073709559811) (nat_lit 42) .leaf))
  (nat_lit 18446744073709617169) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  18446744073709617170) (nat_lit 43) .leaf) (nat_lit 18446744073709617171) (nat_lit 43) .leaf)
  (nat_lit 18446744073709617172) (nat_lit 43) (.node .leaf (nat_lit 18446744073709617185) (nat_lit
  42) .leaf)))) (nat_lit 18446744073709617186) (nat_lit 43) (.node (.node (.node (.node (.node
  .leaf (nat_lit 18446744073709617187) (nat_lit 43) .leaf) (nat_lit 18446744073709617188) (nat_lit
  43) .leaf) (nat_lit 18446744073709617202) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709617203) (nat_lit 43) .leaf) (nat_lit 18446744073709617409) (nat_lit 42) .leaf))
  (nat_lit 18446744073709617410) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  18446744073709617411) (nat_lit 43) .leaf) (nat_lit 18446744073709617412) (nat_lit 43) .leaf)
  (nat_lit 18446744073709617425) (nat_lit 42) (.node (.node .leaf (nat_lit 18446744073709617426)
  (nat_lit 43) .leaf) (nat_lit 18446744073709617427) (nat_lit 43) .leaf))) (nat_lit
  18446744073709617428) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  18446744073709617666) (nat_lit 43) .leaf) (nat_lit 18446744073709617667) (nat_lit 43) .leaf)
  (nat_lit 18446744073709621249) (nat_lit 42) (.node (.node .leaf (nat_lit 18446744073709621250)
  (nat_lit 43) .leaf) (nat_lit 18446744073709621251) (nat_lit 43) .leaf)) (nat_lit
  18446744073709621252) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 18446744073709621265)
  (nat_lit 42) .leaf) (nat_lit 18446744073709621266) (nat_lit 43) .leaf) (nat_lit
  18446744073709621267) (nat_lit 43) (.node .leaf (nat_lit 18446744073709621268) (nat_lit 43)
  .leaf))))) (nat_lit 18446744073709625346) (nat_lit 43) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 18446744073709625347) (nat_lit 43) .leaf) (nat_lit 18446744073709682737) (nat_lit
  43) .leaf) (nat_lit 18446744073709682738) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709682739) (nat_lit 43) .leaf) (nat_lit 18446744073709682977) (nat_lit 43) .leaf))
  (nat_lit 18446744073709682978) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  18446744073709682979) (nat_lit 43) .leaf) (nat_lit 18446744073709682980) (nat_lit 43) .leaf)
  (nat_lit 18446744073709683217) (nat_lit 43) (.node (.node .leaf (nat_lit 18446744073709683218)
  (nat_lit 43) .leaf) (nat_lit 18446744073709683219) (nat_lit 43) .leaf))) (nat_lit
  18446744073709686817) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  18446744073709686818) (nat_lit 43) .leaf) (nat_lit 18446744073709686819) (nat_lit 43) .leaf)
  (nat_lit 18446744073709686820) (nat_lit 43) (.node (.node .leaf (nat_lit 18446744073709687057)
  (nat_lit 42) .leaf) (nat_lit 18446744073709687058) (nat_lit 43) .leaf)) (nat_lit
  18446744073709687059) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 18446744073709687060)
  (nat_lit 43) .leaf) (nat_lit 18446744073709687074) (nat_lit 43) .leaf) (nat_lit
  18446744073709687075) (nat_lit 43) (.node .leaf (nat_lit 18446744073709690897) (nat_lit 43)
  .leaf)))) (nat_lit 18446744073709690898) (nat_lit 43) (.node (.node (.node (.node (.node .leaf
  (nat_lit 18446744073709690899) (nat_lit 43) .leaf) (nat_lit 18446744073709752626) (nat_lit 43)
  .leaf) (nat_lit 18446744073709752627) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709752866) (nat_lit 43) .leaf) (nat_lit 18446744073709752867) (nat_lit 43) .leaf))
  (nat_lit 18446744073709756706) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  18446744073709756707) (nat_lit 43) .leaf) (nat_lit 36893488147419169059) (nat_lit 43) .leaf)
  (nat_lit 36893488147419169060) (nat_lit 43) (.node .leaf (nat_lit 36893488147419169300) (nat_lit
  43) .leaf))) (nat_lit 36893488147419172899) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 36893488147419172900) (nat_lit 43) .leaf) (nat_lit 36893488147419173139) (nat_lit 43)
  .leaf) (nat_lit 36893488147419173140) (nat_lit 43) (.node (.node .leaf (nat_lit
  36893488147419176980) (nat_lit 43) .leaf) (nat_lit 36893488147419238707) (nat_lit 43) .leaf))
  (nat_lit 36893488147419238708) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  36893488147419238947) (nat_lit 43) .leaf) (nat_lit 36893488147419238948) (nat_lit 43) .leaf)
  (nat_lit 36893488147419242787) (nat_lit 43) (.node .leaf (nat_lit 36893488147419308596) (nat_lit
  43) .leaf))))))
theorem hP19 : tP19.all (stepPk (nat_lit 9382499223688) (nat_lit 63) As19 tP19) = true :=
  by decide +kernel
theorem hQ19 : tQ19.all (stepQk (nat_lit 9382499223688) (nat_lit 8947848) (nat_lit 44) Et19 tP19
  tQ19) = true :=
  by decide +kernel
theorem class19 : PoleClass 3 5 A19 E19 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V19 (nat_lit 44) tP19 tQ19 p l :=
  poleClass_of_checks F19 (As := As19) (nz := (nat_lit 63)) (Es := Es19)
    (Et := Et19) (C := C19) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP19 hQ19 (by decide +kernel)
theorem codes19 : codesOk 3 5 (nat_lit 24) A19 E19 tE19 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 19. -/
def tL19 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 2) .leaf) (nat_lit 69907) (nat_lit 2) (.node .leaf (nat_lit 69921)
  (nat_lit 2) .leaf)) (nat_lit 69922) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 69937)
  (nat_lit 2) .leaf) (nat_lit 70161) (nat_lit 1) .leaf) (nat_lit 70162) (nat_lit 1) (.node .leaf
  (nat_lit 70177) (nat_lit 1) .leaf))) (nat_lit 70193) (nat_lit 1) (.node (.node (.node (.node
  .leaf (nat_lit 70417) (nat_lit 1) .leaf) (nat_lit 70433) (nat_lit 1) .leaf) (nat_lit 74001)
  (nat_lit 1) (.node .leaf (nat_lit 74002) (nat_lit 1) .leaf)) (nat_lit 74017) (nat_lit 1) (.node
  (.node .leaf (nat_lit 74033) (nat_lit 1) .leaf) (nat_lit 74257) (nat_lit 1) (.node .leaf
  (nat_lit 74273) (nat_lit 1) .leaf)))) (nat_lit 74513) (nat_lit 1) (.node (.node (.node (.node
  (.node .leaf (nat_lit 78097) (nat_lit 1) .leaf) (nat_lit 78113) (nat_lit 1) .leaf) (nat_lit
  78353) (nat_lit 1) (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf)) (nat_lit 135442) (nat_lit
  2) (.node (.node (.node .leaf (nat_lit 135457) (nat_lit 2) .leaf) (nat_lit 135697) (nat_lit 1)
  .leaf) (nat_lit 135713) (nat_lit 1) (.node .leaf (nat_lit 139537) (nat_lit 1) .leaf))) (nat_lit
  139553) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 139793) (nat_lit 1) .leaf)
  (nat_lit 1118481) (nat_lit 3) .leaf) (nat_lit 1118482) (nat_lit 3) (.node .leaf (nat_lit
  1118483) (nat_lit 2) .leaf)) (nat_lit 1118497) (nat_lit 3) (.node (.node .leaf (nat_lit 1118498)
  (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit 2) (.node .leaf (nat_lit 1118737) (nat_lit 3)
  .leaf))))) (nat_lit 1118738) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1118753) (nat_lit 2) .leaf) (nat_lit 1118769) (nat_lit 2) .leaf) (nat_lit 1118993)
  (nat_lit 2) (.node .leaf (nat_lit 1119009) (nat_lit 1) .leaf)) (nat_lit 1122577) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 1122578) (nat_lit 2) .leaf) (nat_lit 1122593) (nat_lit 2)
  .leaf) (nat_lit 1122609) (nat_lit 2) (.node .leaf (nat_lit 1122833) (nat_lit 1) .leaf)))
  (nat_lit 1122849) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 1123089) (nat_lit 1)
  .leaf) (nat_lit 1126673) (nat_lit 2) .leaf) (nat_lit 1126689) (nat_lit 1) (.node .leaf (nat_lit
  1126929) (nat_lit 1) .leaf)) (nat_lit 1184017) (nat_lit 3) (.node (.node .leaf (nat_lit 1184033)
  (nat_lit 3) .leaf) (nat_lit 1184273) (nat_lit 3) (.node .leaf (nat_lit 1184289) (nat_lit 2)
  .leaf)))) (nat_lit 1188113) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  1188129) (nat_lit 2) .leaf) (nat_lit 1188369) (nat_lit 1) .leaf) (nat_lit 2167057) (nat_lit 3)
  (.node .leaf (nat_lit 2167058) (nat_lit 3) .leaf)) (nat_lit 2167073) (nat_lit 3) (.node (.node
  .leaf (nat_lit 2167313) (nat_lit 3) .leaf) (nat_lit 2167329) (nat_lit 3) (.node .leaf (nat_lit
  2167569) (nat_lit 3) .leaf))) (nat_lit 2171169) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 2171409) (nat_lit 3) .leaf) (nat_lit 2175249) (nat_lit 3) .leaf) (nat_lit 2232609)
  (nat_lit 3) (.node .leaf (nat_lit 2232849) (nat_lit 3) .leaf)) (nat_lit 2232865) (nat_lit 3)
  (.node (.node .leaf (nat_lit 2236689) (nat_lit 3) .leaf) (nat_lit 2236705) (nat_lit 3) (.node
  .leaf (nat_lit 2236945) (nat_lit 3) .leaf))))))
theorem labs19 : tL19.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V19
  (nat_lit 44) tP19 tQ19 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 19 with their checks. -/
noncomputable def cert19 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 24), A19, E19, tE19, tL19, _, class19, codes19, labs19⟩

/-- The orders for the states without numerators. -/
def tP20 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 16)
  (nat_lit 9) (.node .leaf (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit 256) (nat_lit 17) (.node
  (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 4096) (nat_lit 25) .leaf)) (nat_lit
  4097) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128)
  (nat_lit 10) (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf)) (nat_lit 4608) (nat_lit 18) (.node
  (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8193) (nat_lit 26) .leaf))) (nat_lit
  8208) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 8224) (nat_lit 10) .leaf) (nat_lit
  8448) (nat_lit 26) (.node .leaf (nat_lit 8464) (nat_lit 26) .leaf)) (nat_lit 8704) (nat_lit 18)
  (.node (.node .leaf (nat_lit 12560) (nat_lit 26) .leaf) (nat_lit 12576) (nat_lit 10) .leaf))
  (nat_lit 12816) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)
  (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 65552) (nat_lit 10) (.node (.node .leaf (nat_lit
  65568) (nat_lit 10) .leaf) (nat_lit 65792) (nat_lit 18) .leaf)))) (nat_lit 69632) (nat_lit 26)
  (.node (.node (.node (.node (.node .leaf (nat_lit 69633) (nat_lit 3) .leaf) (nat_lit 69648)
  (nat_lit 11) (.node .leaf (nat_lit 69664) (nat_lit 11) .leaf)) (nat_lit 69888) (nat_lit 19)
  (.node (.node .leaf (nat_lit 70144) (nat_lit 19) .leaf) (nat_lit 73728) (nat_lit 26) .leaf))
  (nat_lit 73729) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 73744) (nat_lit 27) .leaf)
  (nat_lit 73760) (nat_lit 11) (.node .leaf (nat_lit 73984) (nat_lit 27) .leaf)) (nat_lit 74000)
  (nat_lit 27) (.node (.node .leaf (nat_lit 74240) (nat_lit 19) .leaf) (nat_lit 78096) (nat_lit
  27) .leaf))) (nat_lit 78112) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 78352)
  (nat_lit 19) .leaf) (nat_lit 131072) (nat_lit 33) (.node .leaf (nat_lit 131073) (nat_lit 34)
  .leaf)) (nat_lit 131088) (nat_lit 34) (.node (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf)
  (nat_lit 135168) (nat_lit 34) .leaf)) (nat_lit 135169) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 135184) (nat_lit 35) .leaf) (nat_lit 135424) (nat_lit 35) .leaf) (nat_lit 139280)
  (nat_lit 27) (.node (.node .leaf (nat_lit 139520) (nat_lit 27) .leaf) (nat_lit 139536) (nat_lit
  27) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ20 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit
  18446744073709560080) (nat_lit 42) .leaf)
  (nat_lit 18446744073709560096) (nat_lit 42) (.node .leaf (nat_lit 18446744073709560336) (nat_lit
  42) .leaf)) (nat_lit 18446744073709564448) (nat_lit 42) (.node (.node .leaf (nat_lit
  18446744073709621264) (nat_lit 42) .leaf) (nat_lit 18446744073709621280) (nat_lit 42) .leaf))
  (nat_lit 18446744073709621504) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  18446744073709621520) (nat_lit 42) .leaf) (nat_lit 18446744073709621760) (nat_lit 42) (.node
  .leaf (nat_lit 18446744073709625616) (nat_lit 42) .leaf)) (nat_lit 18446744073709625617)
  (nat_lit 43) (.node (.node .leaf (nat_lit 18446744073709625632) (nat_lit 43) .leaf) (nat_lit
  18446744073709625872) (nat_lit 43) .leaf))) (nat_lit 18446744073709629984) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 18446744073709682688) (nat_lit 41) .leaf) (nat_lit
  18446744073709682704) (nat_lit 42) (.node .leaf (nat_lit 18446744073709682944) (nat_lit 42)
  .leaf)) (nat_lit 18446744073709686800) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709686816) (nat_lit 43) .leaf) (nat_lit 18446744073709687040) (nat_lit 43) .leaf))
  (nat_lit 18446744073709687056) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  18446744073709691153) (nat_lit 43) .leaf) (nat_lit 18446744073709691168) (nat_lit 43) .leaf)
  (nat_lit 18446744073709691408) (nat_lit 43) (.node (.node .leaf (nat_lit 18446744073709695520)
  (nat_lit 43) .leaf) (nat_lit 36893488147419243040) (nat_lit 43) .leaf))))
theorem hP20 : tP20.all (stepPk (nat_lit 9382499223688) (nat_lit 63) As20 tP20) = true :=
  by decide +kernel
theorem hQ20 : tQ20.all (stepQk (nat_lit 9382499223688) (nat_lit 8947848) (nat_lit 44) Et20 tP20
  tQ20) = true :=
  by decide +kernel
theorem class20 : PoleClass 3 5 A20 E20 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V20 (nat_lit 44) tP20 tQ20 p l :=
  poleClass_of_checks F20 (As := As20) (nz := (nat_lit 63)) (Es := Es20)
    (Et := Et20) (C := C20) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP20 hQ20 (by decide +kernel)
theorem codes20 : codesOk 3 5 (nat_lit 25) A20 E20 tE20 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 20. -/
def tL20 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 2) .leaf) (nat_lit 69907) (nat_lit 2) (.node .leaf (nat_lit 69921) (nat_lit 2)
  .leaf)) (nat_lit 69922) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 69937) (nat_lit 2)
  .leaf) (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit 70162) (nat_lit 2) (.node .leaf (nat_lit
  70177) (nat_lit 2) .leaf))) (nat_lit 74001) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 74002) (nat_lit 2) .leaf) (nat_lit 74017) (nat_lit 2) .leaf) (nat_lit 74033) (nat_lit
  2) (.node .leaf (nat_lit 78097) (nat_lit 2) .leaf)) (nat_lit 78113) (nat_lit 1) (.node (.node
  (.node .leaf (nat_lit 135441) (nat_lit 3) .leaf) (nat_lit 135442) (nat_lit 2) .leaf) (nat_lit
  135457) (nat_lit 2) (.node .leaf (nat_lit 139537) (nat_lit 1) .leaf)))) (nat_lit 139553)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf)) (nat_lit 1118498) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  1118513) (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3)
  (.node .leaf (nat_lit 1118753) (nat_lit 3) .leaf))) (nat_lit 1122577) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 1122578) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3) .leaf)
  (nat_lit 1126673) (nat_lit 3) (.node .leaf (nat_lit 1126689) (nat_lit 2) .leaf)) (nat_lit
  1184017) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1184033) (nat_lit 3) .leaf) (nat_lit
  1188113) (nat_lit 3) .leaf) (nat_lit 1188129) (nat_lit 2) (.node .leaf (nat_lit 2236705)
  (nat_lit 3) .leaf)))))
theorem labs20 : tL20.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V20
  (nat_lit 44) tP20 tQ20 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 20 with their checks. -/
noncomputable def cert20 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 25), A20, E20, tE20, tL20, _, class20, codes20, labs20⟩

/-- The orders for the states without numerators. -/
def tP21 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9)
  (.node (.node .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit
  257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513)
  (nat_lit 18) .leaf) (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit 4097) (nat_lit 2)
  .leaf) (nat_lit 4112) (nat_lit 10) .leaf))) (nat_lit 4113) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit 4129) (nat_lit 11) (.node .leaf
  (nat_lit 4130) (nat_lit 3) .leaf)) (nat_lit 4352) (nat_lit 18) (.node (.node .leaf (nat_lit
  4353) (nat_lit 3) .leaf) (nat_lit 4370) (nat_lit 3) .leaf)) (nat_lit 4609) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 4610) (nat_lit 3) .leaf) (nat_lit 8192) (nat_lit 25) .leaf)
  (nat_lit 8193) (nat_lit 26) (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit
  8209) (nat_lit 27) .leaf)))) (nat_lit 8210) (nat_lit 3) (.node (.node (.node (.node (.node .leaf
  (nat_lit 8225) (nat_lit 11) .leaf) (nat_lit 8226) (nat_lit 3) (.node .leaf (nat_lit 8448)
  (nat_lit 26) .leaf)) (nat_lit 65536) (nat_lit 33) (.node (.node .leaf (nat_lit 69632) (nat_lit
  26) .leaf) (nat_lit 73728) (nat_lit 26) .leaf)) (nat_lit 131072) (nat_lit 33) (.node (.node
  (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit
  1048592) (nat_lit 10) (.node (.node .leaf (nat_lit 1048832) (nat_lit 18) .leaf) (nat_lit
  1114112) (nat_lit 34) .leaf))) (nat_lit 1179648) (nat_lit 34) (.node (.node (.node (.node .leaf
  (nat_lit 2162688) (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777232)
  (nat_lit 10) (.node (.node .leaf (nat_lit 16777472) (nat_lit 18) .leaf) (nat_lit 16842752)
  (nat_lit 34) .leaf)) (nat_lit 16908288) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  33619968) (nat_lit 50) .leaf) (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit 268435472)
  (nat_lit 10) (.node (.node .leaf (nat_lit 268435712) (nat_lit 18) .leaf) (nat_lit 268439552)
  (nat_lit 26) .leaf))))) (nat_lit 268439568) (nat_lit 11) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 268439584) (nat_lit 11) .leaf) (nat_lit 268439808) (nat_lit 19) (.node
  .leaf (nat_lit 268443648) (nat_lit 26) .leaf)) (nat_lit 268443664) (nat_lit 27) (.node (.node
  .leaf (nat_lit 268443665) (nat_lit 27) .leaf) (nat_lit 268443681) (nat_lit 11) .leaf)) (nat_lit
  268443682) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 268443904) (nat_lit 27) .leaf)
  (nat_lit 268447744) (nat_lit 26) .leaf) (nat_lit 268447760) (nat_lit 27) (.node (.node .leaf
  (nat_lit 268448000) (nat_lit 27) .leaf) (nat_lit 268500992) (nat_lit 34) .leaf))) (nat_lit
  268505088) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 268509184) (nat_lit 27)
  .leaf) (nat_lit 268566528) (nat_lit 34) .leaf) (nat_lit 268570624) (nat_lit 35) (.node (.node
  .leaf (nat_lit 269484032) (nat_lit 42) .leaf) (nat_lit 269484048) (nat_lit 11) .leaf)) (nat_lit
  269484288) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 269549568) (nat_lit 35) .leaf)
  (nat_lit 269615104) (nat_lit 35) .leaf) (nat_lit 270532608) (nat_lit 42) (.node (.node .leaf
  (nat_lit 270532624) (nat_lit 43) .leaf) (nat_lit 270532864) (nat_lit 43) .leaf)))) (nat_lit
  270598144) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 270663680) (nat_lit
  35) .leaf) (nat_lit 285212672) (nat_lit 50) (.node .leaf (nat_lit 285212688) (nat_lit 11)
  .leaf)) (nat_lit 285212928) (nat_lit 19) (.node (.node .leaf (nat_lit 285278208) (nat_lit 35)
  .leaf) (nat_lit 285343744) (nat_lit 35) .leaf)) (nat_lit 286392320) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 301989888) (nat_lit 50) .leaf) (nat_lit 301989904) (nat_lit 51) .leaf)
  (nat_lit 301990144) (nat_lit 51) (.node (.node .leaf (nat_lit 302055424) (nat_lit 51) .leaf)
  (nat_lit 302120960) (nat_lit 35) .leaf))) (nat_lit 536870912) (nat_lit 57) (.node (.node (.node
  (.node .leaf (nat_lit 536870928) (nat_lit 58) .leaf) (nat_lit 536871168) (nat_lit 58) .leaf)
  (nat_lit 536875008) (nat_lit 58) (.node (.node .leaf (nat_lit 536875024) (nat_lit 59) .leaf)
  (nat_lit 536875264) (nat_lit 59) .leaf)) (nat_lit 536879104) (nat_lit 26) (.node (.node (.node
  .leaf (nat_lit 536879120) (nat_lit 27) .leaf) (nat_lit 536879360) (nat_lit 27) .leaf) (nat_lit
  536883200) (nat_lit 26) (.node (.node .leaf (nat_lit 536883216) (nat_lit 27) .leaf) (nat_lit
  536883456) (nat_lit 27) .leaf)))))) (nat_lit 536936448) (nat_lit 58) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 536940544) (nat_lit 59) .leaf) (nat_lit 536944640) (nat_lit
  27) (.node .leaf (nat_lit 537006080) (nat_lit 35) .leaf)) (nat_lit 537919488) (nat_lit 58)
  (.node (.node .leaf (nat_lit 537919504) (nat_lit 59) .leaf) (nat_lit 537919744) (nat_lit 59)
  .leaf)) (nat_lit 537923584) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 537923600) (nat_lit
  59) .leaf) (nat_lit 537923840) (nat_lit 59) .leaf) (nat_lit 537985024) (nat_lit 59) (.node
  (.node .leaf (nat_lit 537989120) (nat_lit 59) .leaf) (nat_lit 538050560) (nat_lit 35) .leaf)))
  (nat_lit 538054656) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 538968064) (nat_lit
  42) .leaf) (nat_lit 538968080) (nat_lit 43) .leaf) (nat_lit 538968320) (nat_lit 43) (.node
  (.node .leaf (nat_lit 539033600) (nat_lit 43) .leaf) (nat_lit 539099136) (nat_lit 35) .leaf))
  (nat_lit 553648128) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 553648144) (nat_lit 59)
  .leaf) (nat_lit 553648384) (nat_lit 59) .leaf) (nat_lit 553652224) (nat_lit 58) (.node (.node
  .leaf (nat_lit 553652240) (nat_lit 59) .leaf) (nat_lit 553652480) (nat_lit 59) .leaf))))
  (nat_lit 553713664) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit 553717760)
  (nat_lit 59) .leaf) (nat_lit 553779200) (nat_lit 35) (.node .leaf (nat_lit 553783296) (nat_lit
  35) .leaf)) (nat_lit 554762240) (nat_lit 59) (.node (.node .leaf (nat_lit 554766336) (nat_lit
  59) .leaf) (nat_lit 554827776) (nat_lit 35) .leaf)) (nat_lit 555876352) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 570425344) (nat_lit 50) .leaf) (nat_lit 570425360) (nat_lit 51)
  .leaf) (nat_lit 570425600) (nat_lit 51) (.node (.node .leaf (nat_lit 570490880) (nat_lit 51)
  .leaf) (nat_lit 570556416) (nat_lit 35) .leaf))) (nat_lit 571604992) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 805310464) (nat_lit 58) .leaf) (nat_lit 805310480) (nat_lit 59)
  .leaf) (nat_lit 805310720) (nat_lit 59) (.node (.node .leaf (nat_lit 805314560) (nat_lit 26)
  .leaf) (nat_lit 805314576) (nat_lit 27) .leaf)) (nat_lit 805314816) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 805318656) (nat_lit 26) .leaf) (nat_lit 805318672) (nat_lit 27) .leaf)
  (nat_lit 805318912) (nat_lit 27) (.node (.node .leaf (nat_lit 806354944) (nat_lit 58) .leaf)
  (nat_lit 806359040) (nat_lit 58) .leaf))))) (nat_lit 806359056) (nat_lit 59) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 806359296) (nat_lit 59) .leaf) (nat_lit 806363136)
  (nat_lit 26) (.node .leaf (nat_lit 806363152) (nat_lit 27) .leaf)) (nat_lit 806363392) (nat_lit
  27) (.node (.node .leaf (nat_lit 806420480) (nat_lit 59) .leaf) (nat_lit 806424576) (nat_lit 59)
  .leaf)) (nat_lit 806428672) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 807407616) (nat_lit
  42) .leaf) (nat_lit 807407632) (nat_lit 43) .leaf) (nat_lit 807407872) (nat_lit 43) (.node
  (.node .leaf (nat_lit 807469056) (nat_lit 43) .leaf) (nat_lit 807473152) (nat_lit 43) .leaf)))
  (nat_lit 807538688) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 822083584) (nat_lit
  58) .leaf) (nat_lit 822087680) (nat_lit 58) .leaf) (nat_lit 822087696) (nat_lit 59) (.node
  (.node .leaf (nat_lit 822087936) (nat_lit 59) .leaf) (nat_lit 822091776) (nat_lit 26) .leaf))
  (nat_lit 822091792) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 822092032) (nat_lit 27)
  .leaf) (nat_lit 822149120) (nat_lit 59) .leaf) (nat_lit 822153216) (nat_lit 59) (.node (.node
  .leaf (nat_lit 822157312) (nat_lit 27) .leaf) (nat_lit 823132160) (nat_lit 58) .leaf))))
  (nat_lit 823136256) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit 823136272)
  (nat_lit 59) .leaf) (nat_lit 823136512) (nat_lit 59) (.node .leaf (nat_lit 823140352) (nat_lit
  26) .leaf)) (nat_lit 823140368) (nat_lit 27) (.node (.node .leaf (nat_lit 823140608) (nat_lit
  27) .leaf) (nat_lit 823197696) (nat_lit 59) .leaf)) (nat_lit 823201792) (nat_lit 59) (.node
  (.node (.node .leaf (nat_lit 823205888) (nat_lit 27) .leaf) (nat_lit 823267328) (nat_lit 35)
  .leaf) (nat_lit 824246272) (nat_lit 43) (.node (.node .leaf (nat_lit 824250368) (nat_lit 43)
  .leaf) (nat_lit 824311808) (nat_lit 35) .leaf))) (nat_lit 824315904) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 838864896) (nat_lit 50) .leaf) (nat_lit 838864912) (nat_lit 51)
  .leaf) (nat_lit 838865152) (nat_lit 51) (.node (.node .leaf (nat_lit 838926336) (nat_lit 51)
  .leaf) (nat_lit 838930432) (nat_lit 51) .leaf)) (nat_lit 838995968) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 839974912) (nat_lit 51) .leaf) (nat_lit 839979008) (nat_lit 51) .leaf)
  (nat_lit 840040448) (nat_lit 35) (.node (.node .leaf (nat_lit 840044544) (nat_lit 35) .leaf)
  (nat_lit 841089024) (nat_lit 35) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ21 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914591862818) (nat_lit 43)
  .leaf) (nat_lit 75557863725914591993856) (nat_lit 43) (.node .leaf (nat_lit
  75557863725914592972816) (nat_lit 43) .leaf)) (nat_lit 75557863725914592973056) (nat_lit 43)
  (.node (.node .leaf (nat_lit 75557863725914593038336) (nat_lit 43) .leaf) (nat_lit
  75557863725914608766976) (nat_lit 43) .leaf)) (nat_lit 75557863725914860367872) (nat_lit 43)
  (.node (.node (.node .leaf (nat_lit 75557863725914860367888) (nat_lit 43) .leaf) (nat_lit
  75557863725914860368128) (nat_lit 43) (.node .leaf (nat_lit 75557863725914861346832) (nat_lit
  43) .leaf)) (nat_lit 75557863725914861347072) (nat_lit 43) (.node (.node .leaf (nat_lit
  75557863725914861412352) (nat_lit 43) .leaf) (nat_lit 75557863725914861412368) (nat_lit 43)
  .leaf))) (nat_lit 75557863725914861412608) (nat_lit 43) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914861477888) (nat_lit 43) .leaf) (nat_lit 75557863725914862456832) (nat_lit
  43) (.node .leaf (nat_lit 75557863725914862456848) (nat_lit 43) .leaf)) (nat_lit
  75557863725914862457088) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914862522368)
  (nat_lit 43) .leaf) (nat_lit 75557863725914877140992) (nat_lit 43) .leaf)) (nat_lit
  75557863725914877141008) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914877141248) (nat_lit 43) .leaf) (nat_lit 75557863725914877206528) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914878185472) (nat_lit 43) .leaf)) (nat_lit
  75557863725914878185488) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914878185728)
  (nat_lit 43) .leaf) (nat_lit 75557863725914878189584) (nat_lit 43) .leaf)))) (nat_lit
  75557863725914878189824) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914878251008) (nat_lit 43) .leaf) (nat_lit 75557863725914878255104) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914879295488) (nat_lit 43) .leaf)) (nat_lit
  75557863725914879299584) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725914893914112)
  (nat_lit 43) .leaf) (nat_lit 75557863725914893914128) (nat_lit 43) .leaf)) (nat_lit
  75557863725914893914368) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725914893979648) (nat_lit 43) .leaf) (nat_lit 75557863725914895024128) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725914895028224) (nat_lit 43) .leaf)) (nat_lit
  75557863725915146563600) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915146563840)
  (nat_lit 43) .leaf) (nat_lit 75557863725915146629120) (nat_lit 43) .leaf))) (nat_lit
  75557863725915146629136) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  75557863725915146629376) (nat_lit 43) .leaf) (nat_lit 75557863725915147673600) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915147673616) (nat_lit 43) .leaf)) (nat_lit
  75557863725915147673856) (nat_lit 43) (.node (.node .leaf (nat_lit 75557863725915147739136)
  (nat_lit 43) .leaf) (nat_lit 75557863725915163402240) (nat_lit 43) .leaf)) (nat_lit
  75557863725915163402256) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  75557863725915163402496) (nat_lit 43) .leaf) (nat_lit 75557863725915163467776) (nat_lit 43)
  (.node .leaf (nat_lit 75557863725915164512256) (nat_lit 43) .leaf)) (nat_lit
  75557863725915164516352) (nat_lit 43) (.node (.node .leaf (nat_lit 151115727451829487939600)
  (nat_lit 43) .leaf) (nat_lit 151115727451829487939840) (nat_lit 43) .leaf)))))
theorem hP21 : tP21.all (stepPk (nat_lit 38430716820228232) (nat_lit 511) As21 tP21) = true :=
  by decide +kernel
theorem hQ21 : tQ21.all (stepQk (nat_lit 38430716820228232) (nat_lit 8947848) (nat_lit 56) Et21
  tP21 tQ21) = true :=
  by decide +kernel
theorem class21 : PoleClass 3 5 A21 E21 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V21 (nat_lit 56) tP21 tQ21 p l :=
  poleClass_of_checks F21 (As := As21) (nz := (nat_lit 511)) (Es := Es21)
    (Et := Et21) (C := C21) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP21 hQ21 (by decide +kernel)
theorem codes21 : codesOk 3 5 (nat_lit 25) A21 E21 tE21 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 21. -/
def tL21 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 2) (.node .leaf (nat_lit 69921) (nat_lit 3)
  .leaf)) (nat_lit 69922) (nat_lit 3) (.node (.node .leaf (nat_lit 69937) (nat_lit 3) .leaf)
  (nat_lit 70161) (nat_lit 3) (.node .leaf (nat_lit 70162) (nat_lit 3) .leaf))) (nat_lit 70177)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 70417) (nat_lit 3) .leaf) (nat_lit 74001)
  (nat_lit 3) (.node .leaf (nat_lit 74002) (nat_lit 1) .leaf)) (nat_lit 74017) (nat_lit 1) (.node
  (.node .leaf (nat_lit 74257) (nat_lit 1) .leaf) (nat_lit 135441) (nat_lit 3) (.node .leaf
  (nat_lit 135442) (nat_lit 1) .leaf)))) (nat_lit 135457) (nat_lit 1) (.node (.node (.node (.node
  (.node .leaf (nat_lit 135697) (nat_lit 1) .leaf) (nat_lit 139537) (nat_lit 1) .leaf) (nat_lit
  1118481) (nat_lit 3) (.node .leaf (nat_lit 1118482) (nat_lit 3) .leaf)) (nat_lit 1118483)
  (nat_lit 3) (.node (.node .leaf (nat_lit 1118497) (nat_lit 3) .leaf) (nat_lit 1118513) (nat_lit
  3) (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf))) (nat_lit 1122577) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 1122578) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3) (.node
  .leaf (nat_lit 1122833) (nat_lit 3) .leaf)) (nat_lit 1184017) (nat_lit 3) (.node (.node .leaf
  (nat_lit 1184018) (nat_lit 3) .leaf) (nat_lit 2167073) (nat_lit 3) (.node .leaf (nat_lit
  2167313) (nat_lit 3) .leaf)))))
theorem labs21 : tL21.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V21
  (nat_lit 56) tP21 tQ21 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 21 with their checks. -/
noncomputable def cert21 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 25), A21, E21, tE21, tL21, _, class21, codes21, labs21⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
