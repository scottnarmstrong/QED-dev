/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone48
public import QED.FourLoop.SetThree.Num.PoleAll.Cone49

/-!
# Classes of faces: tables of the pole orders

For the classes 81 to 82 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP81 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  16) (nat_lit 9) (.node .leaf (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit 256) (nat_lit 17) (.node
  (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 4096) (nat_lit 25) .leaf)) (nat_lit
  4112) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit 4352)
  (nat_lit 18) (.node .leaf (nat_lit 4608) (nat_lit 18) .leaf)) (nat_lit 8192) (nat_lit 25) (.node
  (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8224) (nat_lit 10) .leaf))) (nat_lit
  8448) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 8464) (nat_lit 26) .leaf) (nat_lit
  8704) (nat_lit 18) (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf)) (nat_lit 16777216)
  (nat_lit 49) (.node (.node .leaf (nat_lit 16777232) (nat_lit 10) .leaf) (nat_lit 16777248)
  (nat_lit 10) .leaf)) (nat_lit 17825792) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  4294967296) (nat_lit 65) .leaf) (nat_lit 4294967552) (nat_lit 18) .leaf) (nat_lit 4294967808)
  (nat_lit 18) (.node (.node .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf) (nat_lit
  1099511627792) (nat_lit 10) .leaf)))) (nat_lit 1099511627808) (nat_lit 10) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17592186044416) (nat_lit 89) .leaf) (nat_lit 17592186044672)
  (nat_lit 18) (.node .leaf (nat_lit 17592186044928) (nat_lit 18) .leaf)) (nat_lit 17592187092992)
  (nat_lit 42) (.node (.node .leaf (nat_lit 281474976710656) (nat_lit 97) .leaf) (nat_lit
  281474976710672) (nat_lit 10) .leaf)) (nat_lit 281474976710688) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 281474976710912) (nat_lit 18) .leaf) (nat_lit 281474976711168) (nat_lit
  18) .leaf) (nat_lit 281474976714752) (nat_lit 26) (.node (.node .leaf (nat_lit 281474976714768)
  (nat_lit 11) .leaf) (nat_lit 281474976714784) (nat_lit 11) .leaf))) (nat_lit 281474976715008)
  (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 281474976715264) (nat_lit 19) .leaf)
  (nat_lit 281474976718848) (nat_lit 26) (.node .leaf (nat_lit 281474976718864) (nat_lit 27)
  .leaf)) (nat_lit 281474976718880) (nat_lit 11) (.node (.node .leaf (nat_lit 281474976719104)
  (nat_lit 27) .leaf) (nat_lit 281474976719120) (nat_lit 27) .leaf)) (nat_lit 281474976719360)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 281474977759232) (nat_lit 42) .leaf) (nat_lit
  281474993487872) (nat_lit 50) .leaf) (nat_lit 281474993487888) (nat_lit 11) (.node (.node .leaf
  (nat_lit 281474993487904) (nat_lit 11) .leaf) (nat_lit 281474993492000) (nat_lit 11) .leaf)))))
  (nat_lit 281474994536448) (nat_lit 43) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  281479271677952) (nat_lit 66) .leaf) (nat_lit 281479271678208) (nat_lit 19) (.node .leaf
  (nat_lit 281479271678464) (nat_lit 19) .leaf)) (nat_lit 281479271682560) (nat_lit 19) (.node
  (.node .leaf (nat_lit 282574488338432) (nat_lit 82) .leaf) (nat_lit 282574488338448) (nat_lit
  11) .leaf)) (nat_lit 282574488338464) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  282574488342560) (nat_lit 11) .leaf) (nat_lit 299067162755072) (nat_lit 90) .leaf) (nat_lit
  299067162755328) (nat_lit 19) (.node (.node .leaf (nat_lit 299067162755584) (nat_lit 19) .leaf)
  (nat_lit 299067162759680) (nat_lit 19) .leaf))) (nat_lit 299067163803648) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 562949953421312) (nat_lit 97) .leaf) (nat_lit
  562949953421328) (nat_lit 98) (.node .leaf (nat_lit 562949953421568) (nat_lit 98) .leaf))
  (nat_lit 562949953425408) (nat_lit 98) (.node (.node .leaf (nat_lit 562949953425424) (nat_lit
  99) .leaf) (nat_lit 562949953425664) (nat_lit 99) .leaf)) (nat_lit 562949953429504) (nat_lit 26)
  (.node (.node (.node .leaf (nat_lit 562949953429520) (nat_lit 27) .leaf) (nat_lit
  562949953429536) (nat_lit 11) .leaf) (nat_lit 562949953429760) (nat_lit 27) (.node (.node .leaf
  (nat_lit 562949953429776) (nat_lit 27) .leaf) (nat_lit 562949953430016) (nat_lit 19) .leaf))))
  (nat_lit 562949954469888) (nat_lit 98) (.node (.node (.node (.node (.node .leaf (nat_lit
  562949970198528) (nat_lit 98) .leaf) (nat_lit 562949970198544) (nat_lit 99) (.node .leaf
  (nat_lit 562949970202640) (nat_lit 99) .leaf)) (nat_lit 562949970202656) (nat_lit 11) (.node
  (.node .leaf (nat_lit 562949970206752) (nat_lit 11) .leaf) (nat_lit 562949971247104) (nat_lit
  99) .leaf)) (nat_lit 562954248388864) (nat_lit 99) (.node (.node (.node .leaf (nat_lit
  562954248392960) (nat_lit 99) .leaf) (nat_lit 562954248393216) (nat_lit 19) .leaf) (nat_lit
  562954248397312) (nat_lit 19) (.node (.node .leaf (nat_lit 562954265165824) (nat_lit 98) .leaf)
  (nat_lit 564049465049104) (nat_lit 99) .leaf))) (nat_lit 564049465053200) (nat_lit 99) (.node
  (.node (.node (.node .leaf (nat_lit 564049465053216) (nat_lit 11) .leaf) (nat_lit
  564049465057312) (nat_lit 11) (.node .leaf (nat_lit 564049481826336) (nat_lit 11) .leaf))
  (nat_lit 580542139465728) (nat_lit 98) (.node (.node .leaf (nat_lit 580542139465984) (nat_lit
  99) .leaf) (nat_lit 580542139470080) (nat_lit 99) .leaf)) (nat_lit 580542139470336) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 580542139474432) (nat_lit 19) .leaf) (nat_lit
  580542140514304) (nat_lit 99) .leaf) (nat_lit 580542157291520) (nat_lit 99) (.node (.node .leaf
  (nat_lit 580546434433536) (nat_lit 19) .leaf) (nat_lit 581641651093504) (nat_lit 98) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ81 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329220096) (nat_lit 56) .leaf) (nat_lit
  5192296858534827628530496329220112) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329220128) (nat_lit 57) (.node .leaf (nat_lit
  5192296858534827628530496329220352) (nat_lit 57) .leaf)) (nat_lit
  5192296858534827628530496329220608) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329224208) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329224224) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329224448) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496329224464) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628530496329224704) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329228560) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329228576) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329228816) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496330268672) (nat_lit 57) .leaf)) (nat_lit
  5192296858534827628530496345997328) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496345997344) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496347045904) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530500624187648) (nat_lit 58) .leaf)))) (nat_lit
  5192296858534827628530500624187904) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628531595840847888) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628531595840847904) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088515264768) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628548088515265024) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628548088516313344) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971305930752) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628811971305930768) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971305931008) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628811971305934864) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628811971305934880) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971305935104) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305935120) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305935360) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811971305939216) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971305939232) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971305939472) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306979328) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628811971322707984) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827628811971322708000) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628811971322712096) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971323756560) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811975600898304) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811975600898560) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811975600902656) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628813070817558544) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070817558560) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070817562656) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628829563491975424) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628829563491975680) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628829563491979776) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563493024000) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446282649872) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093446299427104) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093446300471312) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093450577617424) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093450594390288) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629094545794277664) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827629094545811050528) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629111038468694544) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038469738752) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038486515984) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629111042763657728) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629112137980317968) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257060992658440224) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992658440464) (nat_lit 57) (.node .leaf (nat_lit
  10384593717069655257060992658440704) (nat_lit 57) .leaf))) (nat_lit
  10384593717069655257060992658444576) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992658444816) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992659489040) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257342467635159584) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342467652981024) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342471930122768) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257343567146783008) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360059822248464) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257642638622335520) (nat_lit 59) .leaf))))))
theorem hP81 : tP81.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 16383) As81 tP81) =
  true :=
  by decide +kernel
theorem hQ81 : tQ81.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 2290649224) (nat_lit
  84) Et81 tP81 tQ81) = true :=
  by decide +kernel
theorem class81 : PoleClass 3 7 A81 E81 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V81 (nat_lit 84) tP81 tQ81 p l
  :=
  poleClass_of_checks F81 (As := As81) (nz := (nat_lit 16383)) (Es := Es81)
    (Et := Et81) (C := C81) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP81 hQ81 (by decide +kernel)
theorem codes81 : codesOk 3 7 (nat_lit 117) A81 E81 tE81 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 81. -/
def tL81 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 0) .leaf) (nat_lit
  17895698) (nat_lit 0) .leaf) (nat_lit 17895713) (nat_lit 0) (.node (.node .leaf (nat_lit
  17895953) (nat_lit 0) .leaf) (nat_lit 17895969) (nat_lit 0) .leaf)) (nat_lit 17899793) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 17961233) (nat_lit 0) .leaf) (nat_lit 17961249) (nat_lit
  0) .leaf) (nat_lit 17961489) (nat_lit 0) (.node (.node .leaf (nat_lit 18944273) (nat_lit 0)
  .leaf) (nat_lit 18944529) (nat_lit 0) .leaf))) (nat_lit 19009809) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 286331153) (nat_lit 3) .leaf) (nat_lit 286331154) (nat_lit 2)
  .leaf) (nat_lit 286331169) (nat_lit 2) (.node (.node .leaf (nat_lit 286331409) (nat_lit 1)
  .leaf) (nat_lit 286331425) (nat_lit 1) .leaf)) (nat_lit 286335249) (nat_lit 1) (.node (.node
  (.node .leaf (nat_lit 286335265) (nat_lit 1) .leaf) (nat_lit 286335505) (nat_lit 0) .leaf)
  (nat_lit 286396689) (nat_lit 1) (.node .leaf (nat_lit 286396705) (nat_lit 1) .leaf)))) (nat_lit
  286396945) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit 286400785) (nat_lit 0)
  .leaf) (nat_lit 287379729) (nat_lit 1) .leaf) (nat_lit 287379745) (nat_lit 1) (.node (.node
  .leaf (nat_lit 287379985) (nat_lit 0) .leaf) (nat_lit 287383825) (nat_lit 1) .leaf)) (nat_lit
  287445265) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 554766609) (nat_lit 3) .leaf)
  (nat_lit 554766610) (nat_lit 3) .leaf) (nat_lit 554766865) (nat_lit 3) (.node (.node .leaf
  (nat_lit 554766881) (nat_lit 2) .leaf) (nat_lit 554770705) (nat_lit 3) .leaf))) (nat_lit
  554770721) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 554770961) (nat_lit 1) .leaf)
  (nat_lit 554832145) (nat_lit 3) .leaf) (nat_lit 554832161) (nat_lit 2) (.node (.node .leaf
  (nat_lit 554832401) (nat_lit 1) .leaf) (nat_lit 554836241) (nat_lit 1) .leaf)) (nat_lit
  555815185) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 555815201) (nat_lit 2) .leaf)
  (nat_lit 555815441) (nat_lit 1) .leaf) (nat_lit 555819281) (nat_lit 1) (.node .leaf (nat_lit
  555880721) (nat_lit 1) .leaf)))))
theorem labs81 : tL81.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V81 (nat_lit 84) tP81 tQ81 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 81 with their checks. -/
noncomputable def cert81 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 117), A81, E81, tE81, tL81, _, class81, codes81, labs81⟩

/-- The orders for the states without numerators. -/
def tP82 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17)
  (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node .leaf (nat_lit 33) (nat_lit 10)
  .leaf) (nat_lit 48) (nat_lit 9) (.node .leaf (nat_lit 256) (nat_lit 17) .leaf))) (nat_lit 512)
  (nat_lit 17) (.node (.node (.node .leaf (nat_lit 768) (nat_lit 17) .leaf) (nat_lit 4096)
  (nat_lit 25) (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf)) (nat_lit 65536) (nat_lit 33)
  (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 65568) (nat_lit 10) (.node
  .leaf (nat_lit 65569) (nat_lit 10) .leaf)))) (nat_lit 65584) (nat_lit 10) (.node (.node (.node
  (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 66048) (nat_lit 18) (.node .leaf
  (nat_lit 66304) (nat_lit 18) .leaf)) (nat_lit 69632) (nat_lit 26) (.node (.node .leaf (nat_lit
  73728) (nat_lit 26) .leaf) (nat_lit 131072) (nat_lit 33) (.node .leaf (nat_lit 131088) (nat_lit
  34) .leaf))) (nat_lit 131104) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 131120) (nat_lit
  10) .leaf) (nat_lit 131328) (nat_lit 34) (.node .leaf (nat_lit 131344) (nat_lit 34) .leaf))
  (nat_lit 131584) (nat_lit 18) (.node (.node .leaf (nat_lit 131840) (nat_lit 18) .leaf) (nat_lit
  135168) (nat_lit 34) (.node .leaf (nat_lit 139264) (nat_lit 26) .leaf))))) (nat_lit 1048576)
  (nat_lit 41) (.node (.node (.node (.node (.node .leaf (nat_lit 1048577) (nat_lit 2) .leaf)
  (nat_lit 2097152) (nat_lit 41) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf)) (nat_lit
  268435712) (nat_lit 18) (.node (.node .leaf (nat_lit 268435968) (nat_lit 18) .leaf) (nat_lit
  268436224) (nat_lit 18) (.node .leaf (nat_lit 268501760) (nat_lit 18) .leaf))) (nat_lit
  536870912) (nat_lit 57) (.node (.node (.node .leaf (nat_lit 536871168) (nat_lit 58) .leaf)
  (nat_lit 536871424) (nat_lit 18) (.node .leaf (nat_lit 536871680) (nat_lit 18) .leaf)) (nat_lit
  4294967296) (nat_lit 65) (.node (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit
  68719476992) (nat_lit 18) (.node .leaf (nat_lit 68719477248) (nat_lit 18) .leaf)))) (nat_lit
  68719477504) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 68719543040) (nat_lit 18)
  .leaf) (nat_lit 68720525312) (nat_lit 42) (.node .leaf (nat_lit 68721573888) (nat_lit 42)
  .leaf)) (nat_lit 73014444032) (nat_lit 66) (.node (.node .leaf (nat_lit 137438953472) (nat_lit
  73) .leaf) (nat_lit 137438953728) (nat_lit 74) (.node .leaf (nat_lit 137438953984) (nat_lit 18)
  .leaf))) (nat_lit 137438954240) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 137440002048)
  (nat_lit 74) .leaf) (nat_lit 137440002304) (nat_lit 74) (.node .leaf (nat_lit 137441050624)
  (nat_lit 42) .leaf)) (nat_lit 141733920768) (nat_lit 74) (.node (.node .leaf (nat_lit
  1099511627776) (nat_lit 81) .leaf) (nat_lit 1099511627792) (nat_lit 10) (.node .leaf (nat_lit
  1099511627808) (nat_lit 10) .leaf)))))) (nat_lit 1099511627824) (nat_lit 10) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 1099511693360) (nat_lit 10) .leaf) (nat_lit
  1103806595072) (nat_lit 66) (.node .leaf (nat_lit 2199023255568) (nat_lit 82) .leaf)) (nat_lit
  2199023255584) (nat_lit 10) (.node (.node .leaf (nat_lit 2199023255600) (nat_lit 10) .leaf)
  (nat_lit 2203318222848) (nat_lit 82) (.node .leaf (nat_lit 17592186044416) (nat_lit 89) .leaf)))
  (nat_lit 17592186048512) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 17592186052608)
  (nat_lit 26) .leaf) (nat_lit 17592186118144) (nat_lit 26) (.node .leaf (nat_lit 17592187092992)
  (nat_lit 42) .leaf)) (nat_lit 17592188141568) (nat_lit 42) (.node (.node .leaf (nat_lit
  35184372092928) (nat_lit 90) .leaf) (nat_lit 35184372097024) (nat_lit 26) (.node .leaf (nat_lit
  35184373137408) (nat_lit 90) .leaf)))) (nat_lit 35184374185984) (nat_lit 42) (.node (.node
  (.node (.node .leaf (nat_lit 281474976710656) (nat_lit 97) .leaf) (nat_lit 281474976710657)
  (nat_lit 2) (.node .leaf (nat_lit 281474976710672) (nat_lit 10) .leaf)) (nat_lit
  281474976710673) (nat_lit 3) (.node (.node .leaf (nat_lit 281474976710688) (nat_lit 10) .leaf)
  (nat_lit 281474976710689) (nat_lit 11) (.node .leaf (nat_lit 281474976710704) (nat_lit 10)
  .leaf))) (nat_lit 281474976710912) (nat_lit 18) (.node (.node (.node .leaf (nat_lit
  281474976711168) (nat_lit 18) .leaf) (nat_lit 281474976711424) (nat_lit 18) (.node .leaf
  (nat_lit 281474976776192) (nat_lit 34) .leaf)) (nat_lit 281474976776208) (nat_lit 11) (.node
  (.node .leaf (nat_lit 281474976776224) (nat_lit 11) .leaf) (nat_lit 281474976776225) (nat_lit
  11) (.node .leaf (nat_lit 281474976776240) (nat_lit 11) .leaf))))) (nat_lit 281474976776448)
  (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 281474976776704) (nat_lit 19)
  .leaf) (nat_lit 281474976776960) (nat_lit 19) (.node .leaf (nat_lit 281474976841728) (nat_lit
  34) .leaf)) (nat_lit 281474976841744) (nat_lit 35) (.node (.node .leaf (nat_lit 281474976841760)
  (nat_lit 11) .leaf) (nat_lit 281474976841776) (nat_lit 11) (.node .leaf (nat_lit
  281474976841984) (nat_lit 35) .leaf))) (nat_lit 281474976842000) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 281474976842240) (nat_lit 19) .leaf) (nat_lit 281474976842496) (nat_lit
  19) (.node .leaf (nat_lit 281474976845824) (nat_lit 34) .leaf)) (nat_lit 281474977759232)
  (nat_lit 42) (.node (.node .leaf (nat_lit 281474977759233) (nat_lit 3) .leaf) (nat_lit
  281474978807808) (nat_lit 42) (.node .leaf (nat_lit 281475245146112) (nat_lit 58) .leaf))))
  (nat_lit 281475245146368) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit
  281475245146624) (nat_lit 19) .leaf) (nat_lit 281475245146880) (nat_lit 19) (.node .leaf
  (nat_lit 281475245212160) (nat_lit 19) .leaf)) (nat_lit 281475245212416) (nat_lit 19) (.node
  (.node .leaf (nat_lit 281475245277952) (nat_lit 19) .leaf) (nat_lit 281475513581568) (nat_lit
  58) (.node .leaf (nat_lit 281475513581824) (nat_lit 59) .leaf))) (nat_lit 281475513582080)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 281475513582336) (nat_lit 19) .leaf) (nat_lit
  281475513647872) (nat_lit 19) (.node .leaf (nat_lit 281543696187392) (nat_lit 74) .leaf))
  (nat_lit 281543696187648) (nat_lit 19) (.node (.node .leaf (nat_lit 281543696187904) (nat_lit
  19) .leaf) (nat_lit 281543696188160) (nat_lit 19) (.node .leaf (nat_lit 281543696253440)
  (nat_lit 19) .leaf))))))) (nat_lit 281543696253696) (nat_lit 19) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 281543696319232) (nat_lit 19) .leaf) (nat_lit
  281543697235968) (nat_lit 43) (.node .leaf (nat_lit 281543698284544) (nat_lit 43) .leaf))
  (nat_lit 281543964623616) (nat_lit 19) (.node (.node .leaf (nat_lit 281612415664128) (nat_lit
  74) .leaf) (nat_lit 281612415664384) (nat_lit 75) (.node .leaf (nat_lit 281612415664640)
  (nat_lit 19) .leaf))) (nat_lit 281612415664896) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  281612415730432) (nat_lit 19) .leaf) (nat_lit 281612416712704) (nat_lit 75) (.node .leaf
  (nat_lit 281612416712960) (nat_lit 75) .leaf)) (nat_lit 281612417761280) (nat_lit 43) (.node
  (.node .leaf (nat_lit 281616710631424) (nat_lit 74) .leaf) (nat_lit 282574488338432) (nat_lit
  82) (.node .leaf (nat_lit 282574488338448) (nat_lit 11) .leaf)))) (nat_lit 282574488338464)
  (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 282574488338480) (nat_lit 11) .leaf)
  (nat_lit 282574488404000) (nat_lit 11) (.node .leaf (nat_lit 282574488404016) (nat_lit 11)
  .leaf)) (nat_lit 282574488469552) (nat_lit 11) (.node (.node .leaf (nat_lit 282647502782464)
  (nat_lit 67) .leaf) (nat_lit 283673999966224) (nat_lit 83) (.node .leaf (nat_lit
  283673999966240) (nat_lit 11) .leaf))) (nat_lit 283673999966256) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 283674000031792) (nat_lit 11) .leaf) (nat_lit 283678294933504) (nat_lit
  82) (.node .leaf (nat_lit 299067162755072) (nat_lit 90) .leaf)) (nat_lit 299067162824704)
  (nat_lit 27) (.node (.node .leaf (nat_lit 299067162894336) (nat_lit 27) .leaf) (nat_lit
  299067163803648) (nat_lit 43) (.node .leaf (nat_lit 299067164852224) (nat_lit 43) .leaf)))))
  (nat_lit 299135884328960) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  316659348803584) (nat_lit 90) .leaf) (nat_lit 316659348873216) (nat_lit 27) (.node .leaf
  (nat_lit 316659349848064) (nat_lit 91) .leaf)) (nat_lit 316659350896640) (nat_lit 43) (.node
  (.node .leaf (nat_lit 562949953421312) (nat_lit 97) .leaf) (nat_lit 562949953421328) (nat_lit
  98) (.node .leaf (nat_lit 562949953421344) (nat_lit 10) .leaf))) (nat_lit 562949953421568)
  (nat_lit 98) (.node (.node (.node .leaf (nat_lit 562949953421824) (nat_lit 18) .leaf) (nat_lit
  562949953486848) (nat_lit 98) (.node .leaf (nat_lit 562949953486864) (nat_lit 99) .leaf))
  (nat_lit 562949953486880) (nat_lit 11) (.node (.node .leaf (nat_lit 562949953486896) (nat_lit
  11) .leaf) (nat_lit 562949953487104) (nat_lit 99) (.node .leaf (nat_lit 562949953487360)
  (nat_lit 19) .leaf)))) (nat_lit 562949953552384) (nat_lit 34) (.node (.node (.node (.node .leaf
  (nat_lit 562949953552400) (nat_lit 35) .leaf) (nat_lit 562949953552416) (nat_lit 11) (.node
  .leaf (nat_lit 562949953552432) (nat_lit 11) .leaf)) (nat_lit 562949953552640) (nat_lit 35)
  (.node (.node .leaf (nat_lit 562949953552656) (nat_lit 35) .leaf) (nat_lit 562949953552896)
  (nat_lit 19) (.node .leaf (nat_lit 562949953553152) (nat_lit 19) .leaf))) (nat_lit
  562949954469888) (nat_lit 98) (.node (.node (.node .leaf (nat_lit 562949955518464) (nat_lit 42)
  .leaf) (nat_lit 562950221856768) (nat_lit 98) (.node .leaf (nat_lit 562950221857024) (nat_lit
  99) .leaf)) (nat_lit 562950221857280) (nat_lit 19) (.node (.node .leaf (nat_lit 562950221922560)
  (nat_lit 99) .leaf) (nat_lit 562950221922816) (nat_lit 19) (.node .leaf (nat_lit
  562950221923072) (nat_lit 19) .leaf)))))) (nat_lit 562950221988352) (nat_lit 19) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 562950221988608) (nat_lit 19) .leaf) (nat_lit
  562950490292224) (nat_lit 58) (.node .leaf (nat_lit 562950490292480) (nat_lit 59) .leaf))
  (nat_lit 562950490292736) (nat_lit 19) (.node (.node .leaf (nat_lit 562950490292992) (nat_lit
  19) .leaf) (nat_lit 562950490358272) (nat_lit 19) (.node .leaf (nat_lit 562950490358528)
  (nat_lit 19) .leaf))) (nat_lit 562950490424064) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  563018672898048) (nat_lit 98) .leaf) (nat_lit 563018672898304) (nat_lit 99) (.node .leaf
  (nat_lit 563018672898560) (nat_lit 19) .leaf)) (nat_lit 563018672963840) (nat_lit 99) (.node
  (.node .leaf (nat_lit 563018672964096) (nat_lit 19) .leaf) (nat_lit 563018672964352) (nat_lit
  19) (.node .leaf (nat_lit 563018673029632) (nat_lit 19) .leaf)))) (nat_lit 563018673029888)
  (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 563018673946624) (nat_lit 99) .leaf)
  (nat_lit 563018674995200) (nat_lit 43) (.node .leaf (nat_lit 563018941334016) (nat_lit 19)
  .leaf)) (nat_lit 563018941334272) (nat_lit 19) (.node (.node .leaf (nat_lit 563019209769728)
  (nat_lit 19) .leaf) (nat_lit 563087392374784) (nat_lit 74) (.node .leaf (nat_lit
  563087392375040) (nat_lit 75) .leaf))) (nat_lit 563087392375296) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 563087392375552) (nat_lit 19) .leaf) (nat_lit 563087392440832) (nat_lit
  19) (.node .leaf (nat_lit 563087392441088) (nat_lit 19) .leaf)) (nat_lit 563087392506624)
  (nat_lit 19) (.node (.node .leaf (nat_lit 563087393423360) (nat_lit 75) .leaf) (nat_lit
  563087393423616) (nat_lit 75) (.node .leaf (nat_lit 563087394471936) (nat_lit 43) .leaf)))))
  (nat_lit 563087660811008) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  564049465049088) (nat_lit 98) .leaf) (nat_lit 564049465049104) (nat_lit 99) (.node .leaf
  (nat_lit 564049465049120) (nat_lit 11) .leaf)) (nat_lit 564049465049136) (nat_lit 11) (.node
  (.node .leaf (nat_lit 564049465114640) (nat_lit 99) .leaf) (nat_lit 564049465114656) (nat_lit
  11) (.node .leaf (nat_lit 564049465114672) (nat_lit 11) .leaf))) (nat_lit 564049465180192)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 564049465180208) (nat_lit 11) .leaf) (nat_lit
  564118184525824) (nat_lit 98) (.node .leaf (nat_lit 564191198969856) (nat_lit 75) .leaf))
  (nat_lit 565148976676880) (nat_lit 83) (.node (.node .leaf (nat_lit 565148976676896) (nat_lit
  11) .leaf) (nat_lit 565148976676912) (nat_lit 11) (.node .leaf (nat_lit 565148976742432)
  (nat_lit 11) .leaf)))) (nat_lit 565148976742448) (nat_lit 11) (.node (.node (.node (.node .leaf
  (nat_lit 565148976807984) (nat_lit 11) .leaf) (nat_lit 565221991120896) (nat_lit 83) (.node
  .leaf (nat_lit 580542139465728) (nat_lit 98) .leaf)) (nat_lit 580542139531264) (nat_lit 98)
  (.node (.node .leaf (nat_lit 580542139600896) (nat_lit 35) .leaf) (nat_lit 580542140514304)
  (nat_lit 99) (.node .leaf (nat_lit 580542141562880) (nat_lit 43) .leaf))) (nat_lit
  580610859991040) (nat_lit 99) (.node (.node (.node .leaf (nat_lit 580610861039616) (nat_lit 43)
  .leaf) (nat_lit 580679580516352) (nat_lit 43) (.node .leaf (nat_lit 598134325579776) (nat_lit
  91) .leaf)) (nat_lit 598134325649408) (nat_lit 27) (.node (.node .leaf (nat_lit 598134326558720)
  (nat_lit 91) .leaf) (nat_lit 598134327607296) (nat_lit 43) (.node .leaf (nat_lit
  598203047084032) (nat_lit 43) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ82 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  5192296858534827628530496329220096) (nat_lit 56) .leaf) (nat_lit
  5192296858534827628530496329220097) (nat_lit 57) (.node .leaf (nat_lit
  5192296858534827628530496329220112) (nat_lit 57) .leaf)) (nat_lit
  5192296858534827628530496329220113) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496329220128) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329220129) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496329220144) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329220352) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329220608) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329220864) (nat_lit 57) (.node (.node .leaf (nat_lit
  5192296858534827628530496329224192) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496329285632) (nat_lit 57) .leaf))) (nat_lit
  5192296858534827628530496329285648) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329285664) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329285665) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496329285680) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496329285888) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496329285904) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329286144) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496329286400) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496329289728) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329293824) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329351200) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496329351216) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329351440) (nat_lit 58) .leaf)))) (nat_lit
  5192296858534827628530496329351456) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530496329351680) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329351696) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496329351936) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496329355280) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496329355520) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496329355536) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496329359360) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496330268672) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496330268673) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496331317248) (nat_lit 57) (.node (.node .leaf (nat_lit
  5192296858534827628530496597655552) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628530496597655808) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628530496597656064) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628530496597656320) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530496597721856) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530496866091264) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530496866091520) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530496866091776) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530500624187392) (nat_lit 57) .leaf)) (nat_lit
  5192296858534827628530565048696832) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530565048697088) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530565048697344) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530565048697600) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530565048763136) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530565049745408) (nat_lit 58) .leaf))))) (nat_lit
  5192296858534827628530565049745664) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628530565050793984) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530569343664128) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628530633768174080) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530633768174336) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628530633769222400) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628530633769222656) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628530633770270976) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628530638063141120) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628531595840847872) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628531595840847888) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628531595840847904) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628531595840847920) (nat_lit 58) .leaf))) (nat_lit
  5192296858534827628531595840913456) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628531600135815168) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628532695352475680) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628532695352475696) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628532699647442960) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628548088515264512) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628548088515268608) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628548088515272704) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628548088515338240) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088516313088) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628548088517361664) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628565680701317120) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628565680702361600) (nat_lit 58) .leaf)))) (nat_lit
  5192296858534827628565680703406080) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628811971305930752) (nat_lit 57) .leaf) (nat_lit
  5192296858534827628811971305930768) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628811971305930769) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971305930784) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628811971305930785) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305931008) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628811971305931264) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971305996288) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971305996304) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305996320) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971305996321) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305996336) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628811971305996544) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971305996560) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971305996800) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811971305997056) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971306061856) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971306061872) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306062096) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971306062112) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971306062336) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306062352) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306062592) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971306065936) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971306066176) (nat_lit 59) .leaf)))))) (nat_lit
  5192296858534827628811971306066192) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 5192296858534827628811971306979328) (nat_lit 58) .leaf) (nat_lit
  5192296858534827628811971306979345) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628811971308027904) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628811971574366208) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827628811971574366464) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971574366720) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628811971574366976) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971574432256) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971574432512) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971574498048) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628811971842801920) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628811971842802176) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628811971842802432) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628811971842867968) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812040025407488) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827628812040025407744) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628812040025408000) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628812040025408256) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812040025473536) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628812040025473792) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628812040025539328) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812040026456064) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812040026456320) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628812040027504640) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812040293843712) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827628812108744884736) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628812108744884992) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812108744950528) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628812108745933056) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628812108745933312) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628812108746981632) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628812113039851776) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628813070817558528) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  5192296858534827628813070817558544) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070817558560) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070817558576) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628813070817624096) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628813070817624112) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827628813070817689648) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827628813143832002560) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628814170329186336) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827628814170329186352) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827628814170329251888) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628814174624153616) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563491975168) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827628829563492044800) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827628829563492114432) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563493023744) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628829563494072320) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827628829632213549056) (nat_lit 59) .leaf) (nat_lit
  5192296858534827628847155678093312) (nat_lit 59) .leaf))))) (nat_lit
  5192296858534827628847155679072256) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827628847155680116736) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446282641408) (nat_lit 57) (.node .leaf (nat_lit
  5192296858534827629093446282641424) (nat_lit 58) .leaf)) (nat_lit
  5192296858534827629093446282706960) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093446282706976) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446282707200) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093446282707216) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093446282772512) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446282772528) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446282772752) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093446282772768) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446282772992) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629093446282773008) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629093446283689984) (nat_lit 58) .leaf) (nat_lit
  5192296858534827629093446283690000) (nat_lit 58) (.node .leaf (nat_lit
  5192296858534827629093446283755536) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093446551076864) (nat_lit 58) (.node (.node .leaf (nat_lit
  5192296858534827629093446551076880) (nat_lit 58) .leaf) (nat_lit
  5192296858534827629093446551077120) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093446551142656) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093446551142672) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446551142912) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446551208448) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093446551208464) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446551208704) (nat_lit 59) .leaf)))) (nat_lit
  5192296858534827629093446819512576) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629093446819512832) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093446819578368) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093446819578624) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093446819644160) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093515002118400) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093515002183936) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093515002183952) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093515002184192) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093515002249728) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093515002249744) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093515002249984) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093515003166720) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629093515003166736) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629093515003166976) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093515003232512) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093515003232528) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093515004215296) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093515270554112) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093515270619648) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093515270619904) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629093515538989824) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093583721595392) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093583721660928) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629093583721661184) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093583721726720) (nat_lit 59) .leaf))))))) (nat_lit
  5192296858534827629093583722643712) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 5192296858534827629093583722643968) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629093583722709504) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629093583723692288) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629093583990031104) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629094545794269200) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545794269216) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629094545794334736) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629094545794334752) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545794334768) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545794334992) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629094545794400288) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629094545794400304) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629094545794400544) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629094614513745920) (nat_lit 58) .leaf) (nat_lit
  5192296858534827629094614513745936) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629094614513746176) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629094614513811728) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629094687528190208) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095645305896992) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629095645305897008) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629095645305962528) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095645305962544) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629095645306028080) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629095718320341008) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038468751360) (nat_lit 58) .leaf)))) (nat_lit
  5192296858534827629111038468751376) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 5192296858534827629111038468751616) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038468821008) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629111038468821248) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629111038468821264) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629111038469734400) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038469734416) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629111038469799936) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  5192296858534827629111038469799952) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111038470782976) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111107189211136) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629111107189211392) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629111107189276928) (nat_lit 59) .leaf))) (nat_lit
  5192296858534827629111107190259712) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  5192296858534827629111175909736704) (nat_lit 59) .leaf) (nat_lit
  5192296858534827629128630654869504) (nat_lit 59) (.node .leaf (nat_lit
  5192296858534827629128630655848448) (nat_lit 59) .leaf)) (nat_lit
  5192296858534827629128630656827392) (nat_lit 59) (.node (.node .leaf (nat_lit
  5192296858534827629128699376304128) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257060992658440192) (nat_lit 56) .leaf)) (nat_lit
  10384593717069655257060992658440208) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992658440224) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992658440448) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992658440464) (nat_lit 57) (.node (.node .leaf (nat_lit
  10384593717069655257060992658440704) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992658440960) (nat_lit 57) .leaf))))) (nat_lit
  10384593717069655257060992658505760) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 10384593717069655257060992658505776) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992658506000) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257060992658506016) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060992658506240) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257060992658506256) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992658506496) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060992658509840) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992658510080) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992658510096) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992658571568) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257060992658571808) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992658572048) (nat_lit 58) .leaf))) (nat_lit
  10384593717069655257060992658575648) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992658575888) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992658579728) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257060992659488768) (nat_lit 57) .leaf)) (nat_lit
  10384593717069655257060992659489024) (nat_lit 57) (.node (.node .leaf (nat_lit
  10384593717069655257060992660537344) (nat_lit 57) .leaf) (nat_lit
  10384593717069655257060992926875904) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257060992926876160) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  10384593717069655257060992926876416) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257060992926941952) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257061061377917440) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257061061377917696) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257061061377983232) (nat_lit 58) .leaf)))) (nat_lit
  10384593717069655257061061378965760) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257061061378966016) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257061061380014336) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257061065672884480) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257062092170067984) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257062092170068000) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257062092170068016) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257062092170133552) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  10384593717069655257062096465035280) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257078584844488704) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257078584844558336) (nat_lit 58) (.node (.node .leaf (nat_lit
  10384593717069655257078584845533184) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257078584845537280) (nat_lit 58) .leaf))) (nat_lit
  10384593717069655257078584846581760) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257342467635150864) (nat_lit 58) .leaf) (nat_lit
  10384593717069655257342467635151104) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257342467635151120) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257342467635216416) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342467635216656) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467635216672) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342467635216896) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257342467635216912) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467635282224) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467635282464) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342467635282704) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467635286304) (nat_lit 59) .leaf)))))) (nat_lit
  10384593717069655257342467635286544) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 10384593717069655257342467635286560) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467636199440) (nat_lit 58) (.node .leaf (nat_lit
  10384593717069655257342467636199680) (nat_lit 58) .leaf)) (nat_lit
  10384593717069655257342467636265232) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342467636265249) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467903586560) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342467903586576) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257342467903586816) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467903652352) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467903652368) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342467903652608) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342467903718160) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257342468172022272) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257342468172022528) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342468172088064) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342536354628096) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342536354693648) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342536354693888) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342536354759440) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342536355676416) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257342536355676432) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342536355676672) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342536355742208) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257342536355742224) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342536356724992) (nat_lit 59) .leaf)))) (nat_lit
  10384593717069655257342536623063808) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257342605075153664) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257342605075219200) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257342605076201984) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257342609370120704) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257343567146778640) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567146778656) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257343567146778896) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257343567146844192) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567146844208) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343567146844448) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257343567146910000) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257343640161222928) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257344666658406448) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257344666658471984) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257344670953373728) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257360059821264912) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257360059821265152) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257360059821334800) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360059822243840) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257360059822243856) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257360059822244096) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360059822313488) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360059822313728) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257360059822313744) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257360059823292416) (nat_lit 59) .leaf))))) (nat_lit
  10384593717069655257360128542769408) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 10384593717069655257377652008361984) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257377652009340928) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257623942880428576) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257623943148798480) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257623943148864272) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257624011332518432) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257624011599905552) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257624011600888336) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257624011868275456) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257624080051995408) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257624080052978192) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257624080320365312) (nat_lit 59) .leaf))) (nat_lit
  10384593717069655257625042123620656) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  10384593717069655257625042391990560) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257625042392056352) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257625110843097632) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257625110844080416) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257625111111467536) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257625183858524688) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257626141635182640) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257626141635248432) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257626214649626912) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257641534799089952) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257641535066477072) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257641535067455760) (nat_lit 59) .leaf)))) (nat_lit
  10384593717069655257641603518566928) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 10384593717069655257641603519545616) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257641603786932736) (nat_lit 59) (.node .leaf (nat_lit
  10384593717069655257641672239022592) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257642634309669152) (nat_lit 59) (.node (.node .leaf (nat_lit
  10384593717069655257642634310647840) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257642703030124816) (nat_lit 59) .leaf)) (nat_lit
  10384593717069655257642703298630176) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  10384593717069655257659126985138448) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257659126986117136) (nat_lit 59) .leaf) (nat_lit
  10384593717069655257659195705594112) (nat_lit 59) (.node (.node .leaf (nat_lit
  15576890575604482885872964232942368) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885873032685032224) (nat_lit 59) .leaf))) (nat_lit
  15576890575604482885873032953398032) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  15576890575604482885874063476134448) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885874063744500256) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885874136491557408) (nat_lit 59) (.node (.node .leaf (nat_lit
  15576890575604482885890556151603744) (nat_lit 59) .leaf) (nat_lit
  15576890575604482885890556419969552) (nat_lit 59) .leaf)) (nat_lit
  15576890575604482885890624872059408) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  15576890575604482885891655663161632) (nat_lit 59) .leaf) (nat_lit
  15576890575604482886173199896285984) (nat_lit 59) .leaf) (nat_lit
  15576890575604482886173272643343136) (nat_lit 59) (.node (.node .leaf (nat_lit
  15576890575604482886174303434445360) (nat_lit 59) .leaf) (nat_lit
  15576890575604482886190791814947360) (nat_lit 59) .leaf))))))))
theorem hP82 : tP82.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 16383) As82 tP82) =
  true :=
  by decide +kernel
theorem hQ82 : tQ82.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 2290649224) (nat_lit
  84) Et82 tP82 tQ82) = true :=
  by decide +kernel
theorem class82 : PoleClass 3 7 A82 E82 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V82 (nat_lit 84) tP82 tQ82 p l
  :=
  poleClass_of_checks F82 (As := As82) (nz := (nat_lit 16383)) (Es := Es82)
    (Et := Et82) (C := C82) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP82 hQ82 (by decide +kernel)
theorem codes82 : codesOk 3 7 (nat_lit 118) A82 E82 tE82 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 82. -/
def tL82 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17895697) (nat_lit 0) .leaf)
  (nat_lit 17895698) (nat_lit 0) .leaf) (nat_lit 17895699) (nat_lit 0) (.node .leaf (nat_lit
  17895713) (nat_lit 0) .leaf)) (nat_lit 17895953) (nat_lit 1) (.node (.node (.node .leaf (nat_lit
  17895954) (nat_lit 1) .leaf) (nat_lit 17895969) (nat_lit 1) .leaf) (nat_lit 17899793) (nat_lit
  0) (.node .leaf (nat_lit 17899809) (nat_lit 0) .leaf))) (nat_lit 17961233) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 17961249) (nat_lit 0) .leaf) (nat_lit 17965329) (nat_lit 0)
  .leaf) (nat_lit 18944273) (nat_lit 0) (.node .leaf (nat_lit 18944289) (nat_lit 0) .leaf))
  (nat_lit 18944529) (nat_lit 1) (.node (.node .leaf (nat_lit 18948369) (nat_lit 0) .leaf)
  (nat_lit 19009809) (nat_lit 0) (.node .leaf (nat_lit 34672913) (nat_lit 0) .leaf)))) (nat_lit
  34672929) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 34677009) (nat_lit 0)
  .leaf) (nat_lit 34738449) (nat_lit 0) .leaf) (nat_lit 35721489) (nat_lit 0) (.node .leaf
  (nat_lit 286331153) (nat_lit 3) .leaf)) (nat_lit 286331154) (nat_lit 2) (.node (.node .leaf
  (nat_lit 286331169) (nat_lit 2) .leaf) (nat_lit 286331409) (nat_lit 2) (.node .leaf (nat_lit
  286335249) (nat_lit 1) .leaf))) (nat_lit 286335265) (nat_lit 1) (.node (.node (.node (.node
  .leaf (nat_lit 286396689) (nat_lit 1) .leaf) (nat_lit 286396705) (nat_lit 1) .leaf) (nat_lit
  286400785) (nat_lit 1) (.node .leaf (nat_lit 287379729) (nat_lit 1) .leaf)) (nat_lit 287379745)
  (nat_lit 1) (.node (.node .leaf (nat_lit 287383825) (nat_lit 0) .leaf) (nat_lit 287445265)
  (nat_lit 0) (.node .leaf (nat_lit 303108369) (nat_lit 0) .leaf))))) (nat_lit 303108385) (nat_lit
  0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 303112465) (nat_lit 0) .leaf)
  (nat_lit 303173905) (nat_lit 0) .leaf) (nat_lit 304156945) (nat_lit 0) (.node .leaf (nat_lit
  554766609) (nat_lit 3) .leaf)) (nat_lit 554766610) (nat_lit 3) (.node (.node .leaf (nat_lit
  554766625) (nat_lit 3) .leaf) (nat_lit 554766865) (nat_lit 3) (.node .leaf (nat_lit 554770705)
  (nat_lit 3) .leaf))) (nat_lit 554770721) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit
  554832145) (nat_lit 3) .leaf) (nat_lit 554832161) (nat_lit 2) .leaf) (nat_lit 554836241)
  (nat_lit 1) (.node .leaf (nat_lit 555815185) (nat_lit 3) .leaf)) (nat_lit 555815201) (nat_lit 2)
  (.node (.node .leaf (nat_lit 555819281) (nat_lit 1) .leaf) (nat_lit 555880721) (nat_lit 1)
  (.node .leaf (nat_lit 571543825) (nat_lit 3) .leaf)))) (nat_lit 571543841) (nat_lit 2) (.node
  (.node (.node (.node (.node .leaf (nat_lit 571547921) (nat_lit 1) .leaf) (nat_lit 571609361)
  (nat_lit 1) .leaf) (nat_lit 572592401) (nat_lit 1) (.node .leaf (nat_lit 823206161) (nat_lit 3)
  .leaf)) (nat_lit 823206177) (nat_lit 3) (.node (.node .leaf (nat_lit 823267601) (nat_lit 3)
  .leaf) (nat_lit 823267617) (nat_lit 3) (.node .leaf (nat_lit 823271697) (nat_lit 3) .leaf)))
  (nat_lit 824250641) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 824250657) (nat_lit
  3) .leaf) (nat_lit 824254737) (nat_lit 3) .leaf) (nat_lit 824316177) (nat_lit 3) (.node .leaf
  (nat_lit 839979281) (nat_lit 3) .leaf)) (nat_lit 839979297) (nat_lit 3) (.node (.node .leaf
  (nat_lit 839983377) (nat_lit 3) .leaf) (nat_lit 840044817) (nat_lit 3) (.node .leaf (nat_lit
  841027857) (nat_lit 3) .leaf))))))
theorem labs82 : tL82.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V82 (nat_lit 84) tP82 tQ82 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 82 with their checks. -/
noncomputable def cert82 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 118), A82, E82, tE82, tL82, _, class82, codes82, labs82⟩

end QED.FourLoop.SetThree.Num.PoleAll
