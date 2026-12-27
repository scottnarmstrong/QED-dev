/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone47

/-!
# Classes of faces: tables of the pole orders

For the classes 80 to 80 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP80 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16)
  (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf))
  (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit
  34) (nat_lit 2) (.node .leaf (nat_lit 48) (nat_lit 9) .leaf)) (nat_lit 49) (nat_lit 10) (.node
  (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 258)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513)
  (nat_lit 18) (.node .leaf (nat_lit 514) (nat_lit 2) .leaf)) (nat_lit 768) (nat_lit 17) (.node
  (.node .leaf (nat_lit 769) (nat_lit 18) .leaf) (nat_lit 4096) (nat_lit 25) .leaf)) (nat_lit
  4097) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 8192)
  (nat_lit 25) .leaf) (nat_lit 8193) (nat_lit 26) (.node (.node .leaf (nat_lit 65536) (nat_lit 33)
  .leaf) (nat_lit 65537) (nat_lit 2) .leaf)))) (nat_lit 65538) (nat_lit 2) (.node (.node (.node
  (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 65553) (nat_lit 3) (.node .leaf
  (nat_lit 65554) (nat_lit 3) .leaf)) (nat_lit 65568) (nat_lit 10) (.node (.node .leaf (nat_lit
  65569) (nat_lit 11) .leaf) (nat_lit 65570) (nat_lit 3) .leaf)) (nat_lit 65584) (nat_lit 10)
  (.node (.node (.node .leaf (nat_lit 65585) (nat_lit 11) .leaf) (nat_lit 65792) (nat_lit 18)
  (.node .leaf (nat_lit 65793) (nat_lit 3) .leaf)) (nat_lit 65794) (nat_lit 3) (.node (.node .leaf
  (nat_lit 66048) (nat_lit 18) .leaf) (nat_lit 66049) (nat_lit 19) .leaf))) (nat_lit 66050)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 66304) (nat_lit 18) .leaf) (nat_lit
  66305) (nat_lit 19) (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf)) (nat_lit 69633) (nat_lit
  3) (.node (.node .leaf (nat_lit 69634) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit 26) .leaf))
  (nat_lit 73729) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf)
  (nat_lit 131073) (nat_lit 34) .leaf) (nat_lit 131088) (nat_lit 34) (.node (.node .leaf (nat_lit
  131089) (nat_lit 35) .leaf) (nat_lit 131090) (nat_lit 3) .leaf))))) (nat_lit 131104) (nat_lit
  10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 131105) (nat_lit 11) .leaf)
  (nat_lit 131106) (nat_lit 3) (.node .leaf (nat_lit 131120) (nat_lit 10) .leaf)) (nat_lit 131121)
  (nat_lit 11) (.node (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf) (nat_lit 131329) (nat_lit
  35) .leaf)) (nat_lit 131330) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 131344) (nat_lit
  34) .leaf) (nat_lit 131345) (nat_lit 35) (.node .leaf (nat_lit 131346) (nat_lit 3) .leaf))
  (nat_lit 131584) (nat_lit 18) (.node (.node .leaf (nat_lit 131585) (nat_lit 19) .leaf) (nat_lit
  131586) (nat_lit 3) .leaf))) (nat_lit 131840) (nat_lit 18) (.node (.node (.node (.node .leaf
  (nat_lit 131841) (nat_lit 19) .leaf) (nat_lit 135168) (nat_lit 34) (.node .leaf (nat_lit 135169)
  (nat_lit 35) .leaf)) (nat_lit 135170) (nat_lit 3) (.node (.node .leaf (nat_lit 139264) (nat_lit
  26) .leaf) (nat_lit 139265) (nat_lit 27) .leaf)) (nat_lit 1048576) (nat_lit 41) (.node (.node
  (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 33554432) (nat_lit 49) .leaf)
  (nat_lit 268435456) (nat_lit 57) (.node (.node .leaf (nat_lit 268435472) (nat_lit 10) .leaf)
  (nat_lit 268435488) (nat_lit 10) .leaf)))) (nat_lit 268435504) (nat_lit 10) (.node (.node (.node
  (.node (.node .leaf (nat_lit 269484032) (nat_lit 42) .leaf) (nat_lit 285212672) (nat_lit 50)
  (.node .leaf (nat_lit 301989888) (nat_lit 50) .leaf)) (nat_lit 4294967296) (nat_lit 65) (.node
  (.node .leaf (nat_lit 8589934592) (nat_lit 65) .leaf) (nat_lit 68719476736) (nat_lit 73) .leaf))
  (nat_lit 68719476992) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 68719477248) (nat_lit 18)
  .leaf) (nat_lit 68719477504) (nat_lit 18) (.node .leaf (nat_lit 68719477505) (nat_lit 18)
  .leaf)) (nat_lit 68719543040) (nat_lit 18) (.node (.node .leaf (nat_lit 68719543041) (nat_lit
  19) .leaf) (nat_lit 68720525312) (nat_lit 42) .leaf))) (nat_lit 73014444032) (nat_lit 66) (.node
  (.node (.node (.node .leaf (nat_lit 77309411328) (nat_lit 66) .leaf) (nat_lit 137438953472)
  (nat_lit 73) (.node .leaf (nat_lit 137438953728) (nat_lit 74) .leaf)) (nat_lit 137438953984)
  (nat_lit 18) (.node (.node .leaf (nat_lit 137438954240) (nat_lit 18) .leaf) (nat_lit
  137440002048) (nat_lit 74) .leaf)) (nat_lit 141733920768) (nat_lit 74) (.node (.node (.node
  .leaf (nat_lit 141733921024) (nat_lit 74) .leaf) (nat_lit 146028888064) (nat_lit 66) .leaf)
  (nat_lit 1099511627776) (nat_lit 81) (.node (.node .leaf (nat_lit 17592186044416) (nat_lit 89)
  .leaf) (nat_lit 17592186044432) (nat_lit 10) .leaf)))))) (nat_lit 17592186044448) (nat_lit 10)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17592186044464) (nat_lit 10)
  .leaf) (nat_lit 17592186044465) (nat_lit 10) (.node .leaf (nat_lit 17592186110000) (nat_lit 10)
  .leaf)) (nat_lit 17592186110001) (nat_lit 11) (.node (.node .leaf (nat_lit 17596481011712)
  (nat_lit 66) .leaf) (nat_lit 17600775979008) (nat_lit 66) .leaf)) (nat_lit 18691697672192)
  (nat_lit 82) (.node (.node (.node .leaf (nat_lit 35184372088832) (nat_lit 89) .leaf) (nat_lit
  35184372088848) (nat_lit 90) (.node .leaf (nat_lit 35184372088864) (nat_lit 10) .leaf)) (nat_lit
  35184372088880) (nat_lit 10) (.node (.node .leaf (nat_lit 35188667056128) (nat_lit 90) .leaf)
  (nat_lit 35188667056144) (nat_lit 90) .leaf))) (nat_lit 35192962023424) (nat_lit 66) (.node
  (.node (.node (.node .leaf (nat_lit 36283883716608) (nat_lit 90) .leaf) (nat_lit
  281474976710656) (nat_lit 97) (.node .leaf (nat_lit 281474976710912) (nat_lit 18) .leaf))
  (nat_lit 281474976711168) (nat_lit 18) (.node (.node .leaf (nat_lit 281474976711424) (nat_lit
  18) .leaf) (nat_lit 281474976711425) (nat_lit 18) .leaf)) (nat_lit 281474976776960) (nat_lit 18)
  (.node (.node (.node .leaf (nat_lit 281474976776961) (nat_lit 19) .leaf) (nat_lit
  281474993487872) (nat_lit 50) .leaf) (nat_lit 281475010265088) (nat_lit 50) (.node (.node .leaf
  (nat_lit 282574488338432) (nat_lit 82) .leaf) (nat_lit 562949953421312) (nat_lit 97) .leaf))))
  (nat_lit 562949953421568) (nat_lit 98) (.node (.node (.node (.node (.node .leaf (nat_lit
  562949953421824) (nat_lit 18) .leaf) (nat_lit 562949953422080) (nat_lit 18) (.node .leaf
  (nat_lit 562949970198528) (nat_lit 98) .leaf)) (nat_lit 562949970198784) (nat_lit 98) (.node
  (.node .leaf (nat_lit 562949986975744) (nat_lit 50) .leaf) (nat_lit 564049465049088) (nat_lit
  98) .leaf)) (nat_lit 4503599627370496) (nat_lit 105) (.node (.node (.node .leaf (nat_lit
  4503599627374592) (nat_lit 26) .leaf) (nat_lit 4503599627378688) (nat_lit 26) (.node .leaf
  (nat_lit 4503599627378689) (nat_lit 26) .leaf)) (nat_lit 4503599627444224) (nat_lit 26) (.node
  (.node .leaf (nat_lit 4503599627444225) (nat_lit 27) .leaf) (nat_lit 4503599644147712) (nat_lit
  50) .leaf))) (nat_lit 4503599660924928) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  4503603922337792) (nat_lit 66) .leaf) (nat_lit 4503608217305088) (nat_lit 66) (.node .leaf
  (nat_lit 9007199254740992) (nat_lit 105) .leaf)) (nat_lit 9007199254745088) (nat_lit 106) (.node
  (.node .leaf (nat_lit 9007199254749184) (nat_lit 26) .leaf) (nat_lit 9007199271518208) (nat_lit
  106) .leaf)) (nat_lit 9007199288295424) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  9007203549708288) (nat_lit 106) .leaf) (nat_lit 9007207844675584) (nat_lit 66) .leaf) (nat_lit
  72057594037927936) (nat_lit 113) (.node (.node .leaf (nat_lit 72057594037927952) (nat_lit 10)
  .leaf) (nat_lit 72057594037927968) (nat_lit 10) .leaf))))) (nat_lit 72057594037927984) (nat_lit
  10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 72057594037928192) (nat_lit 18)
  .leaf) (nat_lit 72057594037928448) (nat_lit 18) (.node .leaf (nat_lit 72057594037928704)
  (nat_lit 18) .leaf)) (nat_lit 72057594037993472) (nat_lit 34) (.node (.node .leaf (nat_lit
  72057594037993488) (nat_lit 11) .leaf) (nat_lit 72057594037993504) (nat_lit 11) .leaf)) (nat_lit
  72057594037993520) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 72057594037993728) (nat_lit
  19) .leaf) (nat_lit 72057594037993984) (nat_lit 19) (.node .leaf (nat_lit 72057594037994240)
  (nat_lit 19) .leaf)) (nat_lit 72057594038059008) (nat_lit 34) (.node (.node .leaf (nat_lit
  72057594038059009) (nat_lit 34) .leaf) (nat_lit 72057594038059024) (nat_lit 35) .leaf)))
  (nat_lit 72057594038059025) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  72057594038059026) (nat_lit 3) .leaf) (nat_lit 72057594038059040) (nat_lit 11) (.node .leaf
  (nat_lit 72057594038059041) (nat_lit 11) .leaf)) (nat_lit 72057594038059042) (nat_lit 3) (.node
  (.node .leaf (nat_lit 72057594038059056) (nat_lit 11) .leaf) (nat_lit 72057594038059057)
  (nat_lit 11) .leaf)) (nat_lit 72057594038059264) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 72057594038059265) (nat_lit 35) .leaf) (nat_lit 72057594038059266) (nat_lit 3) .leaf)
  (nat_lit 72057594038059280) (nat_lit 35) (.node (.node .leaf (nat_lit 72057594038059281)
  (nat_lit 35) .leaf) (nat_lit 72057594038059282) (nat_lit 3) .leaf)))) (nat_lit
  72057594038059520) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  72057594038059521) (nat_lit 19) .leaf) (nat_lit 72057594038059522) (nat_lit 3) (.node .leaf
  (nat_lit 72057594038059776) (nat_lit 19) .leaf)) (nat_lit 72057594038059777) (nat_lit 19) (.node
  (.node .leaf (nat_lit 72057594038063104) (nat_lit 34) .leaf) (nat_lit 72057594038063105)
  (nat_lit 35) .leaf)) (nat_lit 72057594038063106) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  72057594054705152) (nat_lit 50) .leaf) (nat_lit 72057594071482368) (nat_lit 50) .leaf) (nat_lit
  72057594306363392) (nat_lit 58) (.node (.node .leaf (nat_lit 72057594306363408) (nat_lit 11)
  .leaf) (nat_lit 72057594306363424) (nat_lit 11) .leaf))) (nat_lit 72057594306363440) (nat_lit
  11) (.node (.node (.node (.node .leaf (nat_lit 72057594306428960) (nat_lit 11) .leaf) (nat_lit
  72057594306428976) (nat_lit 11) (.node .leaf (nat_lit 72057594323140608) (nat_lit 51) .leaf))
  (nat_lit 72057594339917824) (nat_lit 51) (.node (.node .leaf (nat_lit 72057598332895232)
  (nat_lit 66) .leaf) (nat_lit 72057602627862528) (nat_lit 66) .leaf)) (nat_lit 72057662757404672)
  (nat_lit 74) (.node (.node (.node .leaf (nat_lit 72057662757404928) (nat_lit 19) .leaf) (nat_lit
  72057662757405184) (nat_lit 19) .leaf) (nat_lit 72057662757405440) (nat_lit 19) (.node (.node
  .leaf (nat_lit 72057662757470720) (nat_lit 19) .leaf) (nat_lit 72057662757470976) (nat_lit 19)
  .leaf))))))) (nat_lit 72057662757536512) (nat_lit 19) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 72057662757536513) (nat_lit 19) .leaf) (nat_lit 72057663026888704)
  (nat_lit 43) (.node .leaf (nat_lit 72057667052371968) (nat_lit 67) .leaf)) (nat_lit
  72057671347339264) (nat_lit 67) (.node (.node .leaf (nat_lit 72057731476881408) (nat_lit 74)
  .leaf) (nat_lit 72057731476881664) (nat_lit 75) .leaf)) (nat_lit 72057731476881920) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 72057731476882176) (nat_lit 19) .leaf) (nat_lit
  72057731476947712) (nat_lit 19) (.node .leaf (nat_lit 72057731477929984) (nat_lit 74) .leaf))
  (nat_lit 72057735771848704) (nat_lit 75) (.node (.node .leaf (nat_lit 72057735771848960)
  (nat_lit 75) .leaf) (nat_lit 72057740066816000) (nat_lit 67) .leaf))) (nat_lit
  72075186223972352) (nat_lit 90) (.node (.node (.node (.node .leaf (nat_lit 72075186223972368)
  (nat_lit 11) .leaf) (nat_lit 72075186223972384) (nat_lit 11) (.node .leaf (nat_lit
  72075186223972400) (nat_lit 11) .leaf)) (nat_lit 72075186224037920) (nat_lit 11) (.node (.node
  .leaf (nat_lit 72075186224037936) (nat_lit 11) .leaf) (nat_lit 72075186224103472) (nat_lit 11)
  .leaf)) (nat_lit 72075186224103473) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  72075186492407856) (nat_lit 11) .leaf) (nat_lit 72075190518939648) (nat_lit 67) .leaf) (nat_lit
  72075194813906944) (nat_lit 67) (.node (.node .leaf (nat_lit 72075263533383680) (nat_lit 67)
  .leaf) (nat_lit 72092778410016768) (nat_lit 90) .leaf)))) (nat_lit 72092778410016784) (nat_lit
  91) (.node (.node (.node (.node (.node .leaf (nat_lit 72092778410016800) (nat_lit 11) .leaf)
  (nat_lit 72092778410016816) (nat_lit 11) (.node .leaf (nat_lit 72092778410082352) (nat_lit 11)
  .leaf)) (nat_lit 72092782704984064) (nat_lit 91) (.node (.node .leaf (nat_lit 72092782704984080)
  (nat_lit 91) .leaf) (nat_lit 72092786999951360) (nat_lit 67) .leaf)) (nat_lit 72093877921644544)
  (nat_lit 90) (.node (.node (.node .leaf (nat_lit 72339069014638592) (nat_lit 98) .leaf) (nat_lit
  72339069014638848) (nat_lit 19) (.node .leaf (nat_lit 72339069014639104) (nat_lit 19) .leaf))
  (nat_lit 72339069014639360) (nat_lit 19) (.node (.node .leaf (nat_lit 72339069014704640)
  (nat_lit 19) .leaf) (nat_lit 72339069014704896) (nat_lit 19) .leaf))) (nat_lit
  72339069014770432) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 72339069014770433)
  (nat_lit 19) .leaf) (nat_lit 72339069031415808) (nat_lit 51) (.node .leaf (nat_lit
  72339069048193024) (nat_lit 51) .leaf)) (nat_lit 72339069316628480) (nat_lit 51) (.node (.node
  .leaf (nat_lit 72339137734116096) (nat_lit 19) .leaf) (nat_lit 72357760712310784) (nat_lit 83)
  .leaf)) (nat_lit 72620543991349248) (nat_lit 98) (.node (.node (.node .leaf (nat_lit
  72620543991349504) (nat_lit 99) .leaf) (nat_lit 72620543991349760) (nat_lit 19) .leaf) (nat_lit
  72620543991350016) (nat_lit 19) (.node (.node .leaf (nat_lit 72620543991415552) (nat_lit 19)
  .leaf) (nat_lit 72620544008126464) (nat_lit 99) .leaf))))) (nat_lit 72620544008126720) (nat_lit
  99) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 72620544024903680) (nat_lit 51)
  .leaf) (nat_lit 72621643502977024) (nat_lit 98) (.node .leaf (nat_lit 76561193665298432)
  (nat_lit 106) .leaf)) (nat_lit 76561193665368064) (nat_lit 27) (.node (.node .leaf (nat_lit
  76561193665437696) (nat_lit 27) .leaf) (nat_lit 76561193665437697) (nat_lit 27) .leaf)) (nat_lit
  76561193682075648) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 76561193698852864) (nat_lit
  51) .leaf) (nat_lit 76561193967288320) (nat_lit 51) (.node .leaf (nat_lit 76561197960265728)
  (nat_lit 67) .leaf)) (nat_lit 76561202255233024) (nat_lit 67) (.node (.node .leaf (nat_lit
  76561270974709760) (nat_lit 67) .leaf) (nat_lit 76578794441277440) (nat_lit 67) .leaf)))
  (nat_lit 76842668675563520) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  81064793292668928) (nat_lit 106) .leaf) (nat_lit 81064793292673024) (nat_lit 106) (.node .leaf
  (nat_lit 81064793292742656) (nat_lit 27) .leaf)) (nat_lit 81064793309446144) (nat_lit 107)
  (.node (.node .leaf (nat_lit 81064793326223360) (nat_lit 51) .leaf) (nat_lit 81064797587636224)
  (nat_lit 107) .leaf)) (nat_lit 81064801882603520) (nat_lit 67) (.node (.node (.node .leaf
  (nat_lit 144115188075855872) (nat_lit 113) .leaf) (nat_lit 144115188075855888) (nat_lit 114)
  .leaf) (nat_lit 144115188075855904) (nat_lit 10) (.node (.node .leaf (nat_lit
  144115188075856128) (nat_lit 114) .leaf) (nat_lit 144115188075856384) (nat_lit 18) .leaf))))
  (nat_lit 144115188075921408) (nat_lit 114) (.node (.node (.node (.node (.node .leaf (nat_lit
  144115188075921424) (nat_lit 115) .leaf) (nat_lit 144115188075921440) (nat_lit 11) (.node .leaf
  (nat_lit 144115188075921664) (nat_lit 115) .leaf)) (nat_lit 144115188075921920) (nat_lit 19)
  (.node (.node .leaf (nat_lit 144115188075986944) (nat_lit 34) .leaf) (nat_lit
  144115188075986960) (nat_lit 35) .leaf)) (nat_lit 144115188075986976) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 144115188075986992) (nat_lit 11) .leaf) (nat_lit 144115188075987200)
  (nat_lit 35) .leaf) (nat_lit 144115188075987216) (nat_lit 35) (.node (.node .leaf (nat_lit
  144115188075987456) (nat_lit 19) .leaf) (nat_lit 144115188075987712) (nat_lit 19) .leaf)))
  (nat_lit 144115188092633088) (nat_lit 114) (.node (.node (.node (.node .leaf (nat_lit
  144115188344291328) (nat_lit 114) .leaf) (nat_lit 144115188344291344) (nat_lit 115) (.node .leaf
  (nat_lit 144115188344291360) (nat_lit 11) .leaf)) (nat_lit 144115188344356880) (nat_lit 115)
  (.node (.node .leaf (nat_lit 144115188344356896) (nat_lit 11) .leaf) (nat_lit
  144115188344356912) (nat_lit 11) .leaf)) (nat_lit 144115188344422432) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 144115188344422448) (nat_lit 11) .leaf) (nat_lit 144115188361068544)
  (nat_lit 115) .leaf) (nat_lit 144115188377845760) (nat_lit 51) (.node (.node .leaf (nat_lit
  144115192370823168) (nat_lit 114) .leaf) (nat_lit 144115256795332608) (nat_lit 114) .leaf))))))
  (nat_lit 144115256795332864) (nat_lit 115) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 144115256795333120) (nat_lit 19) .leaf) (nat_lit 144115256795398400) (nat_lit
  115) (.node .leaf (nat_lit 144115256795398656) (nat_lit 19) .leaf)) (nat_lit 144115256795398912)
  (nat_lit 19) (.node (.node .leaf (nat_lit 144115256795464192) (nat_lit 19) .leaf) (nat_lit
  144115256795464448) (nat_lit 19) .leaf)) (nat_lit 144115257063768064) (nat_lit 114) (.node
  (.node (.node .leaf (nat_lit 144115261090299904) (nat_lit 115) .leaf) (nat_lit
  144115265385267200) (nat_lit 67) (.node .leaf (nat_lit 144115325514809344) (nat_lit 74) .leaf))
  (nat_lit 144115325514809600) (nat_lit 75) (.node (.node .leaf (nat_lit 144115325514809856)
  (nat_lit 19) .leaf) (nat_lit 144115325514810112) (nat_lit 19) .leaf))) (nat_lit
  144115325514875392) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 144115325514875648)
  (nat_lit 19) .leaf) (nat_lit 144115325514941184) (nat_lit 19) (.node .leaf (nat_lit
  144115325784293376) (nat_lit 75) .leaf)) (nat_lit 144115329809776640) (nat_lit 75) (.node (.node
  .leaf (nat_lit 144115329809776896) (nat_lit 75) .leaf) (nat_lit 144115334104743936) (nat_lit 67)
  .leaf)) (nat_lit 144132780261900288) (nat_lit 114) (.node (.node (.node .leaf (nat_lit
  144132780261900304) (nat_lit 115) .leaf) (nat_lit 144132780261900320) (nat_lit 11) .leaf)
  (nat_lit 144132780261965840) (nat_lit 115) (.node (.node .leaf (nat_lit 144132780261965856)
  (nat_lit 11) .leaf) (nat_lit 144132780261965872) (nat_lit 11) .leaf)))) (nat_lit
  144132780262031392) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  144132780262031408) (nat_lit 11) .leaf) (nat_lit 144132780530335776) (nat_lit 11) (.node .leaf
  (nat_lit 144132780530335792) (nat_lit 11) .leaf)) (nat_lit 144132784556867584) (nat_lit 115)
  (.node (.node .leaf (nat_lit 144132788851834880) (nat_lit 67) .leaf) (nat_lit
  144132853276344320) (nat_lit 115) .leaf)) (nat_lit 144132857571311616) (nat_lit 67) (.node
  (.node (.node .leaf (nat_lit 144132926290788352) (nat_lit 67) .leaf) (nat_lit
  144150372447944704) (nat_lit 90) (.node .leaf (nat_lit 144150372447944720) (nat_lit 91) .leaf))
  (nat_lit 144150372447944736) (nat_lit 11) (.node (.node .leaf (nat_lit 144150372447944752)
  (nat_lit 11) .leaf) (nat_lit 144150372448010272) (nat_lit 11) .leaf))) (nat_lit
  144150372448010288) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 144150372448075824)
  (nat_lit 11) .leaf) (nat_lit 144150372716380208) (nat_lit 11) (.node .leaf (nat_lit
  144150376742912000) (nat_lit 91) .leaf)) (nat_lit 144150376742912016) (nat_lit 91) (.node (.node
  .leaf (nat_lit 144150381037879296) (nat_lit 67) .leaf) (nat_lit 144150449757356032) (nat_lit 67)
  .leaf)) (nat_lit 144396663052566528) (nat_lit 114) (.node (.node (.node .leaf (nat_lit
  144396663052566784) (nat_lit 115) .leaf) (nat_lit 144396663052567040) (nat_lit 19) .leaf)
  (nat_lit 144396663052632320) (nat_lit 115) (.node (.node .leaf (nat_lit 144396663052632576)
  (nat_lit 19) .leaf) (nat_lit 144396663052632832) (nat_lit 19) .leaf))))) (nat_lit
  144396663052698112) (nat_lit 19) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  144396663052698368) (nat_lit 19) .leaf) (nat_lit 144396663069343744) (nat_lit 115) (.node .leaf
  (nat_lit 144396663086120960) (nat_lit 51) .leaf)) (nat_lit 144396663337779200) (nat_lit 115)
  (.node (.node .leaf (nat_lit 144396663354556416) (nat_lit 51) .leaf) (nat_lit
  144396731772043776) (nat_lit 19) .leaf)) (nat_lit 144396731772044032) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 144396800491520768) (nat_lit 19) .leaf) (nat_lit 144414255238610944)
  (nat_lit 114) (.node .leaf (nat_lit 144432946936283136) (nat_lit 91) .leaf)) (nat_lit
  144678138029277184) (nat_lit 98) (.node (.node .leaf (nat_lit 144678138029277440) (nat_lit 99)
  .leaf) (nat_lit 144678138029277696) (nat_lit 19) .leaf))) (nat_lit 144678138029277952) (nat_lit
  19) (.node (.node (.node (.node .leaf (nat_lit 144678138029343232) (nat_lit 19) .leaf) (nat_lit
  144678138029343488) (nat_lit 19) (.node .leaf (nat_lit 144678138029409024) (nat_lit 19) .leaf))
  (nat_lit 144678138046054400) (nat_lit 99) (.node (.node .leaf (nat_lit 144678138046054656)
  (nat_lit 99) .leaf) (nat_lit 144678138062831616) (nat_lit 51) .leaf)) (nat_lit
  144678138331267072) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 144678206748754688)
  (nat_lit 19) .leaf) (nat_lit 144696829726949376) (nat_lit 99) .leaf) (nat_lit
  148618787703226368) (nat_lit 114) (.node (.node .leaf (nat_lit 148618787703291904) (nat_lit 114)
  .leaf) (nat_lit 148618787703361536) (nat_lit 35) .leaf)))) (nat_lit 148618787720003584) (nat_lit
  115) (.node (.node (.node (.node (.node .leaf (nat_lit 148618787736780800) (nat_lit 51) .leaf)
  (nat_lit 148618787988439040) (nat_lit 115) (.node .leaf (nat_lit 148618788005216256) (nat_lit
  51) .leaf)) (nat_lit 148618791998193664) (nat_lit 115) (.node (.node .leaf (nat_lit
  148618796293160960) (nat_lit 67) .leaf) (nat_lit 148618860717670400) (nat_lit 115) .leaf))
  (nat_lit 148618865012637696) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  148618933732114432) (nat_lit 67) .leaf) (nat_lit 148636384184238080) (nat_lit 115) .leaf)
  (nat_lit 148636388479205376) (nat_lit 67) (.node (.node .leaf (nat_lit 148653980665249792)
  (nat_lit 67) .leaf) (nat_lit 148900262696714240) (nat_lit 115) .leaf))) (nat_lit
  148900262713491456) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 149181737690202112)
  (nat_lit 51) .leaf) (nat_lit 153122387330596864) (nat_lit 106) (.node .leaf (nat_lit
  153122387330666496) (nat_lit 107) .leaf)) (nat_lit 153122387330736128) (nat_lit 27) (.node
  (.node .leaf (nat_lit 153122387347374080) (nat_lit 107) .leaf) (nat_lit 153122387364151296)
  (nat_lit 51) .leaf)) (nat_lit 153122387632586752) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 153122391625564160) (nat_lit 107) .leaf) (nat_lit 153122395920531456) (nat_lit 67)
  .leaf) (nat_lit 153122464640008192) (nat_lit 67) (.node (.node .leaf (nat_lit
  153139988106575872) (nat_lit 67) .leaf) (nat_lit 153403862340861952) (nat_lit 51) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ80 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit
  1329227995784915872903807060280344576) (nat_lit 56) .leaf) (nat_lit
  1329227995784915872903807060280344577) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060280344592) (nat_lit 57) (.node (.node .leaf (nat_lit
  1329227995784915872903807060280344593) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280344608) (nat_lit 57) .leaf)) (nat_lit
  1329227995784915872903807060280344609) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280344624) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060280344625) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280344832) (nat_lit 57) (.node .leaf (nat_lit
  1329227995784915872903807060280344833) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872903807060280345088) (nat_lit 57) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280345089) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280345344) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060280345345) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060280348672) (nat_lit 57) .leaf)) (nat_lit
  1329227995784915872903807060280348673) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280410112) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060280410113) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280410128) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060280410129) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872903807060280410130) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872903807060280410144) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280410145) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280410146) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060280410160) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903807060280410161) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280410368) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280410369) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280410370) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060280410384) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872903807060280410385) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280410386) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280410624) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280410625) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060280410626) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872903807060280410880) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280410881) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280414208) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280414209) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060280414210) (nat_lit 59) .leaf))))) (nat_lit
  1329227995784915872903807060280418304) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915872903807060280418305) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280475680) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280475681) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060280475696) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903807060280475697) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280475920) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280475921) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280475936) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060280475937) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872903807060280475938) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280476160) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280476161) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280476176) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060280476177) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872903807060280476178) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280476416) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280476417) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280479760) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060280479761) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872903807060280480000) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872903807060280480001) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280480017) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280480018) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060280483840) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903807060280483841) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060297121792) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060313899008) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060548780032) (nat_lit 57) (.node .leaf (nat_lit
  1329227995784915872903807060548780048) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872903807060548780064) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060548780080) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060549828608) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060565557248) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060565557264) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903807060582334464) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807064575311872) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807068870279168) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807128999821312) (nat_lit 57) (.node .leaf (nat_lit
  1329227995784915872903807128999821568) (nat_lit 58) .leaf)))))) (nat_lit
  1329227995784915872903807128999821824) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1329227995784915872903807128999822080) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807128999822081) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807128999887616) (nat_lit 58) (.node (.node .leaf (nat_lit
  1329227995784915872903807128999887617) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807129000869888) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903807133294788608) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807133294788864) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807137589755904) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807197719298560) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807197719298816) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872903807197720346880) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807202014265600) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807202014265856) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807206309232896) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903808159791972352) (nat_lit 57) .leaf)) (nat_lit
  1329227995784915872903824652466388992) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903824652466389008) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903824652466389024) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903824652466389040) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903824652466389041) (nat_lit 58) .leaf)))) (nat_lit
  1329227995784915872903824652466454576) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872903824652466454577) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903824656761356288) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903824656761356304) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903824661056323584) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903825751978016768) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903842244652433440) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903842244652433456) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903842248947400720) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903842248947400736) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872903842253242368016) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903843344164061200) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904088535257055232) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872904088535257055488) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872904088535257055744) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872904088535257056000) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872904088535257056001) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904088535257121536) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904088535257121537) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872904088535273832448) (nat_lit 58) .leaf))))) (nat_lit
  1329227995784915872904088535273832704) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915872904088535290609664) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904089634768683008) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904370010233766400) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872904370010233766656) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872904370010250543360) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872904370010250543616) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904370010267320576) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904371109745393920) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872908310659907715072) (nat_lit 57) .leaf))) (nat_lit
  1329227995784915872908310659907719168) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872908310659907723264) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872908310659907723265) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872908310659907788800) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872908310659907788801) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872908310659924492288) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872908310659941269504) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872908310664202682368) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872908310668497649664) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872912814259535093760) (nat_lit 58) .leaf)))) (nat_lit
  1329227995784915872912814259551866880) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872912814259568640000) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872912814263830056960) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872912814263846830080) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872912814268125020160) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872975864654318272512) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654318272528) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864654318272544) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864654318272768) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872975864654318273024) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872975864654318338048) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654318338064) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318338080) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318338096) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654318338304) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864654318338320) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654318338560) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318338816) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318403616) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654318403617) (nat_lit 59) .leaf))))))) (nat_lit
  1329227995784915872975864654318403632) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 1329227995784915872975864654318403633) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318403856) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318403857) (nat_lit 59) (.node (.node .leaf (nat_lit
  1329227995784915872975864654318403872) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318403873) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864654318403874) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654318404096) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318404097) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318404112) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654318404113) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872975864654318404114) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654318404352) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318404353) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318407696) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654318407697) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864654318407936) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654318407937) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318407952) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318407953) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654318407954) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872975864654335049728) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872975864654351826944) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864654586707968) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864654586707984) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654586708000) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864654586708016) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654586773536) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654586773552) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654603485184) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654603485200) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872975864654620262400) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864658613239808) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864662908207104) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864723037749248) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872975864723037749504) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864723037749760) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864723037750016) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864723037815296) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864723037815552) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864723037881088) (nat_lit 59) .leaf))))) (nat_lit
  1329227995784915872975864723037881089) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915872975864723307233280) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864727332716544) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864727332716800) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864731627683840) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864791757226496) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864791757226752) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864791757292288) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864791758274816) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864796052193536) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872975864796052193792) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864800347160832) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882246504316928) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975882246504316944) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975882246504316960) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975882246504316976) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975882246504382496) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882246504382512) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882246504448048) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975882246504448049) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872975882246772752432) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872975882250799284224) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882250799284240) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882255094251520) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975882323813728256) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975899838690361376) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975899838690361392) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975899838690426928) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975899842985328656) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975899842985328672) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872975899847280295952) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872975900938201989136) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976146129294983168) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872976146129294983424) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872976146129294983680) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872976146129294983936) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872976146129295049216) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976146129295049472) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976146129295115008) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872976146129295115009) (nat_lit 59) .leaf)))))) (nat_lit
  1329227995784915872976146129311760384) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1329227995784915872976146129311760640) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976146129328537600) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976146129596973056) (nat_lit 59) (.node (.node .leaf (nat_lit
  1329227995784915872976146198014460672) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976164820992655360) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872976427604271694336) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872976427604271694592) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976427604271760128) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976427604288471296) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872976427604288471552) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872976427604305248512) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872976428703783321856) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872980368253945643008) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872980368253945712640) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872980368253945782272) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872980368253945782273) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872980368253962420224) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872980368253979197440) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872980368254247632896) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872980368258240610304) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872980368262535577600) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872980368331255054336) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872980385854721622016) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872980649728955908096) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872984871853573087232) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872984871853589794816) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872984871853606567936) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872984871857867984896) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872984871857884758016) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872984871862162948096) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873047922248356200448) (nat_lit 57) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922248356266000) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248356266240) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248356266256) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922248356331552) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047922248356331792) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922248356331808) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248356332032) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248356332048) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922248624635920) (nat_lit 59) .leaf))))) (nat_lit
  1329227995784915873047922248624701456) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915873047922248624701472) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248624701712) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248624767008) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922248624767024) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047922248624767264) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922248641413120) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248641413136) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248641478672) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922317075677440) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873047922317075742976) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922317075742992) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922317075743232) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922317075808768) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922317075808784) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047922317075809024) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922317344112640) (nat_lit 58) .leaf) (nat_lit
  1329227995784915873047922317344112656) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922317344112896) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922317344178448) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915873047922321370644480) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915873047922321370644736) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922321370710272) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922385795154432) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922385795219968) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047922385795220224) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922385795285760) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922386064638208) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922390090121472) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922390090121728) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873047922390090187264) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922394385088768) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939840542244880) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939840542310416) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047939840542310432) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047939840542310672) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047939840542375968) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939840542375984) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939840542376224) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047939840810680352) (nat_lit 59) .leaf)))))))) (nat_lit
  1329227995784915873047939840810745888) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 1329227995784915873047939840810745904) (nat_lit 59) .leaf)
  (nat_lit 1329227995784915873047939844837212160) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939844837212176) (nat_lit 59) (.node (.node .leaf (nat_lit
  1329227995784915873047939844837277712) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939913556688912) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047939913556689152) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047939913556754704) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939917851656192) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939986571133184) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047957432728289312) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873047957432728354848) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873047957432728354864) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047957432728420400) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047957432996724784) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047957437023256592) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047957437023256608) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047957437023322144) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047957441318223888) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047957510037700624) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048203723332911360) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915873048203723332976896) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915873048203723332976912) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203723332977152) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203723333042688) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048203723333042704) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873048203723333042944) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873048203723349688320) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203723349688576) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203723349754112) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048203723618123792) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873048203723618124032) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873048203723618189584) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203723634900992) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203792052388352) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048203792052453888) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873048203792052454144) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873048203860771865344) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048221315518955520) (nat_lit 58) .leaf) (nat_lit
  1329227995784915873048221315518955536) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048221315518955776) (nat_lit 59) .leaf))))) (nat_lit
  1329227995784915873048221315519021328) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915873048240007216627728) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048485198309622272) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048485198309687808) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048485198309688064) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873048485198309753600) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873048485198326399232) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048485198326399488) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048485198326465024) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048485198343176448) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873048485198611611904) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873048485267029099264) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048503890007294208) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425847983636480) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915873052425847983636496) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873052425847983636736) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873052425847983706128) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425847983706368) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425847983706384) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052425848000348160) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915873052425848000413696) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915873052425848268783616) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425848268783632) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425848268849168) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052425848285560832) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873052425852278538240) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873052425852278603776) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425920998014976) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425920998015232) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052425920998080768) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873052425925292982272) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873052425994012459264) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052443444464582656) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052443444464582672) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052443444464648208) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873052443448759549952) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873052461040945594384) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052707322977058816) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052707322977059072) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052707322977124608) (nat_lit 59) .leaf)))))) (nat_lit
  1329227995784915873052707322993836032) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1329227995784915873052988797970546944) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873056929447611080704) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873056929447627788288) (nat_lit 59) (.node (.node .leaf (nat_lit
  1329227995784915873056929447644495872) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873056929447912931328) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873056929451905978368) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873056929451922685952) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873056929456200876032) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873056929524920352768) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873056947048386920448) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873057210922621206528) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120560689152) (nat_lit 56) .leaf) (nat_lit
  2658455991569831745807614120560689168) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614120560689184) (nat_lit 57) (.node .leaf (nat_lit
  2658455991569831745807614120560689200) (nat_lit 57) .leaf)) (nat_lit
  2658455991569831745807614120560689408) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120560689424) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614120560689664) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614120560689920) (nat_lit 57) (.node .leaf (nat_lit
  2658455991569831745807614120560754720) (nat_lit 58) .leaf)))) (nat_lit
  2658455991569831745807614120560754721) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745807614120560754736) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614120560754737) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120560754960) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807614120560754961) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745807614120560754976) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120560754977) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120560755200) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614120560755201) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745807614120560755216) (nat_lit 58) .leaf))) (nat_lit
  2658455991569831745807614120560755217) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120560755456) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614120560755457) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120560758800) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807614120560758801) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745807614120560759040) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120560759041) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120560759057) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120560820529) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745807614120560820769) (nat_lit 59) .leaf))))) (nat_lit
  2658455991569831745807614120560821009) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2658455991569831745807614120560824609) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120560824849) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120560828689) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745807614120577466368) (nat_lit 57) .leaf)) (nat_lit
  2658455991569831745807614120577466384) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120577466624) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614120577466640) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614120594243584) (nat_lit 57) (.node .leaf (nat_lit
  2658455991569831745807614124855656448) (nat_lit 57) .leaf))) (nat_lit
  2658455991569831745807614124855656464) (nat_lit 57) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614124855656704) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614124855656720) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614129150623744) (nat_lit 57) (.node .leaf (nat_lit
  2658455991569831745807614189280166400) (nat_lit 58) .leaf)) (nat_lit
  2658455991569831745807614189280166656) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614189280232192) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614189280232193) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614193575133440) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807614193575133696) (nat_lit 58) .leaf)))) (nat_lit
  2658455991569831745807614197870100736) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745807631712746733600) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807631712746733616) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807631712746799152) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807631712746799153) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745807631717041700880) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807631717041700896) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807631721336668176) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807632812258361360) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807895595537400320) (nat_lit 58) .leaf))) (nat_lit
  2658455991569831745807895595537400576) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745807895595537466112) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807895595537466113) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807895595554177280) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807895595554177536) (nat_lit 58) .leaf)) (nat_lit
  2658455991569831745807895595570954496) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807896695049027840) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745812117720188133376) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745812117720188133377) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745812117720204840960) (nat_lit 58) .leaf))))))) (nat_lit
  2658455991569831745812117720221614080) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 2658455991569831745812117724483031040) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745812117724499804160) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745812117728777994240) (nat_lit 58) (.node (.node .leaf (nat_lit
  2658455991569831745879671714598617360) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745879671714598682656) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879671714598682896) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671714598682912) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714598683136) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714598683152) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671714598748464) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745879671714598748465) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671714598748704) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714598748705) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714598748944) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671714598748945) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879671714598752544) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671714598752545) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714598752784) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714598752785) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671714598752801) (nat_lit 59) .leaf)))) (nat_lit
  2658455991569831745879671714598752802) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745879671714615394320) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745879671714615394560) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745879671714615460112) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671714867052576) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879671714867118128) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671714867118368) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714883829776) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714883829792) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671714883830032) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745879671714883895328) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671714883895584) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714900606992) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671718893584400) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745879671718893584640) (nat_lit 58) .leaf)) (nat_lit
  2658455991569831745879671718893650192) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671783318094336) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671783318159888) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671783318160128) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671783318225680) (nat_lit 59) .leaf))))) (nat_lit
  2658455991569831745879671783318225681) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2658455991569831745879671783587578128) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671787613061376) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671787613061392) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671787613061632) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879671787613127168) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671787613127184) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671791908028672) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671856332538624) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671856332604160) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745879671856333586944) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671860627505664) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689306784661536) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689306784727088) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879689306784727328) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879689306784792880) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879689306784792881) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689307053097008) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689311079628816) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879689311079628832) (nat_lit 59) .leaf)))) (nat_lit
  2658455991569831745879689311079629072) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745879689311079694368) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689311079694624) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689315374596112) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879689384094073104) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879706903265673264) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879706903265738800) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879706907560640544) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879708002777301024) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879953189575328256) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745879953189575393808) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745879953189575394048) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879953189575459600) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879953189575459601) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879953189592105216) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879953189592105232) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879953189592105472) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879953189592171008) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879953189592171024) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879953189608882432) (nat_lit 59) .leaf)))))) (nat_lit
  2658455991569831745879953189877317904) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 2658455991569831745879953258294805248) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879971881273000208) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745880234664568816384) (nat_lit 59) (.node (.node .leaf (nat_lit
  2658455991569831745880234664568881920) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745880234664585593344) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745880235764080443904) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745884175314226127120) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175314226127121) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175314242834448) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745884175314242834688) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745884175314259542016) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745884175314527977488) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175318521024528) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175318521024768) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745884175318537732096) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745884175318537732112) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745884175318537732352) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175318537802000) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175322815922176) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745884175391535399168) (nat_lit 59) .leaf)))) (nat_lit
  2658455991569831745884192915001966608) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745884456789236252928) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745888678918165176320) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745888678918181883904) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745888678922460073984) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745951729377624588832) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745951729450370597648) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745951729450640015888) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745951746901091156272) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745951746973837165088) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745951746974105534752) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745951747046851543568) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745951764497303732528) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745951764497572102192) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745951764570318111008) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745952010783898599968) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745952010852332864272) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745952010852618011152) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745952010925347242752) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745952028375799431712) (nat_lit 59) .leaf))))) (nat_lit
  2658455991569831745952028376084578592) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2658455991569831745952028448813810192) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745952047071792005408) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745952292258606875408) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745952292258892022288) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745952292327326286592) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745952310950304481808) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956232908549263648) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956232981278495248) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745956232981563638032) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745956233054292869632) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745956250504745062688) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956250505030205472) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956250577759437072) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745956268101226004512) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745956514383257539088) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745956514383542681872) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956514456271913472) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956531979738480912) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745956532048726463008) (nat_lit 59) .leaf)))) (nat_lit
  2658455991569831745956795858250957312) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745960736512203170064) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745960736512488312848) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745960736585217544448) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745960754108684111888) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745961017987196588288) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  3987683987354747618783478847893541665) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618783496371360109105) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618783496444374483488) (nat_lit 59) (.node .leaf (nat_lit
  3987683987354747618783760249872585505) (nat_lit 59) .leaf))) (nat_lit
  3987683987354747618783760322886959888) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  3987683987354747618783778945865155104) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618787982378818216481) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618787982451832590864) (nat_lit 59) (.node .leaf (nat_lit
  3987683987354747618787999975299158304) (nat_lit 59) .leaf)) (nat_lit
  3987683987354747618788263853811634704) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  3987683987354747618860339182022300448) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618860357804999447088) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618860621683511923488) (nat_lit 59) (.node .leaf (nat_lit
  3987683987354747618864842712945926688) (nat_lit 59) .leaf)))))))))
theorem hP80 : tP80.all (stepPk (nat_lit 2640938750475477919784798344) (nat_lit 65535) As80 tP80)
  = true :=
  by decide +kernel
theorem hQ80 : tQ80.all (stepQk (nat_lit 2640938750475477919784798344) (nat_lit 2290649224)
  (nat_lit 92) Et80 tP80 tQ80) = true :=
  by decide +kernel
theorem class80 : PoleClass 3 7 A80 E80 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V80 (nat_lit 92) tP80 tQ80 p l
  :=
  poleClass_of_checks F80 (As := As80) (nz := (nat_lit 65535)) (Es := Es80)
    (Et := Et80) (C := C80) (mk := (nat_lit
      1713630080239299317701298131982760962778672217919138010763715691930616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP80 hQ80 (by decide +kernel)
theorem codes80 : codesOk 3 7 (nat_lit 113) A80 E80 tE80 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 80. -/
def tL80 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17895697) (nat_lit 0) .leaf)
  (nat_lit 17895698) (nat_lit 1) .leaf) (nat_lit 17895713) (nat_lit 1) (.node .leaf (nat_lit
  17895953) (nat_lit 0) .leaf)) (nat_lit 17895954) (nat_lit 1) (.node (.node (.node .leaf (nat_lit
  17896209) (nat_lit 0) .leaf) (nat_lit 17899793) (nat_lit 0) .leaf) (nat_lit 17899809) (nat_lit
  1) (.node .leaf (nat_lit 17900049) (nat_lit 0) .leaf))) (nat_lit 17903889) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 17961233) (nat_lit 0) .leaf) (nat_lit 17961234) (nat_lit 1)
  .leaf) (nat_lit 17961249) (nat_lit 1) (.node .leaf (nat_lit 17961489) (nat_lit 0) .leaf))
  (nat_lit 17965329) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18944273) (nat_lit 0) .leaf)
  (nat_lit 18944289) (nat_lit 1) .leaf) (nat_lit 18944529) (nat_lit 0) (.node .leaf (nat_lit
  18948369) (nat_lit 0) .leaf)))) (nat_lit 19009809) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 34672913) (nat_lit 0) .leaf) (nat_lit 34672914) (nat_lit 1) .leaf)
  (nat_lit 34672929) (nat_lit 1) (.node .leaf (nat_lit 34673169) (nat_lit 0) .leaf)) (nat_lit
  34677009) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34738449) (nat_lit 0) .leaf) (nat_lit
  35721489) (nat_lit 0) .leaf) (nat_lit 286331153) (nat_lit 3) (.node .leaf (nat_lit 286331154)
  (nat_lit 3) .leaf))) (nat_lit 286331169) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  286331409) (nat_lit 1) .leaf) (nat_lit 286335249) (nat_lit 1) .leaf) (nat_lit 286335265)
  (nat_lit 2) (.node .leaf (nat_lit 286396689) (nat_lit 1) .leaf)) (nat_lit 286396705) (nat_lit 2)
  (.node (.node .leaf (nat_lit 286400785) (nat_lit 0) .leaf) (nat_lit 287379729) (nat_lit 1)
  (.node .leaf (nat_lit 287379745) (nat_lit 2) .leaf))))) (nat_lit 287383825) (nat_lit 1) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 287445265) (nat_lit 0) .leaf) (nat_lit
  303108369) (nat_lit 0) .leaf) (nat_lit 303108385) (nat_lit 1) (.node .leaf (nat_lit 303112465)
  (nat_lit 0) .leaf)) (nat_lit 303173905) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  304156945) (nat_lit 0) .leaf) (nat_lit 554766609) (nat_lit 3) .leaf) (nat_lit 554766610)
  (nat_lit 3) (.node .leaf (nat_lit 554766625) (nat_lit 3) .leaf))) (nat_lit 554766865) (nat_lit
  3) (.node (.node (.node (.node .leaf (nat_lit 554770705) (nat_lit 3) .leaf) (nat_lit 554770721)
  (nat_lit 3) .leaf) (nat_lit 554832145) (nat_lit 3) (.node .leaf (nat_lit 554832161) (nat_lit 3)
  .leaf)) (nat_lit 554836241) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 555815185) (nat_lit
  3) .leaf) (nat_lit 555815201) (nat_lit 3) .leaf) (nat_lit 555819281) (nat_lit 1) (.node .leaf
  (nat_lit 555880721) (nat_lit 1) .leaf)))) (nat_lit 571543825) (nat_lit 3) (.node (.node (.node
  (.node (.node .leaf (nat_lit 571543841) (nat_lit 3) .leaf) (nat_lit 571547921) (nat_lit 1)
  .leaf) (nat_lit 571609361) (nat_lit 1) (.node .leaf (nat_lit 572592401) (nat_lit 1) .leaf))
  (nat_lit 823206161) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 823206177) (nat_lit 3)
  .leaf) (nat_lit 823267601) (nat_lit 3) .leaf) (nat_lit 823267617) (nat_lit 3) (.node .leaf
  (nat_lit 823271697) (nat_lit 3) .leaf))) (nat_lit 824250641) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 824250657) (nat_lit 3) .leaf) (nat_lit 824254737) (nat_lit 3) .leaf)
  (nat_lit 824316177) (nat_lit 3) (.node .leaf (nat_lit 839979281) (nat_lit 3) .leaf)) (nat_lit
  839979297) (nat_lit 3) (.node (.node .leaf (nat_lit 839983377) (nat_lit 3) .leaf) (nat_lit
  840044817) (nat_lit 3) (.node .leaf (nat_lit 841027857) (nat_lit 3) .leaf))))))
theorem labs80 : tL80.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V80 (nat_lit 92) tP80 tQ80 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 80 with their checks. -/
noncomputable def cert80 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 113), A80, E80, tE80, tL80, _, class80, codes80, labs80⟩

end QED.FourLoop.SetThree.Num.PoleAll
