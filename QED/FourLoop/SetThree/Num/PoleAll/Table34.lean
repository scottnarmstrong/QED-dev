/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone42

/-!
# Classes of faces: tables of the pole orders

For the classes 75 to 75 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP75 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17)
  (nat_lit 2) (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10)
  .leaf)) (nat_lit 34) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 48) (nat_lit 9) .leaf)
  (nat_lit 49) (nat_lit 10) (.node .leaf (nat_lit 50) (nat_lit 2) .leaf)) (nat_lit 256) (nat_lit
  17) (.node (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 274) (nat_lit 2) .leaf)))
  (nat_lit 4096) (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf)
  (nat_lit 4112) (nat_lit 10) (.node .leaf (nat_lit 4113) (nat_lit 3) .leaf)) (nat_lit 4114)
  (nat_lit 3) (.node (.node .leaf (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit 4129) (nat_lit 11)
  .leaf)) (nat_lit 4352) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 4353) (nat_lit 3) .leaf)
  (nat_lit 4354) (nat_lit 3) (.node .leaf (nat_lit 4370) (nat_lit 3) .leaf)) (nat_lit 8192)
  (nat_lit 25) (.node (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf) (nat_lit 8194) (nat_lit 2)
  .leaf)))) (nat_lit 8208) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 8209)
  (nat_lit 27) .leaf) (nat_lit 8210) (nat_lit 3) (.node .leaf (nat_lit 8225) (nat_lit 11) .leaf))
  (nat_lit 8448) (nat_lit 26) (.node (.node .leaf (nat_lit 8449) (nat_lit 27) .leaf) (nat_lit
  8450) (nat_lit 3) .leaf)) (nat_lit 12288) (nat_lit 25) (.node (.node (.node .leaf (nat_lit
  12289) (nat_lit 26) .leaf) (nat_lit 12304) (nat_lit 26) (.node .leaf (nat_lit 12305) (nat_lit
  27) .leaf)) (nat_lit 65536) (nat_lit 33) (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf)
  (nat_lit 65568) (nat_lit 10) .leaf))) (nat_lit 131072) (nat_lit 33) (.node (.node (.node (.node
  .leaf (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit 131104) (nat_lit 10) (.node .leaf (nat_lit
  196608) (nat_lit 33) .leaf)) (nat_lit 196624) (nat_lit 34) (.node (.node .leaf (nat_lit 1048576)
  (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10) .leaf)) (nat_lit 1048608) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit 2097168) (nat_lit 42) .leaf)
  (nat_lit 16777216) (nat_lit 49) (.node (.node .leaf (nat_lit 16777232) (nat_lit 10) .leaf)
  (nat_lit 16777248) (nat_lit 10) .leaf))))) (nat_lit 16781312) (nat_lit 26) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16781328) (nat_lit 11) .leaf) (nat_lit 16781344) (nat_lit
  11) (.node .leaf (nat_lit 16781345) (nat_lit 11) .leaf)) (nat_lit 16785408) (nat_lit 26) (.node
  (.node .leaf (nat_lit 16785424) (nat_lit 27) .leaf) (nat_lit 16785425) (nat_lit 27) .leaf))
  (nat_lit 16785440) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 16785441) (nat_lit 11)
  .leaf) (nat_lit 16785664) (nat_lit 26) (.node .leaf (nat_lit 16785665) (nat_lit 27) .leaf))
  (nat_lit 16785682) (nat_lit 3) (.node (.node .leaf (nat_lit 16789504) (nat_lit 26) .leaf)
  (nat_lit 16789505) (nat_lit 26) .leaf))) (nat_lit 16789520) (nat_lit 27) (.node (.node (.node
  (.node .leaf (nat_lit 16789521) (nat_lit 27) .leaf) (nat_lit 16842752) (nat_lit 34) (.node .leaf
  (nat_lit 16842768) (nat_lit 11) .leaf)) (nat_lit 16842784) (nat_lit 11) (.node (.node .leaf
  (nat_lit 16908288) (nat_lit 34) .leaf) (nat_lit 16908304) (nat_lit 35) .leaf)) (nat_lit
  16908320) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 16973824) (nat_lit 34) .leaf)
  (nat_lit 16973840) (nat_lit 35) .leaf) (nat_lit 17825792) (nat_lit 42) (.node (.node .leaf
  (nat_lit 17825808) (nat_lit 11) .leaf) (nat_lit 17825824) (nat_lit 11) .leaf)))) (nat_lit
  18874368) (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit 18874384) (nat_lit 43)
  .leaf) (nat_lit 33554432) (nat_lit 49) (.node .leaf (nat_lit 33554448) (nat_lit 50) .leaf))
  (nat_lit 33558528) (nat_lit 50) (.node (.node .leaf (nat_lit 33558544) (nat_lit 51) .leaf)
  (nat_lit 33558560) (nat_lit 11) .leaf)) (nat_lit 33562624) (nat_lit 26) (.node (.node (.node
  .leaf (nat_lit 33562640) (nat_lit 27) .leaf) (nat_lit 33562656) (nat_lit 11) (.node .leaf
  (nat_lit 33562657) (nat_lit 11) .leaf)) (nat_lit 33566720) (nat_lit 26) (.node (.node .leaf
  (nat_lit 33566736) (nat_lit 27) .leaf) (nat_lit 33566737) (nat_lit 27) .leaf))) (nat_lit
  33619968) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 33619984) (nat_lit 51) .leaf)
  (nat_lit 33620000) (nat_lit 11) (.node .leaf (nat_lit 33624064) (nat_lit 50) .leaf)) (nat_lit
  33624080) (nat_lit 51) (.node (.node .leaf (nat_lit 33624096) (nat_lit 11) .leaf) (nat_lit
  33685504) (nat_lit 34) .leaf)) (nat_lit 33685520) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 33685536) (nat_lit 11) .leaf) (nat_lit 33751040) (nat_lit 34) .leaf) (nat_lit 33751056)
  (nat_lit 35) (.node (.node .leaf (nat_lit 34603008) (nat_lit 50) .leaf) (nat_lit 34603024)
  (nat_lit 51) .leaf)))))) (nat_lit 34603040) (nat_lit 11) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 35651584) (nat_lit 42) .leaf) (nat_lit 35651600) (nat_lit 43)
  (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf)) (nat_lit 268435712) (nat_lit 18) (.node
  (.node .leaf (nat_lit 536870912) (nat_lit 57) .leaf) (nat_lit 4294967296) (nat_lit 65) .leaf))
  (nat_lit 8589934592) (nat_lit 65) (.node (.node (.node .leaf (nat_lit 68719476736) (nat_lit 73)
  .leaf) (nat_lit 68719542272) (nat_lit 34) (.node .leaf (nat_lit 68719607808) (nat_lit 34)
  .leaf)) (nat_lit 68719673344) (nat_lit 34) (.node (.node .leaf (nat_lit 68719673360) (nat_lit
  34) .leaf) (nat_lit 68736450560) (nat_lit 34) .leaf))) (nat_lit 68736450576) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 73014444032) (nat_lit 66) .leaf) (nat_lit 77309411328)
  (nat_lit 66) (.node .leaf (nat_lit 137438953472) (nat_lit 73) .leaf)) (nat_lit 137439019008)
  (nat_lit 74) (.node (.node .leaf (nat_lit 137439084544) (nat_lit 34) .leaf) (nat_lit
  137439150080) (nat_lit 34) .leaf)) (nat_lit 141733920768) (nat_lit 74) (.node (.node (.node
  .leaf (nat_lit 141733986304) (nat_lit 74) .leaf) (nat_lit 146028888064) (nat_lit 66) (.node
  .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf)) (nat_lit 17592186044416) (nat_lit 89) (.node
  (.node .leaf (nat_lit 17592186109952) (nat_lit 34) .leaf) (nat_lit 17592186175488) (nat_lit 34)
  .leaf)))) (nat_lit 17592186241024) (nat_lit 34) (.node (.node (.node (.node (.node .leaf
  (nat_lit 17592186241040) (nat_lit 34) .leaf) (nat_lit 17592203018240) (nat_lit 34) (.node .leaf
  (nat_lit 17592203018256) (nat_lit 35) .leaf)) (nat_lit 17592454479872) (nat_lit 58) (.node
  (.node .leaf (nat_lit 17592722915328) (nat_lit 58) .leaf) (nat_lit 18691697672192) (nat_lit 82)
  .leaf)) (nat_lit 35184372088832) (nat_lit 89) (.node (.node (.node .leaf (nat_lit
  35184372154368) (nat_lit 90) .leaf) (nat_lit 35184372219904) (nat_lit 34) (.node .leaf (nat_lit
  35184372285440) (nat_lit 34) .leaf)) (nat_lit 35184640524288) (nat_lit 90) (.node (.node .leaf
  (nat_lit 35184640589824) (nat_lit 90) .leaf) (nat_lit 35184908959744) (nat_lit 58) .leaf)))
  (nat_lit 36283883716608) (nat_lit 90) (.node (.node (.node (.node .leaf (nat_lit
  281474976710656) (nat_lit 97) .leaf) (nat_lit 281474976714752) (nat_lit 26) (.node .leaf
  (nat_lit 281474976718848) (nat_lit 26) .leaf)) (nat_lit 281474976722944) (nat_lit 26) (.node
  (.node .leaf (nat_lit 281474976722945) (nat_lit 26) .leaf) (nat_lit 281474976722960) (nat_lit
  26) .leaf)) (nat_lit 281474976722961) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  281474993500160) (nat_lit 26) .leaf) (nat_lit 281474993500176) (nat_lit 27) .leaf) (nat_lit
  281479271677952) (nat_lit 66) (.node (.node .leaf (nat_lit 281483566645248) (nat_lit 66) .leaf)
  (nat_lit 282574488338432) (nat_lit 82) .leaf))))) (nat_lit 562949953421312) (nat_lit 97) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 562949953425408) (nat_lit 98) .leaf) (nat_lit
  562949953429504) (nat_lit 26) (.node .leaf (nat_lit 562949953433600) (nat_lit 26) .leaf))
  (nat_lit 562954248388608) (nat_lit 98) (.node (.node .leaf (nat_lit 562954248392704) (nat_lit
  98) .leaf) (nat_lit 562958543355904) (nat_lit 66) .leaf)) (nat_lit 564049465049088) (nat_lit 98)
  (.node (.node (.node .leaf (nat_lit 4503599627370496) (nat_lit 105) .leaf) (nat_lit
  4503599628419072) (nat_lit 42) (.node .leaf (nat_lit 4503599629467648) (nat_lit 42) .leaf))
  (nat_lit 4503599629467664) (nat_lit 42) (.node (.node .leaf (nat_lit 4503599646244864) (nat_lit
  42) .leaf) (nat_lit 4503599646244880) (nat_lit 43) .leaf))) (nat_lit 4503599895805952) (nat_lit
  58) (.node (.node (.node (.node .leaf (nat_lit 4503600164241408) (nat_lit 58) .leaf) (nat_lit
  4503603922337792) (nat_lit 66) (.node .leaf (nat_lit 4503608217305088) (nat_lit 66) .leaf))
  (nat_lit 9007199254740992) (nat_lit 105) (.node (.node .leaf (nat_lit 9007199255789568) (nat_lit
  106) .leaf) (nat_lit 9007199256838144) (nat_lit 42) .leaf)) (nat_lit 9007199523176448) (nat_lit
  106) (.node (.node (.node .leaf (nat_lit 9007199791611904) (nat_lit 58) .leaf) (nat_lit
  9007203549708288) (nat_lit 106) .leaf) (nat_lit 9007207844675584) (nat_lit 66) (.node (.node
  .leaf (nat_lit 72057594037927936) (nat_lit 113) .leaf) (nat_lit 72057594037928192) (nat_lit 18)
  .leaf)))) (nat_lit 72057594037932032) (nat_lit 26) (.node (.node (.node (.node (.node .leaf
  (nat_lit 72057594037932288) (nat_lit 19) .leaf) (nat_lit 72057594037936128) (nat_lit 26) (.node
  .leaf (nat_lit 72057594037936384) (nat_lit 27) .leaf)) (nat_lit 72057594037940224) (nat_lit 26)
  (.node (.node .leaf (nat_lit 72057594037993472) (nat_lit 34) .leaf) (nat_lit 72057594038059008)
  (nat_lit 34) .leaf)) (nat_lit 72057594038124544) (nat_lit 34) (.node (.node (.node .leaf
  (nat_lit 72057594054705152) (nat_lit 50) .leaf) (nat_lit 72057594054709248) (nat_lit 27) (.node
  .leaf (nat_lit 72057594054713344) (nat_lit 27) .leaf)) (nat_lit 72057594054713600) (nat_lit 27)
  (.node (.node .leaf (nat_lit 72057594054713601) (nat_lit 27) .leaf) (nat_lit 72057594054717440)
  (nat_lit 27) .leaf))) (nat_lit 72057594054770688) (nat_lit 35) (.node (.node (.node (.node .leaf
  (nat_lit 72057594054836224) (nat_lit 35) .leaf) (nat_lit 72057594054901760) (nat_lit 35) (.node
  .leaf (nat_lit 72057594071482368) (nat_lit 50) .leaf)) (nat_lit 72057594071482384) (nat_lit 50)
  (.node (.node .leaf (nat_lit 72057594071486464) (nat_lit 51) .leaf) (nat_lit 72057594071486480)
  (nat_lit 51) .leaf)) (nat_lit 72057594071486496) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 72057594071490560) (nat_lit 27) .leaf) (nat_lit 72057594071490576) (nat_lit 27) .leaf)
  (nat_lit 72057594071490592) (nat_lit 11) (.node (.node .leaf (nat_lit 72057594071490593)
  (nat_lit 11) .leaf) (nat_lit 72057594071494656) (nat_lit 27) .leaf))))))) (nat_lit
  72057594071494672) (nat_lit 27) (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 72057594071494673) (nat_lit 27) .leaf) (nat_lit 72057594071547904) (nat_lit 51) (.node
  .leaf (nat_lit 72057594071547920) (nat_lit 51) .leaf)) (nat_lit 72057594071547936) (nat_lit 11)
  (.node (.node .leaf (nat_lit 72057594071552000) (nat_lit 51) .leaf) (nat_lit 72057594071552016)
  (nat_lit 51) .leaf)) (nat_lit 72057594071552032) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 72057594071613440) (nat_lit 35) .leaf) (nat_lit 72057594071613456) (nat_lit 35) (.node
  .leaf (nat_lit 72057594071613472) (nat_lit 11) .leaf)) (nat_lit 72057594071678976) (nat_lit 35)
  (.node (.node .leaf (nat_lit 72057594071678992) (nat_lit 35) .leaf) (nat_lit 72057594072530944)
  (nat_lit 50) .leaf))) (nat_lit 72057594072530960) (nat_lit 51) (.node (.node (.node (.node .leaf
  (nat_lit 72057594072530976) (nat_lit 11) .leaf) (nat_lit 72057594306363392) (nat_lit 58) (.node
  .leaf (nat_lit 72057594306363648) (nat_lit 19) .leaf)) (nat_lit 72057594574798848) (nat_lit 58)
  (.node (.node .leaf (nat_lit 72057598332895232) (nat_lit 66) .leaf) (nat_lit 72057602627862528)
  (nat_lit 66) .leaf)) (nat_lit 72057662757404672) (nat_lit 74) (.node (.node (.node .leaf
  (nat_lit 72057662757470208) (nat_lit 35) .leaf) (nat_lit 72057662757535744) (nat_lit 35) (.node
  .leaf (nat_lit 72057662757601280) (nat_lit 35) .leaf)) (nat_lit 72057662774312960) (nat_lit 35)
  (.node (.node .leaf (nat_lit 72057662774378496) (nat_lit 35) .leaf) (nat_lit 72057662791155712)
  (nat_lit 35) .leaf)))) (nat_lit 72057662791155728) (nat_lit 35) (.node (.node (.node (.node
  (.node .leaf (nat_lit 72057667052371968) (nat_lit 67) .leaf) (nat_lit 72057671347339264)
  (nat_lit 67) (.node .leaf (nat_lit 72057731476881408) (nat_lit 74) .leaf)) (nat_lit
  72057731476946944) (nat_lit 75) (.node (.node .leaf (nat_lit 72057731477012480) (nat_lit 35)
  .leaf) (nat_lit 72057731477078016) (nat_lit 35) .leaf)) (nat_lit 72057731493855232) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 72057735771848704) (nat_lit 75) .leaf) (nat_lit
  72057735771914240) (nat_lit 75) (.node .leaf (nat_lit 72057740066816000) (nat_lit 67) .leaf))
  (nat_lit 72075186223972352) (nat_lit 90) (.node (.node .leaf (nat_lit 72075186224037888)
  (nat_lit 35) .leaf) (nat_lit 72075186224103424) (nat_lit 35) .leaf))) (nat_lit
  72075186224168960) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 72075186240880640)
  (nat_lit 35) .leaf) (nat_lit 72075186240946176) (nat_lit 35) (.node .leaf (nat_lit
  72075186257723392) (nat_lit 35) .leaf)) (nat_lit 72075186257723408) (nat_lit 35) (.node (.node
  .leaf (nat_lit 72075186492407808) (nat_lit 59) .leaf) (nat_lit 72075186760843264) (nat_lit 59)
  .leaf)) (nat_lit 72075254943645696) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  72092778410016768) (nat_lit 90) .leaf) (nat_lit 72092778410082304) (nat_lit 91) .leaf) (nat_lit
  72092778410147840) (nat_lit 35) (.node (.node .leaf (nat_lit 72092778410213376) (nat_lit 35)
  .leaf) (nat_lit 72092778426990592) (nat_lit 35) .leaf))))) (nat_lit 72092778678452224) (nat_lit
  91) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 72092778678517760) (nat_lit 91)
  .leaf) (nat_lit 72092778946887680) (nat_lit 59) (.node .leaf (nat_lit 72093877921644544)
  (nat_lit 90) .leaf)) (nat_lit 72339069014638592) (nat_lit 98) (.node (.node .leaf (nat_lit
  72339069014642688) (nat_lit 27) .leaf) (nat_lit 72339069014646784) (nat_lit 27) .leaf)) (nat_lit
  72339069014650880) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 72339069031424000) (nat_lit
  27) .leaf) (nat_lit 72339069031428096) (nat_lit 27) (.node .leaf (nat_lit 72339069048205312)
  (nat_lit 27) .leaf)) (nat_lit 72339069048205328) (nat_lit 27) (.node (.node .leaf (nat_lit
  72339073309605888) (nat_lit 67) .leaf) (nat_lit 72339077604573184) (nat_lit 67) .leaf)))
  (nat_lit 72339146324049920) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  72357760712310784) (nat_lit 83) .leaf) (nat_lit 72620543991349248) (nat_lit 98) (.node .leaf
  (nat_lit 72620543991353344) (nat_lit 99) .leaf)) (nat_lit 72620543991357440) (nat_lit 27) (.node
  (.node .leaf (nat_lit 72620543991361536) (nat_lit 27) .leaf) (nat_lit 72620544008138752)
  (nat_lit 27) .leaf)) (nat_lit 72620548286316544) (nat_lit 99) (.node (.node (.node .leaf
  (nat_lit 72620548286320640) (nat_lit 99) .leaf) (nat_lit 72620552581283840) (nat_lit 67) .leaf)
  (nat_lit 72621643502977024) (nat_lit 98) (.node (.node .leaf (nat_lit 76561193665298432)
  (nat_lit 106) .leaf) (nat_lit 76561193683124224) (nat_lit 43) .leaf)))) (nat_lit
  76561193700950016) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  76561193700950032) (nat_lit 43) .leaf) (nat_lit 76561193933733888) (nat_lit 59) (.node .leaf
  (nat_lit 76561194202169344) (nat_lit 59) .leaf)) (nat_lit 76561197960265728) (nat_lit 67) (.node
  (.node .leaf (nat_lit 76561202255233024) (nat_lit 67) .leaf) (nat_lit 76561270974709760)
  (nat_lit 67) .leaf)) (nat_lit 76578786388213760) (nat_lit 59) (.node (.node (.node .leaf
  (nat_lit 76842677231943680) (nat_lit 67) .leaf) (nat_lit 81064793292668928) (nat_lit 106) (.node
  .leaf (nat_lit 81064793293717504) (nat_lit 106) .leaf)) (nat_lit 81064793311543296) (nat_lit 43)
  (.node (.node .leaf (nat_lit 81064793561104384) (nat_lit 107) .leaf) (nat_lit 81064793829539840)
  (nat_lit 59) .leaf))) (nat_lit 81064797587636224) (nat_lit 107) (.node (.node (.node (.node
  .leaf (nat_lit 81064801882603520) (nat_lit 67) .leaf) (nat_lit 144115188075855872) (nat_lit 113)
  (.node .leaf (nat_lit 144115188075859968) (nat_lit 114) .leaf)) (nat_lit 144115188075864064)
  (nat_lit 26) (.node (.node .leaf (nat_lit 144115188075921408) (nat_lit 114) .leaf) (nat_lit
  144115188075986944) (nat_lit 34) .leaf)) (nat_lit 144115188092633088) (nat_lit 114) (.node
  (.node (.node .leaf (nat_lit 144115188092637184) (nat_lit 115) .leaf) (nat_lit
  144115188092641280) (nat_lit 27) .leaf) (nat_lit 144115188092645376) (nat_lit 27) (.node (.node
  .leaf (nat_lit 144115188092698624) (nat_lit 115) .leaf) (nat_lit 144115188092764160) (nat_lit
  35) .leaf)))))) (nat_lit 144115188109410304) (nat_lit 50) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 144115188109414400) (nat_lit 51) .leaf) (nat_lit
  144115188109418496) (nat_lit 27) (.node .leaf (nat_lit 144115188109422592) (nat_lit 27) .leaf))
  (nat_lit 144115188109475840) (nat_lit 51) (.node (.node .leaf (nat_lit 144115188109479936)
  (nat_lit 51) .leaf) (nat_lit 144115188109541376) (nat_lit 35) .leaf)) (nat_lit
  144115188109606912) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 144115188344291328)
  (nat_lit 114) .leaf) (nat_lit 144115188612726784) (nat_lit 58) (.node .leaf (nat_lit
  144115192370823168) (nat_lit 114) .leaf)) (nat_lit 144115256795332608) (nat_lit 114) (.node
  (.node .leaf (nat_lit 144115256795398144) (nat_lit 115) .leaf) (nat_lit 144115256795463680)
  (nat_lit 35) .leaf))) (nat_lit 144115256812175360) (nat_lit 115) (.node (.node (.node (.node
  .leaf (nat_lit 144115256812240896) (nat_lit 35) .leaf) (nat_lit 144115256812306432) (nat_lit 35)
  (.node .leaf (nat_lit 144115256829018112) (nat_lit 35) .leaf)) (nat_lit 144115256829083648)
  (nat_lit 35) (.node (.node .leaf (nat_lit 144115261090299904) (nat_lit 115) .leaf) (nat_lit
  144115265385267200) (nat_lit 67) .leaf)) (nat_lit 144115325514809344) (nat_lit 74) (.node (.node
  (.node .leaf (nat_lit 144115325514874880) (nat_lit 75) .leaf) (nat_lit 144115325514940416)
  (nat_lit 35) (.node .leaf (nat_lit 144115325515005952) (nat_lit 35) .leaf)) (nat_lit
  144115325531717632) (nat_lit 35) (.node (.node .leaf (nat_lit 144115325531783168) (nat_lit 35)
  .leaf) (nat_lit 144115325548560384) (nat_lit 35) .leaf)))) (nat_lit 144115329809776640) (nat_lit
  75) (.node (.node (.node (.node (.node .leaf (nat_lit 144115329809842176) (nat_lit 75) .leaf)
  (nat_lit 144115334104743936) (nat_lit 67) (.node .leaf (nat_lit 144132780261900288) (nat_lit
  114) .leaf)) (nat_lit 144132780261965824) (nat_lit 115) (.node (.node .leaf (nat_lit
  144132780262031360) (nat_lit 35) .leaf) (nat_lit 144132780278743040) (nat_lit 115) .leaf))
  (nat_lit 144132780278808576) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  144132780278874112) (nat_lit 35) .leaf) (nat_lit 144132780295585792) (nat_lit 35) (.node .leaf
  (nat_lit 144132780295651328) (nat_lit 35) .leaf)) (nat_lit 144132780530335744) (nat_lit 115)
  (.node (.node .leaf (nat_lit 144132780798771200) (nat_lit 59) .leaf) (nat_lit
  144132848981508096) (nat_lit 35) .leaf))) (nat_lit 144132848981573632) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 144132917701050368) (nat_lit 35) .leaf) (nat_lit
  144150372447944704) (nat_lit 90) (.node .leaf (nat_lit 144150372448010240) (nat_lit 91) .leaf))
  (nat_lit 144150372448075776) (nat_lit 35) (.node (.node .leaf (nat_lit 144150372448141312)
  (nat_lit 35) .leaf) (nat_lit 144150372464852992) (nat_lit 35) .leaf)) (nat_lit
  144150372464918528) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 144150372481695744)
  (nat_lit 35) .leaf) (nat_lit 144150372716380160) (nat_lit 91) .leaf) (nat_lit
  144150372716445696) (nat_lit 91) (.node (.node .leaf (nat_lit 144150372984815616) (nat_lit 59)
  .leaf) (nat_lit 144150441167618048) (nat_lit 35) .leaf))))) (nat_lit 144396663052566528)
  (nat_lit 114) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 144396663052570624)
  (nat_lit 115) .leaf) (nat_lit 144396663052574720) (nat_lit 27) (.node .leaf (nat_lit
  144396663052578816) (nat_lit 27) .leaf)) (nat_lit 144396663069347840) (nat_lit 115) (.node
  (.node .leaf (nat_lit 144396663069351936) (nat_lit 27) .leaf) (nat_lit 144396663069356032)
  (nat_lit 27) .leaf)) (nat_lit 144396663086129152) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 144396663086133248) (nat_lit 27) .leaf) (nat_lit 144396667347533824) (nat_lit 115)
  (.node .leaf (nat_lit 144396671642501120) (nat_lit 67) .leaf)) (nat_lit 144396736067010560)
  (nat_lit 115) (.node (.node .leaf (nat_lit 144396740361977856) (nat_lit 67) .leaf) (nat_lit
  144396809081454592) (nat_lit 67) .leaf))) (nat_lit 144414255238610944) (nat_lit 114) (.node
  (.node (.node (.node .leaf (nat_lit 144432946936283136) (nat_lit 91) .leaf) (nat_lit
  144678138029277184) (nat_lit 98) (.node .leaf (nat_lit 144678138029281280) (nat_lit 99) .leaf))
  (nat_lit 144678138029285376) (nat_lit 27) (.node (.node .leaf (nat_lit 144678138029289472)
  (nat_lit 27) .leaf) (nat_lit 144678138046062592) (nat_lit 27) .leaf)) (nat_lit
  144678138046066688) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 144678138062843904)
  (nat_lit 27) .leaf) (nat_lit 144678142324244480) (nat_lit 99) .leaf) (nat_lit
  144678142324248576) (nat_lit 99) (.node (.node .leaf (nat_lit 144678146619211776) (nat_lit 67)
  .leaf) (nat_lit 144678215338688512) (nat_lit 67) .leaf)))) (nat_lit 144696829726949376) (nat_lit
  99) (.node (.node (.node (.node (.node .leaf (nat_lit 148618787703226368) (nat_lit 114) .leaf)
  (nat_lit 148618787720003584) (nat_lit 114) (.node .leaf (nat_lit 148618787737829376) (nat_lit
  51) .leaf)) (nat_lit 148618787971661824) (nat_lit 115) (.node (.node .leaf (nat_lit
  148618788240097280) (nat_lit 59) .leaf) (nat_lit 148618791998193664) (nat_lit 115) .leaf))
  (nat_lit 148618796293160960) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  148618860717670400) (nat_lit 115) .leaf) (nat_lit 148618865012637696) (nat_lit 67) (.node .leaf
  (nat_lit 148618933732114432) (nat_lit 67) .leaf)) (nat_lit 148636380157706240) (nat_lit 115)
  (.node (.node .leaf (nat_lit 148636380426141696) (nat_lit 59) .leaf) (nat_lit
  148653972612186112) (nat_lit 59) .leaf))) (nat_lit 148900266974904320) (nat_lit 115) (.node
  (.node (.node (.node .leaf (nat_lit 148900271269871616) (nat_lit 67) .leaf) (nat_lit
  149181746246582272) (nat_lit 67) (.node .leaf (nat_lit 153122387330596864) (nat_lit 106) .leaf))
  (nat_lit 153122387348422656) (nat_lit 107) (.node (.node .leaf (nat_lit 153122387366248448)
  (nat_lit 43) .leaf) (nat_lit 153122387599032320) (nat_lit 107) .leaf)) (nat_lit
  153122387867467776) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 153122391625564160)
  (nat_lit 107) .leaf) (nat_lit 153122395920531456) (nat_lit 67) .leaf) (nat_lit
  153122464640008192) (nat_lit 67) (.node (.node .leaf (nat_lit 153139980053512192) (nat_lit 59)
  .leaf) (nat_lit 153403870897242112) (nat_lit 67) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ75 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit
  1329227995784915872903807060280344576) (nat_lit 56) .leaf) (nat_lit
  1329227995784915872903807060280344592) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060280344593) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060280344832) (nat_lit 57) .leaf)) (nat_lit
  1329227995784915872903807060280344833) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280348672) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060280348673) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280348688) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060280348689) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872903807060280348928) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280348929) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280348946) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280352768) (nat_lit 57) (.node .leaf (nat_lit
  1329227995784915872903807060280352769) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903807060280352784) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280352785) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280352786) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060280353025) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060280353026) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872903807060280356864) (nat_lit 57) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872903807060280356865) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060280410112) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060280410128) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060280475648) (nat_lit 57) .leaf)) (nat_lit
  1329227995784915872903807060280475664) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280541184) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807060280541200) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060281393152) (nat_lit 57) (.node .leaf (nat_lit
  1329227995784915872903807060281393168) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872903807060297121792) (nat_lit 57) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060297121808) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060297125888) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060297125904) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060297125920) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872903807060297125921) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060297129984) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060297130000) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060297130001) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060297130017) (nat_lit 59) .leaf))))) (nat_lit
  1329227995784915872903807060297130241) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915872903807060297130258) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060297134080) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060297134081) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060297134096) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872903807060297134097) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060297187328) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060297187344) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060297187360) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060297191424) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872903807060297191440) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060297191456) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060297191457) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060297252864) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060297252880) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872903807060297252896) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060297318400) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060297318416) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060298170368) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060298170384) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872903807060298170400) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872903807060299218944) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060299218960) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060313907200) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060313907216) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872903807060313911296) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060313911312) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060313911313) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060313968640) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060313968656) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872903807060313972736) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060313972752) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060313972768) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060313972769) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060314030080) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903807060314030096) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060314034176) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060314034192) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060314034208) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060314095616) (nat_lit 58) .leaf)))))) (nat_lit
  1329227995784915872903807060314095632) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1329227995784915872903807060314951680) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060314951696) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060315013120) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807060315013136) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872903807060315017232) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060315017248) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903807060315996160) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807060315996176) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872903807060548780032) (nat_lit 57) .leaf))) (nat_lit
  1329227995784915872903807060548780288) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060817215488) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807064575311872) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903807068870279168) (nat_lit 57) (.node .leaf (nat_lit
  1329227995784915872903807128999821312) (nat_lit 57) .leaf)) (nat_lit
  1329227995784915872903807128999886848) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807128999952384) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807129000017920) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807129000017936) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807129016795136) (nat_lit 58) .leaf)))) (nat_lit
  1329227995784915872903807129016795152) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872903807133294788608) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807133294854144) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807137589755904) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807197719363584) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903807197719429120) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807197719494656) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807202014330880) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903807202014396416) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903807206309298176) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872903808159791972352) (nat_lit 57) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903824652466388992) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872903824652466454528) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903824652466520064) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903824652466585600) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903824652466585616) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903824652483362816) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903824652483362832) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872903824652734824448) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903824652734889984) (nat_lit 58) .leaf))))) (nat_lit
  1329227995784915872903824653003259904) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915872903825751978016768) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903842244652564480) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903842244652630016) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872903842244920934400) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872903842244920999936) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903842245189369856) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872903843344164126720) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904088535257055232) (nat_lit 57) (.node .leaf (nat_lit
  1329227995784915872904088535257059328) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872904088535257063424) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872904088535257067520) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904088535257067521) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904088535257067537) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872904088535273844736) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872904088535273844752) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872904088539552022528) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904088539552026624) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904088543846989824) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872904089634768683008) (nat_lit 58) .leaf)))) (nat_lit
  1329227995784915872904370010233774080) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872904370010233778176) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904370014528737280) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872904370014528741376) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872904370018823704576) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872904371109745397760) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872908310659907715072) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872908310659908763648) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872908310659909812224) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872908310659909812240) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872908310659926589440) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872908310659926589456) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872908310660176150528) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872908310660444585984) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872908310664202682368) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872908310668497649664) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872912814259537182720) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872912814259804569600) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872912814260071956480) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872912814263831101440) (nat_lit 58) .leaf))))))) (nat_lit
  1329227995784915872912814264098488320) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 1329227995784915872912814268125020160) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864654318272512) (nat_lit 57) .leaf) (nat_lit
  1329227995784915872975864654318276608) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872975864654318276864) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864654318280704) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654318280960) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654318338048) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864654318403584) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872975864654335049728) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872975864654335053824) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654335057920) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654335058176) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654335058177) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654335062016) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864654335115264) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654335119360) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654335180800) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654335246336) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654351835136) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872975864654351835152) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872975864654351839232) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654351839248) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654351839249) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654351896576) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864654351896592) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654351900672) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654351900688) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654351900704) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654351900705) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872975864654351958016) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654351958032) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654351962112) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654351962128) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654351962144) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864654352023552) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654352023568) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654352879616) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654352879632) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654352941056) (nat_lit 59) .leaf))))) (nat_lit
  1329227995784915872975864654352941072) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915872975864654352945152) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654352945168) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864654352945184) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864654586707968) (nat_lit 58) .leaf)) (nat_lit
  1329227995784915872975864654586712320) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864654855143424) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864658613239808) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975864662908207104) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915872975864723037749248) (nat_lit 58) .leaf))) (nat_lit
  1329227995784915872975864723037814784) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864723037880320) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864723037945856) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864723054657536) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864723054723072) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864723071500288) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864723071500304) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864727332716544) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864727332782080) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864731627683840) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872975864791757291520) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872975864791757357056) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864791757422592) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975864791774199808) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975864796052258816) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975864796052324352) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975864800347226112) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882246504316928) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872975882246504382464) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975882246504448000) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872975882246504513536) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872975882246521225216) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882246521290752) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882246538067968) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975882246538067984) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975882246772752384) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872975882246772817920) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882247041187840) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975882315223990272) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975899838690492416) (nat_lit 59) .leaf)))))) (nat_lit
  1329227995784915872975899838690557952) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1329227995784915872975899838707335168) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975899838958862336) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872975899838958927872) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872975899839227297792) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872975900938202054656) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872976146129294983168) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872976146129294987264) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976146129294991360) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872976146129294995456) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872976146129311768576) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872976146129311772672) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976146129328549888) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976146129328549904) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872976146133589950464) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872976146133589954560) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872976146137884917760) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976146206604394496) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976164820992655360) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872976427604271702016) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915872976427604271706112) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872976427604288483328) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976427608566665216) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872976427608566669312) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872976427612861632512) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872976428703783325696) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872980368253945643008) (nat_lit 58) .leaf) (nat_lit
  1329227995784915872980368253963468800) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872980368253981294592) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872980368253981294608) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915872980368254214078464) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872980368254482513920) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872980368258240610304) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872980368262535577600) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872980368331255054336) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915872980385846668558336) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915872980649737512288256) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872984871853591887872) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872984871853842497536) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915872984871854109884416) (nat_lit 59) .leaf))))) (nat_lit
  1329227995784915872984871857869029376) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915872984871858136416256) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872984871858137464832) (nat_lit 59) .leaf) (nat_lit
  1329227995784915872984871862162948096) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922248356200448) (nat_lit 57) .leaf)) (nat_lit
  1329227995784915873047922248356204544) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922248372981760) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248372985856) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248373043200) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922248373047296) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873047922248389763072) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922248389767168) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248389824512) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922248389828608) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922248389885952) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047922248389890048) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922248624635904) (nat_lit 58) .leaf) (nat_lit
  1329227995784915873047922248624640000) (nat_lit 58) .leaf) (nat_lit
  1329227995784915873047922248641417216) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922317075677184) (nat_lit 58) .leaf)))) (nat_lit
  1329227995784915873047922317075681280) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915873047922317075742720) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922317092519936) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922317092524032) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922317092585472) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047922317109362688) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922317109366784) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922317109428224) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922321370644480) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922321370710016) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873047922321387487232) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922385795219456) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922385795284992) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922385812062208) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922385812127744) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047922385828904960) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047922390090186752) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922390090252288) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047922390107029504) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047922394385154048) (nat_lit 59) .leaf)))))))) (nat_lit
  1329227995784915873047939840542310400) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 1329227995784915873047939840559087616) (nat_lit 59) .leaf)
  (nat_lit 1329227995784915873047939840559091712) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939840559153152) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047939840575930368) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047939840575934464) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047939840575995904) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939840810680320) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939840810684416) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047939840810745856) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873047939840827523072) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873047939840827527168) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939841079115776) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047939909261852672) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047939909278629888) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047939909278695424) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873047939977981394944) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047957432728420352) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047957432745197568) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047957432745263104) (nat_lit 59) .leaf)))) (nat_lit
  1329227995784915873047957432762040320) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915873047957432996790272) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047957432996855808) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873047957433013633024) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873047957433265225728) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873047957501447962624) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873048203723332915200) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203723332919296) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203723349692416) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048203723349696512) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873048203723349700608) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873048203723349757952) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203723366473728) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203723366477824) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048203723366539264) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873048203727627878400) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873048203727627882496) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203727644659712) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203796347359232) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048203796347420672) (nat_lit 59) .leaf))))) (nat_lit
  1329227995784915873048203796364201984) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915873048203800642322432) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048203869361864704) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048221315518955520) (nat_lit 58) (.node .leaf (nat_lit
  1329227995784915873048221315518959616) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873048221315519021056) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873048221315535802368) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048240007216693248) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048485198309629952) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048485198309634048) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873048485198326407168) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873048485198326411264) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048485198343188480) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048485202604593152) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873048485202604597248) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873048485202621374464) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873048485206899560448) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048485275619037184) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873048503890007298048) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052425848000348160) (nat_lit 58) .leaf)))) (nat_lit
  1329227995784915873052425848000352256) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915873052425848000413696) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425848018178048) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425848018239488) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052425848018243584) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873052425848252006400) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873052425848252010496) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425848268783616) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425848268787712) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052425848520441856) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873052425852278538240) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873052425852295315456) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425920998014976) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052425920998080512) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052425921014857728) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873052425925292982272) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873052425994012524544) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052443440438050816) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052443440438116352) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052443440454893568) (nat_lit 59) .leaf)))))) (nat_lit
  1329227995784915873052443440706486272) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1329227995784915873052461032892596224) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052707327255248896) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873052707327255252992) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873052707327272030208) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873052707331550216192) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873052988806526930944) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873056929447646593024) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873056929447897202688) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873056929448147812352) (nat_lit 59) .leaf))) (nat_lit
  1329227995784915873056929451923734528) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915873056929452174344192) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873056929452192169984) (nat_lit 59) .leaf) (nat_lit
  1329227995784915873056929456200876032) (nat_lit 59) (.node .leaf (nat_lit
  1329227995784915873056929524920352768) (nat_lit 59) .leaf)) (nat_lit
  1329227995784915873056947040333856768) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1329227995784915873057210931177586688) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120560689152) (nat_lit 56) .leaf) (nat_lit
  2658455991569831745807614120560693248) (nat_lit 57) (.node .leaf (nat_lit
  2658455991569831745807614120560693265) (nat_lit 59) .leaf)))) (nat_lit
  2658455991569831745807614120560697344) (nat_lit 57) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745807614120560754688) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614120560754704) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614120560758784) (nat_lit 57) (.node .leaf (nat_lit
  2658455991569831745807614120560758801) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745807614120560759041) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120560820224) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614120560885760) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614120577474560) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807614120577474576) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745807614120577474577) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120577478657) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614120577536000) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614120577536016) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745807614120577540096) (nat_lit 58) .leaf)) (nat_lit
  2658455991569831745807614120577540112) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120577540113) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120577540370) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120577597440) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807614120577597456) (nat_lit 59) .leaf))))) (nat_lit
  2658455991569831745807614120577601536) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2658455991569831745807614120577601552) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120577662976) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614120577662992) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745807614120578519040) (nat_lit 58) .leaf)) (nat_lit
  2658455991569831745807614120578519056) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120578580480) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614120578580496) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120578584592) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745807614120594321424) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745807614120594321425) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120594382864) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120594444304) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614120595365904) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745807614120595427344) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745807614120596410384) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120829124608) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614120829190144) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614121097560064) (nat_lit 57) (.node .leaf (nat_lit
  2658455991569831745807614124855656448) (nat_lit 57) .leaf)))) (nat_lit
  2658455991569831745807614124855660544) (nat_lit 57) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745807614124855721984) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614124855726080) (nat_lit 57) .leaf) (nat_lit
  2658455991569831745807614129150623744) (nat_lit 57) (.node .leaf (nat_lit
  2658455991569831745807614189280296960) (nat_lit 58) .leaf)) (nat_lit
  2658455991569831745807614189280362496) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614189297139712) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807614189297139728) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807614193575198720) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807614193575264256) (nat_lit 58) .leaf))) (nat_lit
  2658455991569831745807614197870166016) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745807631712746864640) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807631712746930176) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807631712763707392) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807631712763707408) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745807631713015234560) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807631713015300096) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807631713283670016) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807632812258426880) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807895595537408000) (nat_lit 58) .leaf))))))) (nat_lit
  2658455991569831745807895595537412097) (nat_lit 58) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 2658455991569831745807895595554189312) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745807895595554189329) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745807895599832371200) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745807895599832375296) (nat_lit 58) .leaf)) (nat_lit
  2658455991569831745807895604127338496) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807896695049031680) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745812117720206934016) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745812117720206934032) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745812117720457543680) (nat_lit 58) .leaf))) (nat_lit
  2658455991569831745812117720724930560) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745812117724484075520) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745812117724751462400) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745812117728777994240) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745879671714598686720) (nat_lit 58) .leaf)) (nat_lit
  2658455991569831745879671714615402496) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671714615463936) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714615468032) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714615525376) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671714615529472) (nat_lit 59) .leaf)))) (nat_lit
  2658455991569831745879671714632249344) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745879671714632249361) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714632310784) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714632310800) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671714632372224) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879671714632372240) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671714633293824) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714633293840) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714633355264) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671714633355280) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745879671714633359376) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671714633359393) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671714867056640) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745879671714867118080) (nat_lit 58) (.node .leaf (nat_lit
  2658455991569831745879671714883899392) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879671714883903745) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671718893588480) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745879671718893649920) (nat_lit 58) .leaf) (nat_lit
  2658455991569831745879671718910431232) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671783318224896) (nat_lit 59) .leaf))))) (nat_lit
  2658455991569831745879671783335006208) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2658455991569831745879671783335067648) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671783351848960) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671783351848976) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671787613126656) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879671787613130752) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671787613192192) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671787629969408) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671787629973504) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879671791908093952) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745879671856332668928) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745879671856332734464) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671856349511680) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879671860627636224) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879689306784792576) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879689306801573888) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879689306801635328) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689306818416640) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689306818416656) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879689307053162496) (nat_lit 59) .leaf)))) (nat_lit
  2658455991569831745879689307053166592) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745879689307053228032) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689307070005248) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879689307070009344) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879689307321597952) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879689375504334848) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879706899239337984) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879706899256115200) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879706899507707904) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879707998750900224) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745879953189575335936) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745879953189592117248) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879953189592178688) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879953189608960000) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879953189608960016) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745879953193870299136) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745879953193870303232) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879953193870364672) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879953193887080448) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745879953193887145984) (nat_lit 59) .leaf)))))) (nat_lit
  2658455991569831745879953198165266432) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 2658455991569831745879953266884808704) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745879971881273069568) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745880234668847017984) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745880234668863795200) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745880234673141981184) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745880235768358641664) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175314261708800) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175314261708816) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745884175314512252928) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745884175314512314368) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745884175314762858496) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175318538784768) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175318538846208) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745884175318789390336) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745884175318789394432) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745884175318789455872) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175318807285760) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745884175322815922176) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745884175391535464448) (nat_lit 59) .leaf)))) (nat_lit
  2658455991569831745884192906948968448) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745884456797792636928) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745888678918435635200) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745888678918686244864) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745888678922712776704) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745951729377389715456) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745951729450387378176) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745951729450404220928) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745951746901124718592) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745951746969575821312) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745951746969827414016) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745951747042573484032) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745951764493310824448) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745951764493562417152) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745951764562013519872) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745952010783646887936) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745952010856644550656) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745952010856661393408) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745952010929659056128) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745952028375832993792) (nat_lit 59) .leaf))))) (nat_lit
  2658455991569831745952028376084586496) (nat_lit 59) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2658455991569831745952028448830656512) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745952047067782320128) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745952292262901723136) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745952292262918565888) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745952292335916228608) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745952310954599456768) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956232908567027712) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956232981313097728) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745956232981563641856) (nat_lit 59) .leaf))) (nat_lit
  2658455991569831745956233054309711872) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745956250500753133568) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956250501003677696) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956250573749747712) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745956268093189783552) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745956514387570270208) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2658455991569831745956514387820814336) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956514460566884352) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745956531980006920192) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745956532048744292352) (nat_lit 59) .leaf)))) (nat_lit
  2658455991569831745956795866824056832) (nat_lit 59) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745960736512490409984) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745960736512740954112) (nat_lit 59) .leaf) (nat_lit
  2658455991569831745960736585487024128) (nat_lit 59) (.node .leaf (nat_lit
  2658455991569831745960754104927059968) (nat_lit 59) .leaf)) (nat_lit
  2658455991569831745961017991744196608) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  3987683987354747618783478847928213520) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618783496367368249360) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618783496440364863488) (nat_lit 59) (.node .leaf (nat_lit
  3987683987354747618783760254185386001) (nat_lit 59) .leaf))) (nat_lit
  3987683987354747618783760327182000128) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  3987683987354747618783778946133663744) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618787982379105525776) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618787982452102139904) (nat_lit 59) (.node .leaf (nat_lit
  3987683987354747618787999971542175744) (nat_lit 59) .leaf)) (nat_lit
  3987683987354747618788263858359312384) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  3987683987354747618860339182039146496) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618860357800990810112) (nat_lit 59) .leaf) (nat_lit
  3987683987354747618860621687807946752) (nat_lit 59) (.node .leaf (nat_lit
  3987683987354747618864842713216458752) (nat_lit 59) .leaf)))))))))
theorem hP75 : tP75.all (stepPk (nat_lit 2640938750475477919784798344) (nat_lit 65535) As75 tP75)
  = true :=
  by decide +kernel
theorem hQ75 : tQ75.all (stepQk (nat_lit 2640938750475477919784798344) (nat_lit 2290649224)
  (nat_lit 92) Et75 tP75 tQ75) = true :=
  by decide +kernel
theorem class75 : PoleClass 3 7 A75 E75 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V75 (nat_lit 92) tP75 tQ75 p l
  :=
  poleClass_of_checks F75 (As := As75) (nz := (nat_lit 65535)) (Es := Es75)
    (Et := Et75) (C := C75) (mk := (nat_lit
      1713630080239299317701298131982760962778672217919138010763715691930616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP75 hQ75 (by decide +kernel)
theorem codes75 : codesOk 3 7 (nat_lit 99) A75 E75 tE75 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 75. -/
def tL75 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17895697) (nat_lit 0) .leaf)
  (nat_lit 17895698) (nat_lit 2) .leaf) (nat_lit 17895713) (nat_lit 1) (.node (.node .leaf
  (nat_lit 17895714) (nat_lit 2) .leaf) (nat_lit 17895953) (nat_lit 2) .leaf)) (nat_lit 17899793)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17899794) (nat_lit 2) .leaf) (nat_lit 17899809)
  (nat_lit 1) .leaf) (nat_lit 17903889) (nat_lit 0) (.node .leaf (nat_lit 17961233) (nat_lit 0)
  .leaf))) (nat_lit 17961234) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 17961249)
  (nat_lit 1) .leaf) (nat_lit 18944273) (nat_lit 0) .leaf) (nat_lit 18944274) (nat_lit 2) (.node
  (.node .leaf (nat_lit 18944289) (nat_lit 2) .leaf) (nat_lit 18948369) (nat_lit 0) .leaf))
  (nat_lit 19009809) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34672913) (nat_lit 0) .leaf)
  (nat_lit 34672914) (nat_lit 2) .leaf) (nat_lit 34672929) (nat_lit 1) (.node .leaf (nat_lit
  34673169) (nat_lit 2) .leaf)))) (nat_lit 34677009) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 34738449) (nat_lit 0) .leaf) (nat_lit 35721489) (nat_lit 0) .leaf)
  (nat_lit 51450129) (nat_lit 0) (.node (.node .leaf (nat_lit 286331153) (nat_lit 3) .leaf)
  (nat_lit 286331154) (nat_lit 3) .leaf)) (nat_lit 286331169) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 286331409) (nat_lit 3) .leaf) (nat_lit 286335249) (nat_lit 1) .leaf) (nat_lit
  286335265) (nat_lit 2) (.node .leaf (nat_lit 286335505) (nat_lit 2) .leaf))) (nat_lit 286339345)
  (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 286396689) (nat_lit 1) .leaf) (nat_lit
  286396705) (nat_lit 2) .leaf) (nat_lit 286400785) (nat_lit 1) (.node .leaf (nat_lit 287379729)
  (nat_lit 1) .leaf)) (nat_lit 287379745) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  287383825) (nat_lit 0) .leaf) (nat_lit 287445265) (nat_lit 0) .leaf) (nat_lit 287445281)
  (nat_lit 2) (.node .leaf (nat_lit 303108369) (nat_lit 0) .leaf))))) (nat_lit 303108385) (nat_lit
  1) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 303112465) (nat_lit 0) .leaf)
  (nat_lit 303173905) (nat_lit 0) .leaf) (nat_lit 304156945) (nat_lit 0) (.node (.node .leaf
  (nat_lit 304156961) (nat_lit 2) .leaf) (nat_lit 554766609) (nat_lit 3) .leaf)) (nat_lit
  554766610) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 554766625) (nat_lit 3) .leaf)
  (nat_lit 554766865) (nat_lit 3) .leaf) (nat_lit 554766881) (nat_lit 3) (.node .leaf (nat_lit
  554770705) (nat_lit 3) .leaf))) (nat_lit 554770721) (nat_lit 3) (.node (.node (.node (.node
  .leaf (nat_lit 554770961) (nat_lit 3) .leaf) (nat_lit 554774801) (nat_lit 2) .leaf) (nat_lit
  554832145) (nat_lit 3) (.node (.node .leaf (nat_lit 554832161) (nat_lit 3) .leaf) (nat_lit
  554836241) (nat_lit 1) .leaf)) (nat_lit 555815185) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 555815201) (nat_lit 3) .leaf) (nat_lit 555819281) (nat_lit 1) .leaf) (nat_lit
  555880721) (nat_lit 1) (.node .leaf (nat_lit 555880737) (nat_lit 3) .leaf)))) (nat_lit
  571543825) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 571543841) (nat_lit 3)
  .leaf) (nat_lit 571547921) (nat_lit 1) .leaf) (nat_lit 571609361) (nat_lit 1) (.node (.node
  .leaf (nat_lit 571609377) (nat_lit 2) .leaf) (nat_lit 572592401) (nat_lit 1) .leaf)) (nat_lit
  572592417) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 823206161) (nat_lit 3) .leaf)
  (nat_lit 823206177) (nat_lit 3) .leaf) (nat_lit 823267601) (nat_lit 3) (.node .leaf (nat_lit
  823267617) (nat_lit 3) .leaf))) (nat_lit 823271697) (nat_lit 3) (.node (.node (.node (.node
  .leaf (nat_lit 824250641) (nat_lit 3) .leaf) (nat_lit 824250657) (nat_lit 3) .leaf) (nat_lit
  824254737) (nat_lit 3) (.node .leaf (nat_lit 824316177) (nat_lit 3) .leaf)) (nat_lit 839979281)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 839979297) (nat_lit 3) .leaf) (nat_lit
  839983377) (nat_lit 3) .leaf) (nat_lit 840044817) (nat_lit 3) (.node .leaf (nat_lit 841027857)
  (nat_lit 3) .leaf))))))
theorem labs75 : tL75.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V75 (nat_lit 92) tP75 tQ75 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 75 with their checks. -/
noncomputable def cert75 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 99), A75, E75, tE75, tL75, _, class75, codes75, labs75⟩

end QED.FourLoop.SetThree.Num.PoleAll
