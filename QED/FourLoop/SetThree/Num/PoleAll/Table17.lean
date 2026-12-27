/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone16

/-!
# Classes of faces: tables of the pole orders

For the classes 44 to 44 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP44 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit
  17) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit 33) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 48) (nat_lit 9) .leaf) (nat_lit 49)
  (nat_lit 10) (.node (.node .leaf (nat_lit 50) (nat_lit 2) .leaf) (nat_lit 64) (nat_lit 9)
  .leaf))) (nat_lit 65) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 66) (nat_lit 2)
  .leaf) (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node (.node .leaf (nat_lit
  258) (nat_lit 2) .leaf) (nat_lit 274) (nat_lit 2) .leaf)) (nat_lit 512) (nat_lit 17) (.node
  (.node (.node .leaf (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514) (nat_lit 2) .leaf) (nat_lit
  4096) (nat_lit 25) (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf)))) (nat_lit 4098) (nat_lit 2)
  (.node (.node (.node (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4113)
  (nat_lit 3) .leaf) (nat_lit 4114) (nat_lit 3) (.node (.node .leaf (nat_lit 4128) (nat_lit 10)
  .leaf) (nat_lit 4129) (nat_lit 11) .leaf)) (nat_lit 4130) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 4144) (nat_lit 10) .leaf) (nat_lit 4145) (nat_lit 11) .leaf) (nat_lit 4146) (nat_lit 3)
  (.node (.node .leaf (nat_lit 4160) (nat_lit 10) .leaf) (nat_lit 4161) (nat_lit 11) .leaf)))
  (nat_lit 4162) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf)
  (nat_lit 4353) (nat_lit 3) .leaf) (nat_lit 4354) (nat_lit 3) (.node (.node .leaf (nat_lit 4370)
  (nat_lit 3) .leaf) (nat_lit 4387) (nat_lit 3) .leaf)) (nat_lit 4608) (nat_lit 18) (.node (.node
  (.node .leaf (nat_lit 4609) (nat_lit 19) .leaf) (nat_lit 4610) (nat_lit 3) .leaf) (nat_lit 4611)
  (nat_lit 3) (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf))))) (nat_lit 8193) (nat_lit 26)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf) (nat_lit 8208)
  (nat_lit 26) .leaf) (nat_lit 8209) (nat_lit 27) (.node (.node .leaf (nat_lit 8210) (nat_lit 3)
  .leaf) (nat_lit 8224) (nat_lit 10) .leaf)) (nat_lit 8225) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 8226) (nat_lit 3) .leaf) (nat_lit 8227) (nat_lit 3) .leaf) (nat_lit 8240)
  (nat_lit 10) (.node (.node .leaf (nat_lit 8241) (nat_lit 11) .leaf) (nat_lit 8242) (nat_lit 3)
  .leaf))) (nat_lit 8257) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 8258) (nat_lit
  3) .leaf) (nat_lit 8448) (nat_lit 26) .leaf) (nat_lit 8449) (nat_lit 27) (.node (.node .leaf
  (nat_lit 8450) (nat_lit 3) .leaf) (nat_lit 8451) (nat_lit 3) .leaf)) (nat_lit 8467) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 8704) (nat_lit 18) .leaf) (nat_lit 8705) (nat_lit 19) .leaf)
  (nat_lit 8706) (nat_lit 3) (.node .leaf (nat_lit 8707) (nat_lit 3) .leaf)))) (nat_lit 12288)
  (nat_lit 25) (.node (.node (.node (.node (.node .leaf (nat_lit 12289) (nat_lit 26) .leaf)
  (nat_lit 12290) (nat_lit 2) .leaf) (nat_lit 12291) (nat_lit 2) (.node (.node .leaf (nat_lit
  12304) (nat_lit 26) .leaf) (nat_lit 12305) (nat_lit 27) .leaf)) (nat_lit 12306) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 12307) (nat_lit 3) .leaf) (nat_lit 12320) (nat_lit 10)
  .leaf) (nat_lit 12321) (nat_lit 11) (.node .leaf (nat_lit 12322) (nat_lit 3) .leaf))) (nat_lit
  12323) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 12336) (nat_lit 10) .leaf)
  (nat_lit 12337) (nat_lit 11) .leaf) (nat_lit 12338) (nat_lit 3) (.node (.node .leaf (nat_lit
  12544) (nat_lit 26) .leaf) (nat_lit 12545) (nat_lit 27) .leaf)) (nat_lit 12546) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 12547) (nat_lit 3) .leaf) (nat_lit 12801) (nat_lit 19)
  .leaf) (nat_lit 12802) (nat_lit 3) (.node .leaf (nat_lit 12803) (nat_lit 3) .leaf)))))) (nat_lit
  65536) (nat_lit 33) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 65552)
  (nat_lit 10) .leaf) (nat_lit 65568) (nat_lit 10) .leaf) (nat_lit 65584) (nat_lit 10) (.node
  (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit 131104) (nat_lit 10) .leaf)) (nat_lit
  131120) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit
  1048592) (nat_lit 10) .leaf) (nat_lit 1048608) (nat_lit 10) (.node (.node .leaf (nat_lit
  1048624) (nat_lit 10) .leaf) (nat_lit 2097152) (nat_lit 41) .leaf))) (nat_lit 2097168) (nat_lit
  42) (.node (.node (.node (.node .leaf (nat_lit 2097184) (nat_lit 10) .leaf) (nat_lit 2097200)
  (nat_lit 10) .leaf) (nat_lit 16777216) (nat_lit 49) (.node (.node .leaf (nat_lit 16777232)
  (nat_lit 10) .leaf) (nat_lit 16777248) (nat_lit 10) .leaf)) (nat_lit 16777264) (nat_lit 10)
  (.node (.node (.node .leaf (nat_lit 16777280) (nat_lit 10) .leaf) (nat_lit 16777281) (nat_lit
  10) .leaf) (nat_lit 16781312) (nat_lit 26) (.node .leaf (nat_lit 16781328) (nat_lit 11)
  .leaf)))) (nat_lit 16781344) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  16781345) (nat_lit 11) .leaf) (nat_lit 16781360) (nat_lit 11) .leaf) (nat_lit 16781361) (nat_lit
  11) (.node (.node .leaf (nat_lit 16781362) (nat_lit 3) .leaf) (nat_lit 16781376) (nat_lit 11)
  .leaf)) (nat_lit 16781377) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 16781378) (nat_lit
  3) .leaf) (nat_lit 16781379) (nat_lit 3) .leaf) (nat_lit 16785408) (nat_lit 26) (.node .leaf
  (nat_lit 16785424) (nat_lit 27) .leaf))) (nat_lit 16785425) (nat_lit 27) (.node (.node (.node
  (.node .leaf (nat_lit 16785440) (nat_lit 11) .leaf) (nat_lit 16785441) (nat_lit 11) .leaf)
  (nat_lit 16785442) (nat_lit 3) (.node (.node .leaf (nat_lit 16785456) (nat_lit 11) .leaf)
  (nat_lit 16785457) (nat_lit 11) .leaf)) (nat_lit 16785458) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 16785459) (nat_lit 3) .leaf) (nat_lit 16785472) (nat_lit 11) .leaf) (nat_lit
  16785473) (nat_lit 11) (.node .leaf (nat_lit 16785474) (nat_lit 3) .leaf))))) (nat_lit 16785475)
  (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16785664) (nat_lit 26)
  .leaf) (nat_lit 16785665) (nat_lit 27) .leaf) (nat_lit 16785682) (nat_lit 3) (.node (.node .leaf
  (nat_lit 16785699) (nat_lit 3) .leaf) (nat_lit 16789504) (nat_lit 26) .leaf)) (nat_lit 16789505)
  (nat_lit 26) (.node (.node (.node .leaf (nat_lit 16789520) (nat_lit 27) .leaf) (nat_lit
  16789521) (nat_lit 27) .leaf) (nat_lit 16789522) (nat_lit 3) (.node (.node .leaf (nat_lit
  16789536) (nat_lit 11) .leaf) (nat_lit 16789537) (nat_lit 11) .leaf))) (nat_lit 16789538)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 16789539) (nat_lit 3) .leaf) (nat_lit
  16789552) (nat_lit 11) .leaf) (nat_lit 16789553) (nat_lit 11) (.node (.node .leaf (nat_lit
  16789554) (nat_lit 3) .leaf) (nat_lit 16789555) (nat_lit 3) .leaf)) (nat_lit 16789569) (nat_lit
  11) (.node (.node (.node .leaf (nat_lit 16789570) (nat_lit 3) .leaf) (nat_lit 16789571) (nat_lit
  3) .leaf) (nat_lit 16789760) (nat_lit 26) (.node .leaf (nat_lit 16789761) (nat_lit 27) .leaf))))
  (nat_lit 16789762) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 16789779)
  (nat_lit 3) .leaf) (nat_lit 16790017) (nat_lit 19) .leaf) (nat_lit 16790018) (nat_lit 3) (.node
  (.node .leaf (nat_lit 16790019) (nat_lit 3) .leaf) (nat_lit 16842752) (nat_lit 34) .leaf))
  (nat_lit 16842768) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 16842784) (nat_lit 11)
  .leaf) (nat_lit 16842800) (nat_lit 11) .leaf) (nat_lit 16842816) (nat_lit 11) (.node .leaf
  (nat_lit 16842817) (nat_lit 11) .leaf))) (nat_lit 16908288) (nat_lit 34) (.node (.node (.node
  (.node .leaf (nat_lit 16908304) (nat_lit 35) .leaf) (nat_lit 16908320) (nat_lit 11) .leaf)
  (nat_lit 16908336) (nat_lit 11) (.node (.node .leaf (nat_lit 16908352) (nat_lit 11) .leaf)
  (nat_lit 17825792) (nat_lit 42) .leaf)) (nat_lit 17825808) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 17825824) (nat_lit 11) .leaf) (nat_lit 17825840) (nat_lit 11) .leaf) (nat_lit
  17825856) (nat_lit 11) (.node .leaf (nat_lit 17825857) (nat_lit 11) .leaf))))))) (nat_lit
  18874368) (nat_lit 42) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  18874384) (nat_lit 43) .leaf) (nat_lit 18874400) (nat_lit 11) .leaf) (nat_lit 18874416) (nat_lit
  11) (.node (.node .leaf (nat_lit 18874432) (nat_lit 11) .leaf) (nat_lit 33554432) (nat_lit 49)
  .leaf)) (nat_lit 33554448) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 33554464) (nat_lit
  10) .leaf) (nat_lit 33554480) (nat_lit 10) .leaf) (nat_lit 33558528) (nat_lit 50) (.node (.node
  .leaf (nat_lit 33558544) (nat_lit 51) .leaf) (nat_lit 33558560) (nat_lit 11) .leaf))) (nat_lit
  33558576) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 33558592) (nat_lit 11) .leaf)
  (nat_lit 33558593) (nat_lit 11) .leaf) (nat_lit 33562624) (nat_lit 26) (.node (.node .leaf
  (nat_lit 33562640) (nat_lit 27) .leaf) (nat_lit 33562656) (nat_lit 11) .leaf)) (nat_lit
  33562657) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 33562672) (nat_lit 11) .leaf)
  (nat_lit 33562673) (nat_lit 11) .leaf) (nat_lit 33562674) (nat_lit 3) (.node .leaf (nat_lit
  33562688) (nat_lit 11) .leaf)))) (nat_lit 33562689) (nat_lit 11) (.node (.node (.node (.node
  (.node .leaf (nat_lit 33562690) (nat_lit 3) .leaf) (nat_lit 33562691) (nat_lit 3) .leaf)
  (nat_lit 33566720) (nat_lit 26) (.node (.node .leaf (nat_lit 33566736) (nat_lit 27) .leaf)
  (nat_lit 33566737) (nat_lit 27) .leaf)) (nat_lit 33566752) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 33566753) (nat_lit 11) .leaf) (nat_lit 33566754) (nat_lit 3) .leaf) (nat_lit
  33566768) (nat_lit 11) (.node (.node .leaf (nat_lit 33566769) (nat_lit 11) .leaf) (nat_lit
  33566770) (nat_lit 3) .leaf))) (nat_lit 33566771) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 33566785) (nat_lit 11) .leaf) (nat_lit 33566786) (nat_lit 3) .leaf) (nat_lit 33566787)
  (nat_lit 3) (.node (.node .leaf (nat_lit 33566977) (nat_lit 27) .leaf) (nat_lit 33566994)
  (nat_lit 3) .leaf)) (nat_lit 33567011) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 33619968)
  (nat_lit 50) .leaf) (nat_lit 33619984) (nat_lit 51) .leaf) (nat_lit 33620000) (nat_lit 11)
  (.node .leaf (nat_lit 33620016) (nat_lit 11) .leaf))))) (nat_lit 33620032) (nat_lit 11) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 33624064) (nat_lit 50) .leaf) (nat_lit
  33624080) (nat_lit 51) .leaf) (nat_lit 33624096) (nat_lit 11) (.node (.node .leaf (nat_lit
  33624112) (nat_lit 11) .leaf) (nat_lit 33624128) (nat_lit 11) .leaf)) (nat_lit 33624129)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 33685504) (nat_lit 34) .leaf) (nat_lit
  33685520) (nat_lit 35) .leaf) (nat_lit 33685536) (nat_lit 11) (.node (.node .leaf (nat_lit
  33685552) (nat_lit 11) .leaf) (nat_lit 33685568) (nat_lit 11) .leaf))) (nat_lit 34603008)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 34603024) (nat_lit 51) .leaf) (nat_lit
  34603040) (nat_lit 11) .leaf) (nat_lit 34603056) (nat_lit 11) (.node (.node .leaf (nat_lit
  34603072) (nat_lit 11) .leaf) (nat_lit 34607104) (nat_lit 50) .leaf)) (nat_lit 34607120)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 34607136) (nat_lit 11) .leaf) (nat_lit
  34607152) (nat_lit 11) .leaf) (nat_lit 34607168) (nat_lit 11) (.node .leaf (nat_lit 34607169)
  (nat_lit 11) .leaf)))) (nat_lit 35651584) (nat_lit 42) (.node (.node (.node (.node (.node .leaf
  (nat_lit 35651600) (nat_lit 43) .leaf) (nat_lit 35651616) (nat_lit 11) .leaf) (nat_lit 35651632)
  (nat_lit 11) (.node (.node .leaf (nat_lit 35651648) (nat_lit 11) .leaf) (nat_lit 50331664)
  (nat_lit 50) .leaf)) (nat_lit 50331680) (nat_lit 10) (.node (.node (.node .leaf (nat_lit
  50335744) (nat_lit 50) .leaf) (nat_lit 50335760) (nat_lit 51) .leaf) (nat_lit 50335776) (nat_lit
  11) (.node .leaf (nat_lit 50335792) (nat_lit 11) .leaf))) (nat_lit 50339840) (nat_lit 26) (.node
  (.node (.node (.node .leaf (nat_lit 50339856) (nat_lit 27) .leaf) (nat_lit 50339872) (nat_lit
  11) .leaf) (nat_lit 50339888) (nat_lit 11) (.node (.node .leaf (nat_lit 50339904) (nat_lit 11)
  .leaf) (nat_lit 50339905) (nat_lit 11) .leaf)) (nat_lit 50343952) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 50343968) (nat_lit 11) .leaf) (nat_lit 50343969) (nat_lit 11) .leaf)
  (nat_lit 50343984) (nat_lit 11) (.node .leaf (nat_lit 50343985) (nat_lit 11) .leaf))))))
  (nat_lit 50343986) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  50344001) (nat_lit 11) .leaf) (nat_lit 50344002) (nat_lit 3) .leaf) (nat_lit 50344003) (nat_lit
  3) (.node (.node .leaf (nat_lit 50397184) (nat_lit 50) .leaf) (nat_lit 50397200) (nat_lit 51)
  .leaf)) (nat_lit 50397216) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 50401280) (nat_lit
  50) .leaf) (nat_lit 50401296) (nat_lit 51) .leaf) (nat_lit 50401312) (nat_lit 11) (.node (.node
  .leaf (nat_lit 50401328) (nat_lit 11) .leaf) (nat_lit 50405392) (nat_lit 27) .leaf))) (nat_lit
  50405408) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 50405424) (nat_lit 11) .leaf)
  (nat_lit 50405440) (nat_lit 11) .leaf) (nat_lit 50405441) (nat_lit 11) (.node (.node .leaf
  (nat_lit 50462736) (nat_lit 35) .leaf) (nat_lit 50462752) (nat_lit 11) .leaf)) (nat_lit
  50462768) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 50466832) (nat_lit 35) .leaf)
  (nat_lit 50466848) (nat_lit 11) .leaf) (nat_lit 50466864) (nat_lit 11) (.node .leaf (nat_lit
  50466880) (nat_lit 11) .leaf)))) (nat_lit 51380224) (nat_lit 50) (.node (.node (.node (.node
  (.node .leaf (nat_lit 51380240) (nat_lit 51) .leaf) (nat_lit 51380256) (nat_lit 11) .leaf)
  (nat_lit 51384320) (nat_lit 50) (.node (.node .leaf (nat_lit 51384336) (nat_lit 51) .leaf)
  (nat_lit 51384352) (nat_lit 11) .leaf)) (nat_lit 51384368) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 51388432) (nat_lit 27) .leaf) (nat_lit 51388448) (nat_lit 11) .leaf) (nat_lit
  51388464) (nat_lit 11) (.node .leaf (nat_lit 51388480) (nat_lit 11) .leaf))) (nat_lit 51388481)
  (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 51445776) (nat_lit 51) .leaf) (nat_lit
  51445792) (nat_lit 11) .leaf) (nat_lit 51445808) (nat_lit 11) (.node (.node .leaf (nat_lit
  51449872) (nat_lit 51) .leaf) (nat_lit 51449888) (nat_lit 11) .leaf)) (nat_lit 51449904)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 51449920) (nat_lit 11) .leaf) (nat_lit
  51454000) (nat_lit 11) .leaf) (nat_lit 51454017) (nat_lit 11) (.node .leaf (nat_lit 52428816)
  (nat_lit 43) .leaf))))) (nat_lit 52428832) (nat_lit 11) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 52428848) (nat_lit 11) .leaf) (nat_lit 52432912) (nat_lit 43) .leaf)
  (nat_lit 52432928) (nat_lit 11) (.node (.node .leaf (nat_lit 52432944) (nat_lit 11) .leaf)
  (nat_lit 52432960) (nat_lit 11) .leaf)) (nat_lit 268435456) (nat_lit 57) (.node (.node (.node
  .leaf (nat_lit 268439552) (nat_lit 26) .leaf) (nat_lit 268443648) (nat_lit 26) .leaf) (nat_lit
  536870912) (nat_lit 57) (.node (.node .leaf (nat_lit 536875008) (nat_lit 58) .leaf) (nat_lit
  4294967296) (nat_lit 65) .leaf))) (nat_lit 4294967552) (nat_lit 18) (.node (.node (.node (.node
  .leaf (nat_lit 4295032832) (nat_lit 34) .leaf) (nat_lit 4295098368) (nat_lit 34) .leaf) (nat_lit
  4295098384) (nat_lit 34) (.node (.node .leaf (nat_lit 4311875584) (nat_lit 34) .leaf) (nat_lit
  4311875600) (nat_lit 35) .leaf)) (nat_lit 4311875616) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 4563402752) (nat_lit 58) .leaf) (nat_lit 4831838208) (nat_lit 58) .leaf) (nat_lit
  8589934592) (nat_lit 65) (.node .leaf (nat_lit 8590000128) (nat_lit 66) .leaf)))) (nat_lit
  8590065664) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit 8858370048) (nat_lit
  66) .leaf) (nat_lit 8858435584) (nat_lit 66) .leaf) (nat_lit 9126805504) (nat_lit 58) (.node
  (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit 68719476992) (nat_lit 18)
  .leaf)) (nat_lit 68720525312) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 68721573888)
  (nat_lit 42) .leaf) (nat_lit 68721573904) (nat_lit 42) .leaf) (nat_lit 68738351104) (nat_lit 42)
  (.node .leaf (nat_lit 68738351120) (nat_lit 43) .leaf))) (nat_lit 68738351136) (nat_lit 11)
  (.node (.node (.node (.node .leaf (nat_lit 68987912192) (nat_lit 58) .leaf) (nat_lit
  69256347648) (nat_lit 58) .leaf) (nat_lit 137438953472) (nat_lit 73) (.node (.node .leaf
  (nat_lit 137440002048) (nat_lit 74) .leaf) (nat_lit 137441050624) (nat_lit 42) .leaf)) (nat_lit
  137707388928) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 137708437504) (nat_lit 74) .leaf)
  (nat_lit 137975824384) (nat_lit 58) .leaf) (nat_lit 1099511627776) (nat_lit 81) (.node .leaf
  (nat_lit 1099511628032) (nat_lit 18) .leaf)))))))) (nat_lit 1099511631872) (nat_lit 26) (.node
  (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1099511632128) (nat_lit
  19) .leaf) (nat_lit 1099511632384) (nat_lit 19) .leaf) (nat_lit 1099511635968) (nat_lit 26)
  (.node (.node .leaf (nat_lit 1099511636224) (nat_lit 27) .leaf) (nat_lit 1099511636480) (nat_lit
  19) .leaf)) (nat_lit 1099511636481) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  1099511640064) (nat_lit 26) .leaf) (nat_lit 1099511640320) (nat_lit 27) .leaf) (nat_lit
  1099511640321) (nat_lit 27) (.node (.node .leaf (nat_lit 1099511640577) (nat_lit 19) .leaf)
  (nat_lit 1099511640578) (nat_lit 3) .leaf))) (nat_lit 1099528404992) (nat_lit 50) (.node (.node
  (.node (.node .leaf (nat_lit 1099528409088) (nat_lit 27) .leaf) (nat_lit 1099528413184) (nat_lit
  27) .leaf) (nat_lit 1099528413440) (nat_lit 27) (.node (.node .leaf (nat_lit 1099528413441)
  (nat_lit 27) .leaf) (nat_lit 1099528417280) (nat_lit 27) .leaf)) (nat_lit 1099528417281)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1099528417536) (nat_lit 27) .leaf) (nat_lit
  1099528417537) (nat_lit 27) .leaf) (nat_lit 1099528417538) (nat_lit 3) (.node .leaf (nat_lit
  1099528417793) (nat_lit 19) .leaf)))) (nat_lit 1099528417794) (nat_lit 3) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1099528417795) (nat_lit 3) .leaf) (nat_lit 1099545182208) (nat_lit
  50) .leaf) (nat_lit 1099545182224) (nat_lit 50) (.node (.node .leaf (nat_lit 1099545182240)
  (nat_lit 10) .leaf) (nat_lit 1099545186304) (nat_lit 51) .leaf)) (nat_lit 1099545186320)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1099545186336) (nat_lit 11) .leaf) (nat_lit
  1099545190400) (nat_lit 27) .leaf) (nat_lit 1099545190416) (nat_lit 27) (.node (.node .leaf
  (nat_lit 1099545190432) (nat_lit 11) .leaf) (nat_lit 1099545190433) (nat_lit 11) .leaf)))
  (nat_lit 1099545194496) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 1099545194512)
  (nat_lit 27) .leaf) (nat_lit 1099545194513) (nat_lit 27) .leaf) (nat_lit 1099545194528) (nat_lit
  11) (.node (.node .leaf (nat_lit 1099545194529) (nat_lit 11) .leaf) (nat_lit 1099545194530)
  (nat_lit 3) .leaf)) (nat_lit 1099545194752) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  1099545194753) (nat_lit 27) .leaf) (nat_lit 1099545194770) (nat_lit 3) .leaf) (nat_lit
  1099545194787) (nat_lit 3) (.node .leaf (nat_lit 1099545247744) (nat_lit 50) .leaf))))) (nat_lit
  1099545247760) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1099545247776) (nat_lit 11) .leaf) (nat_lit 1099545251840) (nat_lit 51) .leaf) (nat_lit
  1099545251856) (nat_lit 51) (.node (.node .leaf (nat_lit 1099545251872) (nat_lit 11) .leaf)
  (nat_lit 1099546230784) (nat_lit 50) .leaf)) (nat_lit 1099546230800) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 1099546230816) (nat_lit 11) .leaf) (nat_lit 1099546234880) (nat_lit 51)
  .leaf) (nat_lit 1099546234896) (nat_lit 51) (.node (.node .leaf (nat_lit 1099546234912) (nat_lit
  11) .leaf) (nat_lit 1099561959440) (nat_lit 50) .leaf))) (nat_lit 1099561959456) (nat_lit 10)
  (.node (.node (.node (.node .leaf (nat_lit 1099561963520) (nat_lit 51) .leaf) (nat_lit
  1099561963536) (nat_lit 51) .leaf) (nat_lit 1099561963552) (nat_lit 11) (.node (.node .leaf
  (nat_lit 1099561963568) (nat_lit 11) .leaf) (nat_lit 1099561967616) (nat_lit 27) .leaf))
  (nat_lit 1099561967632) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1099561967648) (nat_lit
  11) .leaf) (nat_lit 1099561967664) (nat_lit 11) .leaf) (nat_lit 1099561967680) (nat_lit 11)
  (.node .leaf (nat_lit 1099561967681) (nat_lit 11) .leaf)))) (nat_lit 1099561971712) (nat_lit 27)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1099561971728) (nat_lit 27) .leaf) (nat_lit
  1099561971744) (nat_lit 11) .leaf) (nat_lit 1099561971745) (nat_lit 11) (.node (.node .leaf
  (nat_lit 1099561971760) (nat_lit 11) .leaf) (nat_lit 1099561971761) (nat_lit 11) .leaf))
  (nat_lit 1099561971762) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1099561971777) (nat_lit
  11) .leaf) (nat_lit 1099561971778) (nat_lit 3) .leaf) (nat_lit 1099561971779) (nat_lit 3) (.node
  .leaf (nat_lit 1099562024960) (nat_lit 50) .leaf))) (nat_lit 1099562024976) (nat_lit 51) (.node
  (.node (.node (.node .leaf (nat_lit 1099562024992) (nat_lit 11) .leaf) (nat_lit 1099562029056)
  (nat_lit 51) .leaf) (nat_lit 1099562029072) (nat_lit 51) (.node (.node .leaf (nat_lit
  1099562029088) (nat_lit 11) .leaf) (nat_lit 1099562029104) (nat_lit 11) .leaf)) (nat_lit
  1099562033152) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1099562033168) (nat_lit 27)
  .leaf) (nat_lit 1099562033184) (nat_lit 11) .leaf) (nat_lit 1099562033200) (nat_lit 11) (.node
  .leaf (nat_lit 1099562033216) (nat_lit 11) .leaf)))))) (nat_lit 1099562033217) (nat_lit 11)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1099562090512) (nat_lit 35)
  .leaf) (nat_lit 1099562090528) (nat_lit 11) .leaf) (nat_lit 1099562090544) (nat_lit 11) (.node
  (.node .leaf (nat_lit 1099562094592) (nat_lit 35) .leaf) (nat_lit 1099562094608) (nat_lit 35)
  .leaf)) (nat_lit 1099562094624) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 1099562094640)
  (nat_lit 11) .leaf) (nat_lit 1099562094656) (nat_lit 11) .leaf) (nat_lit 1099563008000) (nat_lit
  50) (.node (.node .leaf (nat_lit 1099563008016) (nat_lit 51) .leaf) (nat_lit 1099563008032)
  (nat_lit 11) .leaf))) (nat_lit 1099563012096) (nat_lit 51) (.node (.node (.node (.node .leaf
  (nat_lit 1099563012112) (nat_lit 51) .leaf) (nat_lit 1099563012128) (nat_lit 11) .leaf) (nat_lit
  1099563012144) (nat_lit 11) (.node (.node .leaf (nat_lit 1099563016192) (nat_lit 27) .leaf)
  (nat_lit 1099563016208) (nat_lit 27) .leaf)) (nat_lit 1099563016224) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 1099563016240) (nat_lit 11) .leaf) (nat_lit 1099563016256) (nat_lit 11)
  .leaf) (nat_lit 1099563016257) (nat_lit 11) (.node .leaf (nat_lit 1099563073552) (nat_lit 51)
  .leaf)))) (nat_lit 1099563073568) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  1099563073584) (nat_lit 11) .leaf) (nat_lit 1099563077632) (nat_lit 51) .leaf) (nat_lit
  1099563077648) (nat_lit 51) (.node (.node .leaf (nat_lit 1099563077664) (nat_lit 11) .leaf)
  (nat_lit 1099563077680) (nat_lit 11) .leaf)) (nat_lit 1099563077696) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 1099563081744) (nat_lit 27) .leaf) (nat_lit 1099563081760) (nat_lit 11)
  .leaf) (nat_lit 1099563081776) (nat_lit 11) (.node .leaf (nat_lit 1099563081793) (nat_lit 11)
  .leaf))) (nat_lit 1099564056592) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  1099564056608) (nat_lit 11) .leaf) (nat_lit 1099564056624) (nat_lit 11) .leaf) (nat_lit
  1099564060672) (nat_lit 43) (.node (.node .leaf (nat_lit 1099564060688) (nat_lit 43) .leaf)
  (nat_lit 1099564060704) (nat_lit 11) .leaf)) (nat_lit 1099564060720) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 1099564060736) (nat_lit 11) .leaf) (nat_lit 1099780063232) (nat_lit 58)
  .leaf) (nat_lit 1099780067328) (nat_lit 27) (.node .leaf (nat_lit 1099780071424) (nat_lit 27)
  .leaf))))) (nat_lit 1100048498688) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1100048502784) (nat_lit 59) .leaf) (nat_lit 1103806595072) (nat_lit 66) .leaf) (nat_lit
  1103806595328) (nat_lit 19) (.node (.node .leaf (nat_lit 1103823437824) (nat_lit 35) .leaf)
  (nat_lit 1103840280576) (nat_lit 35) .leaf)) (nat_lit 1103840280592) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 1103840280608) (nat_lit 11) .leaf) (nat_lit 1104075030528) (nat_lit 59)
  .leaf) (nat_lit 1104343465984) (nat_lit 59) (.node (.node .leaf (nat_lit 1108101562368) (nat_lit
  66) .leaf) (nat_lit 1108101627904) (nat_lit 66) .leaf))) (nat_lit 1108118470656) (nat_lit 35)
  (.node (.node (.node (.node .leaf (nat_lit 1108369997824) (nat_lit 67) .leaf) (nat_lit
  1108370063360) (nat_lit 67) .leaf) (nat_lit 1108638433280) (nat_lit 59) (.node (.node .leaf
  (nat_lit 1168231104512) (nat_lit 74) .leaf) (nat_lit 1168231104768) (nat_lit 19) .leaf))
  (nat_lit 1168248930304) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 1168266756096) (nat_lit
  43) .leaf) (nat_lit 1168266756112) (nat_lit 43) .leaf) (nat_lit 1168266756128) (nat_lit 11)
  (.node .leaf (nat_lit 1168499539968) (nat_lit 59) .leaf)))) (nat_lit 1168767975424) (nat_lit 59)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1173062942720) (nat_lit 59) .leaf) (nat_lit
  1236950581248) (nat_lit 74) .leaf) (nat_lit 1236951629824) (nat_lit 74) (.node (.node .leaf
  (nat_lit 1236969455616) (nat_lit 43) .leaf) (nat_lit 1237219016704) (nat_lit 75) .leaf))
  (nat_lit 1237220065280) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 1237487452160) (nat_lit
  59) .leaf) (nat_lit 2199023255552) (nat_lit 81) .leaf) (nat_lit 2199023259648) (nat_lit 82)
  (.node .leaf (nat_lit 2199023259904) (nat_lit 83) .leaf))) (nat_lit 2199023263744) (nat_lit 26)
  (.node (.node (.node (.node .leaf (nat_lit 2199023264000) (nat_lit 27) .leaf) (nat_lit
  2199023267840) (nat_lit 26) .leaf) (nat_lit 2199023268096) (nat_lit 27) (.node (.node .leaf
  (nat_lit 2199040032768) (nat_lit 82) .leaf) (nat_lit 2199040036864) (nat_lit 83) .leaf))
  (nat_lit 2199040040960) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 2199040041216) (nat_lit
  27) .leaf) (nat_lit 2199040045056) (nat_lit 27) .leaf) (nat_lit 2199040045312) (nat_lit 27)
  (.node .leaf (nat_lit 2199056809984) (nat_lit 50) .leaf))))))) (nat_lit 2199056814080) (nat_lit
  51) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2199056818176)
  (nat_lit 27) .leaf) (nat_lit 2199056822272) (nat_lit 27) .leaf) (nat_lit 2199056822528) (nat_lit
  27) (.node (.node .leaf (nat_lit 2199056822529) (nat_lit 27) .leaf) (nat_lit 2199073591296)
  (nat_lit 51) .leaf)) (nat_lit 2199073591312) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  2199073595392) (nat_lit 27) .leaf) (nat_lit 2199073595408) (nat_lit 27) .leaf) (nat_lit
  2199073599488) (nat_lit 27) (.node (.node .leaf (nat_lit 2199073599504) (nat_lit 27) .leaf)
  (nat_lit 2199073599520) (nat_lit 11) .leaf))) (nat_lit 2199073599521) (nat_lit 11) (.node (.node
  (.node (.node .leaf (nat_lit 2199073652736) (nat_lit 50) .leaf) (nat_lit 2199073652752) (nat_lit
  51) .leaf) (nat_lit 2199073656832) (nat_lit 51) (.node (.node .leaf (nat_lit 2199073656848)
  (nat_lit 51) .leaf) (nat_lit 2199073660928) (nat_lit 27) .leaf)) (nat_lit 2199073660944)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 2199073660960) (nat_lit 11) .leaf) (nat_lit
  2199074635776) (nat_lit 50) .leaf) (nat_lit 2199074635792) (nat_lit 51) (.node .leaf (nat_lit
  2199074639872) (nat_lit 51) .leaf)))) (nat_lit 2199074639888) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 2199074643968) (nat_lit 27) .leaf) (nat_lit 2199074643984) (nat_lit
  27) .leaf) (nat_lit 2199074644000) (nat_lit 11) (.node (.node .leaf (nat_lit 2199074701328)
  (nat_lit 51) .leaf) (nat_lit 2199074705408) (nat_lit 51) .leaf)) (nat_lit 2199074705424)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 2199074705440) (nat_lit 11) .leaf) (nat_lit
  2199074709504) (nat_lit 27) .leaf) (nat_lit 2199074709520) (nat_lit 27) (.node .leaf (nat_lit
  2199074709536) (nat_lit 11) .leaf))) (nat_lit 2199291691008) (nat_lit 82) (.node (.node (.node
  (.node .leaf (nat_lit 2199291695104) (nat_lit 83) .leaf) (nat_lit 2199291699200) (nat_lit 27)
  .leaf) (nat_lit 2199308468224) (nat_lit 82) (.node (.node .leaf (nat_lit 2199308472320) (nat_lit
  83) .leaf) (nat_lit 2199308476416) (nat_lit 27) .leaf)) (nat_lit 2199560130560) (nat_lit 59)
  (.node (.node (.node .leaf (nat_lit 2203318222848) (nat_lit 82) .leaf) (nat_lit 2203318226944)
  (nat_lit 82) .leaf) (nat_lit 2203318227200) (nat_lit 83) (.node .leaf (nat_lit 2203335000064)
  (nat_lit 82) .leaf))))) (nat_lit 2203335004160) (nat_lit 83) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 2203351842816) (nat_lit 51) .leaf) (nat_lit 2203351846912) (nat_lit 51)
  .leaf) (nat_lit 2203368685584) (nat_lit 35) (.node (.node .leaf (nat_lit 2203368689664) (nat_lit
  35) .leaf) (nat_lit 2203368689680) (nat_lit 35) .leaf)) (nat_lit 2203368689696) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 2203586658304) (nat_lit 83) .leaf) (nat_lit 2203586662400)
  (nat_lit 83) .leaf) (nat_lit 2203603435520) (nat_lit 83) (.node (.node .leaf (nat_lit
  2203603439616) (nat_lit 83) .leaf) (nat_lit 2203855093760) (nat_lit 59) .leaf))) (nat_lit
  2203855097856) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 2207613190144) (nat_lit
  66) .leaf) (nat_lit 2207630032896) (nat_lit 67) .leaf) (nat_lit 2207646875648) (nat_lit 35)
  (.node (.node .leaf (nat_lit 2207881625600) (nat_lit 67) .leaf) (nat_lit 2207898468352) (nat_lit
  67) .leaf)) (nat_lit 2208150061056) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2267742732288) (nat_lit 82) .leaf) (nat_lit 2267742736384) (nat_lit 82) .leaf) (nat_lit
  2267742736640) (nat_lit 83) (.node .leaf (nat_lit 2267759509504) (nat_lit 82) .leaf)))) (nat_lit
  2267759513600) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit 2267777335296)
  (nat_lit 51) .leaf) (nat_lit 2267777339392) (nat_lit 51) .leaf) (nat_lit 2267795161104) (nat_lit
  43) (.node (.node .leaf (nat_lit 2267795165184) (nat_lit 43) .leaf) (nat_lit 2267795165200)
  (nat_lit 43) .leaf)) (nat_lit 2267795165216) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  2268011167744) (nat_lit 83) .leaf) (nat_lit 2268011171840) (nat_lit 83) .leaf) (nat_lit
  2268027944960) (nat_lit 83) (.node .leaf (nat_lit 2268027949056) (nat_lit 83) .leaf))) (nat_lit
  2268279603200) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 2268279607296) (nat_lit
  59) .leaf) (nat_lit 2272306135040) (nat_lit 83) .leaf) (nat_lit 2272322912256) (nat_lit 83)
  (.node (.node .leaf (nat_lit 2272574570496) (nat_lit 59) .leaf) (nat_lit 2276869537792) (nat_lit
  59) .leaf)) (nat_lit 2336462209024) (nat_lit 74) (.node (.node (.node .leaf (nat_lit
  2336480034816) (nat_lit 75) .leaf) (nat_lit 2336497860608) (nat_lit 43) .leaf) (nat_lit
  2336730644480) (nat_lit 75) (.node .leaf (nat_lit 2336748470272) (nat_lit 75) .leaf))))))
  (nat_lit 2336999079936) (nat_lit 59) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 2341294047232) (nat_lit 59) .leaf) (nat_lit 3298534887424) (nat_lit 82) .leaf) (nat_lit
  3298534891520) (nat_lit 26) (.node (.node .leaf (nat_lit 3298551660544) (nat_lit 82) .leaf)
  (nat_lit 3298551664640) (nat_lit 83) .leaf)) (nat_lit 3298551668736) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 3298551672832) (nat_lit 27) .leaf) (nat_lit 3298568437760) (nat_lit 50)
  .leaf) (nat_lit 3298568441856) (nat_lit 51) (.node (.node .leaf (nat_lit 3298568445952) (nat_lit
  27) .leaf) (nat_lit 3298568450048) (nat_lit 27) .leaf))) (nat_lit 3298585219072) (nat_lit 51)
  (.node (.node (.node (.node .leaf (nat_lit 3298585223168) (nat_lit 27) .leaf) (nat_lit
  3298585227264) (nat_lit 27) .leaf) (nat_lit 3298820100096) (nat_lit 83) (.node (.node .leaf
  (nat_lit 3302829850624) (nat_lit 82) .leaf) (nat_lit 3302829854720) (nat_lit 82) .leaf))
  (nat_lit 3302846627840) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 3302846631936) (nat_lit
  83) .leaf) (nat_lit 3302846636032) (nat_lit 27) .leaf) (nat_lit 3302863405056) (nat_lit 50)
  (.node .leaf (nat_lit 3302863409152) (nat_lit 51) .leaf)))) (nat_lit 3302863413248) (nat_lit 27)
  (.node (.node (.node (.node (.node .leaf (nat_lit 3302880251904) (nat_lit 51) .leaf) (nat_lit
  3302880256000) (nat_lit 27) .leaf) (nat_lit 3303098286080) (nat_lit 83) (.node (.node .leaf
  (nat_lit 3303098290176) (nat_lit 83) .leaf) (nat_lit 3303115063296) (nat_lit 83) .leaf))
  (nat_lit 3303115067392) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 3303115071488) (nat_lit
  27) .leaf) (nat_lit 3303131844608) (nat_lit 51) .leaf) (nat_lit 3303131848704) (nat_lit 27)
  (.node .leaf (nat_lit 3307141595136) (nat_lit 66) .leaf))) (nat_lit 3307141599232) (nat_lit 67)
  (.node (.node (.node (.node .leaf (nat_lit 3307158437888) (nat_lit 51) .leaf) (nat_lit
  3307158441984) (nat_lit 51) .leaf) (nat_lit 3307175284736) (nat_lit 35) (.node (.node .leaf
  (nat_lit 3307410030592) (nat_lit 67) .leaf) (nat_lit 3307410034688) (nat_lit 67) .leaf))
  (nat_lit 3307426877440) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 3307678470144) (nat_lit
  59) .leaf) (nat_lit 3367254360064) (nat_lit 82) .leaf) (nat_lit 3367254364160) (nat_lit 82)
  (.node .leaf (nat_lit 3367271137280) (nat_lit 82) .leaf))))) (nat_lit 3367271141376) (nat_lit
  83) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 3367271145472) (nat_lit 27) .leaf)
  (nat_lit 3367287914496) (nat_lit 50) .leaf) (nat_lit 3367287918592) (nat_lit 51) (.node (.node
  .leaf (nat_lit 3367287922688) (nat_lit 27) .leaf) (nat_lit 3367305744384) (nat_lit 51) .leaf))
  (nat_lit 3367305748480) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 3367522795520) (nat_lit
  83) .leaf) (nat_lit 3367522799616) (nat_lit 83) .leaf) (nat_lit 3367539572736) (nat_lit 83)
  (.node (.node .leaf (nat_lit 3367539576832) (nat_lit 83) .leaf) (nat_lit 3367539580928) (nat_lit
  27) .leaf))) (nat_lit 3367556354048) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  3367556358144) (nat_lit 27) .leaf) (nat_lit 3371566104576) (nat_lit 82) .leaf) (nat_lit
  3371566108672) (nat_lit 83) (.node (.node .leaf (nat_lit 3371582881792) (nat_lit 50) .leaf)
  (nat_lit 3371582885888) (nat_lit 51) .leaf)) (nat_lit 3371582889984) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 3371600777216) (nat_lit 51) .leaf) (nat_lit 3371600781312) (nat_lit 27)
  .leaf) (nat_lit 3371817762816) (nat_lit 83) (.node .leaf (nat_lit 3371834540032) (nat_lit 83)
  .leaf)))) (nat_lit 3371834544128) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit
  3371851321344) (nat_lit 51) .leaf) (nat_lit 3371851325440) (nat_lit 27) .leaf) (nat_lit
  3372102979584) (nat_lit 59) (.node (.node .leaf (nat_lit 3376129507328) (nat_lit 67) .leaf)
  (nat_lit 3376146350080) (nat_lit 51) .leaf)) (nat_lit 3376146354176) (nat_lit 51) (.node (.node
  (.node .leaf (nat_lit 3376397942784) (nat_lit 59) .leaf) (nat_lit 3435990614016) (nat_lit 74)
  .leaf) (nat_lit 3435990618112) (nat_lit 75) (.node .leaf (nat_lit 3436008439808) (nat_lit 51)
  .leaf))) (nat_lit 3436008443904) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  3436026269696) (nat_lit 43) .leaf) (nat_lit 3436259049472) (nat_lit 75) .leaf) (nat_lit
  3436259053568) (nat_lit 75) (.node (.node .leaf (nat_lit 3436276879360) (nat_lit 51) .leaf)
  (nat_lit 3436527489024) (nat_lit 59) .leaf)) (nat_lit 3440554016768) (nat_lit 75) (.node (.node
  (.node .leaf (nat_lit 3440571842560) (nat_lit 51) .leaf) (nat_lit 3440571846656) (nat_lit 51)
  .leaf) (nat_lit 3440822452224) (nat_lit 59) (.node .leaf (nat_lit 3445117419520) (nat_lit 59)
  .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ44 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  79228162514264337593543950336) (nat_lit 48) .leaf) (nat_lit 79228162514264337593543950352)
  (nat_lit 49) .leaf) (nat_lit 79228162514264337593543950592) (nat_lit 49) (.node (.node .leaf
  (nat_lit 79228162514264337593543954432) (nat_lit 49) .leaf) (nat_lit
  79228162514264337593543954448) (nat_lit 50) .leaf)) (nat_lit 79228162514264337593543954449)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264337593543954688) (nat_lit 50)
  .leaf) (nat_lit 79228162514264337593543954689) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593543954945) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264337593543958528) (nat_lit 49) .leaf) (nat_lit 79228162514264337593543958529)
  (nat_lit 50) .leaf))) (nat_lit 79228162514264337593543958544) (nat_lit 50) (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264337593543958545) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593543958546) (nat_lit 51) .leaf) (nat_lit 79228162514264337593543958785)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264337593543958786) (nat_lit 51) .leaf)
  (nat_lit 79228162514264337593543959042) (nat_lit 51) .leaf)) (nat_lit
  79228162514264337593543959043) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264337593543962624) (nat_lit 49) .leaf) (nat_lit 79228162514264337593543962625)
  (nat_lit 50) .leaf) (nat_lit 79228162514264337593543962626) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264337593543962641) (nat_lit 51) .leaf)))) (nat_lit 79228162514264337593543962642)
  (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit 79228162514264337593543962882)
  (nat_lit 51) .leaf) (nat_lit 79228162514264337593543962883) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593543963139) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264337593544015872) (nat_lit 49) .leaf) (nat_lit 79228162514264337593544015888)
  (nat_lit 50) .leaf)) (nat_lit 79228162514264337593544998912) (nat_lit 49) (.node (.node (.node
  .leaf (nat_lit 79228162514264337593544998928) (nat_lit 50) .leaf) (nat_lit
  79228162514264337593560727552) (nat_lit 49) .leaf) (nat_lit 79228162514264337593560727568)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337593560731648) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337593560731664) (nat_lit 51) .leaf))) (nat_lit
  79228162514264337593560731680) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  79228162514264337593560731681) (nat_lit 51) .leaf) (nat_lit 79228162514264337593560735744)
  (nat_lit 50) .leaf) (nat_lit 79228162514264337593560735760) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264337593560735761) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593560735777) (nat_lit 51) .leaf)) (nat_lit 79228162514264337593560735778)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264337593560736001) (nat_lit 51)
  .leaf) (nat_lit 79228162514264337593560736018) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593560736035) (nat_lit 51) (.node .leaf (nat_lit 79228162514264337593560739840)
  (nat_lit 50) .leaf))))) (nat_lit 79228162514264337593560739841) (nat_lit 50) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 79228162514264337593560739856) (nat_lit 51) .leaf)
  (nat_lit 79228162514264337593560739857) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593560739858) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264337593560739874) (nat_lit 51) .leaf) (nat_lit 79228162514264337593560739875)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264337593560740098) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264337593560740115) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593560740355) (nat_lit 51) .leaf) (nat_lit 79228162514264337593560793088)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337593560793104) (nat_lit 51) .leaf)
  (nat_lit 79228162514264337593560793120) (nat_lit 51) .leaf))) (nat_lit
  79228162514264337593560797184) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  79228162514264337593560797200) (nat_lit 51) .leaf) (nat_lit 79228162514264337593560797216)
  (nat_lit 51) .leaf) (nat_lit 79228162514264337593560797217) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264337593561776128) (nat_lit 50) .leaf) (nat_lit
  79228162514264337593561776144) (nat_lit 51) .leaf)) (nat_lit 79228162514264337593561776160)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264337593561780224) (nat_lit 50)
  .leaf) (nat_lit 79228162514264337593561780240) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593561780256) (nat_lit 51) (.node .leaf (nat_lit 79228162514264337593561780257)
  (nat_lit 51) .leaf)))) (nat_lit 79228162514264337593562824704) (nat_lit 50) (.node (.node (.node
  (.node (.node .leaf (nat_lit 79228162514264337593562824720) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593577512960) (nat_lit 50) .leaf) (nat_lit 79228162514264337593577512976)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264337593577517056) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337593577517072) (nat_lit 51) .leaf)) (nat_lit
  79228162514264337593577517073) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264337593577517089) (nat_lit 51) .leaf) (nat_lit 79228162514264337593577517090)
  (nat_lit 51) .leaf) (nat_lit 79228162514264337593577517106) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264337593577517107) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593577517123) (nat_lit 51) .leaf))) (nat_lit 79228162514264337593577517347)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264337593577574400) (nat_lit
  50) .leaf) (nat_lit 79228162514264337593577574416) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593577578512) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264337593577578528) (nat_lit 51) .leaf) (nat_lit 79228162514264337593577578529)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264337593577578545) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264337593577578546) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593577578562) (nat_lit 51) .leaf) (nat_lit 79228162514264337593577578563)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264337593577639952) (nat_lit 51) .leaf))))))
  (nat_lit 79228162514264337593577639968) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264337593577639984) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593577640001) (nat_lit 51) .leaf) (nat_lit 79228162514264337593578557440)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337593578557456) (nat_lit 51) .leaf)
  (nat_lit 79228162514264337593578561536) (nat_lit 50) .leaf)) (nat_lit
  79228162514264337593578561552) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264337593578561568) (nat_lit 51) .leaf) (nat_lit 79228162514264337593578561569)
  (nat_lit 51) .leaf) (nat_lit 79228162514264337593578561585) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264337593578561586) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593578561602) (nat_lit 51) .leaf))) (nat_lit 79228162514264337593578561603)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264337593578622992) (nat_lit
  51) .leaf) (nat_lit 79228162514264337593578623008) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593578623024) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264337593578623041) (nat_lit 51) .leaf) (nat_lit 79228162514264337593578627105)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264337593578627122) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264337593578627139) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593579606016) (nat_lit 50) .leaf) (nat_lit 79228162514264337593579606032)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264337593579606048) (nat_lit 51) .leaf))))
  (nat_lit 79228162514264337593579606064) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 79228162514264337593579606081) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593595408433) (nat_lit 51) .leaf) (nat_lit 79228162514264337593595408434)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264337593595408450) (nat_lit 51) .leaf)
  (nat_lit 79228162514264337593595408451) (nat_lit 51) .leaf)) (nat_lit
  79228162514264337593595469872) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264337593595469889) (nat_lit 51) .leaf) (nat_lit 79228162514264337593596452912)
  (nat_lit 51) .leaf) (nat_lit 79228162514264337593596452929) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264337593812385792) (nat_lit 49) .leaf) (nat_lit
  79228162514264337593812389888) (nat_lit 49) .leaf))) (nat_lit 79228162514264337593812393984)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 79228162514264337593812393985) (nat_lit
  50) .leaf) (nat_lit 79228162514264337593812398080) (nat_lit 50) .leaf) (nat_lit
  79228162514264337593812398081) (nat_lit 50) (.node (.node .leaf (nat_lit
  79228162514264337594080821248) (nat_lit 49) .leaf) (nat_lit 79228162514264337594080825344)
  (nat_lit 50) .leaf)) (nat_lit 79228162514264337594080829440) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 79228162514264337597838983168) (nat_lit 50) .leaf) (nat_lit
  79228162514264337597855825920) (nat_lit 50) .leaf) (nat_lit 79228162514264337597855825936)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264337598107353088) (nat_lit 50) .leaf)))))
  (nat_lit 79228162514264337598107418624) (nat_lit 50) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 79228162514264337598375788544) (nat_lit 50) .leaf) (nat_lit
  79228162514264337602402385920) (nat_lit 50) .leaf) (nat_lit 79228162514264337602402451456)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337602670821376) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337662263427072) (nat_lit 49) .leaf)) (nat_lit
  79228162514264337662264475648) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  79228162514264337662265524224) (nat_lit 50) .leaf) (nat_lit 79228162514264337662265524240)
  (nat_lit 50) .leaf) (nat_lit 79228162514264337662282301440) (nat_lit 50) (.node (.node .leaf
  (nat_lit 79228162514264337662282301456) (nat_lit 51) .leaf) (nat_lit
  79228162514264337662531862528) (nat_lit 50) .leaf))) (nat_lit 79228162514264337662532911104)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 79228162514264337662800297984) (nat_lit
  50) .leaf) (nat_lit 79228162514264338693055582208) (nat_lit 50) .leaf) (nat_lit
  79228162514264338693055582464) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338693055586304) (nat_lit 50) .leaf) (nat_lit 79228162514264338693055586560)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693055586817) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338693055590400) (nat_lit 50) .leaf) (nat_lit
  79228162514264338693055590657) (nat_lit 51) .leaf) (nat_lit 79228162514264338693055590914)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693072359424) (nat_lit 51) .leaf))))
  (nat_lit 79228162514264338693072363520) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 79228162514264338693072363776) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693072363777) (nat_lit 51) .leaf) (nat_lit 79228162514264338693072367616)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338693072367617) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338693072367873) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338693072367874) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264338693072368130) (nat_lit 51) .leaf) (nat_lit 79228162514264338693072368131)
  (nat_lit 51) .leaf) (nat_lit 79228162514264338693089140736) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338693089140752) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693089144832) (nat_lit 51) .leaf))) (nat_lit 79228162514264338693089144848)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264338693089144849) (nat_lit
  51) .leaf) (nat_lit 79228162514264338693089144865) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693089144866) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338693089145089) (nat_lit 51) .leaf) (nat_lit 79228162514264338693089145106)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693089145123) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338693089202176) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693089202192) (nat_lit 51) .leaf) (nat_lit 79228162514264338693089206272)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693089206288) (nat_lit 51) .leaf)))))))
  (nat_lit 79228162514264338693089206304) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 79228162514264338693089206305) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693090185216) (nat_lit 51) .leaf) (nat_lit 79228162514264338693090185232)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338693090189312) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338693090189328) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338693090189344) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264338693090189345) (nat_lit 51) .leaf) (nat_lit 79228162514264338693090250752)
  (nat_lit 51) .leaf) (nat_lit 79228162514264338693090250768) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338693090250784) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693090254864) (nat_lit 51) .leaf))) (nat_lit 79228162514264338693090254881)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264338693107036176) (nat_lit
  51) .leaf) (nat_lit 79228162514264338693107036192) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693107036193) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338693107036209) (nat_lit 51) .leaf) (nat_lit 79228162514264338693107036210)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693107036226) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338693107036227) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693107097616) (nat_lit 51) .leaf) (nat_lit 79228162514264338693107097632)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693107097648) (nat_lit 51) .leaf))))
  (nat_lit 79228162514264338693107097665) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 79228162514264338693108080656) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693108080672) (nat_lit 51) .leaf) (nat_lit 79228162514264338693108080688)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338693108080705) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338693324013568) (nat_lit 50) .leaf)) (nat_lit
  79228162514264338693324017664) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  79228162514264338693324021760) (nat_lit 51) .leaf) (nat_lit 79228162514264338693324025856)
  (nat_lit 51) .leaf) (nat_lit 79228162514264338693340790784) (nat_lit 50) (.node (.node .leaf
  (nat_lit 79228162514264338693340794880) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693340798976) (nat_lit 51) .leaf))) (nat_lit 79228162514264338693340803072)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264338693592449024) (nat_lit
  50) .leaf) (nat_lit 79228162514264338693592453120) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693592457216) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338697350549760) (nat_lit 51) .leaf) (nat_lit 79228162514264338697367392256)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338697384235008) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338697384235024) (nat_lit 51) .leaf) (nat_lit
  79228162514264338697384235040) (nat_lit 51) .leaf) (nat_lit 79228162514264338697618980864)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338697618984960) (nat_lit 51) .leaf)))))
  (nat_lit 79228162514264338697635823616) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 79228162514264338697635827712) (nat_lit 51) .leaf) (nat_lit
  79228162514264338697887416320) (nat_lit 51) .leaf) (nat_lit 79228162514264338697887420416)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338701914013696) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338701930856448) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338702182449152) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264338761775058944) (nat_lit 50) .leaf) (nat_lit 79228162514264338761775059200)
  (nat_lit 51) .leaf) (nat_lit 79228162514264338761792884736) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338761810710528) (nat_lit 51) .leaf) (nat_lit
  79228162514264338761810710544) (nat_lit 51) .leaf))) (nat_lit 79228162514264338761810710560)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264338762043490304) (nat_lit
  51) .leaf) (nat_lit 79228162514264338762043494400) (nat_lit 51) .leaf) (nat_lit
  79228162514264338762061316096) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338762061320192) (nat_lit 51) .leaf) (nat_lit 79228162514264338762311925760)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338762311929856) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338766606893056) (nat_lit 51) .leaf) (nat_lit
  79228162514264338830764015616) (nat_lit 51) .leaf) (nat_lit 79228162514264338830781841408)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338831032451072) (nat_lit 51) .leaf))))
  (nat_lit 79228162514264339792583995648) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 79228162514264339792600772608) (nat_lit 51) .leaf) (nat_lit
  79228162514264339792600772864) (nat_lit 51) .leaf) (nat_lit 79228162514264339792600772865)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264339792618663936) (nat_lit 51) .leaf)
  (nat_lit 79228162514264339792618663952) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339792618663968) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264339792618663969) (nat_lit 51) .leaf) (nat_lit 79228162514264339792852430848)
  (nat_lit 51) .leaf) (nat_lit 79228162514264339792869208064) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264339796878958848) (nat_lit 51) .leaf) (nat_lit
  79228162514264339796895801344) (nat_lit 51) .leaf))) (nat_lit 79228162514264339796913692672)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264339796913692688) (nat_lit
  51) .leaf) (nat_lit 79228162514264339796913692704) (nat_lit 51) .leaf) (nat_lit
  79228162514264339797147394048) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264339797164236800) (nat_lit 51) .leaf) (nat_lit 79228162514264339797415829504)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264339801442422784) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264339801459265536) (nat_lit 51) .leaf) (nat_lit
  79228162514264339801710858240) (nat_lit 51) .leaf) (nat_lit 79228162514264339861303468288)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339861321293824) (nat_lit 51) .leaf))))))
  (nat_lit 79228162514264339861339185152) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264339861339185168) (nat_lit 51) .leaf) (nat_lit
  79228162514264339861339185184) (nat_lit 51) .leaf) (nat_lit 79228162514264339861571903488)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264339861589729280) (nat_lit 51) .leaf)
  (nat_lit 79228162514264339861840338944) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339865866866688) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264339865884758016) (nat_lit 51) .leaf) (nat_lit 79228162514264339865884762112)
  (nat_lit 51) .leaf) (nat_lit 79228162514264339866135302144) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264339870430330880) (nat_lit 51) .leaf) (nat_lit
  79228162514264339930292424704) (nat_lit 51) .leaf))) (nat_lit 79228162514264339930310250496)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264339930560860160) (nat_lit
  51) .leaf) (nat_lit 79228162514264339934855823360) (nat_lit 51) .leaf) (nat_lit
  79228162514264340965144735744) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264340965395279872) (nat_lit 51) .leaf) (nat_lit 79228162514264340965413171200)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264340969690308608) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264340969708199936) (nat_lit 51) .leaf) (nat_lit
  79228162514264340969958744064) (nat_lit 51) .leaf) (nat_lit 79228162514264341034115801088)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264341034133692416) (nat_lit 51) .leaf))))
  (nat_lit 79228162514264341034384236544) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 79228162514264341038679265280) (nat_lit 51) .leaf) (nat_lit
  158456325028528675187104686080) (nat_lit 50) .leaf) (nat_lit 158456325028528675187104686097)
  (nat_lit 51) (.node (.node .leaf (nat_lit 158456325028528675187104690177) (nat_lit 50) .leaf)
  (nat_lit 158456325028528675187105734656) (nat_lit 50) .leaf)) (nat_lit
  158456325028528675187105734673) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  158456325028528675187122515984) (nat_lit 51) .leaf) (nat_lit 158456325028528675187122515985)
  (nat_lit 51) .leaf) (nat_lit 158456325028528675187122577424) (nat_lit 51) (.node (.node .leaf
  (nat_lit 158456325028528675187123560464) (nat_lit 51) .leaf) (nat_lit
  158456325028528675187356340224) (nat_lit 49) .leaf))) (nat_lit 158456325028528675187356344320)
  (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit 158456325028528675187356348417) (nat_lit
  50) .leaf) (nat_lit 158456325028528675187373121536) (nat_lit 50) .leaf) (nat_lit
  158456325028528675187373121552) (nat_lit 51) (.node (.node .leaf (nat_lit
  158456325028528675187373125632) (nat_lit 50) .leaf) (nat_lit 158456325028528675187373125649)
  (nat_lit 51) .leaf)) (nat_lit 158456325028528675187373125650) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 158456325028528675187373182976) (nat_lit 50) .leaf) (nat_lit
  158456325028528675187373182992) (nat_lit 51) .leaf) (nat_lit 158456325028528675187374166016)
  (nat_lit 50) (.node .leaf (nat_lit 158456325028528675187374166032) (nat_lit 51) .leaf)))))
  (nat_lit 158456325028528675187374170112) (nat_lit 50) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 158456325028528675187374170128) (nat_lit 51) .leaf) (nat_lit
  158456325028528675187374170129) (nat_lit 51) .leaf) (nat_lit 158456325028528675187624771584)
  (nat_lit 49) (.node (.node .leaf (nat_lit 158456325028528675187624775680) (nat_lit 49) .leaf)
  (nat_lit 158456325028528675187624779776) (nat_lit 50) .leaf)) (nat_lit
  158456325028528675256076865536) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  158456325028528675256094691328) (nat_lit 50) .leaf) (nat_lit 158456325028528675256094691344)
  (nat_lit 51) .leaf) (nat_lit 158456325028528675256345296896) (nat_lit 50) (.node (.node .leaf
  (nat_lit 158456325028528675256345300992) (nat_lit 50) .leaf) (nat_lit
  158456325028528676286616318467) (nat_lit 51) .leaf))) (nat_lit 158456325028528676286634143744)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 158456325028528676286634143761) (nat_lit
  51) .leaf) (nat_lit 158456325028528676286634209571) (nat_lit 51) .leaf) (nat_lit
  158456325028528676286652100658) (nat_lit 51) (.node (.node .leaf (nat_lit
  158456325028528676286652100675) (nat_lit 51) .leaf) (nat_lit 158456325028528676286884749312)
  (nat_lit 51) .leaf)) (nat_lit 158456325028528676286884753408) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 158456325028528676286902579200) (nat_lit 51) .leaf) (nat_lit
  158456325028528676286902579216) (nat_lit 51) .leaf) (nat_lit 158456325028528676286902640640)
  (nat_lit 51) (.node .leaf (nat_lit 158456325028528676286902640656) (nat_lit 51) .leaf))))
  (nat_lit 158456325028528676286902644753) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 158456325028528676286902644770) (nat_lit 51) .leaf) (nat_lit
  158456325028528676287153184768) (nat_lit 51) .leaf) (nat_lit 158456325028528676287153188865)
  (nat_lit 51) (.node (.node .leaf (nat_lit 158456325028528676291197673488) (nat_lit 51) .leaf)
  (nat_lit 158456325028528676291448217600) (nat_lit 51) .leaf)) (nat_lit
  158456325028528676295743246336) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  158456325028528676355605274624) (nat_lit 51) .leaf) (nat_lit 158456325028528676355623100416)
  (nat_lit 51) .leaf) (nat_lit 158456325028528676355623100432) (nat_lit 51) (.node .leaf (nat_lit
  158456325028528676355623165968) (nat_lit 51) .leaf))) (nat_lit 158456325028528676355873705984)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 158456325028528676355873710080) (nat_lit
  51) .leaf) (nat_lit 158456325028528676360168738816) (nat_lit 51) .leaf) (nat_lit
  158456325028528677459428716801) (nat_lit 51) (.node (.node .leaf (nat_lit
  158456325028528677459446607888) (nat_lit 51) .leaf) (nat_lit 158456325028528677459446607905)
  (nat_lit 51) .leaf)) (nat_lit 158456325028528677459697152000) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 158456325028528677463992180736) (nat_lit 51) .leaf) (nat_lit
  158456325028528677528417673216) (nat_lit 51) .leaf) (nat_lit 158456325028528678632241115136)
  (nat_lit 51) (.node .leaf (nat_lit 237684487542793013949435555857) (nat_lit 51) .leaf))))))))
theorem hP44 : tP44.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As44 tP44) = true
  :=
  by decide +kernel
theorem hQ44 : tQ44.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et44 tP44 tQ44) = true :=
  by decide +kernel
theorem class44 : PoleClass 3 6 A44 E44 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V44 (nat_lit 72) tP44 tQ44 p l :=
  poleClass_of_checks F44 (As := As44) (nz := (nat_lit 4095)) (Es := Es44)
    (Et := Et44) (C := C44) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP44 hQ44 (by decide +kernel)
theorem codes44 : codesOk 3 6 (nat_lit 47) A44 E44 tE44 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 44. -/
def tL44 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) (.node (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf) (nat_lit 1118498) (nat_lit 3) .leaf)) (nat_lit 1118513) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 1118737) (nat_lit 1) .leaf) (nat_lit 1118738) (nat_lit 3)
  .leaf) (nat_lit 1118753) (nat_lit 3) (.node .leaf (nat_lit 1118993) (nat_lit 2) .leaf)))
  (nat_lit 1122577) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1122578) (nat_lit 3)
  .leaf) (nat_lit 1122593) (nat_lit 3) .leaf) (nat_lit 1122833) (nat_lit 3) (.node .leaf (nat_lit
  1126673) (nat_lit 3) .leaf)) (nat_lit 1184017) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1184018) (nat_lit 2) .leaf) (nat_lit 1184033) (nat_lit 1) .leaf) (nat_lit 1184273) (nat_lit 0)
  (.node .leaf (nat_lit 1188113) (nat_lit 2) .leaf)))) (nat_lit 1249553) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf) (nat_lit 2167058) (nat_lit 2)
  .leaf) (nat_lit 2167073) (nat_lit 1) (.node .leaf (nat_lit 2167313) (nat_lit 0) .leaf)) (nat_lit
  2167329) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 2171153) (nat_lit 2) .leaf) (nat_lit
  2232593) (nat_lit 0) .leaf) (nat_lit 3215633) (nat_lit 0) (.node .leaf (nat_lit 17895697)
  (nat_lit 3) .leaf))) (nat_lit 17895698) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  17895699) (nat_lit 3) .leaf) (nat_lit 17895713) (nat_lit 3) .leaf) (nat_lit 17895714) (nat_lit
  3) (.node .leaf (nat_lit 17895729) (nat_lit 3) .leaf)) (nat_lit 17895953) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 17895954) (nat_lit 3) .leaf) (nat_lit 17895969) (nat_lit 3) .leaf)
  (nat_lit 17896209) (nat_lit 2) (.node .leaf (nat_lit 17896225) (nat_lit 3) .leaf))))) (nat_lit
  17899793) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17899794)
  (nat_lit 3) .leaf) (nat_lit 17899809) (nat_lit 3) .leaf) (nat_lit 17900049) (nat_lit 3) (.node
  .leaf (nat_lit 17903889) (nat_lit 3) .leaf)) (nat_lit 17961233) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 17961234) (nat_lit 3) .leaf) (nat_lit 17961249) (nat_lit 3) .leaf) (nat_lit
  17961489) (nat_lit 1) (.node .leaf (nat_lit 17965329) (nat_lit 3) .leaf))) (nat_lit 18026769)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 18944273) (nat_lit 3) .leaf) (nat_lit
  18944289) (nat_lit 3) .leaf) (nat_lit 18944529) (nat_lit 1) (.node .leaf (nat_lit 18944545)
  (nat_lit 3) .leaf)) (nat_lit 18948369) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 19009809)
  (nat_lit 1) .leaf) (nat_lit 34672913) (nat_lit 3) .leaf) (nat_lit 34672914) (nat_lit 3) (.node
  .leaf (nat_lit 34672915) (nat_lit 3) .leaf)))) (nat_lit 34672929) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 34672930) (nat_lit 3) .leaf) (nat_lit 34673169) (nat_lit 3)
  .leaf) (nat_lit 34673170) (nat_lit 3) (.node .leaf (nat_lit 34673185) (nat_lit 3) .leaf))
  (nat_lit 34673425) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34673441) (nat_lit 3) .leaf)
  (nat_lit 34677009) (nat_lit 3) .leaf) (nat_lit 34677010) (nat_lit 3) (.node .leaf (nat_lit
  34681105) (nat_lit 3) .leaf))) (nat_lit 34738449) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 34738465) (nat_lit 3) .leaf) (nat_lit 34738705) (nat_lit 3) .leaf) (nat_lit 34803985)
  (nat_lit 3) (.node .leaf (nat_lit 35721489) (nat_lit 3) .leaf)) (nat_lit 35721505) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 35721745) (nat_lit 3) .leaf) (nat_lit 35721761) (nat_lit 3)
  .leaf) (nat_lit 35787025) (nat_lit 3) (.node .leaf (nat_lit 52498977) (nat_lit 3) .leaf))))))
theorem labs44 : tL44.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V44 (nat_lit 72) tP44 tQ44 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 44 with their checks. -/
noncomputable def cert44 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 47), A44, E44, tE44, tL44, _, class44, codes44, labs44⟩

end QED.FourLoop.SetThree.Num.PoleAll
