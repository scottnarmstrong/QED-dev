/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone17

/-!
# Classes of faces: tables of the pole orders

For the classes 45 to 45 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP45 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17)
  (nat_lit 2) (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10)
  .leaf)) (nat_lit 34) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 48) (nat_lit 9) .leaf)
  (nat_lit 49) (nat_lit 10) (.node .leaf (nat_lit 50) (nat_lit 2) .leaf)) (nat_lit 64) (nat_lit 9)
  (.node (.node .leaf (nat_lit 65) (nat_lit 10) .leaf) (nat_lit 66) (nat_lit 2) .leaf))) (nat_lit
  256) (nat_lit 17) (.node (.node (.node (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit
  258) (nat_lit 2) (.node .leaf (nat_lit 274) (nat_lit 2) .leaf)) (nat_lit 513) (nat_lit 18)
  (.node (.node .leaf (nat_lit 514) (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) .leaf))
  (nat_lit 4097) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit
  4112) (nat_lit 10) .leaf) (nat_lit 4113) (nat_lit 3) (.node (.node .leaf (nat_lit 4114) (nat_lit
  3) .leaf) (nat_lit 4128) (nat_lit 10) .leaf)))) (nat_lit 4129) (nat_lit 11) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4130) (nat_lit 3) .leaf) (nat_lit 4144) (nat_lit 10) (.node .leaf
  (nat_lit 4145) (nat_lit 11) .leaf)) (nat_lit 4146) (nat_lit 3) (.node (.node .leaf (nat_lit
  4160) (nat_lit 10) .leaf) (nat_lit 4161) (nat_lit 11) .leaf)) (nat_lit 4162) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 4352) (nat_lit 18) .leaf) (nat_lit 4353) (nat_lit 3) .leaf)
  (nat_lit 4354) (nat_lit 3) (.node (.node .leaf (nat_lit 4370) (nat_lit 3) .leaf) (nat_lit 4387)
  (nat_lit 3) .leaf))) (nat_lit 4609) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit
  4610) (nat_lit 3) .leaf) (nat_lit 4611) (nat_lit 3) (.node .leaf (nat_lit 8192) (nat_lit 25)
  .leaf)) (nat_lit 8193) (nat_lit 26) (.node (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf)
  (nat_lit 8208) (nat_lit 26) .leaf)) (nat_lit 8209) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 8210) (nat_lit 3) .leaf) (nat_lit 8224) (nat_lit 10) .leaf) (nat_lit 8225) (nat_lit 11)
  (.node (.node .leaf (nat_lit 8226) (nat_lit 3) .leaf) (nat_lit 8227) (nat_lit 3) .leaf)))))
  (nat_lit 8240) (nat_lit 10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 8241)
  (nat_lit 11) .leaf) (nat_lit 8242) (nat_lit 3) (.node .leaf (nat_lit 8257) (nat_lit 11) .leaf))
  (nat_lit 8258) (nat_lit 3) (.node (.node .leaf (nat_lit 8448) (nat_lit 26) .leaf) (nat_lit 8449)
  (nat_lit 27) .leaf)) (nat_lit 8450) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 8451)
  (nat_lit 3) .leaf) (nat_lit 8467) (nat_lit 3) .leaf) (nat_lit 8705) (nat_lit 19) (.node (.node
  .leaf (nat_lit 8706) (nat_lit 3) .leaf) (nat_lit 8707) (nat_lit 3) .leaf))) (nat_lit 12288)
  (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 12289) (nat_lit 26) .leaf) (nat_lit
  12290) (nat_lit 2) (.node .leaf (nat_lit 12291) (nat_lit 2) .leaf)) (nat_lit 12304) (nat_lit 26)
  (.node (.node .leaf (nat_lit 12305) (nat_lit 27) .leaf) (nat_lit 12306) (nat_lit 3) .leaf))
  (nat_lit 12307) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 12320) (nat_lit 10) .leaf)
  (nat_lit 12321) (nat_lit 11) .leaf) (nat_lit 12322) (nat_lit 3) (.node (.node .leaf (nat_lit
  12323) (nat_lit 3) .leaf) (nat_lit 12336) (nat_lit 10) .leaf)))) (nat_lit 12337) (nat_lit 11)
  (.node (.node (.node (.node (.node .leaf (nat_lit 12338) (nat_lit 3) .leaf) (nat_lit 12544)
  (nat_lit 26) (.node .leaf (nat_lit 12545) (nat_lit 27) .leaf)) (nat_lit 12546) (nat_lit 3)
  (.node (.node .leaf (nat_lit 12547) (nat_lit 3) .leaf) (nat_lit 12801) (nat_lit 19) .leaf))
  (nat_lit 12802) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 12803) (nat_lit 3) .leaf)
  (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65552) (nat_lit 10) (.node (.node .leaf (nat_lit
  65568) (nat_lit 10) .leaf) (nat_lit 65584) (nat_lit 10) .leaf))) (nat_lit 131072) (nat_lit 33)
  (.node (.node (.node (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit 131104) (nat_lit
  10) (.node .leaf (nat_lit 131120) (nat_lit 10) .leaf)) (nat_lit 1048576) (nat_lit 41) (.node
  (.node .leaf (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 1048608) (nat_lit 10) .leaf))
  (nat_lit 1048624) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf)
  (nat_lit 2097168) (nat_lit 42) .leaf) (nat_lit 2097184) (nat_lit 10) (.node (.node .leaf
  (nat_lit 2097200) (nat_lit 10) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf)))))) (nat_lit
  16777232) (nat_lit 10) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16777248)
  (nat_lit 10) .leaf) (nat_lit 16777264) (nat_lit 10) (.node .leaf (nat_lit 16777280) (nat_lit 10)
  .leaf)) (nat_lit 16777281) (nat_lit 10) (.node (.node .leaf (nat_lit 16781312) (nat_lit 26)
  .leaf) (nat_lit 16781328) (nat_lit 11) .leaf)) (nat_lit 16781344) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 16781345) (nat_lit 11) .leaf) (nat_lit 16781360) (nat_lit 11) .leaf)
  (nat_lit 16781361) (nat_lit 11) (.node (.node .leaf (nat_lit 16781362) (nat_lit 3) .leaf)
  (nat_lit 16781376) (nat_lit 11) .leaf))) (nat_lit 16781377) (nat_lit 11) (.node (.node (.node
  (.node .leaf (nat_lit 16781378) (nat_lit 3) .leaf) (nat_lit 16781379) (nat_lit 3) (.node .leaf
  (nat_lit 16785408) (nat_lit 26) .leaf)) (nat_lit 16785424) (nat_lit 27) (.node (.node .leaf
  (nat_lit 16785425) (nat_lit 27) .leaf) (nat_lit 16785440) (nat_lit 11) .leaf)) (nat_lit
  16785441) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 16785442) (nat_lit 3) .leaf) (nat_lit
  16785456) (nat_lit 11) .leaf) (nat_lit 16785457) (nat_lit 11) (.node (.node .leaf (nat_lit
  16785458) (nat_lit 3) .leaf) (nat_lit 16785459) (nat_lit 3) .leaf)))) (nat_lit 16785472)
  (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 16785473) (nat_lit 11) .leaf)
  (nat_lit 16785474) (nat_lit 3) (.node .leaf (nat_lit 16785475) (nat_lit 3) .leaf)) (nat_lit
  16785664) (nat_lit 26) (.node (.node .leaf (nat_lit 16785665) (nat_lit 27) .leaf) (nat_lit
  16785682) (nat_lit 3) .leaf)) (nat_lit 16785699) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  16789504) (nat_lit 26) .leaf) (nat_lit 16789505) (nat_lit 26) .leaf) (nat_lit 16789520) (nat_lit
  27) (.node (.node .leaf (nat_lit 16789521) (nat_lit 27) .leaf) (nat_lit 16789522) (nat_lit 3)
  .leaf))) (nat_lit 16789536) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 16789537)
  (nat_lit 11) .leaf) (nat_lit 16789538) (nat_lit 3) (.node .leaf (nat_lit 16789539) (nat_lit 3)
  .leaf)) (nat_lit 16789552) (nat_lit 11) (.node (.node .leaf (nat_lit 16789553) (nat_lit 11)
  .leaf) (nat_lit 16789554) (nat_lit 3) .leaf)) (nat_lit 16789555) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 16789569) (nat_lit 11) .leaf) (nat_lit 16789570) (nat_lit 3) .leaf)
  (nat_lit 16789571) (nat_lit 3) (.node (.node .leaf (nat_lit 16789760) (nat_lit 26) .leaf)
  (nat_lit 16789761) (nat_lit 27) .leaf))))) (nat_lit 16789762) (nat_lit 3) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16789779) (nat_lit 3) .leaf) (nat_lit 16790017) (nat_lit 19)
  (.node .leaf (nat_lit 16790018) (nat_lit 3) .leaf)) (nat_lit 16790019) (nat_lit 3) (.node (.node
  .leaf (nat_lit 16842752) (nat_lit 34) .leaf) (nat_lit 16842768) (nat_lit 11) .leaf)) (nat_lit
  16842784) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 16842800) (nat_lit 11) .leaf)
  (nat_lit 16842816) (nat_lit 11) .leaf) (nat_lit 16842817) (nat_lit 11) (.node (.node .leaf
  (nat_lit 16908288) (nat_lit 34) .leaf) (nat_lit 16908304) (nat_lit 35) .leaf))) (nat_lit
  16908320) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 16908336) (nat_lit 11) .leaf)
  (nat_lit 16908352) (nat_lit 11) (.node .leaf (nat_lit 17825792) (nat_lit 42) .leaf)) (nat_lit
  17825808) (nat_lit 11) (.node (.node .leaf (nat_lit 17825824) (nat_lit 11) .leaf) (nat_lit
  17825840) (nat_lit 11) .leaf)) (nat_lit 17825856) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 17825857) (nat_lit 11) .leaf) (nat_lit 18874368) (nat_lit 42) .leaf) (nat_lit 18874384)
  (nat_lit 43) (.node (.node .leaf (nat_lit 18874400) (nat_lit 11) .leaf) (nat_lit 18874416)
  (nat_lit 11) .leaf)))) (nat_lit 18874432) (nat_lit 11) (.node (.node (.node (.node (.node .leaf
  (nat_lit 33554432) (nat_lit 49) .leaf) (nat_lit 33554448) (nat_lit 50) (.node .leaf (nat_lit
  33554464) (nat_lit 10) .leaf)) (nat_lit 33554480) (nat_lit 10) (.node (.node .leaf (nat_lit
  33558528) (nat_lit 50) .leaf) (nat_lit 33558544) (nat_lit 51) .leaf)) (nat_lit 33558560)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 33558576) (nat_lit 11) .leaf) (nat_lit
  33558592) (nat_lit 11) .leaf) (nat_lit 33558593) (nat_lit 11) (.node (.node .leaf (nat_lit
  33562624) (nat_lit 26) .leaf) (nat_lit 33562640) (nat_lit 27) .leaf))) (nat_lit 33562656)
  (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 33562657) (nat_lit 11) .leaf) (nat_lit
  33562672) (nat_lit 11) (.node .leaf (nat_lit 33562673) (nat_lit 11) .leaf)) (nat_lit 33562674)
  (nat_lit 3) (.node (.node .leaf (nat_lit 33562688) (nat_lit 11) .leaf) (nat_lit 33562689)
  (nat_lit 11) .leaf)) (nat_lit 33562690) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  33562691) (nat_lit 3) .leaf) (nat_lit 33566720) (nat_lit 26) .leaf) (nat_lit 33566736) (nat_lit
  27) (.node (.node .leaf (nat_lit 33566737) (nat_lit 27) .leaf) (nat_lit 33566752) (nat_lit 11)
  .leaf))))))) (nat_lit 33566753) (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 33566754) (nat_lit 3) .leaf) (nat_lit 33566768) (nat_lit 11) (.node .leaf
  (nat_lit 33566769) (nat_lit 11) .leaf)) (nat_lit 33566770) (nat_lit 3) (.node (.node .leaf
  (nat_lit 33566771) (nat_lit 3) .leaf) (nat_lit 33566785) (nat_lit 11) .leaf)) (nat_lit 33566786)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 33566787) (nat_lit 3) .leaf) (nat_lit 33566977)
  (nat_lit 27) (.node .leaf (nat_lit 33566994) (nat_lit 3) .leaf)) (nat_lit 33567011) (nat_lit 3)
  (.node (.node .leaf (nat_lit 33619968) (nat_lit 50) .leaf) (nat_lit 33619984) (nat_lit 51)
  .leaf))) (nat_lit 33620000) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 33620016)
  (nat_lit 11) .leaf) (nat_lit 33620032) (nat_lit 11) (.node .leaf (nat_lit 33624064) (nat_lit 50)
  .leaf)) (nat_lit 33624080) (nat_lit 51) (.node (.node .leaf (nat_lit 33624096) (nat_lit 11)
  .leaf) (nat_lit 33624112) (nat_lit 11) .leaf)) (nat_lit 33624128) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 33624129) (nat_lit 11) .leaf) (nat_lit 33685504) (nat_lit 34) .leaf)
  (nat_lit 33685520) (nat_lit 35) (.node (.node .leaf (nat_lit 33685536) (nat_lit 11) .leaf)
  (nat_lit 33685552) (nat_lit 11) .leaf)))) (nat_lit 33685568) (nat_lit 11) (.node (.node (.node
  (.node (.node .leaf (nat_lit 34603008) (nat_lit 50) .leaf) (nat_lit 34603024) (nat_lit 51)
  (.node .leaf (nat_lit 34603040) (nat_lit 11) .leaf)) (nat_lit 34603056) (nat_lit 11) (.node
  (.node .leaf (nat_lit 34603072) (nat_lit 11) .leaf) (nat_lit 34607104) (nat_lit 50) .leaf))
  (nat_lit 34607120) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 34607136) (nat_lit 11)
  .leaf) (nat_lit 34607152) (nat_lit 11) .leaf) (nat_lit 34607168) (nat_lit 11) (.node (.node
  .leaf (nat_lit 34607169) (nat_lit 11) .leaf) (nat_lit 35651584) (nat_lit 42) .leaf))) (nat_lit
  35651600) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 35651616) (nat_lit 11) .leaf)
  (nat_lit 35651632) (nat_lit 11) (.node .leaf (nat_lit 35651648) (nat_lit 11) .leaf)) (nat_lit
  50331664) (nat_lit 50) (.node (.node .leaf (nat_lit 50331680) (nat_lit 10) .leaf) (nat_lit
  50335744) (nat_lit 50) .leaf)) (nat_lit 50335760) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 50335776) (nat_lit 11) .leaf) (nat_lit 50335792) (nat_lit 11) .leaf) (nat_lit 50339840)
  (nat_lit 26) (.node (.node .leaf (nat_lit 50339856) (nat_lit 27) .leaf) (nat_lit 50339872)
  (nat_lit 11) .leaf))))) (nat_lit 50339888) (nat_lit 11) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 50339904) (nat_lit 11) .leaf) (nat_lit 50339905) (nat_lit 11) (.node .leaf
  (nat_lit 50343952) (nat_lit 27) .leaf)) (nat_lit 50343968) (nat_lit 11) (.node (.node .leaf
  (nat_lit 50343969) (nat_lit 11) .leaf) (nat_lit 50343984) (nat_lit 11) .leaf)) (nat_lit
  50343985) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 50343986) (nat_lit 3) .leaf) (nat_lit
  50344001) (nat_lit 11) .leaf) (nat_lit 50344002) (nat_lit 3) (.node (.node .leaf (nat_lit
  50344003) (nat_lit 3) .leaf) (nat_lit 50397184) (nat_lit 50) .leaf))) (nat_lit 50397200)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 50397216) (nat_lit 11) .leaf) (nat_lit
  50401280) (nat_lit 50) (.node .leaf (nat_lit 50401296) (nat_lit 51) .leaf)) (nat_lit 50401312)
  (nat_lit 11) (.node (.node .leaf (nat_lit 50401328) (nat_lit 11) .leaf) (nat_lit 50405392)
  (nat_lit 27) .leaf)) (nat_lit 50405408) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  50405424) (nat_lit 11) .leaf) (nat_lit 50405440) (nat_lit 11) .leaf) (nat_lit 50405441) (nat_lit
  11) (.node (.node .leaf (nat_lit 50462736) (nat_lit 35) .leaf) (nat_lit 50462752) (nat_lit 11)
  .leaf)))) (nat_lit 50462768) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  50466832) (nat_lit 35) .leaf) (nat_lit 50466848) (nat_lit 11) (.node .leaf (nat_lit 50466864)
  (nat_lit 11) .leaf)) (nat_lit 50466880) (nat_lit 11) (.node (.node .leaf (nat_lit 51380224)
  (nat_lit 50) .leaf) (nat_lit 51380240) (nat_lit 51) .leaf)) (nat_lit 51380256) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 51384320) (nat_lit 50) .leaf) (nat_lit 51384336) (nat_lit
  51) .leaf) (nat_lit 51384352) (nat_lit 11) (.node (.node .leaf (nat_lit 51384368) (nat_lit 11)
  .leaf) (nat_lit 51388432) (nat_lit 27) .leaf))) (nat_lit 51388448) (nat_lit 11) (.node (.node
  (.node (.node .leaf (nat_lit 51388464) (nat_lit 11) .leaf) (nat_lit 51388480) (nat_lit 11)
  (.node .leaf (nat_lit 51388481) (nat_lit 11) .leaf)) (nat_lit 51445776) (nat_lit 51) (.node
  (.node .leaf (nat_lit 51445792) (nat_lit 11) .leaf) (nat_lit 51445808) (nat_lit 11) .leaf))
  (nat_lit 51449872) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 51449888) (nat_lit 11)
  .leaf) (nat_lit 51449904) (nat_lit 11) .leaf) (nat_lit 51449920) (nat_lit 11) (.node (.node
  .leaf (nat_lit 51453984) (nat_lit 11) .leaf) (nat_lit 51454000) (nat_lit 11) .leaf))))))
  (nat_lit 51454017) (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  52428816) (nat_lit 43) .leaf) (nat_lit 52428832) (nat_lit 11) (.node .leaf (nat_lit 52428848)
  (nat_lit 11) .leaf)) (nat_lit 52432912) (nat_lit 43) (.node (.node .leaf (nat_lit 52432928)
  (nat_lit 11) .leaf) (nat_lit 52432944) (nat_lit 11) .leaf)) (nat_lit 52432960) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit 268435712) (nat_lit
  18) .leaf) (nat_lit 268435968) (nat_lit 18) (.node (.node .leaf (nat_lit 268435969) (nat_lit 18)
  .leaf) (nat_lit 268440064) (nat_lit 18) .leaf))) (nat_lit 268440065) (nat_lit 19) (.node (.node
  (.node (.node .leaf (nat_lit 536870912) (nat_lit 57) .leaf) (nat_lit 536871168) (nat_lit 58)
  (.node .leaf (nat_lit 536871424) (nat_lit 18) .leaf)) (nat_lit 4294967296) (nat_lit 65) (.node
  (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit 1099511627776) (nat_lit 81)
  .leaf)) (nat_lit 1099511631872) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 1099511635968)
  (nat_lit 26) .leaf) (nat_lit 1099511640064) (nat_lit 26) .leaf) (nat_lit 1099511640065) (nat_lit
  26) (.node (.node .leaf (nat_lit 1099511640066) (nat_lit 2) .leaf) (nat_lit 1099511640080)
  (nat_lit 26) .leaf)))) (nat_lit 1099511640081) (nat_lit 27) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1099511640097) (nat_lit 11) .leaf) (nat_lit 1099511640098) (nat_lit 3) (.node
  .leaf (nat_lit 1099511640321) (nat_lit 27) .leaf)) (nat_lit 1099511640322) (nat_lit 3) (.node
  (.node .leaf (nat_lit 1099528417280) (nat_lit 26) .leaf) (nat_lit 1099528417296) (nat_lit 27)
  .leaf)) (nat_lit 1099528417313) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 1103806595072)
  (nat_lit 66) .leaf) (nat_lit 1168231104512) (nat_lit 74) .leaf) (nat_lit 2199023259648) (nat_lit
  82) (.node (.node .leaf (nat_lit 2199023263744) (nat_lit 26) .leaf) (nat_lit 2199023267840)
  (nat_lit 26) .leaf))) (nat_lit 2203318226944) (nat_lit 82) (.node (.node (.node (.node .leaf
  (nat_lit 2267742736384) (nat_lit 82) .leaf) (nat_lit 17592186044416) (nat_lit 89) (.node .leaf
  (nat_lit 17592186109952) (nat_lit 34) .leaf)) (nat_lit 17592186175488) (nat_lit 34) (.node
  (.node .leaf (nat_lit 17592186175504) (nat_lit 34) .leaf) (nat_lit 17592186175520) (nat_lit 10)
  .leaf)) (nat_lit 17592202952704) (nat_lit 34) (.node (.node (.node .leaf (nat_lit
  17592202952720) (nat_lit 35) .leaf) (nat_lit 17592202952736) (nat_lit 11) .leaf) (nat_lit
  17592454479872) (nat_lit 58) (.node (.node .leaf (nat_lit 17592722915328) (nat_lit 58) .leaf)
  (nat_lit 17592722915584) (nat_lit 58) .leaf))))) (nat_lit 17596481011712) (nat_lit 66) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 35184372154368) (nat_lit 90) .leaf) (nat_lit
  35184372219904) (nat_lit 34) (.node .leaf (nat_lit 35184640524288) (nat_lit 90) .leaf)) (nat_lit
  35184640589824) (nat_lit 90) (.node (.node .leaf (nat_lit 35184908959744) (nat_lit 58) .leaf)
  (nat_lit 35188667056128) (nat_lit 90) .leaf)) (nat_lit 281474976710656) (nat_lit 97) (.node
  (.node (.node .leaf (nat_lit 281474977759232) (nat_lit 42) .leaf) (nat_lit 281474978807808)
  (nat_lit 42) .leaf) (nat_lit 281474978807824) (nat_lit 42) (.node (.node .leaf (nat_lit
  281474995585024) (nat_lit 42) .leaf) (nat_lit 281474995585040) (nat_lit 43) .leaf))) (nat_lit
  281474995585056) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 281475245146112)
  (nat_lit 58) .leaf) (nat_lit 281475513581568) (nat_lit 58) (.node .leaf (nat_lit
  281475513581824) (nat_lit 58) .leaf)) (nat_lit 281543696187392) (nat_lit 74) (.node (.node .leaf
  (nat_lit 562949954469888) (nat_lit 98) .leaf) (nat_lit 562949955518464) (nat_lit 42) .leaf))
  (nat_lit 562950221856768) (nat_lit 98) (.node (.node (.node .leaf (nat_lit 562950222905344)
  (nat_lit 98) .leaf) (nat_lit 562950490292224) (nat_lit 58) .leaf) (nat_lit 563018672898048)
  (nat_lit 98) (.node (.node .leaf (nat_lit 4503599627370496) (nat_lit 105) .leaf) (nat_lit
  4503599627374592) (nat_lit 26) .leaf)))) (nat_lit 4503599627378688) (nat_lit 26) (.node (.node
  (.node (.node (.node .leaf (nat_lit 4503599627378944) (nat_lit 26) .leaf) (nat_lit
  4503599627382784) (nat_lit 26) (.node .leaf (nat_lit 4503599627383040) (nat_lit 26) .leaf))
  (nat_lit 4503599627383041) (nat_lit 27) (.node (.node .leaf (nat_lit 4503599627383297) (nat_lit
  19) .leaf) (nat_lit 4503599627383298) (nat_lit 3) .leaf)) (nat_lit 4503599644147712) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 4503599644151808) (nat_lit 27) .leaf) (nat_lit
  4503599644155904) (nat_lit 27) .leaf) (nat_lit 4503599644156160) (nat_lit 27) (.node (.node
  .leaf (nat_lit 4503599644156161) (nat_lit 27) .leaf) (nat_lit 4503599644160000) (nat_lit 27)
  .leaf))) (nat_lit 4503599644160001) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  4503599644160256) (nat_lit 27) .leaf) (nat_lit 4503599644160257) (nat_lit 27) (.node .leaf
  (nat_lit 4503599644160258) (nat_lit 3) .leaf)) (nat_lit 4503599644160513) (nat_lit 19) (.node
  (.node .leaf (nat_lit 4503599644160514) (nat_lit 3) .leaf) (nat_lit 4503599644160515) (nat_lit
  3) .leaf)) (nat_lit 4503599660924928) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  4503599660924944) (nat_lit 50) .leaf) (nat_lit 4503599660924960) (nat_lit 10) .leaf) (nat_lit
  4503599660929024) (nat_lit 51) (.node (.node .leaf (nat_lit 4503599660929040) (nat_lit 51)
  .leaf) (nat_lit 4503599660929056) (nat_lit 11) .leaf)))))))) (nat_lit 4503599660933120) (nat_lit
  27) (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4503599660933136) (nat_lit 27) .leaf) (nat_lit 4503599660933152) (nat_lit 11) (.node .leaf
  (nat_lit 4503599660933153) (nat_lit 11) .leaf)) (nat_lit 4503599660937216) (nat_lit 27) (.node
  (.node .leaf (nat_lit 4503599660937232) (nat_lit 27) .leaf) (nat_lit 4503599660937233) (nat_lit
  27) .leaf)) (nat_lit 4503599660937248) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  4503599660937249) (nat_lit 11) .leaf) (nat_lit 4503599660937250) (nat_lit 3) (.node .leaf
  (nat_lit 4503599660937472) (nat_lit 27) .leaf)) (nat_lit 4503599660937473) (nat_lit 27) (.node
  (.node .leaf (nat_lit 4503599660937490) (nat_lit 3) .leaf) (nat_lit 4503599660937507) (nat_lit
  3) .leaf))) (nat_lit 4503599660990464) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  4503599660990480) (nat_lit 51) .leaf) (nat_lit 4503599660990496) (nat_lit 11) (.node .leaf
  (nat_lit 4503599660994560) (nat_lit 51) .leaf)) (nat_lit 4503599660994576) (nat_lit 51) (.node
  (.node .leaf (nat_lit 4503599660994592) (nat_lit 11) .leaf) (nat_lit 4503599661973504) (nat_lit
  50) .leaf)) (nat_lit 4503599661973520) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  4503599661973536) (nat_lit 11) .leaf) (nat_lit 4503599661977600) (nat_lit 51) .leaf) (nat_lit
  4503599661977616) (nat_lit 51) (.node (.node .leaf (nat_lit 4503599661977632) (nat_lit 11)
  .leaf) (nat_lit 4503599677702160) (nat_lit 50) .leaf)))) (nat_lit 4503599677702176) (nat_lit 10)
  (.node (.node (.node (.node (.node .leaf (nat_lit 4503599677706240) (nat_lit 51) .leaf) (nat_lit
  4503599677706256) (nat_lit 51) (.node .leaf (nat_lit 4503599677706272) (nat_lit 11) .leaf))
  (nat_lit 4503599677706288) (nat_lit 11) (.node (.node .leaf (nat_lit 4503599677710336) (nat_lit
  27) .leaf) (nat_lit 4503599677710352) (nat_lit 27) .leaf)) (nat_lit 4503599677710368) (nat_lit
  11) (.node (.node (.node .leaf (nat_lit 4503599677710384) (nat_lit 11) .leaf) (nat_lit
  4503599677710400) (nat_lit 11) .leaf) (nat_lit 4503599677710401) (nat_lit 11) (.node (.node
  .leaf (nat_lit 4503599677714432) (nat_lit 27) .leaf) (nat_lit 4503599677714448) (nat_lit 27)
  .leaf))) (nat_lit 4503599677714464) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  4503599677714465) (nat_lit 11) .leaf) (nat_lit 4503599677714480) (nat_lit 11) (.node .leaf
  (nat_lit 4503599677714481) (nat_lit 11) .leaf)) (nat_lit 4503599677714482) (nat_lit 3) (.node
  (.node .leaf (nat_lit 4503599677714497) (nat_lit 11) .leaf) (nat_lit 4503599677714498) (nat_lit
  3) .leaf)) (nat_lit 4503599677714499) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  4503599677767680) (nat_lit 50) .leaf) (nat_lit 4503599677767696) (nat_lit 51) .leaf) (nat_lit
  4503599677767712) (nat_lit 11) (.node (.node .leaf (nat_lit 4503599677771776) (nat_lit 51)
  .leaf) (nat_lit 4503599677771792) (nat_lit 51) .leaf))))) (nat_lit 4503599677771808) (nat_lit
  11) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4503599677771824) (nat_lit 11)
  .leaf) (nat_lit 4503599677775872) (nat_lit 27) (.node .leaf (nat_lit 4503599677775888) (nat_lit
  27) .leaf)) (nat_lit 4503599677775904) (nat_lit 11) (.node (.node .leaf (nat_lit
  4503599677775920) (nat_lit 11) .leaf) (nat_lit 4503599677775936) (nat_lit 11) .leaf)) (nat_lit
  4503599677775937) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 4503599677833232) (nat_lit
  35) .leaf) (nat_lit 4503599677833248) (nat_lit 11) .leaf) (nat_lit 4503599677833264) (nat_lit
  11) (.node (.node .leaf (nat_lit 4503599677837312) (nat_lit 35) .leaf) (nat_lit
  4503599677837328) (nat_lit 35) .leaf))) (nat_lit 4503599677837344) (nat_lit 11) (.node (.node
  (.node (.node .leaf (nat_lit 4503599677837360) (nat_lit 11) .leaf) (nat_lit 4503599677837376)
  (nat_lit 11) (.node .leaf (nat_lit 4503599678750720) (nat_lit 50) .leaf)) (nat_lit
  4503599678750736) (nat_lit 51) (.node (.node .leaf (nat_lit 4503599678750752) (nat_lit 11)
  .leaf) (nat_lit 4503599678754816) (nat_lit 51) .leaf)) (nat_lit 4503599678754832) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 4503599678754848) (nat_lit 11) .leaf) (nat_lit
  4503599678754864) (nat_lit 11) .leaf) (nat_lit 4503599678758912) (nat_lit 27) (.node (.node
  .leaf (nat_lit 4503599678758928) (nat_lit 27) .leaf) (nat_lit 4503599678758944) (nat_lit 11)
  .leaf)))) (nat_lit 4503599678758960) (nat_lit 11) (.node (.node (.node (.node (.node .leaf
  (nat_lit 4503599678758976) (nat_lit 11) .leaf) (nat_lit 4503599678758977) (nat_lit 11) (.node
  .leaf (nat_lit 4503599678816272) (nat_lit 51) .leaf)) (nat_lit 4503599678816288) (nat_lit 11)
  (.node (.node .leaf (nat_lit 4503599678816304) (nat_lit 11) .leaf) (nat_lit 4503599678820352)
  (nat_lit 51) .leaf)) (nat_lit 4503599678820368) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  4503599678820384) (nat_lit 11) .leaf) (nat_lit 4503599678820400) (nat_lit 11) .leaf) (nat_lit
  4503599678820416) (nat_lit 11) (.node (.node .leaf (nat_lit 4503599678824464) (nat_lit 27)
  .leaf) (nat_lit 4503599678824480) (nat_lit 11) .leaf))) (nat_lit 4503599678824496) (nat_lit 11)
  (.node (.node (.node (.node .leaf (nat_lit 4503599678824513) (nat_lit 11) .leaf) (nat_lit
  4503599679799312) (nat_lit 43) (.node .leaf (nat_lit 4503599679799328) (nat_lit 11) .leaf))
  (nat_lit 4503599679799344) (nat_lit 11) (.node (.node .leaf (nat_lit 4503599679803392) (nat_lit
  43) .leaf) (nat_lit 4503599679803408) (nat_lit 43) .leaf)) (nat_lit 4503599679803424) (nat_lit
  11) (.node (.node (.node .leaf (nat_lit 4503599679803440) (nat_lit 11) .leaf) (nat_lit
  4503599679803456) (nat_lit 11) .leaf) (nat_lit 4503599895805952) (nat_lit 58) (.node (.node
  .leaf (nat_lit 4503599895810304) (nat_lit 19) .leaf) (nat_lit 4503599895814656) (nat_lit 19)
  .leaf)))))) (nat_lit 4503599895814657) (nat_lit 19) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 4503600164241408) (nat_lit 58) .leaf) (nat_lit 4503600164241664) (nat_lit
  58) (.node .leaf (nat_lit 4503600164246016) (nat_lit 19) .leaf)) (nat_lit 4504699138998272)
  (nat_lit 82) (.node (.node .leaf (nat_lit 4504699139002368) (nat_lit 27) .leaf) (nat_lit
  4504699139006464) (nat_lit 27) .leaf)) (nat_lit 4504699139010560) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 4504699139010816) (nat_lit 27) .leaf) (nat_lit 4504699155783680) (nat_lit
  27) .leaf) (nat_lit 4504699155787776) (nat_lit 27) (.node (.node .leaf (nat_lit
  4504699172564992) (nat_lit 27) .leaf) (nat_lit 4504699172565008) (nat_lit 27) .leaf))) (nat_lit
  4504699172565024) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 4505798650630144)
  (nat_lit 83) .leaf) (nat_lit 4505798650634240) (nat_lit 27) (.node .leaf (nat_lit
  4505798650638336) (nat_lit 27) .leaf)) (nat_lit 4505798667415552) (nat_lit 27) (.node (.node
  .leaf (nat_lit 4505802945597440) (nat_lit 83) .leaf) (nat_lit 4505867370106880) (nat_lit 83)
  .leaf)) (nat_lit 4521191813414912) (nat_lit 90) (.node (.node (.node .leaf (nat_lit
  4521191830257664) (nat_lit 35) .leaf) (nat_lit 4521191847100416) (nat_lit 35) .leaf) (nat_lit
  4521191847100432) (nat_lit 35) (.node (.node .leaf (nat_lit 4521191847100448) (nat_lit 11)
  .leaf) (nat_lit 4521192081850368) (nat_lit 59) .leaf)))) (nat_lit 4521192350285824) (nat_lit 59)
  (.node (.node (.node (.node (.node .leaf (nat_lit 4521192350286080) (nat_lit 59) .leaf) (nat_lit
  4522295620009984) (nat_lit 67) (.node .leaf (nat_lit 4538783999524864) (nat_lit 90) .leaf))
  (nat_lit 4538784016367616) (nat_lit 35) (.node (.node .leaf (nat_lit 4538784267894784) (nat_lit
  91) .leaf) (nat_lit 4538784267960320) (nat_lit 91) .leaf)) (nat_lit 4538784536330240) (nat_lit
  59) (.node (.node (.node .leaf (nat_lit 4538788294426624) (nat_lit 90) .leaf) (nat_lit
  4785074604081152) (nat_lit 98) .leaf) (nat_lit 4785074621906944) (nat_lit 43) (.node (.node
  .leaf (nat_lit 4785074639732736) (nat_lit 43) .leaf) (nat_lit 4785074639732752) (nat_lit 43)
  .leaf))) (nat_lit 4785074639732768) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  4785074872516608) (nat_lit 59) .leaf) (nat_lit 4785075140952064) (nat_lit 59) (.node .leaf
  (nat_lit 4785075140952320) (nat_lit 59) .leaf)) (nat_lit 4786242835185664) (nat_lit 75) (.node
  (.node .leaf (nat_lit 4802667326996480) (nat_lit 59) .leaf) (nat_lit 5066549581840384) (nat_lit
  98) .leaf)) (nat_lit 5066549599666176) (nat_lit 43) (.node (.node (.node .leaf (nat_lit
  5066549849227264) (nat_lit 99) .leaf) (nat_lit 5066549850275840) (nat_lit 99) .leaf) (nat_lit
  5066550117662720) (nat_lit 59) (.node (.node .leaf (nat_lit 5066618300268544) (nat_lit 98)
  .leaf) (nat_lit 9007199254740992) (nat_lit 105) .leaf))))) (nat_lit 9007199254745088) (nat_lit
  106) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 9007199254749184) (nat_lit 26)
  .leaf) (nat_lit 9007199271518208) (nat_lit 106) (.node .leaf (nat_lit 9007199271522304) (nat_lit
  107) .leaf)) (nat_lit 9007199271526400) (nat_lit 27) (.node (.node .leaf (nat_lit
  9007199271530752) (nat_lit 27) .leaf) (nat_lit 9007199288295424) (nat_lit 50) .leaf)) (nat_lit
  9007199288299520) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 9007199288303616) (nat_lit
  27) .leaf) (nat_lit 9007199288307712) (nat_lit 27) .leaf) (nat_lit 9007199288307968) (nat_lit
  27) (.node (.node .leaf (nat_lit 9007199288307969) (nat_lit 27) .leaf) (nat_lit
  9007199305076736) (nat_lit 51) .leaf))) (nat_lit 9007199305076752) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 9007199305080832) (nat_lit 27) .leaf) (nat_lit 9007199305080848)
  (nat_lit 27) (.node .leaf (nat_lit 9007199305084928) (nat_lit 27) .leaf)) (nat_lit
  9007199305084944) (nat_lit 27) (.node (.node .leaf (nat_lit 9007199305084960) (nat_lit 11)
  .leaf) (nat_lit 9007199305084961) (nat_lit 11) .leaf)) (nat_lit 9007199305138176) (nat_lit 50)
  (.node (.node (.node .leaf (nat_lit 9007199305138192) (nat_lit 51) .leaf) (nat_lit
  9007199305142272) (nat_lit 51) .leaf) (nat_lit 9007199305142288) (nat_lit 51) (.node (.node
  .leaf (nat_lit 9007199305146368) (nat_lit 27) .leaf) (nat_lit 9007199305146384) (nat_lit 27)
  .leaf)))) (nat_lit 9007199305146400) (nat_lit 11) (.node (.node (.node (.node (.node .leaf
  (nat_lit 9007199306121216) (nat_lit 50) .leaf) (nat_lit 9007199306121232) (nat_lit 51) (.node
  .leaf (nat_lit 9007199306125312) (nat_lit 51) .leaf)) (nat_lit 9007199306125328) (nat_lit 51)
  (.node (.node .leaf (nat_lit 9007199306129408) (nat_lit 27) .leaf) (nat_lit 9007199306129424)
  (nat_lit 27) .leaf)) (nat_lit 9007199306129440) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  9007199306186768) (nat_lit 51) .leaf) (nat_lit 9007199306190848) (nat_lit 51) .leaf) (nat_lit
  9007199306190864) (nat_lit 51) (.node (.node .leaf (nat_lit 9007199306190880) (nat_lit 11)
  .leaf) (nat_lit 9007199306194944) (nat_lit 27) .leaf))) (nat_lit 9007199306194960) (nat_lit 27)
  (.node (.node (.node (.node .leaf (nat_lit 9007199306194976) (nat_lit 11) .leaf) (nat_lit
  9007199523176448) (nat_lit 106) (.node .leaf (nat_lit 9007199523180544) (nat_lit 106) .leaf))
  (nat_lit 9007199523184896) (nat_lit 27) (.node (.node .leaf (nat_lit 9007199539953664) (nat_lit
  106) .leaf) (nat_lit 9007199539957760) (nat_lit 107) .leaf)) (nat_lit 9007199539962112) (nat_lit
  27) (.node (.node (.node .leaf (nat_lit 9007199791616256) (nat_lit 59) .leaf) (nat_lit
  9008298766368768) (nat_lit 106) .leaf) (nat_lit 9008298766372864) (nat_lit 107) (.node (.node
  .leaf (nat_lit 9008298766376960) (nat_lit 27) .leaf) (nat_lit 9008298766381312) (nat_lit 27)
  .leaf))))))) (nat_lit 9008298783150080) (nat_lit 107) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 9008298783154176) (nat_lit 27) .leaf) (nat_lit 9008298783158272)
  (nat_lit 27) (.node .leaf (nat_lit 9008298799931392) (nat_lit 27) .leaf)) (nat_lit
  9008298799935488) (nat_lit 27) (.node (.node .leaf (nat_lit 9008298816712704) (nat_lit 27)
  .leaf) (nat_lit 9008298816712720) (nat_lit 27) .leaf)) (nat_lit 9008298816712736) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 9009398278000640) (nat_lit 83) .leaf) (nat_lit
  9009398278004736) (nat_lit 27) .leaf) (nat_lit 9009398278008832) (nat_lit 27) (.node (.node
  .leaf (nat_lit 9009398294781952) (nat_lit 27) .leaf) (nat_lit 9009398294786048) (nat_lit 27)
  .leaf))) (nat_lit 9009398311563264) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  9024791440785408) (nat_lit 106) .leaf) (nat_lit 9024791440789504) (nat_lit 106) (.node .leaf
  (nat_lit 9024791457562624) (nat_lit 106) .leaf)) (nat_lit 9024791457566720) (nat_lit 107) (.node
  (.node .leaf (nat_lit 9024791474405376) (nat_lit 51) .leaf) (nat_lit 9024791474409472) (nat_lit
  51) .leaf)) (nat_lit 9024791491248144) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  9024791491252224) (nat_lit 35) .leaf) (nat_lit 9024791491252240) (nat_lit 35) .leaf) (nat_lit
  9024791491252256) (nat_lit 11) (.node (.node .leaf (nat_lit 9024791709220864) (nat_lit 107)
  .leaf) (nat_lit 9024791709224960) (nat_lit 107) .leaf)))) (nat_lit 9024791725998080) (nat_lit
  107) (.node (.node (.node (.node (.node .leaf (nat_lit 9024791726002176) (nat_lit 107) .leaf)
  (nat_lit 9024791977656320) (nat_lit 59) (.node .leaf (nat_lit 9024791977660672) (nat_lit 59)
  .leaf)) (nat_lit 9025890952413184) (nat_lit 106) (.node (.node .leaf (nat_lit 9025890952417280)
  (nat_lit 107) .leaf) (nat_lit 9025890969194496) (nat_lit 107) .leaf)) (nat_lit 9026994759012352)
  (nat_lit 83) (.node (.node (.node .leaf (nat_lit 9042383626829824) (nat_lit 90) .leaf) (nat_lit
  9042383643672576) (nat_lit 91) .leaf) (nat_lit 9042383660515328) (nat_lit 35) (.node (.node
  .leaf (nat_lit 9042383895265280) (nat_lit 91) .leaf) (nat_lit 9042383912108032) (nat_lit 91)
  .leaf))) (nat_lit 9042384163700736) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  9043487433424896) (nat_lit 91) .leaf) (nat_lit 9288674231451648) (nat_lit 106) (.node .leaf
  (nat_lit 9288674231455744) (nat_lit 106) .leaf)) (nat_lit 9288674248228864) (nat_lit 106) (.node
  (.node .leaf (nat_lit 9288674248232960) (nat_lit 107) .leaf) (nat_lit 9288674266054656) (nat_lit
  51) .leaf)) (nat_lit 9288674266058752) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  9288674283880464) (nat_lit 43) .leaf) (nat_lit 9288674283884544) (nat_lit 43) .leaf) (nat_lit
  9288674283884560) (nat_lit 43) (.node (.node .leaf (nat_lit 9288674283884576) (nat_lit 11)
  .leaf) (nat_lit 9288674499887104) (nat_lit 107) .leaf))))) (nat_lit 9288674499891200) (nat_lit
  107) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 9288674516664320) (nat_lit 107)
  .leaf) (nat_lit 9288674516668416) (nat_lit 107) (.node .leaf (nat_lit 9288674768322560) (nat_lit
  59) .leaf)) (nat_lit 9288674768326912) (nat_lit 59) (.node (.node .leaf (nat_lit
  9289773743079424) (nat_lit 106) .leaf) (nat_lit 9289773743083520) (nat_lit 107) .leaf)) (nat_lit
  9289773759860736) (nat_lit 107) (.node (.node (.node .leaf (nat_lit 9290941974188032) (nat_lit
  83) .leaf) (nat_lit 9306266685931520) (nat_lit 107) .leaf) (nat_lit 9306266702708736) (nat_lit
  107) (.node (.node .leaf (nat_lit 9306266954366976) (nat_lit 59) .leaf) (nat_lit
  9323859140411392) (nat_lit 59) .leaf))) (nat_lit 9570149208162304) (nat_lit 98) (.node (.node
  (.node (.node .leaf (nat_lit 9570149225988096) (nat_lit 99) .leaf) (nat_lit 9570149243813888)
  (nat_lit 43) (.node .leaf (nat_lit 9570149476597760) (nat_lit 99) .leaf)) (nat_lit
  9570149494423552) (nat_lit 99) (.node (.node .leaf (nat_lit 9570149745033216) (nat_lit 59)
  .leaf) (nat_lit 9571317439266816) (nat_lit 99) .leaf)) (nat_lit 9587741931077632) (nat_lit 59)
  (.node (.node (.node .leaf (nat_lit 13510798898888704) (nat_lit 106) .leaf) (nat_lit
  13510798898892800) (nat_lit 107) .leaf) (nat_lit 13510798915665920) (nat_lit 50) (.node (.node
  .leaf (nat_lit 13510798915670016) (nat_lit 51) .leaf) (nat_lit 13510798915674112) (nat_lit 27)
  .leaf)))) (nat_lit 13510798932447232) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 13510798932451328) (nat_lit 27) .leaf) (nat_lit 13510798932455424) (nat_lit 27) (.node
  .leaf (nat_lit 13510799167328256) (nat_lit 107) .leaf)) (nat_lit 13511898393739264) (nat_lit
  106) (.node (.node .leaf (nat_lit 13511898393743360) (nat_lit 107) .leaf) (nat_lit
  13511898410516480) (nat_lit 106) .leaf)) (nat_lit 13511898410520576) (nat_lit 107) (.node (.node
  (.node .leaf (nat_lit 13511898410524672) (nat_lit 27) .leaf) (nat_lit 13511898427297792)
  (nat_lit 51) .leaf) (nat_lit 13511898427301888) (nat_lit 27) (.node (.node .leaf (nat_lit
  13511898427305984) (nat_lit 27) .leaf) (nat_lit 13511898444079104) (nat_lit 27) .leaf)))
  (nat_lit 13511898444083200) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  13512997905371136) (nat_lit 83) .leaf) (nat_lit 13512997905375232) (nat_lit 27) (.node .leaf
  (nat_lit 13512997922148352) (nat_lit 83) .leaf)) (nat_lit 13512997922152448) (nat_lit 27) (.node
  (.node .leaf (nat_lit 13512997922156544) (nat_lit 27) .leaf) (nat_lit 13512997938929664)
  (nat_lit 27) .leaf)) (nat_lit 13512997938933760) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 13512997955710976) (nat_lit 27) .leaf) (nat_lit 13528391068155904) (nat_lit 106) .leaf)
  (nat_lit 13528391068160000) (nat_lit 106) (.node (.node .leaf (nat_lit 13528391084933120)
  (nat_lit 106) .leaf) (nat_lit 13528391084937216) (nat_lit 107) .leaf)))))) (nat_lit
  13528391101710336) (nat_lit 50) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  13528391101714432) (nat_lit 51) .leaf) (nat_lit 13528391118557184) (nat_lit 51) (.node .leaf
  (nat_lit 13528391118561280) (nat_lit 27) .leaf)) (nat_lit 13528391336591360) (nat_lit 107)
  (.node (.node .leaf (nat_lit 13528391336595456) (nat_lit 107) .leaf) (nat_lit 13528391353368576)
  (nat_lit 107) .leaf)) (nat_lit 13528391353372672) (nat_lit 107) (.node (.node (.node .leaf
  (nat_lit 13528391370149888) (nat_lit 51) .leaf) (nat_lit 13528391370153984) (nat_lit 27) .leaf)
  (nat_lit 13529490579783680) (nat_lit 106) (.node (.node .leaf (nat_lit 13529490579787776)
  (nat_lit 107) .leaf) (nat_lit 13529490596560896) (nat_lit 106) .leaf))) (nat_lit
  13529490596564992) (nat_lit 107) (.node (.node (.node (.node .leaf (nat_lit 13529490613342208)
  (nat_lit 51) .leaf) (nat_lit 13529490613346304) (nat_lit 27) (.node .leaf (nat_lit
  13529490630189056) (nat_lit 27) .leaf)) (nat_lit 13529490848223232) (nat_lit 107) (.node (.node
  .leaf (nat_lit 13529490865004544) (nat_lit 27) .leaf) (nat_lit 13530590091415552) (nat_lit 83)
  .leaf)) (nat_lit 13530590108192768) (nat_lit 83) (.node (.node (.node .leaf (nat_lit
  13530590108196864) (nat_lit 27) .leaf) (nat_lit 13530590124974080) (nat_lit 27) .leaf) (nat_lit
  13545983270977536) (nat_lit 90) (.node (.node .leaf (nat_lit 13545983270981632) (nat_lit 91)
  .leaf) (nat_lit 13545983287820288) (nat_lit 51) .leaf)))) (nat_lit 13545983287824384) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 13545983304667136) (nat_lit 35) .leaf)
  (nat_lit 13545983539412992) (nat_lit 91) (.node .leaf (nat_lit 13545983539417088) (nat_lit 91)
  .leaf)) (nat_lit 13545983556259840) (nat_lit 51) (.node (.node .leaf (nat_lit 13545983807852544)
  (nat_lit 59) .leaf) (nat_lit 13547082782605312) (nat_lit 90) .leaf)) (nat_lit 13547082782609408)
  (nat_lit 91) (.node (.node (.node .leaf (nat_lit 13547082799452160) (nat_lit 51) .leaf) (nat_lit
  13547083051044864) (nat_lit 91) .leaf) (nat_lit 13548186589204480) (nat_lit 83) (.node (.node
  .leaf (nat_lit 13792273858822144) (nat_lit 106) .leaf) (nat_lit 13792273858826240) (nat_lit 106)
  .leaf))) (nat_lit 13792273875599360) (nat_lit 106) (.node (.node (.node (.node .leaf (nat_lit
  13792273875603456) (nat_lit 107) .leaf) (nat_lit 13792273892376576) (nat_lit 50) (.node .leaf
  (nat_lit 13792273892380672) (nat_lit 51) .leaf)) (nat_lit 13792273910206464) (nat_lit 51) (.node
  (.node .leaf (nat_lit 13792273910210560) (nat_lit 27) .leaf) (nat_lit 13792274127257600)
  (nat_lit 107) .leaf)) (nat_lit 13792274127261696) (nat_lit 107) (.node (.node (.node .leaf
  (nat_lit 13792274144034816) (nat_lit 107) .leaf) (nat_lit 13792274144038912) (nat_lit 107)
  .leaf) (nat_lit 13792274160816128) (nat_lit 51) (.node (.node .leaf (nat_lit 13792274160820224)
  (nat_lit 27) .leaf) (nat_lit 13793373370449920) (nat_lit 106) .leaf))))) (nat_lit
  13793373370454016) (nat_lit 107) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  13793373387227136) (nat_lit 106) .leaf) (nat_lit 13793373387231232) (nat_lit 107) (.node .leaf
  (nat_lit 13793373404008448) (nat_lit 51) .leaf)) (nat_lit 13793373404012544) (nat_lit 27) (.node
  (.node .leaf (nat_lit 13793373421838336) (nat_lit 27) .leaf) (nat_lit 13793373638889472)
  (nat_lit 107) .leaf)) (nat_lit 13793373655670784) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 13794472882081792) (nat_lit 83) .leaf) (nat_lit 13794472898859008) (nat_lit 83) .leaf)
  (nat_lit 13794472898863104) (nat_lit 27) (.node (.node .leaf (nat_lit 13794472915640320)
  (nat_lit 27) .leaf) (nat_lit 13809866061643776) (nat_lit 106) .leaf))) (nat_lit
  13809866078420992) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 13809866096316416)
  (nat_lit 51) .leaf) (nat_lit 13809866313302016) (nat_lit 107) (.node .leaf (nat_lit
  13809866330079232) (nat_lit 107) .leaf)) (nat_lit 13809866346860544) (nat_lit 51) (.node (.node
  .leaf (nat_lit 13809866598518784) (nat_lit 59) .leaf) (nat_lit 13810965573271552) (nat_lit 106)
  .leaf)) (nat_lit 13810965590052864) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  13810965607948288) (nat_lit 27) .leaf) (nat_lit 13810965824929792) (nat_lit 107) .leaf) (nat_lit
  13810965841711104) (nat_lit 107) (.node (.node .leaf (nat_lit 13810965858492416) (nat_lit 27)
  .leaf) (nat_lit 13812065084903424) (nat_lit 83) .leaf)))) (nat_lit 13812065101684736) (nat_lit
  27) (.node (.node (.node (.node (.node .leaf (nat_lit 13827458516123648) (nat_lit 91) .leaf)
  (nat_lit 13827458532966400) (nat_lit 51) (.node .leaf (nat_lit 13827458784559104) (nat_lit 59)
  .leaf)) (nat_lit 13828558027751424) (nat_lit 91) (.node (.node .leaf (nat_lit 13828558044598272)
  (nat_lit 51) .leaf) (nat_lit 14073748852310016) (nat_lit 98) .leaf)) (nat_lit 14073748852314112)
  (nat_lit 99) (.node (.node (.node .leaf (nat_lit 14073748870135808) (nat_lit 51) .leaf) (nat_lit
  14073748870139904) (nat_lit 51) .leaf) (nat_lit 14073748887965696) (nat_lit 43) (.node (.node
  .leaf (nat_lit 14073749120745472) (nat_lit 99) .leaf) (nat_lit 14073749120749568) (nat_lit 99)
  .leaf))) (nat_lit 14073749138575360) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  14073749389185024) (nat_lit 59) .leaf) (nat_lit 14074848363937792) (nat_lit 98) (.node .leaf
  (nat_lit 14074848363941888) (nat_lit 99) .leaf)) (nat_lit 14074848381767680) (nat_lit 51) (.node
  (.node .leaf (nat_lit 14074848632377344) (nat_lit 99) .leaf) (nat_lit 14076016595046400)
  (nat_lit 83) .leaf)) (nat_lit 14091341306789888) (nat_lit 99) (.node (.node (.node .leaf
  (nat_lit 14091341324615680) (nat_lit 51) .leaf) (nat_lit 14091341575225344) (nat_lit 59) .leaf)
  (nat_lit 14092440818417664) (nat_lit 99) (.node (.node .leaf (nat_lit 14092440836247552)
  (nat_lit 51) .leaf) (nat_lit 14108933761269760) (nat_lit 59) .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ45 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  324518553658426726783156020576256) (nat_lit 48) .leaf) (nat_lit
  324518553658426726783156020576272) (nat_lit 49) (.node .leaf (nat_lit
  324518553658426726783156020580352) (nat_lit 49) .leaf)) (nat_lit
  324518553658426726783156020580368) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783156020580369) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156020584448) (nat_lit 49) (.node .leaf (nat_lit
  324518553658426726783156020584449) (nat_lit 50) .leaf))) (nat_lit
  324518553658426726783156020584464) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020584465) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156020584705) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156020584706) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156020588544) (nat_lit 49) (.node (.node .leaf (nat_lit
  324518553658426726783156020588545) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156020588802) (nat_lit 51) .leaf))) (nat_lit
  324518553658426726783156020588803) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020589059) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156020641792) (nat_lit 49) (.node .leaf (nat_lit
  324518553658426726783156020641808) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783156021624832) (nat_lit 49) (.node (.node .leaf (nat_lit
  324518553658426726783156021624848) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156037353472) (nat_lit 49) .leaf)) (nat_lit
  324518553658426726783156037353488) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156037357568) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156037357584) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156037357600) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156037357601) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156037361664) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156037361680) (nat_lit 51) .leaf)))) (nat_lit
  324518553658426726783156037361681) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726783156037361697) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156037361698) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156037361921) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156037361938) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156037361955) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156037365760) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783156037365761) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156037365776) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156037365777) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156037365778) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156037365795) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156037366018) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156037366035) (nat_lit 51) .leaf))) (nat_lit
  324518553658426726783156037366275) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156037419008) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156037419024) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156037419040) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156037423104) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783156037423120) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156037423136) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156037423137) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156037484544) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156037484560) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156038402048) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783156038402064) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156038402080) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156038406144) (nat_lit 50) .leaf))))) (nat_lit
  324518553658426726783156038406160) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726783156038406176) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156038406177) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156039450624) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783156039450640) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156054138880) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156054138896) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156054142976) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156054142992) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156054142993) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156054143009) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156054143010) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156054143026) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156054143027) (nat_lit 51) .leaf))) (nat_lit
  324518553658426726783156054143043) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156054143267) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156054200320) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426726783156054200336) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156054204416) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783156054204432) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156054204448) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156054204449) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156054204465) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156054204466) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156054204482) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156054204483) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156054261760) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156054261776) (nat_lit 51) .leaf)))) (nat_lit
  324518553658426726783156054265856) (nat_lit 50) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726783156054265872) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156054265888) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156054265904) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156054265921) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156055183360) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156055183376) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156055187456) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156055187472) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156055187488) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156055187489) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156055187505) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156055187506) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156055187522) (nat_lit 51) .leaf))) (nat_lit
  324518553658426726783156055187523) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156055244800) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156055244816) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156055248912) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156055248928) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156055248944) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156055248961) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156055253025) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156055253059) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156056227840) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426726783156056227856) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156056231936) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783156056231952) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156056231968) (nat_lit 51) .leaf)))))) (nat_lit
  324518553658426726783156056231984) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 324518553658426726783156056232001) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156072034336) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156072034337) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156072034353) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156072034354) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156072034370) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156072034371) (nat_lit 51) .leaf))) (nat_lit
  324518553658426726783156072095776) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156072095792) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156072095809) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156073078816) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156073078832) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156073078849) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156289011712) (nat_lit 49) .leaf))) (nat_lit
  324518553658426726783156289016064) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156289016065) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156289020418) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156289020419) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156557447168) (nat_lit 49) (.node (.node .leaf (nat_lit
  324518553658426726783156557447424) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156557451777) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783160315543552) (nat_lit 49) (.node (.node (.node .leaf (nat_lit
  324518553658426726783224740052992) (nat_lit 49) .leaf) (nat_lit
  324518553658426726784255532208128) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426726784255532212224) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726784255532216320) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726784255532216321) (nat_lit 50) .leaf) (nat_lit
  324518553658426726784255532216322) (nat_lit 50) .leaf)))) (nat_lit
  324518553658426726784255532216337) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726784255532216578) (nat_lit 51) .leaf) (nat_lit
  324518553658426726784255548993536) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426726784255548993552) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726784255548993553) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726784255548993570) (nat_lit 51) .leaf) (nat_lit
  324518553658426726784259827175424) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726784324251684864) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426726800748206620672) (nat_lit 49) .leaf) (nat_lit
  324518553658426726800748206686208) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426726800748206751744) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726800748206751760) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726800748223528960) (nat_lit 50) .leaf) (nat_lit
  324518553658426726800748223528976) (nat_lit 51) .leaf))) (nat_lit
  324518553658426726800748223528992) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726800748475056128) (nat_lit 50) .leaf) (nat_lit
  324518553658426726800748475121664) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426726800748743491584) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726800752501587968) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426727064630997286912) (nat_lit 49) .leaf) (nat_lit
  324518553658426727064630998335488) (nat_lit 50) .leaf)) (nat_lit
  324518553658426727064630999384064) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  324518553658426727064630999384080) (nat_lit 50) .leaf) (nat_lit
  324518553658426727064631016161280) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426727064631016161296) (nat_lit 51) .leaf)) (nat_lit
  324518553658426727064631265722368) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426727064631266770944) (nat_lit 50) .leaf) (nat_lit
  324518553658426727064631534157824) (nat_lit 50) .leaf))))) (nat_lit
  324518553658426727064699716763648) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426731286755647946752) (nat_lit 49) .leaf) (nat_lit
  324518553658426731286755647950848) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426731286755647954944) (nat_lit 50) .leaf)) (nat_lit
  324518553658426731286755664723968) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426731286755664728064) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755664732160) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755664736256) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731286755664736513) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755664736514) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755681509376) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755681509392) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755681513472) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755681513488) (nat_lit 51) .leaf))) (nat_lit
  324518553658426731286755681513489) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426731286755681513506) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755681513729) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755681513746) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755681513763) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755681570816) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755681570832) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755681574912) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731286755681574928) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755681574944) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755681574945) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755682553856) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755682553872) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755682557952) (nat_lit 51) .leaf)))) (nat_lit
  324518553658426731286755682557968) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426731286755682557984) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755682557985) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755682615296) (nat_lit 50) .leaf)) (nat_lit
  324518553658426731286755682615312) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755682619392) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755682619408) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755682619424) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731286755682623504) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755682623521) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755699404816) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755699404832) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755699404833) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755699404849) (nat_lit 51) .leaf))) (nat_lit
  324518553658426731286755699404850) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426731286755699404866) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755699404867) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755699466256) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755699466272) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755699466288) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755699466305) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755700449296) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731286755700449312) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755700449328) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755700449345) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755916382208) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426731286755916386304) (nat_lit 50) .leaf) (nat_lit
  324518553658426731286755916390656) (nat_lit 51) .leaf))))))) (nat_lit
  324518553658426731286755916395010) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 324518553658426731286755933159424) (nat_lit 50) .leaf) (nat_lit
  324518553658426731286755933163520) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755933167872) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755933167873) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755933172226) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755933172227) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286756184817664) (nat_lit 50) .leaf))) (nat_lit
  324518553658426731286756184822016) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731286756184826369) (nat_lit 51) .leaf) (nat_lit
  324518553658426731287855159578624) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731287855159582720) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731287855159586816) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731287855159587073) (nat_lit 51) .leaf) (nat_lit
  324518553658426731287855176359936) (nat_lit 51) .leaf))) (nat_lit
  324518553658426731287855176364032) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426731287855176364033) (nat_lit 51) .leaf) (nat_lit
  324518553658426731287855193141248) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731287855193141264) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731287855193141281) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731288954671214592) (nat_lit 51) .leaf) (nat_lit
  324518553658426731288954687991808) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731288958966177792) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731289023390687232) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304347833991168) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426731304347833995264) (nat_lit 50) .leaf)) (nat_lit
  324518553658426731304347850833920) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731304347850838016) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304347867676672) (nat_lit 51) .leaf)))) (nat_lit
  324518553658426731304347867676688) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426731304347867680768) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304347867680784) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731304347867680800) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731304348102426624) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731304348102430720) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304348119269376) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731304348119273472) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731304348370862080) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304348370866432) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731305451640590336) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731321940305379328) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731321940556972032) (nat_lit 51) .leaf) (nat_lit
  324518553658426731321944583503872) (nat_lit 51) .leaf))) (nat_lit
  324518553658426731568230624657408) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426731568230624661504) (nat_lit 50) .leaf) (nat_lit
  324518553658426731568230642483200) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731568230642487296) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731568230660308992) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731568230660309008) (nat_lit 51) .leaf) (nat_lit
  324518553658426731568230660313088) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731568230660313104) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731568230660313120) (nat_lit 51) .leaf) (nat_lit
  324518553658426731568230893092864) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731568230893096960) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731568230910918656) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731568230910922752) (nat_lit 51) .leaf) (nat_lit
  324518553658426731568231161528320) (nat_lit 51) .leaf))))) (nat_lit
  324518553658426731568231161532672) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426731569398855766016) (nat_lit 51) .leaf) (nat_lit
  324518553658426731585823347572736) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731849705888677888) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731849706139287552) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731849774590328832) (nat_lit 51) .leaf) (nat_lit
  324518553658426735790355326775296) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735790355326775312) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426735790355326775329) (nat_lit 51) .leaf) (nat_lit
  324518553658426735790355577319680) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426735790355577319681) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735791454820511744) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426735791454838403072) (nat_lit 51) .leaf) (nat_lit
  324518553658426735791454838403088) (nat_lit 51) .leaf))) (nat_lit
  324518553658426735791454838403104) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426735791455072170240) (nat_lit 51) .leaf) (nat_lit
  324518553658426735792554315362304) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426735792554332139520) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735807947512881152) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426735807947512881168) (nat_lit 51) .leaf) (nat_lit
  324518553658426735807947512881184) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735807947763425280) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426735807948015018240) (nat_lit 51) .leaf) (nat_lit
  324518553658426735809047006617600) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426735809047258210304) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735810150796369920) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426735825539949531136) (nat_lit 51) .leaf) (nat_lit
  324518553658426735825540201123840) (nat_lit 51) .leaf)))) (nat_lit
  324518553658426735826643739283456) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426736071830304530432) (nat_lit 51) .leaf) (nat_lit
  324518553658426736071830304530448) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426736071830304530464) (nat_lit 51) .leaf)) (nat_lit
  324518553658426736071830555074560) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426736071830805684480) (nat_lit 51) .leaf) (nat_lit
  324518553658426736072929798266880) (nat_lit 51) .leaf)) (nat_lit
  324518553658426736072930048876544) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426736074098011545600) (nat_lit 51) .leaf) (nat_lit
  324518553658426736089422741180416) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426736089422991724544) (nat_lit 51) .leaf)) (nat_lit
  324518553658426736090522234916864) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426736090522252812288) (nat_lit 51) .leaf) (nat_lit
  324518553658426736107015177830400) (nat_lit 51) .leaf))) (nat_lit
  324518553658426736353305532829696) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426736353305783439360) (nat_lit 51) .leaf) (nat_lit
  324518553658426736354473746108416) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426736370897969479680) (nat_lit 51) .leaf)) (nat_lit
  324518553658426740594121896964096) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426740595221140156416) (nat_lit 51) .leaf) (nat_lit
  324518553658426740595221390700544) (nat_lit 51) .leaf)) (nat_lit
  324518553658426740611714083069952) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426740611714333614080) (nat_lit 51) .leaf) (nat_lit
  324518553658426740612817871773696) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426740875596874719232) (nat_lit 51) .leaf)) (nat_lit
  324518553658426740875597125263360) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426740876765087932416) (nat_lit 51) .leaf) (nat_lit
  324518553658426740893189311369216) (nat_lit 51) .leaf)))))) (nat_lit
  649037107316853453566312041156608) (nat_lit 49) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 649037107316853453566312041160704) (nat_lit 49) .leaf) (nat_lit
  649037107316853453566312057937920) (nat_lit 50) (.node .leaf (nat_lit
  649037107316853453566312057937936) (nat_lit 51) .leaf)) (nat_lit
  649037107316853453566312057937937) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853453566312057942017) (nat_lit 50) .leaf) (nat_lit
  649037107316853453566312057999360) (nat_lit 50) (.node .leaf (nat_lit
  649037107316853453566312057999376) (nat_lit 51) .leaf))) (nat_lit
  649037107316853453566312058003456) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  649037107316853453566312058003472) (nat_lit 51) .leaf) (nat_lit
  649037107316853453566312058003473) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853453566312058982400) (nat_lit 50) .leaf)) (nat_lit
  649037107316853453566312058982416) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853453566312058986496) (nat_lit 50) .leaf) (nat_lit
  649037107316853453566312058986512) (nat_lit 51) .leaf))) (nat_lit
  649037107316853453566312058986513) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853453566312074784784) (nat_lit 51) .leaf) (nat_lit
  649037107316853453566312074784785) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853453566312074846224) (nat_lit 51) .leaf)) (nat_lit
  649037107316853453566312075767824) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853453566312075767825) (nat_lit 51) .leaf) (nat_lit
  649037107316853453566312075829264) (nat_lit 51) .leaf)) (nat_lit
  649037107316853453566312075890704) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  649037107316853453566312076812304) (nat_lit 51) .leaf) (nat_lit
  649037107316853453566312076873744) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853453566312309587968) (nat_lit 49) .leaf)) (nat_lit
  649037107316853453566312309592064) (nat_lit 49) (.node (.node .leaf (nat_lit
  649037107316853453566312326434816) (nat_lit 50) .leaf) (nat_lit
  649037107316853453566312326434832) (nat_lit 51) .leaf)))) (nat_lit
  649037107316853453566312327417856) (nat_lit 50) (.node (.node (.node (.node (.node .leaf
  (nat_lit 649037107316853453566312327417872) (nat_lit 51) .leaf) (nat_lit
  649037107316853453566312327479296) (nat_lit 50) (.node .leaf (nat_lit
  649037107316853453566312327479312) (nat_lit 51) .leaf)) (nat_lit
  649037107316853453566312327483408) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853453566312578023424) (nat_lit 49) .leaf) (nat_lit
  649037107316853453567411552788480) (nat_lit 50) .leaf)) (nat_lit
  649037107316853453567411552792577) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  649037107316853453567411569569792) (nat_lit 50) .leaf) (nat_lit
  649037107316853453567411569569809) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853453567415847755776) (nat_lit 50) .leaf)) (nat_lit
  649037107316853453567480272265216) (nat_lit 50) (.node (.node .leaf (nat_lit
  649037107316853453583904244109312) (nat_lit 50) .leaf) (nat_lit
  649037107316853453583904244109328) (nat_lit 51) .leaf))) (nat_lit
  649037107316853453583904495697920) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853453583904495702016) (nat_lit 50) .leaf) (nat_lit
  649037107316853453583904512540672) (nat_lit 50) (.node .leaf (nat_lit
  649037107316853453583904512540688) (nat_lit 51) .leaf)) (nat_lit
  649037107316853453583904764133376) (nat_lit 50) (.node (.node .leaf (nat_lit
  649037107316853453583908522233856) (nat_lit 50) .leaf) (nat_lit
  649037107316853453847787036741632) (nat_lit 50) .leaf)) (nat_lit
  649037107316853453847787036741648) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  649037107316853453847787287347200) (nat_lit 50) .leaf) (nat_lit
  649037107316853453847787287351296) (nat_lit 50) (.node .leaf (nat_lit
  649037107316853453847787305172992) (nat_lit 50) .leaf)) (nat_lit
  649037107316853453847787305173008) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853453847787555782656) (nat_lit 50) .leaf) (nat_lit
  649037107316853453847855738392576) (nat_lit 50) .leaf))))) (nat_lit
  649037107316853458069911702155264) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 649037107316853458069911702155281) (nat_lit 51) .leaf) (nat_lit
  649037107316853458069911703138304) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853458069911703138321) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458069911703199744) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853458069911703199760) (nat_lit 51) .leaf) (nat_lit
  649037107316853458069911721095201) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458069911721095218) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  649037107316853458069911721095235) (nat_lit 51) .leaf) (nat_lit
  649037107316853458069911953743872) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853458069911971635200) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458069911971635216) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853458069911971639587) (nat_lit 51) .leaf) (nat_lit
  649037107316853458069912222183939) (nat_lit 51) .leaf))) (nat_lit
  649037107316853458071011196936192) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853458071011196940288) (nat_lit 51) .leaf) (nat_lit
  649037107316853458071011213783040) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853458071011213783056) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458071011214766080) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853458071011214766096) (nat_lit 51) .leaf) (nat_lit
  649037107316853458071011214831633) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458071011214831650) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  649037107316853458071011465376002) (nat_lit 51) .leaf) (nat_lit
  649037107316853458087503888261120) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853458087503888261136) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458087504139849728) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853458087504139853824) (nat_lit 51) .leaf) (nat_lit
  649037107316853458087504157741056) (nat_lit 51) .leaf)))) (nat_lit
  649037107316853458087504157741072) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 649037107316853458087504157745168) (nat_lit 51) .leaf) (nat_lit
  649037107316853458087504157745185) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853458087504408285184) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458088607678013440) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853458088607946448896) (nat_lit 51) .leaf) (nat_lit
  649037107316853458351386680893440) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458351386680893456) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  649037107316853458351386931499008) (nat_lit 51) .leaf) (nat_lit
  649037107316853458351386931503104) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853458351386949390336) (nat_lit 51) .leaf)) (nat_lit
  649037107316853458351386949390352) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853458351386949394448) (nat_lit 51) .leaf) (nat_lit
  649037107316853458351387199934464) (nat_lit 51) .leaf))) (nat_lit
  649037107316853458352554894172160) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  649037107316853458352555162607616) (nat_lit 51) .leaf) (nat_lit
  649037107316853458368979386040320) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853458368979386044416) (nat_lit 51) .leaf)) (nat_lit
  649037107316853462873678291283984) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853462873678291284001) (nat_lit 51) .leaf) (nat_lit
  649037107316853462873678541828353) (nat_lit 51) .leaf)) (nat_lit
  649037107316853462874850799464448) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  649037107316853462891275022901248) (nat_lit 51) .leaf) (nat_lit
  649037107316853463155222239059968) (nat_lit 51) (.node .leaf (nat_lit
  649037107316853467677517875916800) (nat_lit 51) .leaf)) (nat_lit
  973555660975280184871763984920593) (nat_lit 51) (.node (.node .leaf (nat_lit
  973555660975280185135711201079313) (nat_lit 51) .leaf) (nat_lit
  973555660975280185152135424516112) (nat_lit 51) .leaf))))))))
theorem hP45 : tP45.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 32767) As45 tP45) =
  true :=
  by decide +kernel
theorem hQ45 : tQ45.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 143165576) (nat_lit
  84) Et45 tP45 tQ45) = true :=
  by decide +kernel
theorem class45 : PoleClass 3 6 A45 E45 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V45 (nat_lit 84) tP45 tQ45 p l :=
  poleClass_of_checks F45 (As := As45) (nz := (nat_lit 32767)) (Es := Es45)
    (Et := Et45) (C := C45) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP45 hQ45 (by decide +kernel)
theorem codes45 : codesOk 3 6 (nat_lit 48) A45 E45 tE45 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 45. -/
def tL45 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf)) (nat_lit 1118498) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3) .leaf) (nat_lit 1118993) (nat_lit 3)
  (.node .leaf (nat_lit 1122577) (nat_lit 1) .leaf))) (nat_lit 1122578) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 1122593) (nat_lit 3) .leaf) (nat_lit 1122833) (nat_lit 3) .leaf)
  (nat_lit 1184017) (nat_lit 0) (.node .leaf (nat_lit 1184018) (nat_lit 2) .leaf)) (nat_lit
  1184033) (nat_lit 1) (.node (.node .leaf (nat_lit 1184273) (nat_lit 2) .leaf) (nat_lit 1188113)
  (nat_lit 0) (.node .leaf (nat_lit 1249553) (nat_lit 0) .leaf)))) (nat_lit 2167057) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 2167058) (nat_lit 2) .leaf) (nat_lit 2167073)
  (nat_lit 1) .leaf) (nat_lit 2167313) (nat_lit 2) (.node .leaf (nat_lit 2171153) (nat_lit 0)
  .leaf)) (nat_lit 2232593) (nat_lit 0) (.node (.node .leaf (nat_lit 2236689) (nat_lit 0) .leaf)
  (nat_lit 17895697) (nat_lit 3) (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf))) (nat_lit
  17895699) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17895713) (nat_lit 3) .leaf)
  (nat_lit 17895729) (nat_lit 3) .leaf) (nat_lit 17895953) (nat_lit 3) (.node .leaf (nat_lit
  17895954) (nat_lit 3) .leaf)) (nat_lit 17896209) (nat_lit 3) (.node (.node .leaf (nat_lit
  17899793) (nat_lit 3) .leaf) (nat_lit 17899794) (nat_lit 3) (.node .leaf (nat_lit 17899809)
  (nat_lit 3) .leaf))))) (nat_lit 17961233) (nat_lit 3) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 17961234) (nat_lit 3) .leaf) (nat_lit 17961249) (nat_lit 3) .leaf) (nat_lit
  17965329) (nat_lit 1) (.node .leaf (nat_lit 17965345) (nat_lit 3) .leaf)) (nat_lit 18944273)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 18944289) (nat_lit 3) .leaf) (nat_lit 18948369)
  (nat_lit 1) .leaf) (nat_lit 18948385) (nat_lit 3) (.node .leaf (nat_lit 19009809) (nat_lit 1)
  .leaf))) (nat_lit 34672913) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 34672914)
  (nat_lit 3) .leaf) (nat_lit 34672915) (nat_lit 3) .leaf) (nat_lit 34672929) (nat_lit 3) (.node
  .leaf (nat_lit 34672930) (nat_lit 3) .leaf)) (nat_lit 34672945) (nat_lit 3) (.node (.node .leaf
  (nat_lit 34673169) (nat_lit 3) .leaf) (nat_lit 34673170) (nat_lit 3) (.node .leaf (nat_lit
  34673425) (nat_lit 3) .leaf)))) (nat_lit 34677009) (nat_lit 3) (.node (.node (.node (.node
  (.node .leaf (nat_lit 34677010) (nat_lit 3) .leaf) (nat_lit 34677025) (nat_lit 3) .leaf)
  (nat_lit 34677265) (nat_lit 3) (.node .leaf (nat_lit 34738449) (nat_lit 3) .leaf)) (nat_lit
  34738450) (nat_lit 3) (.node (.node .leaf (nat_lit 34738465) (nat_lit 3) .leaf) (nat_lit
  34742545) (nat_lit 3) (.node .leaf (nat_lit 34742561) (nat_lit 3) .leaf))) (nat_lit 35721489)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 35721505) (nat_lit 3) .leaf) (nat_lit
  35725585) (nat_lit 3) .leaf) (nat_lit 35725601) (nat_lit 3) (.node .leaf (nat_lit 35787025)
  (nat_lit 3) .leaf)) (nat_lit 35787041) (nat_lit 3) (.node (.node .leaf (nat_lit 51519777)
  (nat_lit 3) .leaf) (nat_lit 52502817) (nat_lit 3) (.node .leaf (nat_lit 52564257) (nat_lit 3)
  .leaf))))))
theorem labs45 : tL45.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V45 (nat_lit 84) tP45 tQ45 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 45 with their checks. -/
noncomputable def cert45 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 48), A45, E45, tE45, tL45, _, class45, codes45, labs45⟩

end QED.FourLoop.SetThree.Num.PoleAll
