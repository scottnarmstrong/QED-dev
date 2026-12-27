/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone20

/-!
# Classes of faces: tables of the pole orders

For the classes 52 to 52 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP52 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 0) (nat_lit
  0) .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3)
  (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf) (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 19) (nat_lit 2) (.node .leaf (nat_lit 32)
  (nat_lit 9) .leaf))) (nat_lit 33) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 34)
  (nat_lit 2) .leaf) (nat_lit 35) (nat_lit 2) .leaf) (nat_lit 48) (nat_lit 9) (.node .leaf
  (nat_lit 49) (nat_lit 10) .leaf)) (nat_lit 50) (nat_lit 2) (.node (.node .leaf (nat_lit 256)
  (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node .leaf (nat_lit 258) (nat_lit 2) .leaf))))
  (nat_lit 259) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17)
  .leaf) (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514) (nat_lit 2) (.node .leaf (nat_lit 4096)
  (nat_lit 25) .leaf)) (nat_lit 4097) (nat_lit 2) (.node (.node .leaf (nat_lit 4098) (nat_lit 2)
  .leaf) (nat_lit 4099) (nat_lit 2) (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf))) (nat_lit
  8193) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf) (nat_lit
  65536) (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) (.node .leaf (nat_lit 65538) (nat_lit 2)
  .leaf)) (nat_lit 65539) (nat_lit 2) (.node (.node .leaf (nat_lit 65540) (nat_lit 2) .leaf)
  (nat_lit 65552) (nat_lit 10) (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf))))) (nat_lit 65554)
  (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 65555) (nat_lit 3) .leaf)
  (nat_lit 65556) (nat_lit 3) .leaf) (nat_lit 65568) (nat_lit 10) (.node .leaf (nat_lit 65569)
  (nat_lit 11) .leaf)) (nat_lit 65570) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 65571)
  (nat_lit 3) .leaf) (nat_lit 65572) (nat_lit 3) .leaf) (nat_lit 65584) (nat_lit 10) (.node .leaf
  (nat_lit 65585) (nat_lit 11) .leaf))) (nat_lit 65586) (nat_lit 3) (.node (.node (.node (.node
  .leaf (nat_lit 65587) (nat_lit 3) .leaf) (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 65793)
  (nat_lit 3) (.node .leaf (nat_lit 65794) (nat_lit 3) .leaf)) (nat_lit 65795) (nat_lit 3) (.node
  (.node .leaf (nat_lit 65796) (nat_lit 3) .leaf) (nat_lit 66048) (nat_lit 18) (.node .leaf
  (nat_lit 66049) (nat_lit 19) .leaf)))) (nat_lit 66050) (nat_lit 3) (.node (.node (.node (.node
  (.node .leaf (nat_lit 66051) (nat_lit 3) .leaf) (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit
  69633) (nat_lit 3) (.node .leaf (nat_lit 69634) (nat_lit 3) .leaf)) (nat_lit 69635) (nat_lit 3)
  (.node (.node .leaf (nat_lit 69636) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit 26) (.node .leaf
  (nat_lit 73729) (nat_lit 27) .leaf))) (nat_lit 73730) (nat_lit 3) (.node (.node (.node (.node
  .leaf (nat_lit 73731) (nat_lit 3) .leaf) (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131073)
  (nat_lit 34) (.node .leaf (nat_lit 131074) (nat_lit 2) .leaf)) (nat_lit 131088) (nat_lit 34)
  (.node (.node .leaf (nat_lit 131089) (nat_lit 35) .leaf) (nat_lit 131090) (nat_lit 3) (.node
  .leaf (nat_lit 131091) (nat_lit 3) .leaf)))))) (nat_lit 131104) (nat_lit 10) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 131105) (nat_lit 11) .leaf) (nat_lit 131106)
  (nat_lit 3) .leaf) (nat_lit 131107) (nat_lit 3) (.node .leaf (nat_lit 131108) (nat_lit 3)
  .leaf)) (nat_lit 131120) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 131121) (nat_lit 11)
  .leaf) (nat_lit 131122) (nat_lit 3) .leaf) (nat_lit 131123) (nat_lit 3) (.node .leaf (nat_lit
  131328) (nat_lit 34) .leaf))) (nat_lit 131329) (nat_lit 35) (.node (.node (.node (.node .leaf
  (nat_lit 131330) (nat_lit 3) .leaf) (nat_lit 131331) (nat_lit 3) .leaf) (nat_lit 131344)
  (nat_lit 34) (.node .leaf (nat_lit 131345) (nat_lit 35) .leaf)) (nat_lit 131346) (nat_lit 3)
  (.node (.node .leaf (nat_lit 131347) (nat_lit 3) .leaf) (nat_lit 131348) (nat_lit 3) (.node
  .leaf (nat_lit 131584) (nat_lit 18) .leaf)))) (nat_lit 131585) (nat_lit 19) (.node (.node (.node
  (.node (.node .leaf (nat_lit 131586) (nat_lit 3) .leaf) (nat_lit 131587) (nat_lit 3) .leaf)
  (nat_lit 135168) (nat_lit 34) (.node .leaf (nat_lit 135169) (nat_lit 35) .leaf)) (nat_lit
  135170) (nat_lit 3) (.node (.node .leaf (nat_lit 135171) (nat_lit 3) .leaf) (nat_lit 135184)
  (nat_lit 34) (.node .leaf (nat_lit 135185) (nat_lit 35) .leaf))) (nat_lit 135186) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 135187) (nat_lit 3) .leaf) (nat_lit 135188) (nat_lit
  3) .leaf) (nat_lit 139264) (nat_lit 26) (.node .leaf (nat_lit 139265) (nat_lit 27) .leaf))
  (nat_lit 139266) (nat_lit 3) (.node (.node .leaf (nat_lit 139267) (nat_lit 3) .leaf) (nat_lit
  196624) (nat_lit 34) (.node .leaf (nat_lit 196625) (nat_lit 35) .leaf))))) (nat_lit 196640)
  (nat_lit 10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 196641) (nat_lit 11)
  .leaf) (nat_lit 196642) (nat_lit 3) .leaf) (nat_lit 196657) (nat_lit 11) (.node .leaf (nat_lit
  196658) (nat_lit 3) .leaf)) (nat_lit 196659) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  196864) (nat_lit 34) .leaf) (nat_lit 196865) (nat_lit 35) .leaf) (nat_lit 196880) (nat_lit 34)
  (.node .leaf (nat_lit 196881) (nat_lit 35) .leaf))) (nat_lit 196882) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 196897) (nat_lit 11) .leaf) (nat_lit 196898) (nat_lit 3) .leaf)
  (nat_lit 196899) (nat_lit 3) (.node .leaf (nat_lit 197121) (nat_lit 19) .leaf)) (nat_lit 197122)
  (nat_lit 3) (.node (.node .leaf (nat_lit 197137) (nat_lit 19) .leaf) (nat_lit 197138) (nat_lit
  3) (.node .leaf (nat_lit 197139) (nat_lit 3) .leaf)))) (nat_lit 200704) (nat_lit 34) (.node
  (.node (.node (.node (.node .leaf (nat_lit 200705) (nat_lit 35) .leaf) (nat_lit 200720) (nat_lit
  34) .leaf) (nat_lit 200721) (nat_lit 35) (.node .leaf (nat_lit 200722) (nat_lit 3) .leaf))
  (nat_lit 200737) (nat_lit 11) (.node (.node .leaf (nat_lit 200738) (nat_lit 3) .leaf) (nat_lit
  200739) (nat_lit 3) (.node .leaf (nat_lit 200961) (nat_lit 35) .leaf))) (nat_lit 200962)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 200977) (nat_lit 35) .leaf) (nat_lit
  200978) (nat_lit 3) .leaf) (nat_lit 200979) (nat_lit 3) (.node .leaf (nat_lit 200994) (nat_lit
  3) .leaf)) (nat_lit 200995) (nat_lit 3) (.node (.node .leaf (nat_lit 204801) (nat_lit 27) .leaf)
  (nat_lit 204802) (nat_lit 3) (.node .leaf (nat_lit 204817) (nat_lit 27) .leaf))))))) (nat_lit
  204818) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  204819) (nat_lit 3) .leaf) (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10)
  (.node .leaf (nat_lit 1048608) (nat_lit 10) .leaf)) (nat_lit 2097152) (nat_lit 41) (.node (.node
  (.node .leaf (nat_lit 2097168) (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf)
  (nat_lit 268435456) (nat_lit 57) (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf)))
  (nat_lit 4294967312) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 4294967328)
  (nat_lit 10) .leaf) (nat_lit 4294967344) (nat_lit 10) .leaf) (nat_lit 4294967345) (nat_lit 10)
  (.node .leaf (nat_lit 4295032880) (nat_lit 10) .leaf)) (nat_lit 4295032881) (nat_lit 11) (.node
  (.node .leaf (nat_lit 4295032882) (nat_lit 3) .leaf) (nat_lit 4311744512) (nat_lit 50) (.node
  .leaf (nat_lit 4563402752) (nat_lit 58) .leaf)))) (nat_lit 8589934608) (nat_lit 66) (.node
  (.node (.node (.node (.node .leaf (nat_lit 8589934624) (nat_lit 10) .leaf) (nat_lit 8589934640)
  (nat_lit 10) .leaf) (nat_lit 8606711824) (nat_lit 66) (.node .leaf (nat_lit 8858370064) (nat_lit
  66) .leaf)) (nat_lit 68719476736) (nat_lit 73) (.node (.node .leaf (nat_lit 68719476992)
  (nat_lit 18) .leaf) (nat_lit 68719477248) (nat_lit 18) (.node .leaf (nat_lit 68719477249)
  (nat_lit 18) .leaf))) (nat_lit 68719542784) (nat_lit 18) (.node (.node (.node (.node .leaf
  (nat_lit 68719542785) (nat_lit 19) .leaf) (nat_lit 68719542786) (nat_lit 3) .leaf) (nat_lit
  68720525312) (nat_lit 42) (.node .leaf (nat_lit 68721573888) (nat_lit 42) .leaf)) (nat_lit
  68736253952) (nat_lit 50) (.node (.node .leaf (nat_lit 137438953728) (nat_lit 74) .leaf)
  (nat_lit 137438953984) (nat_lit 18) (.node .leaf (nat_lit 137440002048) (nat_lit 74) .leaf)))))
  (nat_lit 137440002304) (nat_lit 74) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  137441050624) (nat_lit 42) .leaf) (nat_lit 137455730688) (nat_lit 74) .leaf) (nat_lit
  1099511627776) (nat_lit 81) (.node .leaf (nat_lit 1099511631872) (nat_lit 26) .leaf)) (nat_lit
  1099511635968) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 1099511635969) (nat_lit 26)
  .leaf) (nat_lit 1099511701504) (nat_lit 26) .leaf) (nat_lit 1099511701505) (nat_lit 27) (.node
  .leaf (nat_lit 1099511701506) (nat_lit 3) .leaf))) (nat_lit 1099512676352) (nat_lit 42) (.node
  (.node (.node (.node .leaf (nat_lit 1099513724928) (nat_lit 42) .leaf) (nat_lit 1099780063232)
  (nat_lit 58) .leaf) (nat_lit 2199023259648) (nat_lit 82) (.node .leaf (nat_lit 2199023263744)
  (nat_lit 26) .leaf)) (nat_lit 2199024304128) (nat_lit 82) (.node (.node .leaf (nat_lit
  2199024308224) (nat_lit 82) .leaf) (nat_lit 2199025352704) (nat_lit 42) (.node .leaf (nat_lit
  2199291691008) (nat_lit 82) .leaf)))) (nat_lit 17592186044416) (nat_lit 89) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17592186044432) (nat_lit 10) .leaf) (nat_lit 17592186044448)
  (nat_lit 10) .leaf) (nat_lit 17592186044464) (nat_lit 10) (.node .leaf (nat_lit 17592186109952)
  (nat_lit 34) .leaf)) (nat_lit 17592186109968) (nat_lit 11) (.node (.node .leaf (nat_lit
  17592186109984) (nat_lit 11) .leaf) (nat_lit 17592186110000) (nat_lit 11) (.node .leaf (nat_lit
  17592186175488) (nat_lit 34) .leaf))) (nat_lit 17592186175489) (nat_lit 34) (.node (.node (.node
  (.node .leaf (nat_lit 17592186175504) (nat_lit 35) .leaf) (nat_lit 17592186175505) (nat_lit 35)
  .leaf) (nat_lit 17592186175506) (nat_lit 3) (.node .leaf (nat_lit 17592186175520) (nat_lit 11)
  .leaf)) (nat_lit 17592186175521) (nat_lit 11) (.node (.node .leaf (nat_lit 17592186175522)
  (nat_lit 3) .leaf) (nat_lit 17592186175536) (nat_lit 11) (.node .leaf (nat_lit 17592186175537)
  (nat_lit 11) .leaf)))))) (nat_lit 17592186175538) (nat_lit 3) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 17592186175744) (nat_lit 34) .leaf) (nat_lit 17592186175745)
  (nat_lit 35) .leaf) (nat_lit 17592186175746) (nat_lit 3) (.node .leaf (nat_lit 17592186175760)
  (nat_lit 35) .leaf)) (nat_lit 17592186175761) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  17592186175762) (nat_lit 3) .leaf) (nat_lit 17592186179584) (nat_lit 34) .leaf) (nat_lit
  17592186179585) (nat_lit 35) (.node .leaf (nat_lit 17592186179586) (nat_lit 3) .leaf))) (nat_lit
  17592186179600) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 17592186179601) (nat_lit
  35) .leaf) (nat_lit 17592186179602) (nat_lit 3) .leaf) (nat_lit 17592186241040) (nat_lit 35)
  (.node .leaf (nat_lit 17592186241041) (nat_lit 35) .leaf)) (nat_lit 17592186241056) (nat_lit 11)
  (.node (.node .leaf (nat_lit 17592186241057) (nat_lit 11) .leaf) (nat_lit 17592186241058)
  (nat_lit 3) (.node .leaf (nat_lit 17592186241072) (nat_lit 11) .leaf)))) (nat_lit
  17592186241073) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 17592186241074)
  (nat_lit 3) .leaf) (nat_lit 17592186241075) (nat_lit 3) .leaf) (nat_lit 17592186241280) (nat_lit
  34) (.node .leaf (nat_lit 17592186241281) (nat_lit 35) .leaf)) (nat_lit 17592186241296) (nat_lit
  35) (.node (.node .leaf (nat_lit 17592186241297) (nat_lit 35) .leaf) (nat_lit 17592186241298)
  (nat_lit 3) (.node .leaf (nat_lit 17592186241312) (nat_lit 11) .leaf))) (nat_lit 17592186241313)
  (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 17592186241314) (nat_lit 3) .leaf)
  (nat_lit 17592186241315) (nat_lit 3) .leaf) (nat_lit 17592186241537) (nat_lit 19) (.node .leaf
  (nat_lit 17592186241538) (nat_lit 3) .leaf)) (nat_lit 17592186241552) (nat_lit 19) (.node (.node
  .leaf (nat_lit 17592186241553) (nat_lit 19) .leaf) (nat_lit 17592186241554) (nat_lit 3) (.node
  .leaf (nat_lit 17592186241555) (nat_lit 3) .leaf))))) (nat_lit 17592186245120) (nat_lit 34)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17592186245121) (nat_lit 35) .leaf)
  (nat_lit 17592186245136) (nat_lit 35) .leaf) (nat_lit 17592186245137) (nat_lit 35) (.node .leaf
  (nat_lit 17592186245138) (nat_lit 3) .leaf)) (nat_lit 17592186245152) (nat_lit 11) (.node (.node
  .leaf (nat_lit 17592186245153) (nat_lit 11) .leaf) (nat_lit 17592186245154) (nat_lit 3) (.node
  .leaf (nat_lit 17592186245155) (nat_lit 3) .leaf))) (nat_lit 17592186245377) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 17592186245378) (nat_lit 3) .leaf) (nat_lit 17592186245392)
  (nat_lit 35) .leaf) (nat_lit 17592186245393) (nat_lit 35) (.node .leaf (nat_lit 17592186245394)
  (nat_lit 3) .leaf)) (nat_lit 17592186245395) (nat_lit 3) (.node (.node .leaf (nat_lit
  17592186245409) (nat_lit 11) .leaf) (nat_lit 17592186245410) (nat_lit 3) (.node .leaf (nat_lit
  17592186245411) (nat_lit 3) .leaf)))) (nat_lit 17592186249217) (nat_lit 27) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17592186249218) (nat_lit 3) .leaf) (nat_lit 17592186249232)
  (nat_lit 27) .leaf) (nat_lit 17592186249233) (nat_lit 27) (.node .leaf (nat_lit 17592186249234)
  (nat_lit 3) .leaf)) (nat_lit 17592186249235) (nat_lit 3) (.node (.node .leaf (nat_lit
  17592187092992) (nat_lit 42) .leaf) (nat_lit 17592187093008) (nat_lit 11) (.node .leaf (nat_lit
  17592187093024) (nat_lit 11) .leaf))) (nat_lit 17592188141568) (nat_lit 42) (.node (.node (.node
  (.node .leaf (nat_lit 17592188141584) (nat_lit 43) .leaf) (nat_lit 17596481011712) (nat_lit 66)
  .leaf) (nat_lit 17596481011728) (nat_lit 11) (.node .leaf (nat_lit 17596481011744) (nat_lit 11)
  .leaf)) (nat_lit 17596481011760) (nat_lit 11) (.node (.node .leaf (nat_lit 17596481077280)
  (nat_lit 11) .leaf) (nat_lit 17596481077296) (nat_lit 11) (.node .leaf (nat_lit 17596481142832)
  (nat_lit 11) .leaf)))))))) (nat_lit 17596481142833) (nat_lit 11) (.node (.node (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 17596481142834) (nat_lit 3) .leaf) (nat_lit
  17600775979024) (nat_lit 67) .leaf) (nat_lit 17600775979040) (nat_lit 11) (.node .leaf (nat_lit
  17600775979056) (nat_lit 11) .leaf)) (nat_lit 17600776044592) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 17600792756240) (nat_lit 67) .leaf) (nat_lit 17601044414480) (nat_lit 67) .leaf)
  (nat_lit 17660905521152) (nat_lit 74) (.node .leaf (nat_lit 17660905586944) (nat_lit 19)
  .leaf))) (nat_lit 17660905652736) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit
  17660905652737) (nat_lit 19) .leaf) (nat_lit 17660905652738) (nat_lit 3) .leaf) (nat_lit
  17660906569728) (nat_lit 43) (.node .leaf (nat_lit 17660907618304) (nat_lit 43) .leaf)) (nat_lit
  17665217265664) (nat_lit 51) (.node (.node .leaf (nat_lit 17729624998144) (nat_lit 74) .leaf)
  (nat_lit 17729625063936) (nat_lit 19) (.node .leaf (nat_lit 17729626046464) (nat_lit 75)
  .leaf)))) (nat_lit 17729626046720) (nat_lit 75) (.node (.node (.node (.node (.node .leaf
  (nat_lit 17729627095040) (nat_lit 43) .leaf) (nat_lit 17729641775104) (nat_lit 74) .leaf)
  (nat_lit 18691697672192) (nat_lit 82) (.node .leaf (nat_lit 18691697741824) (nat_lit 27) .leaf))
  (nat_lit 18691697811456) (nat_lit 27) (.node (.node .leaf (nat_lit 18691697811457) (nat_lit 27)
  .leaf) (nat_lit 18691697811458) (nat_lit 3) (.node .leaf (nat_lit 18691698720768) (nat_lit 43)
  .leaf))) (nat_lit 18691699769344) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  18696261074944) (nat_lit 59) .leaf) (nat_lit 18760419246080) (nat_lit 43) .leaf) (nat_lit
  19791209304064) (nat_lit 82) (.node .leaf (nat_lit 19791209373696) (nat_lit 27) .leaf)) (nat_lit
  19791210348544) (nat_lit 83) (.node (.node .leaf (nat_lit 19791210352640) (nat_lit 83) .leaf)
  (nat_lit 19791211397120) (nat_lit 43) (.node .leaf (nat_lit 19791477735424) (nat_lit 82)
  .leaf))))) (nat_lit 35184372088832) (nat_lit 89) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 35184372088848) (nat_lit 90) .leaf) (nat_lit 35184372088864) (nat_lit 10) .leaf)
  (nat_lit 35184372154368) (nat_lit 90) (.node .leaf (nat_lit 35184372154384) (nat_lit 91) .leaf))
  (nat_lit 35184372154400) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 35184372154416)
  (nat_lit 11) .leaf) (nat_lit 35184372219904) (nat_lit 34) .leaf) (nat_lit 35184372219920)
  (nat_lit 35) (.node .leaf (nat_lit 35184372219936) (nat_lit 11) .leaf))) (nat_lit
  35184372219952) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 35184372285456) (nat_lit
  35) .leaf) (nat_lit 35184372285457) (nat_lit 35) .leaf) (nat_lit 35184372285472) (nat_lit 11)
  (.node .leaf (nat_lit 35184372285473) (nat_lit 11) .leaf)) (nat_lit 35184372285488) (nat_lit 11)
  (.node (.node .leaf (nat_lit 35184372285489) (nat_lit 11) .leaf) (nat_lit 35184372285490)
  (nat_lit 3) (.node .leaf (nat_lit 35184372285696) (nat_lit 34) .leaf)))) (nat_lit
  35184372285697) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit 35184372285712)
  (nat_lit 35) .leaf) (nat_lit 35184372285713) (nat_lit 35) .leaf) (nat_lit 35184372285728)
  (nat_lit 11) (.node .leaf (nat_lit 35184372285729) (nat_lit 11) .leaf)) (nat_lit 35184372285730)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35184372289536) (nat_lit 34) .leaf) (nat_lit
  35184372289537) (nat_lit 35) (.node .leaf (nat_lit 35184372289552) (nat_lit 35) .leaf)))
  (nat_lit 35184372289553) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 35184372289568)
  (nat_lit 11) .leaf) (nat_lit 35184372289569) (nat_lit 11) .leaf) (nat_lit 35184372289570)
  (nat_lit 3) (.node .leaf (nat_lit 35184372289793) (nat_lit 35) .leaf)) (nat_lit 35184372289808)
  (nat_lit 35) (.node (.node .leaf (nat_lit 35184372289809) (nat_lit 35) .leaf) (nat_lit
  35184372289810) (nat_lit 3) (.node .leaf (nat_lit 35184372289824) (nat_lit 11) .leaf))))))
  (nat_lit 35184372289825) (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 35184372289826) (nat_lit 3) .leaf) (nat_lit 35184373137408) (nat_lit 90) .leaf)
  (nat_lit 35184373137424) (nat_lit 91) (.node .leaf (nat_lit 35184373137440) (nat_lit 11) .leaf))
  (nat_lit 35184373202944) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 35184373202960)
  (nat_lit 91) .leaf) (nat_lit 35184373202976) (nat_lit 11) .leaf) (nat_lit 35184374186000)
  (nat_lit 43) (.node .leaf (nat_lit 35188667056128) (nat_lit 90) .leaf))) (nat_lit
  35188667056144) (nat_lit 91) (.node (.node (.node (.node .leaf (nat_lit 35188667056160) (nat_lit
  11) .leaf) (nat_lit 35188667056176) (nat_lit 11) .leaf) (nat_lit 35188667121680) (nat_lit 91)
  (.node .leaf (nat_lit 35188667121696) (nat_lit 11) .leaf)) (nat_lit 35188667121712) (nat_lit 11)
  (.node (.node .leaf (nat_lit 35188667187232) (nat_lit 11) .leaf) (nat_lit 35188667187248)
  (nat_lit 11) (.node .leaf (nat_lit 35188667252784) (nat_lit 11) .leaf)))) (nat_lit
  35188667252785) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 35188667252786)
  (nat_lit 3) .leaf) (nat_lit 35192962023440) (nat_lit 67) .leaf) (nat_lit 35192962023456)
  (nat_lit 11) (.node .leaf (nat_lit 35192962023472) (nat_lit 11) .leaf)) (nat_lit 35192962088992)
  (nat_lit 11) (.node (.node .leaf (nat_lit 35192962089008) (nat_lit 11) .leaf) (nat_lit
  35192962154544) (nat_lit 11) (.node .leaf (nat_lit 35253091565568) (nat_lit 90) .leaf)))
  (nat_lit 35253091565584) (nat_lit 90) (.node (.node (.node (.node .leaf (nat_lit 35253091631104)
  (nat_lit 90) .leaf) (nat_lit 35253091631120) (nat_lit 91) .leaf) (nat_lit 35253091696896)
  (nat_lit 35) (.node .leaf (nat_lit 35253091696912) (nat_lit 35) .leaf)) (nat_lit 35253091762689)
  (nat_lit 19) (.node (.node .leaf (nat_lit 35253091762704) (nat_lit 19) .leaf) (nat_lit
  35253091762705) (nat_lit 19) (.node .leaf (nat_lit 35253091762706) (nat_lit 3) .leaf)))))
  (nat_lit 35253092614144) (nat_lit 91) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  35253092614160) (nat_lit 91) .leaf) (nat_lit 35253092679680) (nat_lit 91) .leaf) (nat_lit
  35253092679696) (nat_lit 91) (.node .leaf (nat_lit 35253093662720) (nat_lit 43) .leaf)) (nat_lit
  35253093662736) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 35257386532864) (nat_lit 90)
  .leaf) (nat_lit 35257386532880) (nat_lit 91) .leaf) (nat_lit 35257386598416) (nat_lit 91) (.node
  .leaf (nat_lit 35261698277392) (nat_lit 67) .leaf))) (nat_lit 35321811042304) (nat_lit 74)
  (.node (.node (.node (.node .leaf (nat_lit 35321811108096) (nat_lit 75) .leaf) (nat_lit
  35321811173888) (nat_lit 19) .leaf) (nat_lit 35321812090880) (nat_lit 75) (.node .leaf (nat_lit
  35321812156672) (nat_lit 75) .leaf)) (nat_lit 35321813139456) (nat_lit 43) (.node (.node .leaf
  (nat_lit 35326122786816) (nat_lit 75) .leaf) (nat_lit 36283883716608) (nat_lit 90) (.node .leaf
  (nat_lit 36283883716624) (nat_lit 90) .leaf)))) (nat_lit 36283883782144) (nat_lit 90) (.node
  (.node (.node (.node (.node .leaf (nat_lit 36283883782160) (nat_lit 91) .leaf) (nat_lit
  36283883851776) (nat_lit 35) .leaf) (nat_lit 36283883851792) (nat_lit 35) (.node .leaf (nat_lit
  36283883921409) (nat_lit 27) .leaf)) (nat_lit 36283883921424) (nat_lit 27) (.node (.node .leaf
  (nat_lit 36283883921425) (nat_lit 27) .leaf) (nat_lit 36283883921426) (nat_lit 3) (.node .leaf
  (nat_lit 36283884765184) (nat_lit 91) .leaf))) (nat_lit 36283884765200) (nat_lit 91) (.node
  (.node (.node (.node .leaf (nat_lit 36283884830720) (nat_lit 91) .leaf) (nat_lit 36283884830736)
  (nat_lit 91) .leaf) (nat_lit 36283885813760) (nat_lit 43) (.node .leaf (nat_lit 36283885813776)
  (nat_lit 43) .leaf)) (nat_lit 36288178683904) (nat_lit 90) (.node (.node .leaf (nat_lit
  36288178683920) (nat_lit 91) .leaf) (nat_lit 36288178749456) (nat_lit 91) (.node .leaf (nat_lit
  36292742086672) (nat_lit 67) .leaf))))))) (nat_lit 36352604241920) (nat_lit 91) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 36352604307456) (nat_lit 91) .leaf)
  (nat_lit 36352605290496) (nat_lit 43) .leaf) (nat_lit 36421324767232) (nat_lit 43) (.node .leaf
  (nat_lit 37383395344384) (nat_lit 82) .leaf)) (nat_lit 37383395414016) (nat_lit 83) (.node
  (.node (.node .leaf (nat_lit 37383395483648) (nat_lit 27) .leaf) (nat_lit 37383396392960)
  (nat_lit 83) .leaf) (nat_lit 37383396462592) (nat_lit 83) (.node .leaf (nat_lit 37383397441536)
  (nat_lit 43) .leaf))) (nat_lit 37387958747136) (nat_lit 83) (.node (.node (.node (.node .leaf
  (nat_lit 37452116918272) (nat_lit 43) .leaf) (nat_lit 52776558198784) (nat_lit 90) .leaf)
  (nat_lit 52776558198800) (nat_lit 91) (.node .leaf (nat_lit 52776558264320) (nat_lit 34) .leaf))
  (nat_lit 52776558264336) (nat_lit 35) (.node (.node .leaf (nat_lit 52776558264352) (nat_lit 11)
  .leaf) (nat_lit 52776558329872) (nat_lit 35) (.node .leaf (nat_lit 52776558329888) (nat_lit 11)
  .leaf)))) (nat_lit 52776558329904) (nat_lit 11) (.node (.node (.node (.node (.node .leaf
  (nat_lit 52776559247376) (nat_lit 91) .leaf) (nat_lit 52780853100544) (nat_lit 90) .leaf)
  (nat_lit 52780853100560) (nat_lit 91) (.node .leaf (nat_lit 52780853166080) (nat_lit 90) .leaf))
  (nat_lit 52780853166096) (nat_lit 91) (.node (.node .leaf (nat_lit 52780853166112) (nat_lit 11)
  .leaf) (nat_lit 52780853231632) (nat_lit 35) (.node .leaf (nat_lit 52780853231648) (nat_lit 11)
  .leaf))) (nat_lit 52780853231664) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  52780853297184) (nat_lit 11) .leaf) (nat_lit 52780853297200) (nat_lit 11) .leaf) (nat_lit
  52785148067856) (nat_lit 67) (.node .leaf (nat_lit 52785148067872) (nat_lit 11) .leaf)) (nat_lit
  52785148133392) (nat_lit 67) (.node (.node .leaf (nat_lit 52785148133408) (nat_lit 11) .leaf)
  (nat_lit 52785148133424) (nat_lit 11) (.node .leaf (nat_lit 52785148198944) (nat_lit 11)
  .leaf))))) (nat_lit 52785148198960) (nat_lit 11) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 52785148264496) (nat_lit 11) .leaf) (nat_lit 52845277609984) (nat_lit 90) .leaf)
  (nat_lit 52845277610000) (nat_lit 90) (.node .leaf (nat_lit 52845277675520) (nat_lit 90) .leaf))
  (nat_lit 52845277675536) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 52845277741056)
  (nat_lit 34) .leaf) (nat_lit 52845277741072) (nat_lit 35) .leaf) (nat_lit 52845277806864)
  (nat_lit 35) (.node .leaf (nat_lit 52845277806880) (nat_lit 11) .leaf))) (nat_lit
  52845278658560) (nat_lit 91) (.node (.node (.node (.node .leaf (nat_lit 52845278658576) (nat_lit
  91) .leaf) (nat_lit 52845278724096) (nat_lit 91) .leaf) (nat_lit 52845278724112) (nat_lit 91)
  (.node .leaf (nat_lit 52845278789648) (nat_lit 35) .leaf)) (nat_lit 52845278789664) (nat_lit 11)
  (.node (.node .leaf (nat_lit 52849572577280) (nat_lit 90) .leaf) (nat_lit 52849572577296)
  (nat_lit 91) (.node .leaf (nat_lit 52849572642816) (nat_lit 90) .leaf)))) (nat_lit
  52849572642832) (nat_lit 91) (.node (.node (.node (.node (.node .leaf (nat_lit 52849572708368)
  (nat_lit 35) .leaf) (nat_lit 52849572708384) (nat_lit 11) .leaf) (nat_lit 52849572774176)
  (nat_lit 11) (.node .leaf (nat_lit 52849573625872) (nat_lit 91) .leaf)) (nat_lit 52849573691424)
  (nat_lit 11) (.node (.node .leaf (nat_lit 52853867544592) (nat_lit 67) .leaf) (nat_lit
  52853867610128) (nat_lit 67) (.node .leaf (nat_lit 52853867610144) (nat_lit 11) .leaf)))
  (nat_lit 52853867675680) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 52913997152256)
  (nat_lit 74) .leaf) (nat_lit 52913997152272) (nat_lit 75) .leaf) (nat_lit 52913997218048)
  (nat_lit 35) (.node .leaf (nat_lit 52913997218064) (nat_lit 35) .leaf)) (nat_lit 52913997283856)
  (nat_lit 19) (.node (.node .leaf (nat_lit 52913998200832) (nat_lit 75) .leaf) (nat_lit
  52913998200848) (nat_lit 75) (.node .leaf (nat_lit 52913998266640) (nat_lit 35) .leaf))))))
  (nat_lit 52913999249424) (nat_lit 43) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 52918292119552) (nat_lit 74) .leaf) (nat_lit 52918292119568) (nat_lit 75) .leaf)
  (nat_lit 52918292185360) (nat_lit 35) (.node .leaf (nat_lit 52918293168144) (nat_lit 75) .leaf))
  (nat_lit 52922603864080) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 53876069761024)
  (nat_lit 90) .leaf) (nat_lit 53876069761040) (nat_lit 90) .leaf) (nat_lit 53876069826560)
  (nat_lit 90) (.node .leaf (nat_lit 53876069826576) (nat_lit 91) .leaf))) (nat_lit
  53876069892096) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 53876069892112) (nat_lit
  35) .leaf) (nat_lit 53876069961744) (nat_lit 35) .leaf) (nat_lit 53876069961760) (nat_lit 11)
  (.node .leaf (nat_lit 53876070809600) (nat_lit 91) .leaf)) (nat_lit 53876070809616) (nat_lit 91)
  (.node (.node .leaf (nat_lit 53876070875136) (nat_lit 91) .leaf) (nat_lit 53876070875152)
  (nat_lit 91) (.node .leaf (nat_lit 53876070940688) (nat_lit 35) .leaf)))) (nat_lit
  53876070940704) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 53880364728320)
  (nat_lit 90) .leaf) (nat_lit 53880364728336) (nat_lit 91) .leaf) (nat_lit 53880364793856)
  (nat_lit 90) (.node .leaf (nat_lit 53880364793872) (nat_lit 91) .leaf)) (nat_lit 53880364859408)
  (nat_lit 35) (.node (.node .leaf (nat_lit 53880364859424) (nat_lit 11) .leaf) (nat_lit
  53880364929056) (nat_lit 11) (.node .leaf (nat_lit 53880365776912) (nat_lit 91) .leaf)))
  (nat_lit 53880365842464) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 53884659695632)
  (nat_lit 67) .leaf) (nat_lit 53884659761168) (nat_lit 67) .leaf) (nat_lit 53884659761184)
  (nat_lit 11) (.node .leaf (nat_lit 53884659826720) (nat_lit 11) .leaf)) (nat_lit 53944789303296)
  (nat_lit 90) (.node (.node .leaf (nat_lit 53944789368832) (nat_lit 34) .leaf) (nat_lit
  53944789438736) (nat_lit 35) (.node .leaf (nat_lit 53944790286336) (nat_lit 91) .leaf)))))
  (nat_lit 53944790351872) (nat_lit 91) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  53944790417424) (nat_lit 35) .leaf) (nat_lit 53944791400464) (nat_lit 43) .leaf) (nat_lit
  53949084270592) (nat_lit 90) (.node .leaf (nat_lit 53949084336144) (nat_lit 35) .leaf)) (nat_lit
  53949084406048) (nat_lit 11) (.node (.node .leaf (nat_lit 53949085253632) (nat_lit 91) .leaf)
  (nat_lit 53949085319184) (nat_lit 91) (.node .leaf (nat_lit 53949085384736) (nat_lit 11)
  .leaf))) (nat_lit 53953379237904) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  53953379303456) (nat_lit 11) .leaf) (nat_lit 54013509828608) (nat_lit 75) .leaf) (nat_lit
  54013509894400) (nat_lit 35) (.node .leaf (nat_lit 54013510877184) (nat_lit 43) .leaf)) (nat_lit
  54017804795904) (nat_lit 75) (.node (.node .leaf (nat_lit 54017804861712) (nat_lit 35) .leaf)
  (nat_lit 54975581454336) (nat_lit 82) (.node .leaf (nat_lit 54975581454352) (nat_lit 83)
  .leaf)))) (nat_lit 54975581523968) (nat_lit 35) (.node (.node (.node (.node (.node .leaf
  (nat_lit 54975581523984) (nat_lit 35) .leaf) (nat_lit 54975581593616) (nat_lit 27) .leaf)
  (nat_lit 54975582502912) (nat_lit 83) (.node .leaf (nat_lit 54975582502928) (nat_lit 83) .leaf))
  (nat_lit 54975582572560) (nat_lit 35) (.node (.node .leaf (nat_lit 54975583551504) (nat_lit 43)
  .leaf) (nat_lit 54979876421632) (nat_lit 82) (.node .leaf (nat_lit 54979876421648) (nat_lit 83)
  .leaf))) (nat_lit 54979876491280) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  54979877470224) (nat_lit 83) .leaf) (nat_lit 54984439824400) (nat_lit 67) .leaf) (nat_lit
  55044301979648) (nat_lit 83) (.node .leaf (nat_lit 55044302049280) (nat_lit 35) .leaf)) (nat_lit
  55044303028224) (nat_lit 43) (.node (.node .leaf (nat_lit 55048596946944) (nat_lit 83) .leaf)
  (nat_lit 55048597016592) (nat_lit 35) (.node .leaf (nat_lit 55113022504960) (nat_lit 43)
  .leaf)))))))))
/-- The orders for the states with numerators. -/
def tQ52 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  1267650600228229401496703205376) (nat_lit 48) .leaf) (nat_lit 1267650600228229401496703205377)
  (nat_lit 49) (.node .leaf (nat_lit 1267650600228229401496703205392) (nat_lit 49) .leaf))
  (nat_lit 1267650600228229401496703205393) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401496703205408) (nat_lit 49) .leaf) (nat_lit 1267650600228229401496703205409)
  (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496703205424) (nat_lit 49) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496703205425) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496703205632) (nat_lit 49) .leaf) (nat_lit 1267650600228229401496703205633)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401496703209472) (nat_lit 49) .leaf)
  (nat_lit 1267650600228229401496703209473) (nat_lit 50) .leaf))) (nat_lit
  1267650600228229401496703270912) (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703270913) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703270928)
  (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703270929) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229401496703270930) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703270944) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496703270945)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703270946) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229401496703270960) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496703270961) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229401496703270962) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703271168)
  (nat_lit 50) .leaf)))) (nat_lit 1267650600228229401496703271169) (nat_lit 51) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1267650600228229401496703271184) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401496703271185) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703271186) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229401496703271424) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703271425)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703275008) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496703275009) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703275024) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703275025)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229401496703275026) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229401496703279104) (nat_lit 50) .leaf))) (nat_lit
  1267650600228229401496703279105) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703336480) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703336481)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703336496) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1267650600228229401496703336497) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703336498) (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703336499)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703336720) (nat_lit 50)
  .leaf) (nat_lit 1267650600228229401496703336721) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703336736) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401496703336737) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703336738)
  (nat_lit 51) .leaf))))) (nat_lit 1267650600228229401496703336739) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401496703336960) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401496703336961) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703336976) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401496703336977) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703336978)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703336979) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496703340560) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496703340561) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703340576)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401496703340577) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229401496703340578) (nat_lit 51) .leaf))) (nat_lit
  1267650600228229401496703340579) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703340800) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703340801)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703340817) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229401496703340818) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703340819) (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703340834)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703340835) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229401496703340836) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703344640) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401496703344641) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703344656)
  (nat_lit 50) .leaf)))) (nat_lit 1267650600228229401496703344657) (nat_lit 51) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1267650600228229401496703344658) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229401496703344659) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703406386) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229401496703406387) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703406626)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703406627) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496703410466) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703410467) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496704253952)
  (nat_lit 49) (.node (.node .leaf (nat_lit 1267650600228229401496704253968) (nat_lit 49) .leaf)
  (nat_lit 1267650600228229401496704253984) (nat_lit 50) .leaf))) (nat_lit
  1267650600228229401496704254000) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496705302528) (nat_lit 49) .leaf) (nat_lit 1267650600228229401496705302544)
  (nat_lit 50) .leaf) (nat_lit 1267650600228229401496705302560) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1267650600228229401496719982592) (nat_lit 49) .leaf) (nat_lit
  1267650600228229401496971640832) (nat_lit 49) .leaf)) (nat_lit 1267650600228229401500998172688)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1267650600228229401500998172704) (nat_lit 50)
  .leaf) (nat_lit 1267650600228229401500998172720) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401500998172721) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401500998238256) (nat_lit 50) .leaf) (nat_lit 1267650600228229401500998238257)
  (nat_lit 51) .leaf)))))) (nat_lit 1267650600228229401501014949904) (nat_lit 50) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401501266608144) (nat_lit 50)
  .leaf) (nat_lit 1267650600228229401505293140016) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401505309917216) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401505561575456) (nat_lit 50) .leaf) (nat_lit 1267650600228229401565422682112)
  (nat_lit 49) .leaf)) (nat_lit 1267650600228229401565422682368) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401565422682624) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401565422682625) (nat_lit 50) .leaf) (nat_lit 1267650600228229401565422748160)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401565422748161) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229401565423730688) (nat_lit 50) .leaf))) (nat_lit
  1267650600228229401565423730944) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401565424779264) (nat_lit 50) .leaf) (nat_lit 1267650600228229401565439459328)
  (nat_lit 50) .leaf) (nat_lit 1267650600228229402596214833152) (nat_lit 49) (.node (.node .leaf
  (nat_lit 1267650600228229402596214837248) (nat_lit 50) .leaf) (nat_lit
  1267650600228229402596214841344) (nat_lit 50) .leaf)) (nat_lit 1267650600228229402596214841345)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1267650600228229402596214906880) (nat_lit 50)
  .leaf) (nat_lit 1267650600228229402596214906881) (nat_lit 51) .leaf) (nat_lit
  1267650600228229402596215881728) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229402596215885824) (nat_lit 50) .leaf) (nat_lit 1267650600228229402596216930304)
  (nat_lit 50) .leaf)))) (nat_lit 1267650600228229402596483268608) (nat_lit 50) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1267650600228229419088889249792) (nat_lit 49) .leaf)
  (nat_lit 1267650600228229419088889249808) (nat_lit 50) .leaf) (nat_lit
  1267650600228229419088889249824) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229419088889315328) (nat_lit 50) .leaf) (nat_lit 1267650600228229419088889315344)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088889315360) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229419088889315376) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889380896) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889380897)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419088889380912) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419088889380913) (nat_lit 51) .leaf))) (nat_lit
  1267650600228229419088889380914) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229419088889381136) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889381137)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889381152) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229419088889381153) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889381154) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088889384976)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419088889384977) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229419088889384992) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889384993) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419088889384994) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889385216)
  (nat_lit 50) .leaf))))) (nat_lit 1267650600228229419088889385217) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 1267650600228229419088889385232) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419088889385233) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889385234) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419088889385249) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889385250)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088889450801) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229419088889450802) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889450803) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889451041)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419088889451042) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419088889451043) (nat_lit 51) .leaf))) (nat_lit
  1267650600228229419088889454881) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229419088889454882) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889454883)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419088890298368) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1267650600228229419088890298384) (nat_lit 50) .leaf) (nat_lit
  1267650600228229419088890298400) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088890298416)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419088890363904) (nat_lit 50)
  .leaf) (nat_lit 1267650600228229419088890363920) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088890363936) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419088890363952) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088891346944)
  (nat_lit 50) .leaf)))) (nat_lit 1267650600228229419088891346960) (nat_lit 51) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1267650600228229419088891346976) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419093184217104) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419093184217120) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419093184217136) (nat_lit 51) .leaf) (nat_lit 1267650600228229419093184282656)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229419093184282672) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229419093184348208) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419093184348209) (nat_lit 51) .leaf) (nat_lit 1267650600228229419093184348210)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419097479184432) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419097479249968) (nat_lit 51) .leaf))) (nat_lit
  1267650600228229419097495961632) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229419097747619872) (nat_lit 51) .leaf) (nat_lit 1267650600228229419157608726528)
  (nat_lit 50) .leaf) (nat_lit 1267650600228229419157608726544) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1267650600228229419157608792320) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419157608792336) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419157608858112)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419157608858113) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229419157608858128) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419157608858129) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419157608858130) (nat_lit 51) .leaf) (nat_lit 1267650600228229419157609775104)
  (nat_lit 51) .leaf))))))) (nat_lit 1267650600228229419157609775120) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1267650600228229419157609840896)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419157609840912) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419157610823680) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419157610823696)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419161920471056) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419226329317888) (nat_lit 51) .leaf)) (nat_lit
  1267650600228229419226330300672) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229419226346029312) (nat_lit 51) .leaf) (nat_lit 1267650600228229420188400877568)
  (nat_lit 50) .leaf) (nat_lit 1267650600228229420188400877584) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1267650600228229420188400947200) (nat_lit 51) .leaf) (nat_lit
  1267650600228229420188400947216) (nat_lit 51) .leaf))) (nat_lit 1267650600228229420188401016832)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229420188401016833)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229420188401016848) (nat_lit 51) .leaf) (nat_lit
  1267650600228229420188401016849) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229420188401016850) (nat_lit 51) .leaf) (nat_lit 1267650600228229420188401926144)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229420188401926160) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229420188401995776) (nat_lit 51) .leaf) (nat_lit
  1267650600228229420188401995792) (nat_lit 51) .leaf) (nat_lit 1267650600228229420188402974720)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229420188402974736) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229420192964280336) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229420257122451456) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229421287913627648) (nat_lit 51) .leaf) (nat_lit 1267650600228229421287914606592)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229421288181993472) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229436681075495216) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436681075495217) (nat_lit 51) .leaf)) (nat_lit 1267650600228229436681075495218)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229436681076473904) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229436685370392624) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436685370462512) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229436685370462513) (nat_lit 51) .leaf) (nat_lit 1267650600228229436685370462514)
  (nat_lit 51) .leaf))) (nat_lit 1267650600228229436685371375664) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 1267650600228229436689665294384) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436689665359920) (nat_lit 51) .leaf) (nat_lit 1267650600228229436749794972192)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229436749794972193) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229436749794972194) (nat_lit 51) .leaf)) (nat_lit
  1267650600228229436749795950880) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229436749796933664) (nat_lit 51) .leaf) (nat_lit 1267650600228229436754089869600)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229436754090852384) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229436758401548320) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436818515427856) (nat_lit 51) .leaf))))) (nat_lit
  1267650600228229436818516410640) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229436822827106576) (nat_lit 51) .leaf) (nat_lit
  1267650600228229437780587127072) (nat_lit 51) .leaf) (nat_lit 1267650600228229437780587127073)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229437780587127074) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229437780588105760) (nat_lit 51) .leaf)) (nat_lit
  1267650600228229437780589084704) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229437784882024480) (nat_lit 51) .leaf) (nat_lit 1267650600228229437784883003424)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229437789445357600) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229437849307582736) (nat_lit 51) .leaf) (nat_lit
  1267650600228229437849308561424) (nat_lit 51) .leaf))) (nat_lit 1267650600228229437853602480144)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229437853602550048)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229437918028038400) (nat_lit 51) .leaf) (nat_lit
  1267650600228229438880099737616) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229438880100716560) (nat_lit 51) .leaf) (nat_lit 1267650600228229438884663070736)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229438948820193280) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229455445788660016) (nat_lit 51) .leaf) (nat_lit
  1267650600228229455450082578736) (nat_lit 51) .leaf) (nat_lit 1267650600228229455450083557424)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229455514508136992) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229455514509115680) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229455518819811616) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229456545300291872) (nat_lit 51) .leaf) (nat_lit 1267650600228229456545301270560)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229456549863624736) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1267650600228229456614020747536) (nat_lit 51) .leaf) (nat_lit
  2535301200456458802993406410768) (nat_lit 49) .leaf)) (nat_lit 2535301200456458802993406410784)
  (nat_lit 49) (.node (.node (.node .leaf (nat_lit 2535301200456458802993406410800) (nat_lit 49)
  .leaf) (nat_lit 2535301200456458802993406476320) (nat_lit 50) .leaf) (nat_lit
  2535301200456458802993406476321) (nat_lit 51) (.node (.node .leaf (nat_lit
  2535301200456458802993406476336) (nat_lit 50) .leaf) (nat_lit 2535301200456458802993406476337)
  (nat_lit 51) .leaf))) (nat_lit 2535301200456458802993406476560) (nat_lit 50) (.node (.node
  (.node (.node .leaf (nat_lit 2535301200456458802993406476561) (nat_lit 51) .leaf) (nat_lit
  2535301200456458802993406476576) (nat_lit 50) .leaf) (nat_lit 2535301200456458802993406476577)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458802993406480400) (nat_lit 50) .leaf)
  (nat_lit 2535301200456458802993406480401) (nat_lit 51) .leaf)) (nat_lit
  2535301200456458802993406480416) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  2535301200456458802993406480417) (nat_lit 51) .leaf) (nat_lit 2535301200456458802993406542129)
  (nat_lit 51) .leaf) (nat_lit 2535301200456458802993406542369) (nat_lit 51) (.node (.node .leaf
  (nat_lit 2535301200456458802993406545969) (nat_lit 51) .leaf) (nat_lit
  2535301200456458802993406546209) (nat_lit 51) .leaf)))))) (nat_lit
  2535301200456458802993406546449) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2535301200456458802993406550049) (nat_lit 51) .leaf) (nat_lit
  2535301200456458802993406550289) (nat_lit 51) .leaf) (nat_lit 2535301200456458802993407459328)
  (nat_lit 49) (.node (.node .leaf (nat_lit 2535301200456458802993407459344) (nat_lit 49) .leaf)
  (nat_lit 2535301200456458802993407459360) (nat_lit 49) .leaf)) (nat_lit
  2535301200456458802993407524896) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  2535301200456458802993407524897) (nat_lit 51) .leaf) (nat_lit 2535301200456458802993407525136)
  (nat_lit 50) .leaf) (nat_lit 2535301200456458802993407525137) (nat_lit 51) (.node (.node .leaf
  (nat_lit 2535301200456458802993407528976) (nat_lit 50) .leaf) (nat_lit
  2535301200456458802993407528977) (nat_lit 51) .leaf))) (nat_lit 2535301200456458802993407529216)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 2535301200456458802993407529217)
  (nat_lit 51) .leaf) (nat_lit 2535301200456458802993407529233) (nat_lit 51) .leaf) (nat_lit
  2535301200456458802993408507904) (nat_lit 49) (.node (.node .leaf (nat_lit
  2535301200456458802993408507920) (nat_lit 49) .leaf) (nat_lit 2535301200456458802997701378080)
  (nat_lit 50) .leaf)) (nat_lit 2535301200456458802997701378096) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 2535301200456458802997701443632) (nat_lit 50) .leaf) (nat_lit
  2535301200456458802997701443633) (nat_lit 51) .leaf) (nat_lit 2535301200456458802997718155296)
  (nat_lit 50) (.node (.node .leaf (nat_lit 2535301200456458802997969813536) (nat_lit 50) .leaf)
  (nat_lit 2535301200456458803062125953552) (nat_lit 50) .leaf)))) (nat_lit
  2535301200456458803062125953553) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458803062126936320) (nat_lit 50) .leaf) (nat_lit 2535301200456458803062126936336)
  (nat_lit 50) .leaf) (nat_lit 2535301200456458803062127002112) (nat_lit 50) (.node (.node .leaf
  (nat_lit 2535301200456458803062127002113) (nat_lit 51) .leaf) (nat_lit
  2535301200456458803062127984896) (nat_lit 50) .leaf)) (nat_lit 2535301200456458803062142664976)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 2535301200456458804092918112272) (nat_lit 50)
  .leaf) (nat_lit 2535301200456458804092918112273) (nat_lit 51) .leaf) (nat_lit
  2535301200456458804092919091200) (nat_lit 50) (.node (.node .leaf (nat_lit
  2535301200456458804092919091216) (nat_lit 50) .leaf) (nat_lit 2535301200456458804092919160832)
  (nat_lit 50) .leaf))) (nat_lit 2535301200456458804092919160833) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 2535301200456458804092920139776) (nat_lit 50) .leaf) (nat_lit
  2535301200456458804093186478096) (nat_lit 50) .leaf) (nat_lit 2535301200456458820585592586544)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458820585592586545) (nat_lit 51) .leaf)
  (nat_lit 2535301200456458820585592590384) (nat_lit 51) .leaf)) (nat_lit
  2535301200456458820585592590385) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  2535301200456458820585592590624) (nat_lit 51) .leaf) (nat_lit 2535301200456458820585592590625)
  (nat_lit 51) .leaf) (nat_lit 2535301200456458820585592660530) (nat_lit 51) (.node (.node .leaf
  (nat_lit 2535301200456458820585592660531) (nat_lit 51) .leaf) (nat_lit
  2535301200456458820585593569312) (nat_lit 51) .leaf))))) (nat_lit
  2535301200456458820585593639200) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 2535301200456458820585593639201) (nat_lit 51) .leaf) (nat_lit
  2535301200456458820585593639217) (nat_lit 51) .leaf) (nat_lit 2535301200456458820585593639218)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458820585594617904) (nat_lit 51) .leaf)
  (nat_lit 2535301200456458820589887488032) (nat_lit 51) .leaf)) (nat_lit
  2535301200456458820589887488048) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  2535301200456458820589887553840) (nat_lit 51) .leaf) (nat_lit 2535301200456458820589887553841)
  (nat_lit 51) .leaf) (nat_lit 2535301200456458820589887557680) (nat_lit 51) (.node (.node .leaf
  (nat_lit 2535301200456458820589887557681) (nat_lit 51) .leaf) (nat_lit
  2535301200456458820589887557937) (nat_lit 51) .leaf))) (nat_lit 2535301200456458820589888536624)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 2535301200456458820594467668016)
  (nat_lit 51) .leaf) (nat_lit 2535301200456458820654312063520) (nat_lit 51) .leaf) (nat_lit
  2535301200456458820654312063521) (nat_lit 51) (.node (.node .leaf (nat_lit
  2535301200456458820654313046288) (nat_lit 51) .leaf) (nat_lit 2535301200456458820654313046304)
  (nat_lit 51) .leaf)) (nat_lit 2535301200456458820654313116176) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 2535301200456458820654313116177) (nat_lit 51) .leaf) (nat_lit
  2535301200456458820654313116193) (nat_lit 51) .leaf) (nat_lit 2535301200456458820654314094864)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458820654314094880) (nat_lit 51) .leaf)
  (nat_lit 2535301200456458820658623742240) (nat_lit 51) .leaf)))) (nat_lit
  2535301200456458820658624790816) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458821685104222240) (nat_lit 51) .leaf) (nat_lit 2535301200456458821685104222241)
  (nat_lit 51) .leaf) (nat_lit 2535301200456458821685105201168) (nat_lit 51) (.node (.node .leaf
  (nat_lit 2535301200456458821685105201184) (nat_lit 51) .leaf) (nat_lit
  2535301200456458821685105271056) (nat_lit 51) .leaf)) (nat_lit 2535301200456458821685105271057)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 2535301200456458821685105271073) (nat_lit 51)
  .leaf) (nat_lit 2535301200456458821685106249744) (nat_lit 51) .leaf) (nat_lit
  2535301200456458821685106249760) (nat_lit 51) (.node (.node .leaf (nat_lit
  2535301200456458821689667555360) (nat_lit 51) .leaf) (nat_lit 2535301200456458821689668603936)
  (nat_lit 51) .leaf))) (nat_lit 2535301200456458821753825726720) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 2535301200456458821753825726736) (nat_lit 51) .leaf) (nat_lit
  2535301200456458839350305825329) (nat_lit 51) .leaf) (nat_lit 2535301200456458839350305825330)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458839350306804016) (nat_lit 51) .leaf)
  (nat_lit 2535301200456458839354885935408) (nat_lit 51) .leaf)) (nat_lit
  2535301200456458839419043058208) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  2535301200456458840450086871328) (nat_lit 51) .leaf) (nat_lit 2535301200456458858115304202800)
  (nat_lit 51) .leaf) (nat_lit 3802951800684688222155328066097) (nat_lit 51) (.node (.node .leaf
  (nat_lit 3802951800684688223186371879217) (nat_lit 51) .leaf) (nat_lit
  3802951800684688223250529002017) (nat_lit 51) .leaf))))))))
theorem hP52 : tP52.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 8191) As52 tP52) = true
  :=
  by decide +kernel
theorem hQ52 : tQ52.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 143165576) (nat_lit 76)
  Et52 tP52 tQ52) = true :=
  by decide +kernel
theorem class52 : PoleClass 3 6 A52 E52 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V52 (nat_lit 76) tP52 tQ52 p l :=
  poleClass_of_checks F52 (As := As52) (nz := (nat_lit 8191)) (Es := Es52)
    (Et := Et52) (C := C52) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP52 hQ52 (by decide +kernel)
theorem codes52 : codesOk 3 6 (nat_lit 56) A52 E52 tE52 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 52. -/
def tL52 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) (.node (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf) (nat_lit 1118498) (nat_lit 3) .leaf)) (nat_lit 1118513) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 1118737) (nat_lit 1) .leaf) (nat_lit 1118738) (nat_lit 2)
  .leaf) (nat_lit 1118753) (nat_lit 2) (.node (.node .leaf (nat_lit 1118993) (nat_lit 1) .leaf)
  (nat_lit 1122577) (nat_lit 1) .leaf))) (nat_lit 1122578) (nat_lit 2) (.node (.node (.node (.node
  .leaf (nat_lit 1122593) (nat_lit 2) .leaf) (nat_lit 1122833) (nat_lit 1) .leaf) (nat_lit
  1126673) (nat_lit 1) (.node (.node .leaf (nat_lit 1184017) (nat_lit 0) .leaf) (nat_lit 1184018)
  (nat_lit 1) .leaf)) (nat_lit 1184033) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 1184273)
  (nat_lit 0) .leaf) (nat_lit 1188113) (nat_lit 0) .leaf) (nat_lit 1188129) (nat_lit 1) (.node
  .leaf (nat_lit 1249553) (nat_lit 0) .leaf)))) (nat_lit 2167057) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 2167058) (nat_lit 1) .leaf) (nat_lit 2167073) (nat_lit 1) .leaf)
  (nat_lit 2167313) (nat_lit 0) (.node (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf) (nat_lit
  2171169) (nat_lit 1) .leaf)) (nat_lit 2171409) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  2175249) (nat_lit 0) .leaf) (nat_lit 2232593) (nat_lit 0) .leaf) (nat_lit 2232609) (nat_lit 1)
  (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf))) (nat_lit 17895698) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 17895699) (nat_lit 3) .leaf) (nat_lit 17895713) (nat_lit 3)
  .leaf) (nat_lit 17895714) (nat_lit 3) (.node (.node .leaf (nat_lit 17895729) (nat_lit 3) .leaf)
  (nat_lit 17895953) (nat_lit 3) .leaf)) (nat_lit 17895954) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 17895969) (nat_lit 3) .leaf) (nat_lit 17896209) (nat_lit 2) .leaf) (nat_lit 17899793)
  (nat_lit 3) (.node .leaf (nat_lit 17899809) (nat_lit 3) .leaf))))) (nat_lit 17900049) (nat_lit
  1) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17961233) (nat_lit 3) .leaf)
  (nat_lit 17961249) (nat_lit 3) .leaf) (nat_lit 17961489) (nat_lit 1) (.node (.node .leaf
  (nat_lit 17965329) (nat_lit 1) .leaf) (nat_lit 17965345) (nat_lit 2) .leaf)) (nat_lit 18026769)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 18944273) (nat_lit 3) .leaf) (nat_lit 18944289)
  (nat_lit 3) .leaf) (nat_lit 18944529) (nat_lit 1) (.node .leaf (nat_lit 18948369) (nat_lit 1)
  .leaf))) (nat_lit 18948385) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 18948625)
  (nat_lit 1) .leaf) (nat_lit 19009809) (nat_lit 1) .leaf) (nat_lit 19009825) (nat_lit 1) (.node
  (.node .leaf (nat_lit 34672913) (nat_lit 3) .leaf) (nat_lit 34672914) (nat_lit 3) .leaf))
  (nat_lit 34672929) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34672930) (nat_lit 3) .leaf)
  (nat_lit 34672945) (nat_lit 3) .leaf) (nat_lit 34673169) (nat_lit 3) (.node .leaf (nat_lit
  34673170) (nat_lit 3) .leaf)))) (nat_lit 34673185) (nat_lit 3) (.node (.node (.node (.node
  (.node .leaf (nat_lit 34673425) (nat_lit 3) .leaf) (nat_lit 34677009) (nat_lit 3) .leaf)
  (nat_lit 34677025) (nat_lit 3) (.node (.node .leaf (nat_lit 34677265) (nat_lit 3) .leaf)
  (nat_lit 34681105) (nat_lit 3) .leaf)) (nat_lit 34738449) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 34738465) (nat_lit 3) .leaf) (nat_lit 34738705) (nat_lit 3) .leaf) (nat_lit 34742545)
  (nat_lit 3) (.node .leaf (nat_lit 34742561) (nat_lit 3) .leaf))) (nat_lit 35721489) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 35721505) (nat_lit 3) .leaf) (nat_lit 35721745)
  (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) (.node (.node .leaf (nat_lit 35725601)
  (nat_lit 3) .leaf) (nat_lit 35725841) (nat_lit 1) .leaf)) (nat_lit 35787025) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 35787041) (nat_lit 3) .leaf) (nat_lit 51519777) (nat_lit 3) .leaf)
  (nat_lit 52502817) (nat_lit 3) (.node .leaf (nat_lit 52564257) (nat_lit 3) .leaf))))))
theorem labs52 : tL52.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V52 (nat_lit 76) tP52 tQ52 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 52 with their checks. -/
noncomputable def cert52 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 56), A52, E52, tE52, tL52, _, class52, codes52, labs52⟩

end QED.FourLoop.SetThree.Num.PoleAll
