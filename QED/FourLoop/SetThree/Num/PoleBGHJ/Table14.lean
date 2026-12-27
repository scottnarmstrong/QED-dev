/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone17
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone18
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone19

/-!
# Classes of faces: tables of the pole orders

For the classes 45 to 47 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP45 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 3) (nat_lit
  1) (.node (.node .leaf (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) (.node .leaf
  (nat_lit 18) (nat_lit 2) .leaf))) (nat_lit 19) (nat_lit 2) (.node (.node (.node .leaf (nat_lit
  32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10) (.node .leaf (nat_lit 34) (nat_lit 2) .leaf))
  (nat_lit 35) (nat_lit 2) (.node (.node .leaf (nat_lit 48) (nat_lit 9) .leaf) (nat_lit 49)
  (nat_lit 10) .leaf))) (nat_lit 256) (nat_lit 17) (.node (.node (.node (.node .leaf (nat_lit 257)
  (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) (.node .leaf (nat_lit 259) (nat_lit 2) .leaf))
  (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 4098)
  (nat_lit 2) .leaf)) (nat_lit 4099) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 65536)
  (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) (.node .leaf (nat_lit 65538) (nat_lit 2) .leaf))
  (nat_lit 65539) (nat_lit 2) (.node (.node .leaf (nat_lit 65540) (nat_lit 2) .leaf) (nat_lit
  65552) (nat_lit 10) .leaf)))) (nat_lit 65553) (nat_lit 3) (.node (.node (.node (.node (.node
  .leaf (nat_lit 65554) (nat_lit 3) .leaf) (nat_lit 65555) (nat_lit 3) (.node .leaf (nat_lit
  65556) (nat_lit 3) .leaf)) (nat_lit 65568) (nat_lit 10) (.node (.node .leaf (nat_lit 65569)
  (nat_lit 11) .leaf) (nat_lit 65570) (nat_lit 3) .leaf)) (nat_lit 65571) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 65572) (nat_lit 3) .leaf) (nat_lit 65584) (nat_lit 10) (.node .leaf
  (nat_lit 65585) (nat_lit 11) .leaf)) (nat_lit 65792) (nat_lit 18) (.node (.node .leaf (nat_lit
  65793) (nat_lit 3) .leaf) (nat_lit 65794) (nat_lit 3) .leaf))) (nat_lit 65795) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 65796) (nat_lit 3) .leaf) (nat_lit 69632) (nat_lit
  26) (.node .leaf (nat_lit 69633) (nat_lit 3) .leaf)) (nat_lit 69634) (nat_lit 3) (.node (.node
  .leaf (nat_lit 69635) (nat_lit 3) .leaf) (nat_lit 69636) (nat_lit 3) .leaf)) (nat_lit 73728)
  (nat_lit 26) (.node (.node (.node .leaf (nat_lit 73729) (nat_lit 27) .leaf) (nat_lit 131072)
  (nat_lit 33) (.node .leaf (nat_lit 131073) (nat_lit 34) .leaf)) (nat_lit 131074) (nat_lit 2)
  (.node (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit 131089) (nat_lit 35)
  .leaf))))) (nat_lit 131090) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  131091) (nat_lit 3) .leaf) (nat_lit 131104) (nat_lit 10) (.node .leaf (nat_lit 131105) (nat_lit
  11) .leaf)) (nat_lit 131106) (nat_lit 3) (.node (.node .leaf (nat_lit 131107) (nat_lit 3) .leaf)
  (nat_lit 131108) (nat_lit 3) .leaf)) (nat_lit 131120) (nat_lit 10) (.node (.node (.node .leaf
  (nat_lit 131121) (nat_lit 11) .leaf) (nat_lit 131328) (nat_lit 34) (.node .leaf (nat_lit 131329)
  (nat_lit 35) .leaf)) (nat_lit 131330) (nat_lit 3) (.node (.node .leaf (nat_lit 131331) (nat_lit
  3) .leaf) (nat_lit 131344) (nat_lit 34) .leaf))) (nat_lit 131345) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 131346) (nat_lit 3) .leaf) (nat_lit 131347) (nat_lit 3) (.node
  .leaf (nat_lit 131348) (nat_lit 3) .leaf)) (nat_lit 131584) (nat_lit 18) (.node (.node .leaf
  (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit 135169) (nat_lit 35) .leaf)) (nat_lit 135170)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 135171) (nat_lit 3) .leaf) (nat_lit 135184)
  (nat_lit 34) (.node .leaf (nat_lit 135185) (nat_lit 35) .leaf)) (nat_lit 135186) (nat_lit 3)
  (.node (.node .leaf (nat_lit 135187) (nat_lit 3) .leaf) (nat_lit 135188) (nat_lit 3) .leaf))))
  (nat_lit 139264) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 139265) (nat_lit
  27) .leaf) (nat_lit 196624) (nat_lit 34) (.node .leaf (nat_lit 196640) (nat_lit 10) .leaf))
  (nat_lit 196880) (nat_lit 34) (.node (.node .leaf (nat_lit 200720) (nat_lit 34) .leaf) (nat_lit
  1048576) (nat_lit 41) .leaf)) (nat_lit 1048592) (nat_lit 10) (.node (.node (.node .leaf (nat_lit
  1048608) (nat_lit 10) .leaf) (nat_lit 2097152) (nat_lit 41) (.node .leaf (nat_lit 2097168)
  (nat_lit 42) .leaf)) (nat_lit 268435456) (nat_lit 57) (.node (.node .leaf (nat_lit 4294967296)
  (nat_lit 65) .leaf) (nat_lit 4294967312) (nat_lit 10) .leaf))) (nat_lit 4294967328) (nat_lit 10)
  (.node (.node (.node (.node .leaf (nat_lit 4294967344) (nat_lit 10) .leaf) (nat_lit 4294967345)
  (nat_lit 10) (.node .leaf (nat_lit 4295032880) (nat_lit 10) .leaf)) (nat_lit 4295032881)
  (nat_lit 11) (.node (.node .leaf (nat_lit 4311744512) (nat_lit 50) .leaf) (nat_lit 4563402752)
  (nat_lit 58) .leaf)) (nat_lit 8589934608) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  8589934624) (nat_lit 10) .leaf) (nat_lit 8589934640) (nat_lit 10) (.node .leaf (nat_lit
  8606711824) (nat_lit 66) .leaf)) (nat_lit 8858370064) (nat_lit 66) (.node (.node .leaf (nat_lit
  68719476736) (nat_lit 73) .leaf) (nat_lit 68719476992) (nat_lit 18) .leaf)))))) (nat_lit
  68719542784) (nat_lit 18) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  68720525312) (nat_lit 42) .leaf) (nat_lit 68721573888) (nat_lit 42) (.node .leaf (nat_lit
  68736253952) (nat_lit 50) .leaf)) (nat_lit 137438953728) (nat_lit 74) (.node (.node .leaf
  (nat_lit 137438953984) (nat_lit 18) .leaf) (nat_lit 137440002048) (nat_lit 74) .leaf)) (nat_lit
  137440002304) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 137441050624) (nat_lit 42) .leaf)
  (nat_lit 137455730688) (nat_lit 74) (.node .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf))
  (nat_lit 1099511631872) (nat_lit 26) (.node (.node .leaf (nat_lit 1099511635968) (nat_lit 26)
  .leaf) (nat_lit 1099511635969) (nat_lit 26) .leaf))) (nat_lit 1099511701504) (nat_lit 26) (.node
  (.node (.node (.node .leaf (nat_lit 1099511701505) (nat_lit 27) .leaf) (nat_lit 1099512676352)
  (nat_lit 42) (.node .leaf (nat_lit 1099513724928) (nat_lit 42) .leaf)) (nat_lit 1099780063232)
  (nat_lit 58) (.node (.node .leaf (nat_lit 2199023259648) (nat_lit 82) .leaf) (nat_lit
  2199023263744) (nat_lit 26) .leaf)) (nat_lit 2199024304128) (nat_lit 82) (.node (.node (.node
  .leaf (nat_lit 2199024308224) (nat_lit 82) .leaf) (nat_lit 2199025352704) (nat_lit 42) (.node
  .leaf (nat_lit 2199291691008) (nat_lit 82) .leaf)) (nat_lit 17592186044416) (nat_lit 89) (.node
  (.node .leaf (nat_lit 17592186044432) (nat_lit 10) .leaf) (nat_lit 17592186044448) (nat_lit 10)
  .leaf)))) (nat_lit 17592186044464) (nat_lit 10) (.node (.node (.node (.node (.node .leaf
  (nat_lit 17592186109952) (nat_lit 34) .leaf) (nat_lit 17592186109968) (nat_lit 11) (.node .leaf
  (nat_lit 17592186109984) (nat_lit 11) .leaf)) (nat_lit 17592186110000) (nat_lit 11) (.node
  (.node .leaf (nat_lit 17592186175488) (nat_lit 34) .leaf) (nat_lit 17592186175504) (nat_lit 35)
  .leaf)) (nat_lit 17592186175505) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  17592186175520) (nat_lit 11) .leaf) (nat_lit 17592186175521) (nat_lit 11) (.node .leaf (nat_lit
  17592186175522) (nat_lit 3) .leaf)) (nat_lit 17592186175536) (nat_lit 11) (.node (.node .leaf
  (nat_lit 17592186175537) (nat_lit 11) .leaf) (nat_lit 17592186175744) (nat_lit 34) .leaf)))
  (nat_lit 17592186175745) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 17592186175760)
  (nat_lit 35) .leaf) (nat_lit 17592186175761) (nat_lit 35) (.node .leaf (nat_lit 17592186175762)
  (nat_lit 3) .leaf)) (nat_lit 17592186179584) (nat_lit 34) (.node (.node .leaf (nat_lit
  17592186179585) (nat_lit 35) .leaf) (nat_lit 17592186179600) (nat_lit 35) .leaf)) (nat_lit
  17592186179601) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 17592186179602) (nat_lit 3)
  .leaf) (nat_lit 17592186241040) (nat_lit 35) (.node .leaf (nat_lit 17592186241056) (nat_lit 11)
  .leaf)) (nat_lit 17592186241072) (nat_lit 11) (.node (.node .leaf (nat_lit 17592186241296)
  (nat_lit 35) .leaf) (nat_lit 17592186241312) (nat_lit 11) .leaf))))) (nat_lit 17592186241552)
  (nat_lit 19) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17592186245136) (nat_lit
  35) .leaf) (nat_lit 17592186245152) (nat_lit 11) (.node .leaf (nat_lit 17592186245392) (nat_lit
  35) .leaf)) (nat_lit 17592186249232) (nat_lit 27) (.node (.node .leaf (nat_lit 17592187092992)
  (nat_lit 42) .leaf) (nat_lit 17592187093008) (nat_lit 11) .leaf)) (nat_lit 17592187093024)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 17592188141568) (nat_lit 42) .leaf) (nat_lit
  17592188141584) (nat_lit 43) (.node .leaf (nat_lit 17596481011712) (nat_lit 66) .leaf)) (nat_lit
  17596481011728) (nat_lit 11) (.node (.node .leaf (nat_lit 17596481011744) (nat_lit 11) .leaf)
  (nat_lit 17596481011760) (nat_lit 11) .leaf))) (nat_lit 17596481077280) (nat_lit 11) (.node
  (.node (.node (.node .leaf (nat_lit 17596481077296) (nat_lit 11) .leaf) (nat_lit 17596481142832)
  (nat_lit 11) (.node .leaf (nat_lit 17596481142833) (nat_lit 11) .leaf)) (nat_lit 17600775979024)
  (nat_lit 67) (.node (.node .leaf (nat_lit 17600775979040) (nat_lit 11) .leaf) (nat_lit
  17600775979056) (nat_lit 11) .leaf)) (nat_lit 17600776044592) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 17600792756240) (nat_lit 67) .leaf) (nat_lit 17601044414480) (nat_lit 67) (.node
  .leaf (nat_lit 17660905521152) (nat_lit 74) .leaf)) (nat_lit 17660905586944) (nat_lit 19) (.node
  (.node .leaf (nat_lit 17660905652736) (nat_lit 19) .leaf) (nat_lit 17660906569728) (nat_lit 43)
  .leaf)))) (nat_lit 17660907618304) (nat_lit 43) (.node (.node (.node (.node (.node .leaf
  (nat_lit 17665217265664) (nat_lit 51) .leaf) (nat_lit 17729624998144) (nat_lit 74) (.node .leaf
  (nat_lit 17729625063936) (nat_lit 19) .leaf)) (nat_lit 17729626046464) (nat_lit 75) (.node
  (.node .leaf (nat_lit 17729626046720) (nat_lit 75) .leaf) (nat_lit 17729627095040) (nat_lit 43)
  .leaf)) (nat_lit 17729641775104) (nat_lit 74) (.node (.node (.node .leaf (nat_lit
  18691697672192) (nat_lit 82) .leaf) (nat_lit 18691697741824) (nat_lit 27) (.node .leaf (nat_lit
  18691697811456) (nat_lit 27) .leaf)) (nat_lit 18691697811457) (nat_lit 27) (.node (.node .leaf
  (nat_lit 18691698720768) (nat_lit 43) .leaf) (nat_lit 18691699769344) (nat_lit 43) .leaf)))
  (nat_lit 18696261074944) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 18760419246080)
  (nat_lit 43) .leaf) (nat_lit 19791209304064) (nat_lit 82) (.node .leaf (nat_lit 19791209373696)
  (nat_lit 27) .leaf)) (nat_lit 19791210348544) (nat_lit 83) (.node (.node .leaf (nat_lit
  19791210352640) (nat_lit 83) .leaf) (nat_lit 19791211397120) (nat_lit 43) .leaf)) (nat_lit
  19791477735424) (nat_lit 82) (.node (.node (.node .leaf (nat_lit 35184372088832) (nat_lit 89)
  .leaf) (nat_lit 35184372088848) (nat_lit 90) (.node .leaf (nat_lit 35184372088864) (nat_lit 10)
  .leaf)) (nat_lit 35184372154368) (nat_lit 90) (.node (.node .leaf (nat_lit 35184372154384)
  (nat_lit 91) .leaf) (nat_lit 35184372154400) (nat_lit 11) .leaf))))))) (nat_lit 35184372154416)
  (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  35184372219904) (nat_lit 34) .leaf) (nat_lit 35184372219920) (nat_lit 35) (.node .leaf (nat_lit
  35184372219936) (nat_lit 11) .leaf)) (nat_lit 35184372219952) (nat_lit 11) (.node (.node .leaf
  (nat_lit 35184372285456) (nat_lit 35) .leaf) (nat_lit 35184372285472) (nat_lit 11) (.node .leaf
  (nat_lit 35184372285488) (nat_lit 11) .leaf))) (nat_lit 35184372285712) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 35184372285728) (nat_lit 11) .leaf) (nat_lit 35184372289552)
  (nat_lit 35) (.node .leaf (nat_lit 35184372289568) (nat_lit 11) .leaf)) (nat_lit 35184372289808)
  (nat_lit 35) (.node (.node .leaf (nat_lit 35184372289824) (nat_lit 11) .leaf) (nat_lit
  35184373137408) (nat_lit 90) .leaf))) (nat_lit 35184373137424) (nat_lit 91) (.node (.node (.node
  (.node .leaf (nat_lit 35184373137440) (nat_lit 11) .leaf) (nat_lit 35184373202944) (nat_lit 90)
  (.node .leaf (nat_lit 35184373202960) (nat_lit 91) .leaf)) (nat_lit 35184373202976) (nat_lit 11)
  (.node (.node .leaf (nat_lit 35184374186000) (nat_lit 43) .leaf) (nat_lit 35188667056128)
  (nat_lit 90) .leaf)) (nat_lit 35188667056144) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  35188667056160) (nat_lit 11) .leaf) (nat_lit 35188667056176) (nat_lit 11) (.node .leaf (nat_lit
  35188667121680) (nat_lit 91) .leaf)) (nat_lit 35188667121696) (nat_lit 11) (.node (.node .leaf
  (nat_lit 35188667121712) (nat_lit 11) .leaf) (nat_lit 35188667187232) (nat_lit 11) .leaf))))
  (nat_lit 35188667187248) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  35188667252784) (nat_lit 11) .leaf) (nat_lit 35192962023440) (nat_lit 67) (.node .leaf (nat_lit
  35192962023456) (nat_lit 11) .leaf)) (nat_lit 35192962023472) (nat_lit 11) (.node (.node .leaf
  (nat_lit 35192962088992) (nat_lit 11) .leaf) (nat_lit 35192962089008) (nat_lit 11) .leaf))
  (nat_lit 35192962154544) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 35253091565568)
  (nat_lit 90) .leaf) (nat_lit 35253091565584) (nat_lit 90) (.node .leaf (nat_lit 35253091631104)
  (nat_lit 90) .leaf)) (nat_lit 35253091631120) (nat_lit 91) (.node (.node .leaf (nat_lit
  35253091696896) (nat_lit 35) .leaf) (nat_lit 35253091696912) (nat_lit 35) .leaf))) (nat_lit
  35253091762704) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 35253092614144) (nat_lit
  91) .leaf) (nat_lit 35253092614160) (nat_lit 91) (.node .leaf (nat_lit 35253092679680) (nat_lit
  91) .leaf)) (nat_lit 35253092679696) (nat_lit 91) (.node (.node .leaf (nat_lit 35253093662720)
  (nat_lit 43) .leaf) (nat_lit 35253093662736) (nat_lit 43) .leaf)) (nat_lit 35257386532864)
  (nat_lit 90) (.node (.node (.node .leaf (nat_lit 35257386532880) (nat_lit 91) .leaf) (nat_lit
  35257386598416) (nat_lit 91) (.node .leaf (nat_lit 35261698277392) (nat_lit 67) .leaf)) (nat_lit
  35321811042304) (nat_lit 74) (.node (.node .leaf (nat_lit 35321811108096) (nat_lit 75) .leaf)
  (nat_lit 35321811173888) (nat_lit 19) .leaf))))) (nat_lit 35321812090880) (nat_lit 75) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 35321812156672) (nat_lit 75) .leaf) (nat_lit
  35321813139456) (nat_lit 43) (.node .leaf (nat_lit 35326122786816) (nat_lit 75) .leaf)) (nat_lit
  36283883716608) (nat_lit 90) (.node (.node .leaf (nat_lit 36283883716624) (nat_lit 90) .leaf)
  (nat_lit 36283883782144) (nat_lit 90) .leaf)) (nat_lit 36283883782160) (nat_lit 91) (.node
  (.node (.node .leaf (nat_lit 36283883851776) (nat_lit 35) .leaf) (nat_lit 36283883851792)
  (nat_lit 35) (.node .leaf (nat_lit 36283883921424) (nat_lit 27) .leaf)) (nat_lit 36283884765184)
  (nat_lit 91) (.node (.node .leaf (nat_lit 36283884765200) (nat_lit 91) .leaf) (nat_lit
  36283884830720) (nat_lit 91) .leaf))) (nat_lit 36283884830736) (nat_lit 91) (.node (.node (.node
  (.node .leaf (nat_lit 36283885813760) (nat_lit 43) .leaf) (nat_lit 36283885813776) (nat_lit 43)
  (.node .leaf (nat_lit 36288178683904) (nat_lit 90) .leaf)) (nat_lit 36288178683920) (nat_lit 91)
  (.node (.node .leaf (nat_lit 36288178749456) (nat_lit 91) .leaf) (nat_lit 36292742086672)
  (nat_lit 67) .leaf)) (nat_lit 36352604241920) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  36352604307456) (nat_lit 91) .leaf) (nat_lit 36352605290496) (nat_lit 43) (.node .leaf (nat_lit
  36421324767232) (nat_lit 43) .leaf)) (nat_lit 37383395344384) (nat_lit 82) (.node (.node .leaf
  (nat_lit 37383395414016) (nat_lit 83) .leaf) (nat_lit 37383395483648) (nat_lit 27) .leaf))))
  (nat_lit 37383396392960) (nat_lit 83) (.node (.node (.node (.node (.node .leaf (nat_lit
  37383396462592) (nat_lit 83) .leaf) (nat_lit 37383397441536) (nat_lit 43) (.node .leaf (nat_lit
  37387958747136) (nat_lit 83) .leaf)) (nat_lit 37452116918272) (nat_lit 43) (.node (.node .leaf
  (nat_lit 52776558198784) (nat_lit 90) .leaf) (nat_lit 52776558198800) (nat_lit 91) .leaf))
  (nat_lit 52776558264320) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 52776558264336)
  (nat_lit 35) .leaf) (nat_lit 52776558264352) (nat_lit 11) (.node .leaf (nat_lit 52776558329872)
  (nat_lit 35) .leaf)) (nat_lit 52776558329888) (nat_lit 11) (.node (.node .leaf (nat_lit
  52776558329904) (nat_lit 11) .leaf) (nat_lit 52776559247376) (nat_lit 91) .leaf))) (nat_lit
  52780853100544) (nat_lit 90) (.node (.node (.node (.node .leaf (nat_lit 52780853100560) (nat_lit
  91) .leaf) (nat_lit 52780853166080) (nat_lit 90) (.node .leaf (nat_lit 52780853166096) (nat_lit
  91) .leaf)) (nat_lit 52780853166112) (nat_lit 11) (.node (.node .leaf (nat_lit 52780853231632)
  (nat_lit 35) .leaf) (nat_lit 52780853231648) (nat_lit 11) .leaf)) (nat_lit 52780853231664)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 52780853297184) (nat_lit 11) .leaf) (nat_lit
  52780853297200) (nat_lit 11) (.node .leaf (nat_lit 52785148067856) (nat_lit 67) .leaf)) (nat_lit
  52785148067872) (nat_lit 11) (.node (.node .leaf (nat_lit 52785148133392) (nat_lit 67) .leaf)
  (nat_lit 52785148133408) (nat_lit 11) .leaf)))))) (nat_lit 52785148133424) (nat_lit 11) (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 52785148198944) (nat_lit 11) .leaf)
  (nat_lit 52785148198960) (nat_lit 11) (.node .leaf (nat_lit 52785148264496) (nat_lit 11) .leaf))
  (nat_lit 52845277609984) (nat_lit 90) (.node (.node .leaf (nat_lit 52845277610000) (nat_lit 90)
  .leaf) (nat_lit 52845277675520) (nat_lit 90) .leaf)) (nat_lit 52845277675536) (nat_lit 91)
  (.node (.node (.node .leaf (nat_lit 52845277741056) (nat_lit 34) .leaf) (nat_lit 52845277741072)
  (nat_lit 35) (.node .leaf (nat_lit 52845277806864) (nat_lit 35) .leaf)) (nat_lit 52845277806880)
  (nat_lit 11) (.node (.node .leaf (nat_lit 52845278658560) (nat_lit 91) .leaf) (nat_lit
  52845278658576) (nat_lit 91) .leaf))) (nat_lit 52845278724096) (nat_lit 91) (.node (.node (.node
  (.node .leaf (nat_lit 52845278724112) (nat_lit 91) .leaf) (nat_lit 52845278789648) (nat_lit 35)
  (.node .leaf (nat_lit 52845278789664) (nat_lit 11) .leaf)) (nat_lit 52849572577280) (nat_lit 90)
  (.node (.node .leaf (nat_lit 52849572577296) (nat_lit 91) .leaf) (nat_lit 52849572642816)
  (nat_lit 90) .leaf)) (nat_lit 52849572642832) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  52849572708368) (nat_lit 35) .leaf) (nat_lit 52849572708384) (nat_lit 11) (.node .leaf (nat_lit
  52849572774176) (nat_lit 11) .leaf)) (nat_lit 52849573625872) (nat_lit 91) (.node (.node .leaf
  (nat_lit 52849573691424) (nat_lit 11) .leaf) (nat_lit 52853867544592) (nat_lit 67) .leaf))))
  (nat_lit 52853867610128) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit
  52853867610144) (nat_lit 11) .leaf) (nat_lit 52853867675680) (nat_lit 11) (.node .leaf (nat_lit
  52913997152256) (nat_lit 74) .leaf)) (nat_lit 52913997152272) (nat_lit 75) (.node (.node .leaf
  (nat_lit 52913997218048) (nat_lit 35) .leaf) (nat_lit 52913997218064) (nat_lit 35) .leaf))
  (nat_lit 52913997283856) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 52913998200832)
  (nat_lit 75) .leaf) (nat_lit 52913998200848) (nat_lit 75) (.node .leaf (nat_lit 52913998266640)
  (nat_lit 35) .leaf)) (nat_lit 52913999249424) (nat_lit 43) (.node (.node .leaf (nat_lit
  52918292119552) (nat_lit 74) .leaf) (nat_lit 52918292119568) (nat_lit 75) .leaf))) (nat_lit
  52918292185360) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 52918293168144) (nat_lit
  75) .leaf) (nat_lit 52922603864080) (nat_lit 67) (.node .leaf (nat_lit 53876069761024) (nat_lit
  90) .leaf)) (nat_lit 53876069761040) (nat_lit 90) (.node (.node .leaf (nat_lit 53876069826560)
  (nat_lit 90) .leaf) (nat_lit 53876069826576) (nat_lit 91) .leaf)) (nat_lit 53876069892096)
  (nat_lit 34) (.node (.node (.node .leaf (nat_lit 53876069892112) (nat_lit 35) .leaf) (nat_lit
  53876069961744) (nat_lit 35) (.node .leaf (nat_lit 53876069961760) (nat_lit 11) .leaf)) (nat_lit
  53876070809600) (nat_lit 91) (.node (.node .leaf (nat_lit 53876070809616) (nat_lit 91) .leaf)
  (nat_lit 53876070875136) (nat_lit 91) .leaf))))) (nat_lit 53876070875152) (nat_lit 91) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 53876070940688) (nat_lit 35) .leaf) (nat_lit
  53876070940704) (nat_lit 11) (.node .leaf (nat_lit 53880364728320) (nat_lit 90) .leaf)) (nat_lit
  53880364728336) (nat_lit 91) (.node (.node .leaf (nat_lit 53880364793856) (nat_lit 90) .leaf)
  (nat_lit 53880364793872) (nat_lit 91) .leaf)) (nat_lit 53880364859408) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 53880364859424) (nat_lit 11) .leaf) (nat_lit 53880364929056)
  (nat_lit 11) (.node .leaf (nat_lit 53880365776912) (nat_lit 91) .leaf)) (nat_lit 53880365842464)
  (nat_lit 11) (.node (.node .leaf (nat_lit 53884659695632) (nat_lit 67) .leaf) (nat_lit
  53884659761168) (nat_lit 67) .leaf))) (nat_lit 53884659761184) (nat_lit 11) (.node (.node (.node
  (.node .leaf (nat_lit 53884659826720) (nat_lit 11) .leaf) (nat_lit 53944789303296) (nat_lit 90)
  (.node .leaf (nat_lit 53944789368832) (nat_lit 34) .leaf)) (nat_lit 53944789438736) (nat_lit 35)
  (.node (.node .leaf (nat_lit 53944790286336) (nat_lit 91) .leaf) (nat_lit 53944790351872)
  (nat_lit 91) .leaf)) (nat_lit 53944790417424) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  53944791400464) (nat_lit 43) .leaf) (nat_lit 53949084270592) (nat_lit 90) (.node .leaf (nat_lit
  53949084336144) (nat_lit 35) .leaf)) (nat_lit 53949084406048) (nat_lit 11) (.node (.node .leaf
  (nat_lit 53949085253632) (nat_lit 91) .leaf) (nat_lit 53949085319184) (nat_lit 91) .leaf))))
  (nat_lit 53949085384736) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  53953379237904) (nat_lit 67) .leaf) (nat_lit 53953379303456) (nat_lit 11) (.node .leaf (nat_lit
  54013509828608) (nat_lit 75) .leaf)) (nat_lit 54013509894400) (nat_lit 35) (.node (.node .leaf
  (nat_lit 54013510877184) (nat_lit 43) .leaf) (nat_lit 54017804795904) (nat_lit 75) .leaf))
  (nat_lit 54017804861712) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 54975581454336)
  (nat_lit 82) .leaf) (nat_lit 54975581454352) (nat_lit 83) (.node .leaf (nat_lit 54975581523968)
  (nat_lit 35) .leaf)) (nat_lit 54975581523984) (nat_lit 35) (.node (.node .leaf (nat_lit
  54975581593616) (nat_lit 27) .leaf) (nat_lit 54975582502912) (nat_lit 83) .leaf))) (nat_lit
  54975582502928) (nat_lit 83) (.node (.node (.node (.node .leaf (nat_lit 54975582572560) (nat_lit
  35) .leaf) (nat_lit 54975583551504) (nat_lit 43) (.node .leaf (nat_lit 54979876421632) (nat_lit
  82) .leaf)) (nat_lit 54979876421648) (nat_lit 83) (.node (.node .leaf (nat_lit 54979876491280)
  (nat_lit 35) .leaf) (nat_lit 54979877470224) (nat_lit 83) .leaf)) (nat_lit 54984439824400)
  (nat_lit 67) (.node (.node (.node .leaf (nat_lit 55044301979648) (nat_lit 83) .leaf) (nat_lit
  55044302049280) (nat_lit 35) (.node .leaf (nat_lit 55044303028224) (nat_lit 43) .leaf)) (nat_lit
  55048596946944) (nat_lit 83) (.node (.node .leaf (nat_lit 55048597016592) (nat_lit 35) .leaf)
  (nat_lit 55113022504960) (nat_lit 43) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ45 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  1267650600228229401496703205376) (nat_lit 48) .leaf) (nat_lit 1267650600228229401496703205392)
  (nat_lit 49) .leaf) (nat_lit 1267650600228229401496703205408) (nat_lit 49) (.node .leaf (nat_lit
  1267650600228229401496703205424) (nat_lit 49) .leaf)) (nat_lit 1267650600228229401496703270928)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703270929) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229401496703270944) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496703270945) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229401496703270960) (nat_lit 50) .leaf))) (nat_lit 1267650600228229401496703270961)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401496703271168)
  (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703271169) (nat_lit 51) .leaf) (nat_lit
  1267650600228229401496703271184) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401496703271185) (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703275008)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703275009) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229401496703275024) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496703275025) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229401496703336497) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229401496703336737) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703340577) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703340817)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703340834) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229401496703340835) (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703340836)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703344657) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229401496704253952) (nat_lit 49) .leaf) (nat_lit
  1267650600228229401496704253968) (nat_lit 49) (.node .leaf (nat_lit
  1267650600228229401496704253984) (nat_lit 50) .leaf))) (nat_lit 1267650600228229401496704254000)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401496705302528)
  (nat_lit 49) .leaf) (nat_lit 1267650600228229401496705302544) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496705302560) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401500998172688) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401500998172704)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1267650600228229401500998172720) (nat_lit 50)
  .leaf) (nat_lit 1267650600228229401500998238256) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401500998238257) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229401501266608144) (nat_lit 50) .leaf))))) (nat_lit
  1267650600228229401565423730944) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229402596214837248) (nat_lit 50) .leaf) (nat_lit
  1267650600228229402596214906880) (nat_lit 50) .leaf) (nat_lit 1267650600228229402596214906881)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229402596215881728) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229402596215885824) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  1267650600228229402596216930304) (nat_lit 50) .leaf) (nat_lit 1267650600228229402596483268608)
  (nat_lit 50) .leaf) (nat_lit 1267650600228229419088889315344) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419088889315360) (nat_lit 51) .leaf))) (nat_lit 1267650600228229419088889315376)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229419088889380912)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889380913) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889381152) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419088889381153) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088889384992)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419088889384993) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229419088889385232) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088889385233) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419088889385249) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229419088889385250) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229419088890298384) (nat_lit 50) .leaf) (nat_lit 1267650600228229419088890298400)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419088890298416) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419088890363920) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088890363936)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419088890363952) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229419088891346960) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088891346976) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419093184217104) (nat_lit 51) .leaf))) (nat_lit 1267650600228229419093184217120)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229419093184217136)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419093184282656) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419093184282672) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419093184348208) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419093184348209)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419097479184432) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229419097479249968) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419097495961632) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419097747619872) (nat_lit 51) .leaf)))))) (nat_lit
  1267650600228229419157608792336) (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1267650600228229419157608858128) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419157609775104) (nat_lit 51) .leaf) (nat_lit 1267650600228229419157609775120)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229419157609840896) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229419157609840912) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229419157610823680) (nat_lit 51) .leaf) (nat_lit 1267650600228229419157610823696)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229419161920471056) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419226329317888) (nat_lit 51) .leaf))) (nat_lit 1267650600228229419226330300672)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229419226346029312)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229420188400947216) (nat_lit 51) .leaf) (nat_lit
  1267650600228229420188401016848) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229420188401016849) (nat_lit 51) .leaf)) (nat_lit 1267650600228229420188401926144)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229420188401926160) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229420188401995776) (nat_lit 51) .leaf) (nat_lit
  1267650600228229420188401995792) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229420188402974720) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229420188402974736) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229420192964280336) (nat_lit 51) .leaf) (nat_lit 1267650600228229420257122451456)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229421287913627648) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229421287914606592) (nat_lit 51) .leaf)) (nat_lit 1267650600228229421288181993472)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229436681075495216) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229436681076473904) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436685370392624) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229436685370462512) (nat_lit 51) .leaf))) (nat_lit 1267650600228229436685371375664)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229436689665294384)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229436689665359920) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436749794972192) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229436749795950880) (nat_lit 51) .leaf)) (nat_lit 1267650600228229436749796933664)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229436754089869600) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229436754090852384) (nat_lit 51) .leaf) (nat_lit
  1267650600228229436758401548320) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229436818515427856) (nat_lit 51) .leaf))))) (nat_lit
  1267650600228229436818516410640) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229436822827106576) (nat_lit 51) .leaf) (nat_lit
  1267650600228229437780587127072) (nat_lit 51) .leaf) (nat_lit 1267650600228229437780588105760)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229437780589084704) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229437784882024480) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229437784883003424) (nat_lit 51) .leaf) (nat_lit 1267650600228229437789445357600)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229437849307582736) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229437849308561424) (nat_lit 51) .leaf))) (nat_lit 1267650600228229437853602480144)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229437853602550048)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229437918028038400) (nat_lit 51) .leaf) (nat_lit
  1267650600228229438880099737616) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229438880100716560) (nat_lit 51) .leaf)) (nat_lit 1267650600228229438884663070736)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229438948820193280) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229455445788660016) (nat_lit 51) .leaf) (nat_lit
  1267650600228229455450082578736) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229455450083557424) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229455514508136992) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229455514509115680) (nat_lit 51) .leaf) (nat_lit 1267650600228229455518819811616)
  (nat_lit 51) .leaf) (nat_lit 1267650600228229456545300291872) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229456545301270560) (nat_lit 51) .leaf)) (nat_lit 1267650600228229456549863624736)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229456614020747536) (nat_lit 51)
  .leaf) (nat_lit 2535301200456458802993407459360) (nat_lit 49) .leaf) (nat_lit
  2535301200456458820585593639217) (nat_lit 51) (.node .leaf (nat_lit
  2535301200456458820585594617904) (nat_lit 51) .leaf))) (nat_lit 2535301200456458820589887557937)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 2535301200456458820589888536624)
  (nat_lit 51) .leaf) (nat_lit 2535301200456458821685105271073) (nat_lit 51) .leaf) (nat_lit
  2535301200456458821685106249760) (nat_lit 51) (.node .leaf (nat_lit
  2535301200456458821689668603936) (nat_lit 51) .leaf)) (nat_lit 2535301200456458839350306804016)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 2535301200456458839354885935408) (nat_lit 51)
  .leaf) (nat_lit 2535301200456458839419043058208) (nat_lit 51) .leaf) (nat_lit
  2535301200456458840450086871328) (nat_lit 51) (.node .leaf (nat_lit
  2535301200456458858115304202800) (nat_lit 51) .leaf)))))))
theorem hP45 : tP45.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 8191) As45 tP45) = true
  :=
  by decide +kernel
theorem hQ45 : tQ45.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 143165576) (nat_lit 76)
  Et45 tP45 tQ45) = true :=
  by decide +kernel
theorem class45 : PoleClass 3 6 A45 E45 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V45 (nat_lit 76) tP45 tQ45 p l :=
  poleClass_of_checks F45 (As := As45) (nz := (nat_lit 8191)) (Es := Es45)
    (Et := Et45) (C := C45) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP45 hQ45 (by decide +kernel)
theorem codes45 : codesOk 3 6 (nat_lit 56) A45 E45 tE45 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 45. -/
def tL45 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) (.node .leaf (nat_lit 1118483) (nat_lit 3) .leaf)) (nat_lit 1118497)
  (nat_lit 3) (.node (.node .leaf (nat_lit 1118498) (nat_lit 3) .leaf) (nat_lit 1118513) (nat_lit
  3) (.node .leaf (nat_lit 1118737) (nat_lit 1) .leaf))) (nat_lit 1118738) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 1118753) (nat_lit 2) .leaf) (nat_lit 1118993) (nat_lit 1) (.node
  .leaf (nat_lit 1122577) (nat_lit 1) .leaf)) (nat_lit 1122578) (nat_lit 2) (.node (.node .leaf
  (nat_lit 1122593) (nat_lit 2) .leaf) (nat_lit 1122833) (nat_lit 1) .leaf))) (nat_lit 1184017)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1184018) (nat_lit 1) .leaf) (nat_lit
  1184033) (nat_lit 1) (.node .leaf (nat_lit 1184273) (nat_lit 0) .leaf)) (nat_lit 1249553)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf) (nat_lit 2167058) (nat_lit
  1) (.node .leaf (nat_lit 2167073) (nat_lit 1) .leaf))) (nat_lit 2167313) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf) (nat_lit 2171409) (nat_lit 0) (.node
  .leaf (nat_lit 2232593) (nat_lit 0) .leaf)) (nat_lit 17895697) (nat_lit 3) (.node (.node .leaf
  (nat_lit 17895698) (nat_lit 3) .leaf) (nat_lit 17895699) (nat_lit 3) .leaf)))) (nat_lit
  17895713) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 17895714) (nat_lit 3)
  .leaf) (nat_lit 17895729) (nat_lit 3) (.node .leaf (nat_lit 17895953) (nat_lit 3) .leaf))
  (nat_lit 17895969) (nat_lit 3) (.node (.node .leaf (nat_lit 17896209) (nat_lit 2) .leaf)
  (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit 17899809) (nat_lit 3) .leaf))) (nat_lit
  17900049) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 17961233) (nat_lit 3) .leaf) (nat_lit
  18026769) (nat_lit 2) (.node .leaf (nat_lit 18944273) (nat_lit 3) .leaf)) (nat_lit 18944289)
  (nat_lit 3) (.node (.node .leaf (nat_lit 18944529) (nat_lit 1) .leaf) (nat_lit 18948369)
  (nat_lit 1) .leaf))) (nat_lit 18948625) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit
  19009809) (nat_lit 1) .leaf) (nat_lit 34672913) (nat_lit 3) (.node .leaf (nat_lit 34673169)
  (nat_lit 3) .leaf)) (nat_lit 34673185) (nat_lit 3) (.node (.node .leaf (nat_lit 34673425)
  (nat_lit 3) .leaf) (nat_lit 34677009) (nat_lit 3) (.node .leaf (nat_lit 34677025) (nat_lit 3)
  .leaf))) (nat_lit 34677265) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34738449) (nat_lit
  3) .leaf) (nat_lit 35721489) (nat_lit 3) (.node .leaf (nat_lit 35721505) (nat_lit 3) .leaf))
  (nat_lit 35721745) (nat_lit 3) (.node (.node .leaf (nat_lit 35725585) (nat_lit 3) .leaf)
  (nat_lit 35725841) (nat_lit 1) .leaf)))))
theorem labs45 : tL45.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V45 (nat_lit 76) tP45 tQ45 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 45 with their checks. -/
noncomputable def cert45 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 56), A45, E45, tE45, tL45, _, class45, codes45, labs45⟩

/-- The orders for the states without numerators. -/
def tP46 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit 48) (nat_lit 9)
  (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 4096) (nat_lit 25) (.node .leaf
  (nat_lit 4112) (nat_lit 10) .leaf))) (nat_lit 4128) (nat_lit 10) (.node (.node (.node .leaf
  (nat_lit 4144) (nat_lit 10) .leaf) (nat_lit 4352) (nat_lit 18) (.node .leaf (nat_lit 4608)
  (nat_lit 18) .leaf)) (nat_lit 8192) (nat_lit 25) (.node (.node .leaf (nat_lit 8208) (nat_lit 26)
  .leaf) (nat_lit 8224) (nat_lit 10) (.node .leaf (nat_lit 8240) (nat_lit 10) .leaf)))) (nat_lit
  8448) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 8464) (nat_lit 26) .leaf) (nat_lit
  8704) (nat_lit 18) (.node .leaf (nat_lit 12304) (nat_lit 26) .leaf)) (nat_lit 12320) (nat_lit
  10) (.node (.node .leaf (nat_lit 12560) (nat_lit 26) .leaf) (nat_lit 65536) (nat_lit 33) (.node
  .leaf (nat_lit 65552) (nat_lit 10) .leaf))) (nat_lit 65568) (nat_lit 10) (.node (.node (.node
  .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131088) (nat_lit 34) (.node .leaf (nat_lit
  1048576) (nat_lit 41) .leaf)) (nat_lit 16777216) (nat_lit 49) (.node (.node .leaf (nat_lit
  16777232) (nat_lit 10) .leaf) (nat_lit 16777248) (nat_lit 10) (.node .leaf (nat_lit 16777264)
  (nat_lit 10) .leaf))))) (nat_lit 16781360) (nat_lit 10) (.node (.node (.node (.node (.node .leaf
  (nat_lit 17825792) (nat_lit 42) .leaf) (nat_lit 33554448) (nat_lit 50) (.node .leaf (nat_lit
  33554464) (nat_lit 10) .leaf)) (nat_lit 33554480) (nat_lit 10) (.node (.node .leaf (nat_lit
  34603024) (nat_lit 50) .leaf) (nat_lit 268435456) (nat_lit 57) (.node .leaf (nat_lit 268435712)
  (nat_lit 18) .leaf))) (nat_lit 268435968) (nat_lit 18) (.node (.node (.node .leaf (nat_lit
  268440064) (nat_lit 18) .leaf) (nat_lit 268500992) (nat_lit 34) (.node .leaf (nat_lit 268566528)
  (nat_lit 34) .leaf)) (nat_lit 269484032) (nat_lit 42) (.node (.node .leaf (nat_lit 536871168)
  (nat_lit 58) .leaf) (nat_lit 536871424) (nat_lit 18) (.node .leaf (nat_lit 536936448) (nat_lit
  58) .leaf)))) (nat_lit 536936704) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  537001984) (nat_lit 34) .leaf) (nat_lit 537919488) (nat_lit 58) (.node .leaf (nat_lit
  4294967296) (nat_lit 65) .leaf)) (nat_lit 4294967312) (nat_lit 10) (.node (.node .leaf (nat_lit
  4294967328) (nat_lit 10) .leaf) (nat_lit 4294967344) (nat_lit 10) (.node .leaf (nat_lit
  4294971392) (nat_lit 26) .leaf))) (nat_lit 4294971408) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 4294971424) (nat_lit 11) .leaf) (nat_lit 4294971440) (nat_lit 11) (.node .leaf (nat_lit
  4294975488) (nat_lit 26) .leaf)) (nat_lit 4294975504) (nat_lit 27) (.node (.node .leaf (nat_lit
  4294975520) (nat_lit 11) .leaf) (nat_lit 4294975536) (nat_lit 11) .leaf))))) (nat_lit
  4294975744) (nat_lit 26) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4294975760)
  (nat_lit 27) .leaf) (nat_lit 4294979600) (nat_lit 27) (.node .leaf (nat_lit 4294979616) (nat_lit
  11) .leaf)) (nat_lit 4294979632) (nat_lit 11) (.node (.node .leaf (nat_lit 4294979856) (nat_lit
  27) .leaf) (nat_lit 4294979872) (nat_lit 11) (.node .leaf (nat_lit 4294980112) (nat_lit 19)
  .leaf))) (nat_lit 4295032832) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 4295032848)
  (nat_lit 11) .leaf) (nat_lit 4295032864) (nat_lit 11) (.node .leaf (nat_lit 4295098368) (nat_lit
  34) .leaf)) (nat_lit 4295098384) (nat_lit 35) (.node (.node .leaf (nat_lit 4311744512) (nat_lit
  50) .leaf) (nat_lit 4311744528) (nat_lit 11) (.node .leaf (nat_lit 4311744544) (nat_lit 11)
  .leaf)))) (nat_lit 4311744560) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  4311748640) (nat_lit 11) .leaf) (nat_lit 4311748656) (nat_lit 11) (.node .leaf (nat_lit
  4311752752) (nat_lit 11) .leaf)) (nat_lit 4328521744) (nat_lit 51) (.node (.node .leaf (nat_lit
  4328521760) (nat_lit 11) .leaf) (nat_lit 4328521776) (nat_lit 11) (.node .leaf (nat_lit
  4328525872) (nat_lit 11) .leaf))) (nat_lit 4329570320) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 4563402752) (nat_lit 58) .leaf) (nat_lit 4563407104) (nat_lit 19) (.node .leaf (nat_lit
  4563411456) (nat_lit 19) .leaf)) (nat_lit 4563468288) (nat_lit 35) (.node (.node .leaf (nat_lit
  4563533824) (nat_lit 35) .leaf) (nat_lit 4581228544) (nat_lit 43) (.node .leaf (nat_lit
  4831838464) (nat_lit 58) .leaf))))) (nat_lit 4831842816) (nat_lit 19) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4831903744) (nat_lit 59) .leaf) (nat_lit 4831904000) (nat_lit 59)
  (.node .leaf (nat_lit 4831969280) (nat_lit 35) .leaf)) (nat_lit 4832886784) (nat_lit 58) (.node
  (.node .leaf (nat_lit 8589934592) (nat_lit 65) .leaf) (nat_lit 8589934608) (nat_lit 66) (.node
  .leaf (nat_lit 8589934624) (nat_lit 10) .leaf))) (nat_lit 8589938688) (nat_lit 66) (.node (.node
  (.node .leaf (nat_lit 8589938704) (nat_lit 67) .leaf) (nat_lit 8589938720) (nat_lit 11) (.node
  .leaf (nat_lit 8589938736) (nat_lit 11) .leaf)) (nat_lit 8589942784) (nat_lit 26) (.node (.node
  .leaf (nat_lit 8589942800) (nat_lit 27) .leaf) (nat_lit 8589942816) (nat_lit 11) (.node .leaf
  (nat_lit 8589942832) (nat_lit 11) .leaf)))) (nat_lit 8589946896) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 8589946912) (nat_lit 11) .leaf) (nat_lit 8589946928) (nat_lit 11)
  (.node .leaf (nat_lit 8589947152) (nat_lit 27) .leaf)) (nat_lit 8589947168) (nat_lit 11) (.node
  (.node .leaf (nat_lit 8590000128) (nat_lit 66) .leaf) (nat_lit 8590000144) (nat_lit 67) (.node
  .leaf (nat_lit 8590000160) (nat_lit 11) .leaf))) (nat_lit 8590004224) (nat_lit 66) (.node (.node
  (.node .leaf (nat_lit 8590004240) (nat_lit 67) .leaf) (nat_lit 8590004256) (nat_lit 11) (.node
  .leaf (nat_lit 8590065664) (nat_lit 34) .leaf)) (nat_lit 8590065680) (nat_lit 35) (.node (.node
  .leaf (nat_lit 8606711808) (nat_lit 66) .leaf) (nat_lit 8606711824) (nat_lit 67) .leaf))))))
  (nat_lit 8606711840) (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 8606711856) (nat_lit 11) .leaf) (nat_lit 8606715920) (nat_lit 67) (.node .leaf (nat_lit
  8606715936) (nat_lit 11) .leaf)) (nat_lit 8606715952) (nat_lit 11) (.node (.node .leaf (nat_lit
  8606720032) (nat_lit 11) .leaf) (nat_lit 8606720048) (nat_lit 11) (.node .leaf (nat_lit
  8606724144) (nat_lit 11) .leaf))) (nat_lit 8623489040) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 8623489056) (nat_lit 11) .leaf) (nat_lit 8623489072) (nat_lit 11) (.node .leaf (nat_lit
  8623493152) (nat_lit 11) .leaf)) (nat_lit 8623493168) (nat_lit 11) (.node (.node .leaf (nat_lit
  8623497264) (nat_lit 11) .leaf) (nat_lit 8858370048) (nat_lit 66) (.node .leaf (nat_lit
  8858370064) (nat_lit 66) .leaf)))) (nat_lit 8858374144) (nat_lit 66) (.node (.node (.node (.node
  .leaf (nat_lit 8858374160) (nat_lit 67) .leaf) (nat_lit 8858378496) (nat_lit 27) (.node .leaf
  (nat_lit 8858378512) (nat_lit 27) .leaf)) (nat_lit 8858382864) (nat_lit 19) (.node (.node .leaf
  (nat_lit 8858435584) (nat_lit 67) .leaf) (nat_lit 8858435600) (nat_lit 67) (.node .leaf (nat_lit
  8858439680) (nat_lit 67) .leaf))) (nat_lit 8858439696) (nat_lit 67) (.node (.node (.node .leaf
  (nat_lit 8858501120) (nat_lit 35) .leaf) (nat_lit 8858501136) (nat_lit 35) (.node .leaf (nat_lit
  8875147264) (nat_lit 66) .leaf)) (nat_lit 8875147280) (nat_lit 67) (.node (.node .leaf (nat_lit
  8875151376) (nat_lit 67) .leaf) (nat_lit 8892973072) (nat_lit 51) (.node .leaf (nat_lit
  9126805504) (nat_lit 58) .leaf))))) (nat_lit 9126809856) (nat_lit 59) (.node (.node (.node
  (.node (.node .leaf (nat_lit 9126814208) (nat_lit 19) .leaf) (nat_lit 9126871040) (nat_lit 59)
  (.node .leaf (nat_lit 9126875392) (nat_lit 59) .leaf)) (nat_lit 9126936576) (nat_lit 35) (.node
  (.node .leaf (nat_lit 9144631296) (nat_lit 59) .leaf) (nat_lit 12884905984) (nat_lit 66) (.node
  .leaf (nat_lit 12884906000) (nat_lit 67) .leaf))) (nat_lit 12884910080) (nat_lit 26) (.node
  (.node (.node .leaf (nat_lit 12884910096) (nat_lit 27) .leaf) (nat_lit 12884910112) (nat_lit 11)
  (.node .leaf (nat_lit 12884914192) (nat_lit 27) .leaf)) (nat_lit 12884914208) (nat_lit 11)
  (.node (.node .leaf (nat_lit 12884914224) (nat_lit 11) .leaf) (nat_lit 12884971520) (nat_lit 66)
  (.node .leaf (nat_lit 12884971536) (nat_lit 67) .leaf)))) (nat_lit 12884975632) (nat_lit 27)
  (.node (.node (.node (.node .leaf (nat_lit 12884975648) (nat_lit 11) .leaf) (nat_lit
  12885037072) (nat_lit 35) (.node .leaf (nat_lit 12901679104) (nat_lit 66) .leaf)) (nat_lit
  12901679120) (nat_lit 67) (.node (.node .leaf (nat_lit 12901683200) (nat_lit 66) .leaf) (nat_lit
  12901683216) (nat_lit 67) (.node .leaf (nat_lit 12901683232) (nat_lit 11) .leaf))) (nat_lit
  12901687312) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 12901687328) (nat_lit 11) .leaf)
  (nat_lit 12901687344) (nat_lit 11) (.node .leaf (nat_lit 12901691424) (nat_lit 11) .leaf))
  (nat_lit 12901691440) (nat_lit 11) (.node (.node .leaf (nat_lit 12901744656) (nat_lit 67) .leaf)
  (nat_lit 12901748752) (nat_lit 67) .leaf))))) (nat_lit 12901748768) (nat_lit 11) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 12918456336) (nat_lit 51) .leaf) (nat_lit
  12918456352) (nat_lit 11) (.node .leaf (nat_lit 12918460432) (nat_lit 51) .leaf)) (nat_lit
  12918460448) (nat_lit 11) (.node (.node .leaf (nat_lit 12918460464) (nat_lit 11) .leaf) (nat_lit
  12918464544) (nat_lit 11) (.node .leaf (nat_lit 12918464560) (nat_lit 11) .leaf))) (nat_lit
  12918468656) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 13153337344) (nat_lit 66) .leaf)
  (nat_lit 13153337360) (nat_lit 66) (.node .leaf (nat_lit 13153341440) (nat_lit 66) .leaf))
  (nat_lit 13153341456) (nat_lit 67) (.node (.node .leaf (nat_lit 13153345536) (nat_lit 26) .leaf)
  (nat_lit 13153345552) (nat_lit 27) (.node .leaf (nat_lit 13153349904) (nat_lit 27) .leaf))))
  (nat_lit 13153349920) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 13153402880)
  (nat_lit 67) .leaf) (nat_lit 13153402896) (nat_lit 67) (.node .leaf (nat_lit 13153406976)
  (nat_lit 67) .leaf)) (nat_lit 13153406992) (nat_lit 67) (.node (.node .leaf (nat_lit
  13153411072) (nat_lit 27) .leaf) (nat_lit 13153411088) (nat_lit 27) (.node .leaf (nat_lit
  13153411104) (nat_lit 11) .leaf))) (nat_lit 13153472512) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 13153472528) (nat_lit 35) .leaf) (nat_lit 13170114560) (nat_lit 66) (.node .leaf
  (nat_lit 13170114576) (nat_lit 67) .leaf)) (nat_lit 13170118656) (nat_lit 66) (.node (.node
  .leaf (nat_lit 13170118672) (nat_lit 67) .leaf) (nat_lit 13170122768) (nat_lit 27) .leaf))))
  (nat_lit 13170122784) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit
  13170127136) (nat_lit 11) .leaf) (nat_lit 13170180096) (nat_lit 67) (.node .leaf (nat_lit
  13170180112) (nat_lit 67) .leaf)) (nat_lit 13170184192) (nat_lit 67) (.node (.node .leaf
  (nat_lit 13170184208) (nat_lit 67) .leaf) (nat_lit 13170184224) (nat_lit 11) (.node .leaf
  (nat_lit 13170188304) (nat_lit 27) .leaf))) (nat_lit 13170188320) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 13186891792) (nat_lit 51) .leaf) (nat_lit 13186895888) (nat_lit 51) (.node
  .leaf (nat_lit 13186895904) (nat_lit 11) .leaf)) (nat_lit 13186900000) (nat_lit 11) (.node
  (.node .leaf (nat_lit 13421776896) (nat_lit 58) .leaf) (nat_lit 13421776912) (nat_lit 59) (.node
  .leaf (nat_lit 13421781248) (nat_lit 27) .leaf)))) (nat_lit 13421781264) (nat_lit 27) (.node
  (.node (.node (.node .leaf (nat_lit 13421785616) (nat_lit 19) .leaf) (nat_lit 13421842432)
  (nat_lit 59) (.node .leaf (nat_lit 13421842448) (nat_lit 59) .leaf)) (nat_lit 13421846784)
  (nat_lit 27) (.node (.node .leaf (nat_lit 13421846800) (nat_lit 27) .leaf) (nat_lit 13421907968)
  (nat_lit 35) (.node .leaf (nat_lit 13421907984) (nat_lit 35) .leaf))) (nat_lit 13438554112)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 13438554128) (nat_lit 59) .leaf) (nat_lit
  13438558480) (nat_lit 27) (.node .leaf (nat_lit 13438619648) (nat_lit 59) .leaf)) (nat_lit
  13438619664) (nat_lit 59) (.node (.node .leaf (nat_lit 13438624016) (nat_lit 27) .leaf) (nat_lit
  13456379920) (nat_lit 51) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ46 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724781056)
  (nat_lit 48) .leaf) (nat_lit 309485009821345068724781072) (nat_lit 49) (.node .leaf (nat_lit
  309485009821345068724781088) (nat_lit 49) .leaf)) (nat_lit 309485009821345068724781104) (nat_lit
  49) (.node (.node .leaf (nat_lit 309485009821345068724785168) (nat_lit 50) .leaf) (nat_lit
  309485009821345068724785184) (nat_lit 50) (.node .leaf (nat_lit 309485009821345068724785200)
  (nat_lit 50) .leaf))) (nat_lit 309485009821345068724785408) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 309485009821345068724785424) (nat_lit 50) .leaf) (nat_lit
  309485009821345068724789280) (nat_lit 50) (.node .leaf (nat_lit 309485009821345068724789296)
  (nat_lit 50) .leaf)) (nat_lit 309485009821345068724789520) (nat_lit 50) (.node (.node .leaf
  (nat_lit 309485009821345068724789536) (nat_lit 50) .leaf) (nat_lit 309485009821345068724789776)
  (nat_lit 50) .leaf))) (nat_lit 309485009821345068724846592) (nat_lit 49) (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345068724846608) (nat_lit 49) .leaf) (nat_lit
  309485009821345068724846624) (nat_lit 50) (.node .leaf (nat_lit 309485009821345068724846640)
  (nat_lit 50) .leaf)) (nat_lit 309485009821345068724912128) (nat_lit 49) (.node (.node .leaf
  (nat_lit 309485009821345068724912144) (nat_lit 50) .leaf) (nat_lit 309485009821345068724912160)
  (nat_lit 50) (.node .leaf (nat_lit 309485009821345068741558288) (nat_lit 50) .leaf))) (nat_lit
  309485009821345068741558304) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  309485009821345068741558320) (nat_lit 50) .leaf) (nat_lit 309485009821345068741562416) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345068742606864) (nat_lit 50) .leaf)) (nat_lit
  309485009821345068993216768) (nat_lit 50) (.node (.node .leaf (nat_lit
  309485009821345068993221120) (nat_lit 50) .leaf) (nat_lit 309485009821345068993282048) (nat_lit
  50) .leaf)))) (nat_lit 309485009821345068993282304) (nat_lit 50) (.node (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345068993347584) (nat_lit 50) .leaf) (nat_lit
  309485009821345068994265088) (nat_lit 50) (.node .leaf (nat_lit 309485009821345073019752464)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073019752480) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073019752496) (nat_lit 51) .leaf) (nat_lit 309485009821345073019756576)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073019756592) (nat_lit 51) .leaf))) (nat_lit
  309485009821345073019756816) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345073019756832) (nat_lit 51) .leaf) (nat_lit 309485009821345073019813904) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345073019813920) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073019813936) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345073019818000) (nat_lit 51) .leaf) (nat_lit 309485009821345073019818016) (nat_lit
  51) .leaf))) (nat_lit 309485009821345073019818032) (nat_lit 51) (.node (.node (.node (.node
  .leaf (nat_lit 309485009821345073019879440) (nat_lit 51) .leaf) (nat_lit
  309485009821345073019879456) (nat_lit 51) (.node .leaf (nat_lit 309485009821345073036525584)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073036525600) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073036525616) (nat_lit 51) .leaf) (nat_lit 309485009821345073036529696)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073036529712) (nat_lit 51) .leaf))) (nat_lit
  309485009821345073036533808) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345073053302816) (nat_lit 51) .leaf) (nat_lit 309485009821345073053302832) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073053306928) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073054351392) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345073288188176) (nat_lit 51) .leaf) (nat_lit 309485009821345073288192528) (nat_lit
  51) .leaf))))) (nat_lit 309485009821345073288249344) (nat_lit 51) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 309485009821345073288249360) (nat_lit 51) .leaf) (nat_lit
  309485009821345073288253696) (nat_lit 51) (.node .leaf (nat_lit 309485009821345073288253712)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073288314880) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073288314896) (nat_lit 51) .leaf) (nat_lit 309485009821345073306009616)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073556689408) (nat_lit 51) .leaf))) (nat_lit
  309485009821345073556750592) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345073557733632) (nat_lit 51) .leaf) (nat_lit 309485009821345077314728224) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077314728240) (nat_lit 51) .leaf)) (nat_lit
  309485009821345077314789408) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345077314789424) (nat_lit 51) .leaf) (nat_lit 309485009821345077314850848) (nat_lit
  51) .leaf))) (nat_lit 309485009821345077331501088) (nat_lit 51) (.node (.node (.node (.node
  .leaf (nat_lit 309485009821345077331501104) (nat_lit 51) .leaf) (nat_lit
  309485009821345077331505456) (nat_lit 51) (.node .leaf (nat_lit 309485009821345077331562528)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345077331562544) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345077348274208) (nat_lit 51) .leaf) (nat_lit 309485009821345077348274224)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345077348278320) (nat_lit 51) .leaf))) (nat_lit
  309485009821345077583163936) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345077583225104) (nat_lit 51) .leaf) (nat_lit 309485009821345077583225120) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077583286288) (nat_lit 51) .leaf)) (nat_lit
  309485009821345077583286304) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345077599936800) (nat_lit 51) .leaf) (nat_lit 309485009821345077599997968) (nat_lit
  51) .leaf)))) (nat_lit 309485009821345077599997984) (nat_lit 51) (.node (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345077600002336) (nat_lit 51) .leaf) (nat_lit
  309485009821345077617758240) (nat_lit 51) (.node .leaf (nat_lit 309485009821345077851660816)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345077851721984) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345077851722000) (nat_lit 51) .leaf) (nat_lit 309485009821345077869482256)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345081894973728) (nat_lit 51) .leaf))) (nat_lit
  309485009821345081894973744) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345081895034912) (nat_lit 51) .leaf) (nat_lit 309485009821345081911685424) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345081911746592) (nat_lit 51) .leaf)) (nat_lit
  309485009821345081911746608) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345082163409440) (nat_lit 51) .leaf) (nat_lit 309485009821345082163470608) (nat_lit
  51) .leaf))) (nat_lit 309485009821345082163470624) (nat_lit 51) (.node (.node (.node (.node
  .leaf (nat_lit 309485009821345082181230880) (nat_lit 51) .leaf) (nat_lit
  618970019642690137449627680) (nat_lit 49) (.node .leaf (nat_lit 618970019642690141744603440)
  (nat_lit 51) .leaf)) (nat_lit 618970019642690141744664624) (nat_lit 51) (.node (.node .leaf
  (nat_lit 618970019642690141761315120) (nat_lit 51) .leaf) (nat_lit 618970019642690141761376304)
  (nat_lit 51) .leaf)) (nat_lit 618970019642690142013039136) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 618970019642690142013100320) (nat_lit 51) .leaf) (nat_lit
  618970019642690142030860576) (nat_lit 51) (.node .leaf (nat_lit 618970019642690146324848944)
  (nat_lit 51) .leaf)) (nat_lit 618970019642690146342609200) (nat_lit 51) (.node (.node .leaf
  (nat_lit 618970019642690146594333216) (nat_lit 51) .leaf) (nat_lit 618970019642690150906081840)
  (nat_lit 51) .leaf))))))
theorem hP46 : tP46.all (stepPk (nat_lit 9838263505978427528) (nat_lit 1023) As46 tP46) = true :=
  by decide +kernel
theorem hQ46 : tQ46.all (stepQk (nat_lit 9838263505978427528) (nat_lit 143165576) (nat_lit 64)
  Et46 tP46 tQ46) = true :=
  by decide +kernel
theorem class46 : PoleClass 3 6 A46 E46 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V46 (nat_lit 64) tP46 tQ46 p l :=
  poleClass_of_checks F46 (As := As46) (nz := (nat_lit 1023)) (Es := Es46)
    (Et := Et46) (C := C46) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP46 hQ46 (by decide +kernel)
theorem codes46 : codesOk 3 6 (nat_lit 58) A46 E46 tE46 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 46. -/
def tL46 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) (.node .leaf (nat_lit 1118483) (nat_lit 2) .leaf)) (nat_lit 1118497)
  (nat_lit 2) (.node (.node .leaf (nat_lit 1118498) (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit
  2) (.node .leaf (nat_lit 1118737) (nat_lit 1) .leaf))) (nat_lit 1118738) (nat_lit 1) (.node
  (.node (.node .leaf (nat_lit 1118753) (nat_lit 1) .leaf) (nat_lit 1118993) (nat_lit 1) (.node
  .leaf (nat_lit 1119009) (nat_lit 1) .leaf)) (nat_lit 1122577) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1122578) (nat_lit 1) .leaf) (nat_lit 1122593) (nat_lit 1) .leaf))) (nat_lit 1122833)
  (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 1122849) (nat_lit 1) .leaf) (nat_lit
  1123089) (nat_lit 1) (.node .leaf (nat_lit 1126673) (nat_lit 1) .leaf)) (nat_lit 2167057)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2167058) (nat_lit 0) .leaf) (nat_lit 2167073) (nat_lit
  0) .leaf)) (nat_lit 2167313) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2167329) (nat_lit
  0) .leaf) (nat_lit 2171153) (nat_lit 0) (.node .leaf (nat_lit 2171409) (nat_lit 0) .leaf))
  (nat_lit 17895697) (nat_lit 3) (.node (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf)
  (nat_lit 17895713) (nat_lit 3) .leaf)))) (nat_lit 17895714) (nat_lit 2) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17895729) (nat_lit 2) .leaf) (nat_lit 17895953) (nat_lit 3) (.node
  .leaf (nat_lit 17895969) (nat_lit 2) .leaf)) (nat_lit 17896209) (nat_lit 2) (.node (.node .leaf
  (nat_lit 17896225) (nat_lit 1) .leaf) (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit
  17899809) (nat_lit 2) .leaf))) (nat_lit 17900049) (nat_lit 1) (.node (.node (.node .leaf
  (nat_lit 17900065) (nat_lit 1) .leaf) (nat_lit 17900305) (nat_lit 1) (.node .leaf (nat_lit
  18944273) (nat_lit 3) .leaf)) (nat_lit 18944289) (nat_lit 2) (.node (.node .leaf (nat_lit
  18944529) (nat_lit 1) .leaf) (nat_lit 18944545) (nat_lit 1) .leaf))) (nat_lit 18948369) (nat_lit
  1) (.node (.node (.node (.node .leaf (nat_lit 18948625) (nat_lit 1) .leaf) (nat_lit 34672913)
  (nat_lit 3) (.node .leaf (nat_lit 34673169) (nat_lit 3) .leaf)) (nat_lit 34673185) (nat_lit 3)
  (.node (.node .leaf (nat_lit 34673425) (nat_lit 3) .leaf) (nat_lit 34677009) (nat_lit 3) .leaf))
  (nat_lit 34677025) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34677265) (nat_lit 3) .leaf)
  (nat_lit 35721489) (nat_lit 3) (.node .leaf (nat_lit 35721505) (nat_lit 3) .leaf)) (nat_lit
  35721745) (nat_lit 3) (.node (.node .leaf (nat_lit 35725585) (nat_lit 3) .leaf) (nat_lit
  35725841) (nat_lit 1) .leaf)))))
theorem labs46 : tL46.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V46 (nat_lit 64) tP46 tQ46 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 46 with their checks. -/
noncomputable def cert46 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 58), A46, E46, tE46, tL46, _, class46, codes46, labs46⟩

/-- The orders for the states without numerators. -/
def tP47 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2) .leaf))
  (nat_lit 33) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit
  257) (nat_lit 2) .leaf) (nat_lit 512) (nat_lit 17) (.node .leaf (nat_lit 513) (nat_lit 18)
  .leaf))) (nat_lit 4096) (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 4097) (nat_lit
  2) .leaf) (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4113) (nat_lit 3) (.node .leaf (nat_lit
  4129) (nat_lit 11) .leaf)) (nat_lit 4130) (nat_lit 3) (.node (.node .leaf (nat_lit 4352)
  (nat_lit 18) .leaf) (nat_lit 4353) (nat_lit 3) (.node .leaf (nat_lit 4608) (nat_lit 18)
  .leaf)))) (nat_lit 4609) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 4610)
  (nat_lit 3) .leaf) (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8193) (nat_lit 26) (.node .leaf
  (nat_lit 8194) (nat_lit 2) .leaf)) (nat_lit 8208) (nat_lit 26) (.node (.node .leaf (nat_lit
  8209) (nat_lit 27) .leaf) (nat_lit 8210) (nat_lit 3) (.node .leaf (nat_lit 8225) (nat_lit 11)
  .leaf))) (nat_lit 8226) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 8448) (nat_lit
  26) .leaf) (nat_lit 8449) (nat_lit 27) .leaf) (nat_lit 8450) (nat_lit 3) (.node .leaf (nat_lit
  8705) (nat_lit 19) .leaf)) (nat_lit 8706) (nat_lit 3) (.node (.node .leaf (nat_lit 65536)
  (nat_lit 33) .leaf) (nat_lit 65552) (nat_lit 10) (.node .leaf (nat_lit 65568) (nat_lit 10)
  .leaf))))) (nat_lit 69632) (nat_lit 26) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  69648) (nat_lit 11) .leaf) (nat_lit 69664) (nat_lit 11) .leaf) (nat_lit 131072) (nat_lit 33)
  (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf)) (nat_lit 16777216) (nat_lit 49) (.node (.node
  .leaf (nat_lit 16777472) (nat_lit 18) .leaf) (nat_lit 268435456) (nat_lit 57) (.node .leaf
  (nat_lit 268435712) (nat_lit 18) .leaf))) (nat_lit 268439552) (nat_lit 26) (.node (.node (.node
  (.node .leaf (nat_lit 268439808) (nat_lit 19) .leaf) (nat_lit 268440064) (nat_lit 19) .leaf)
  (nat_lit 268443648) (nat_lit 26) (.node .leaf (nat_lit 268443904) (nat_lit 27) .leaf)) (nat_lit
  268443905) (nat_lit 27) (.node (.node .leaf (nat_lit 268444161) (nat_lit 19) .leaf) (nat_lit
  268444162) (nat_lit 3) (.node .leaf (nat_lit 285212672) (nat_lit 50) .leaf)))) (nat_lit
  285212928) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 281474976710656)
  (nat_lit 97) .leaf) (nat_lit 281474976776192) (nat_lit 34) .leaf) (nat_lit 281474976841728)
  (nat_lit 34) (.node .leaf (nat_lit 281474993487872) (nat_lit 50) .leaf)) (nat_lit
  4503599627370496) (nat_lit 105) (.node (.node .leaf (nat_lit 4503599627374592) (nat_lit 26)
  .leaf) (nat_lit 4503599627378688) (nat_lit 26) (.node .leaf (nat_lit 4503599627436032) (nat_lit
  34) .leaf))) (nat_lit 4503599627440128) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  4503599627501568) (nat_lit 34) .leaf) (nat_lit 4503599895805952) (nat_lit 58) .leaf) (nat_lit
  4503599895810048) (nat_lit 27) (.node .leaf (nat_lit 4503599895814144) (nat_lit 27) .leaf))
  (nat_lit 4785074604081152) (nat_lit 98) (.node (.node .leaf (nat_lit 4785074604146688) (nat_lit
  35) .leaf) (nat_lit 4785074604212224) (nat_lit 35) (.node .leaf (nat_lit 4785074889293824)
  (nat_lit 51) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ47 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267521536)
  (nat_lit 56) .leaf) (nat_lit 83076749736557242056487941267521792) (nat_lit 57) (.node .leaf
  (nat_lit 83076749736557242056487941267525632) (nat_lit 57) .leaf)) (nat_lit
  83076749736557242056487941267525633) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242056487941267525888) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267525889) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941267529728) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267529729) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267529745) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267529985) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941267587072) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487941267591168) (nat_lit 57) .leaf))) (nat_lit
  83076749736557242056487941267591184) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267591185) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267595264) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267595280) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941267595281) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941267595298) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941267652608) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  83076749736557242056487941267652624) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267656704) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056487941267656720) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941284298752) (nat_lit 57) .leaf) (nat_lit
  83076749736557242056487941284299008) (nat_lit 58) .leaf)))) (nat_lit
  83076749736557242056487941535961088) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 83076749736557242056487941535961344) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941535965184) (nat_lit 58) (.node .leaf (nat_lit
  83076749736557242056487941535965440) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242056487941535965441) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242056487941535965698) (nat_lit 59) .leaf) (nat_lit
  83076749736557242056487941552738304) (nat_lit 58) .leaf)) (nat_lit
  83076749736557242056487941552738560) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242056769416244297728) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769416244363264) (nat_lit 58) .leaf) (nat_lit
  83076749736557242056769416261074944) (nat_lit 58) (.node (.node .leaf (nat_lit
  83076749736557242060991540894961664) (nat_lit 58) .leaf) (nat_lit
  83076749736557242060991540894965760) (nat_lit 59) .leaf))) (nat_lit
  83076749736557242060991540895027200) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  83076749736557242060991541163335680) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991541163397120) (nat_lit 59) .leaf) (nat_lit
  83076749736557242060991541163401216) (nat_lit 59) (.node (.node .leaf (nat_lit
  83076749736557242061273015871672320) (nat_lit 59) .leaf) (nat_lit
  83076749736557242061273015871733760) (nat_lit 59) .leaf)) (nat_lit
  83076749736557242061273015871737856) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  83076749736557242061273016156884992) (nat_lit 59) .leaf) (nat_lit
  166153499473114484112975882535116801) (nat_lit 58) .leaf) (nat_lit
  166153499473114484112975882535182353) (nat_lit 59) (.node (.node .leaf (nat_lit
  166153499473114484112975882820329729) (nat_lit 59) .leaf) (nat_lit
  166153499473114484117760957424476160) (nat_lit 59) .leaf)))))
theorem hP47 : tP47.all (stepPk (nat_lit 165058671904717369986549896) (nat_lit 32767) As47 tP47) =
  true :=
  by decide +kernel
theorem hQ47 : tQ47.all (stepQk (nat_lit 165058671904717369986549896) (nat_lit 2290649224)
  (nat_lit 88) Et47 tP47 tQ47) = true :=
  by decide +kernel
theorem class47 : PoleClass 3 7 A47 E47 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V47 (nat_lit 88) tP47 tQ47 p l
  :=
  poleClass_of_checks F47 (As := As47) (nz := (nat_lit 32767)) (Es := Es47)
    (Et := Et47) (C := C47) (mk := (nat_lit
      1673466875233690739942673957014415002713547087811658213636441105400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP47 hQ47 (by decide +kernel)
theorem codes47 : codesOk 3 7 (nat_lit 77) A47 E47 tE47 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 47. -/
def tL47 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 3) (.node .leaf (nat_lit 17895713) (nat_lit 3) .leaf)) (nat_lit 17895953)
  (nat_lit 3) (.node (.node .leaf (nat_lit 17899793) (nat_lit 3) .leaf) (nat_lit 17961233)
  (nat_lit 2) .leaf)) (nat_lit 18944273) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34672913)
  (nat_lit 0) .leaf) (nat_lit 34672929) (nat_lit 2) .leaf) (nat_lit 34677009) (nat_lit 2) (.node
  (.node .leaf (nat_lit 34738449) (nat_lit 1) .leaf) (nat_lit 286331153) (nat_lit 3) .leaf)))
  (nat_lit 286331154) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 286331169) (nat_lit
  3) .leaf) (nat_lit 286331409) (nat_lit 3) (.node .leaf (nat_lit 286335249) (nat_lit 3) .leaf))
  (nat_lit 286396689) (nat_lit 2) (.node (.node .leaf (nat_lit 303108369) (nat_lit 1) .leaf)
  (nat_lit 303108385) (nat_lit 3) .leaf)) (nat_lit 303112465) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 303173905) (nat_lit 2) .leaf) (nat_lit 571543825) (nat_lit 3) .leaf) (nat_lit
  571543841) (nat_lit 3) (.node (.node .leaf (nat_lit 571547921) (nat_lit 3) .leaf) (nat_lit
  571609361) (nat_lit 2) .leaf))))
theorem labs47 : tL47.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V47 (nat_lit 88) tP47 tQ47 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 47 with their checks. -/
noncomputable def cert47 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 77), A47, E47, tE47, tL47, _, class47, codes47, labs47⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
