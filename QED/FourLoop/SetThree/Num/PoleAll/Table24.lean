/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone22

/-!
# Classes of faces: tables of the pole orders

For the classes 55 to 55 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP55 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17)
  (nat_lit 2) (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10)
  .leaf)) (nat_lit 48) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 49) (nat_lit 10) .leaf)
  (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 512) (nat_lit 17) (.node (.node .leaf (nat_lit 4096)
  (nat_lit 25) .leaf) (nat_lit 8192) (nat_lit 25) .leaf))) (nat_lit 65536) (nat_lit 33) (.node
  (.node (.node (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf) (nat_lit 65568) (nat_lit 10)
  (.node .leaf (nat_lit 65569) (nat_lit 10) .leaf)) (nat_lit 65584) (nat_lit 10) (.node (.node
  .leaf (nat_lit 65585) (nat_lit 10) .leaf) (nat_lit 65792) (nat_lit 18) .leaf)) (nat_lit 66048)
  (nat_lit 18) (.node (.node (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 73728)
  (nat_lit 26) .leaf) (nat_lit 131072) (nat_lit 33) (.node (.node .leaf (nat_lit 131088) (nat_lit
  34) .leaf) (nat_lit 131104) (nat_lit 10) .leaf)))) (nat_lit 131120) (nat_lit 10) (.node (.node
  (.node (.node (.node .leaf (nat_lit 131121) (nat_lit 10) .leaf) (nat_lit 131328) (nat_lit 34)
  (.node .leaf (nat_lit 131344) (nat_lit 34) .leaf)) (nat_lit 131584) (nat_lit 18) (.node (.node
  .leaf (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit 135184) (nat_lit 34) .leaf)) (nat_lit
  139264) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 196624) (nat_lit 34) .leaf) (nat_lit
  196640) (nat_lit 10) .leaf) (nat_lit 196656) (nat_lit 10) (.node (.node .leaf (nat_lit 196880)
  (nat_lit 34) .leaf) (nat_lit 196896) (nat_lit 10) .leaf))) (nat_lit 197136) (nat_lit 18) (.node
  (.node (.node (.node .leaf (nat_lit 200720) (nat_lit 34) .leaf) (nat_lit 200736) (nat_lit 10)
  .leaf) (nat_lit 200976) (nat_lit 34) (.node (.node .leaf (nat_lit 200992) (nat_lit 10) .leaf)
  (nat_lit 204816) (nat_lit 26) .leaf)) (nat_lit 1048576) (nat_lit 41) (.node (.node (.node .leaf
  (nat_lit 1048577) (nat_lit 2) .leaf) (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit 2097153)
  (nat_lit 42) (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 268435456)
  (nat_lit 57) .leaf))))) (nat_lit 4294967296) (nat_lit 65) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 4294967312) (nat_lit 10) .leaf) (nat_lit 4294967328) (nat_lit 10) (.node
  .leaf (nat_lit 4294967344) (nat_lit 10) .leaf)) (nat_lit 4294967345) (nat_lit 10) (.node (.node
  .leaf (nat_lit 4295032880) (nat_lit 10) .leaf) (nat_lit 4311744512) (nat_lit 50) .leaf))
  (nat_lit 4563402752) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 8589934608) (nat_lit 66)
  .leaf) (nat_lit 8589934624) (nat_lit 10) .leaf) (nat_lit 8589934640) (nat_lit 10) (.node (.node
  .leaf (nat_lit 8606711824) (nat_lit 66) .leaf) (nat_lit 8858370064) (nat_lit 66) .leaf)))
  (nat_lit 68719476736) (nat_lit 73) (.node (.node (.node (.node .leaf (nat_lit 68719476992)
  (nat_lit 18) .leaf) (nat_lit 68719477248) (nat_lit 18) .leaf) (nat_lit 68719542784) (nat_lit 18)
  (.node (.node .leaf (nat_lit 68720525312) (nat_lit 42) .leaf) (nat_lit 68721573888) (nat_lit 42)
  .leaf)) (nat_lit 68721573889) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 68736253952)
  (nat_lit 50) .leaf) (nat_lit 137438953728) (nat_lit 74) .leaf) (nat_lit 137438953984) (nat_lit
  18) (.node (.node .leaf (nat_lit 137440002048) (nat_lit 74) .leaf) (nat_lit 137440002304)
  (nat_lit 74) .leaf)))) (nat_lit 137441050624) (nat_lit 42) (.node (.node (.node (.node (.node
  .leaf (nat_lit 137455730688) (nat_lit 74) .leaf) (nat_lit 1099511627776) (nat_lit 81) (.node
  .leaf (nat_lit 1099511631872) (nat_lit 26) .leaf)) (nat_lit 1099511635968) (nat_lit 26) (.node
  (.node .leaf (nat_lit 1099511701504) (nat_lit 26) .leaf) (nat_lit 1099512676352) (nat_lit 42)
  .leaf)) (nat_lit 1099513724928) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 1099513724929)
  (nat_lit 42) .leaf) (nat_lit 1099780063232) (nat_lit 58) .leaf) (nat_lit 2199023259648) (nat_lit
  82) (.node (.node .leaf (nat_lit 2199023263744) (nat_lit 26) .leaf) (nat_lit 2199024304128)
  (nat_lit 82) .leaf))) (nat_lit 2199024308224) (nat_lit 82) (.node (.node (.node (.node .leaf
  (nat_lit 2199025352704) (nat_lit 42) .leaf) (nat_lit 2199291691008) (nat_lit 82) .leaf) (nat_lit
  17592186044416) (nat_lit 89) (.node (.node .leaf (nat_lit 17592186044432) (nat_lit 10) .leaf)
  (nat_lit 17592186044448) (nat_lit 10) .leaf)) (nat_lit 17592186044449) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 17592186044464) (nat_lit 10) .leaf) (nat_lit 17592186044465)
  (nat_lit 10) .leaf) (nat_lit 17592186109952) (nat_lit 34) (.node (.node .leaf (nat_lit
  17592186109968) (nat_lit 11) .leaf) (nat_lit 17592186109984) (nat_lit 11) .leaf)))))) (nat_lit
  17592186109985) (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17592186110000) (nat_lit 11) .leaf) (nat_lit 17592186110001) (nat_lit 11) (.node .leaf (nat_lit
  17592186175488) (nat_lit 34) .leaf)) (nat_lit 17592186175504) (nat_lit 35) (.node (.node .leaf
  (nat_lit 17592186175520) (nat_lit 11) .leaf) (nat_lit 17592186175536) (nat_lit 11) .leaf))
  (nat_lit 17592186175537) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 17592186175744)
  (nat_lit 34) .leaf) (nat_lit 17592186175760) (nat_lit 35) .leaf) (nat_lit 17592186179584)
  (nat_lit 34) (.node (.node .leaf (nat_lit 17592186179600) (nat_lit 35) .leaf) (nat_lit
  17592186241040) (nat_lit 35) .leaf))) (nat_lit 17592186241056) (nat_lit 11) (.node (.node (.node
  (.node .leaf (nat_lit 17592186241072) (nat_lit 11) .leaf) (nat_lit 17592186241296) (nat_lit 35)
  .leaf) (nat_lit 17592186241312) (nat_lit 11) (.node (.node .leaf (nat_lit 17592186241552)
  (nat_lit 19) .leaf) (nat_lit 17592186245136) (nat_lit 35) .leaf)) (nat_lit 17592186245152)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 17592186245392) (nat_lit 35) .leaf) (nat_lit
  17592186245408) (nat_lit 11) .leaf) (nat_lit 17592186249232) (nat_lit 27) (.node (.node .leaf
  (nat_lit 17592187092992) (nat_lit 42) .leaf) (nat_lit 17592187093009) (nat_lit 3) .leaf))))
  (nat_lit 17592188141568) (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit
  17592188141569) (nat_lit 42) .leaf) (nat_lit 17596481011712) (nat_lit 66) (.node .leaf (nat_lit
  17596481011728) (nat_lit 11) .leaf)) (nat_lit 17596481011744) (nat_lit 11) (.node (.node .leaf
  (nat_lit 17596481011760) (nat_lit 11) .leaf) (nat_lit 17596481011761) (nat_lit 11) .leaf))
  (nat_lit 17596481077280) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 17596481077296)
  (nat_lit 11) .leaf) (nat_lit 17596481142832) (nat_lit 11) .leaf) (nat_lit 17600775979024)
  (nat_lit 67) (.node (.node .leaf (nat_lit 17600775979040) (nat_lit 11) .leaf) (nat_lit
  17600775979056) (nat_lit 11) .leaf))) (nat_lit 17600776044592) (nat_lit 11) (.node (.node (.node
  (.node .leaf (nat_lit 17600792756240) (nat_lit 67) .leaf) (nat_lit 17601044414480) (nat_lit 67)
  .leaf) (nat_lit 17660905521152) (nat_lit 74) (.node (.node .leaf (nat_lit 17660905586944)
  (nat_lit 19) .leaf) (nat_lit 17660905652736) (nat_lit 19) .leaf)) (nat_lit 17660906569728)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 17660907618304) (nat_lit 43) .leaf) (nat_lit
  17660907618305) (nat_lit 43) .leaf) (nat_lit 17665217265664) (nat_lit 51) (.node (.node .leaf
  (nat_lit 17729624998144) (nat_lit 74) .leaf) (nat_lit 17729625063936) (nat_lit 19) .leaf)))))
  (nat_lit 17729626046464) (nat_lit 75) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17729626046720) (nat_lit 75) .leaf) (nat_lit 17729627095040) (nat_lit 43) (.node .leaf (nat_lit
  17729641775104) (nat_lit 74) .leaf)) (nat_lit 18691697672192) (nat_lit 82) (.node (.node .leaf
  (nat_lit 18691697741824) (nat_lit 27) .leaf) (nat_lit 18691697811456) (nat_lit 27) .leaf))
  (nat_lit 18691698720768) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 18691699769344)
  (nat_lit 43) .leaf) (nat_lit 18691699769345) (nat_lit 43) .leaf) (nat_lit 18696261074944)
  (nat_lit 59) (.node (.node .leaf (nat_lit 18760419246080) (nat_lit 43) .leaf) (nat_lit
  19791209304064) (nat_lit 82) .leaf))) (nat_lit 19791209373696) (nat_lit 27) (.node (.node (.node
  (.node .leaf (nat_lit 19791210348544) (nat_lit 83) .leaf) (nat_lit 19791210352640) (nat_lit 83)
  .leaf) (nat_lit 19791211397120) (nat_lit 43) (.node (.node .leaf (nat_lit 19791477735424)
  (nat_lit 82) .leaf) (nat_lit 35184372088832) (nat_lit 89) .leaf)) (nat_lit 35184372088848)
  (nat_lit 90) (.node (.node (.node .leaf (nat_lit 35184372088864) (nat_lit 10) .leaf) (nat_lit
  35184372154368) (nat_lit 90) .leaf) (nat_lit 35184372154384) (nat_lit 91) (.node (.node .leaf
  (nat_lit 35184372154400) (nat_lit 11) .leaf) (nat_lit 35184372154417) (nat_lit 11) .leaf))))
  (nat_lit 35184372219904) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit
  35184372219920) (nat_lit 35) .leaf) (nat_lit 35184372219936) (nat_lit 11) (.node .leaf (nat_lit
  35184372219952) (nat_lit 11) .leaf)) (nat_lit 35184372219953) (nat_lit 11) (.node (.node .leaf
  (nat_lit 35184372285456) (nat_lit 35) .leaf) (nat_lit 35184372285472) (nat_lit 11) .leaf))
  (nat_lit 35184372285488) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 35184372285712)
  (nat_lit 35) .leaf) (nat_lit 35184372285728) (nat_lit 11) .leaf) (nat_lit 35184372289552)
  (nat_lit 35) (.node (.node .leaf (nat_lit 35184372289568) (nat_lit 11) .leaf) (nat_lit
  35184372289808) (nat_lit 35) .leaf))) (nat_lit 35184372289824) (nat_lit 11) (.node (.node (.node
  (.node .leaf (nat_lit 35184373137408) (nat_lit 90) .leaf) (nat_lit 35184373137424) (nat_lit 90)
  .leaf) (nat_lit 35184373137441) (nat_lit 11) (.node (.node .leaf (nat_lit 35184373202944)
  (nat_lit 90) .leaf) (nat_lit 35184373202960) (nat_lit 91) .leaf)) (nat_lit 35184373202977)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 35184374186001) (nat_lit 43) .leaf) (nat_lit
  35188667056128) (nat_lit 90) .leaf) (nat_lit 35188667056144) (nat_lit 91) (.node (.node .leaf
  (nat_lit 35188667056160) (nat_lit 11) .leaf) (nat_lit 35188667056177) (nat_lit 11) .leaf)))))))
  (nat_lit 35188667121680) (nat_lit 91) (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 35188667121696) (nat_lit 11) .leaf) (nat_lit 35188667121712) (nat_lit 11) (.node
  .leaf (nat_lit 35188667187232) (nat_lit 11) .leaf)) (nat_lit 35188667187248) (nat_lit 11) (.node
  (.node .leaf (nat_lit 35188667252784) (nat_lit 11) .leaf) (nat_lit 35192962023440) (nat_lit 67)
  .leaf)) (nat_lit 35192962023456) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  35192962023472) (nat_lit 11) .leaf) (nat_lit 35192962088992) (nat_lit 11) .leaf) (nat_lit
  35192962089008) (nat_lit 11) (.node (.node .leaf (nat_lit 35192962154544) (nat_lit 11) .leaf)
  (nat_lit 35253091565568) (nat_lit 90) .leaf))) (nat_lit 35253091565584) (nat_lit 90) (.node
  (.node (.node (.node .leaf (nat_lit 35253091631104) (nat_lit 90) .leaf) (nat_lit 35253091631120)
  (nat_lit 91) .leaf) (nat_lit 35253091696896) (nat_lit 35) (.node (.node .leaf (nat_lit
  35253091696912) (nat_lit 35) .leaf) (nat_lit 35253091762704) (nat_lit 19) .leaf)) (nat_lit
  35253092614144) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 35253092614160) (nat_lit 91)
  .leaf) (nat_lit 35253092679680) (nat_lit 91) .leaf) (nat_lit 35253092679696) (nat_lit 91) (.node
  (.node .leaf (nat_lit 35253093662720) (nat_lit 43) .leaf) (nat_lit 35253093662737) (nat_lit 43)
  .leaf)))) (nat_lit 35257386532864) (nat_lit 90) (.node (.node (.node (.node (.node .leaf
  (nat_lit 35257386532880) (nat_lit 91) .leaf) (nat_lit 35257386598416) (nat_lit 91) (.node .leaf
  (nat_lit 35261698277392) (nat_lit 67) .leaf)) (nat_lit 35321811042304) (nat_lit 74) (.node
  (.node .leaf (nat_lit 35321811108096) (nat_lit 75) .leaf) (nat_lit 35321811173888) (nat_lit 19)
  .leaf)) (nat_lit 35321812090880) (nat_lit 75) (.node (.node (.node .leaf (nat_lit
  35321812156672) (nat_lit 75) .leaf) (nat_lit 35321813139456) (nat_lit 43) .leaf) (nat_lit
  35326122786816) (nat_lit 75) (.node (.node .leaf (nat_lit 36283883716608) (nat_lit 90) .leaf)
  (nat_lit 36283883716624) (nat_lit 90) .leaf))) (nat_lit 36283883782144) (nat_lit 90) (.node
  (.node (.node (.node .leaf (nat_lit 36283883782160) (nat_lit 91) .leaf) (nat_lit 36283883851776)
  (nat_lit 35) .leaf) (nat_lit 36283883851792) (nat_lit 35) (.node (.node .leaf (nat_lit
  36283883921424) (nat_lit 27) .leaf) (nat_lit 36283884765184) (nat_lit 91) .leaf)) (nat_lit
  36283884765200) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 36283884830720) (nat_lit 91)
  .leaf) (nat_lit 36283884830736) (nat_lit 91) .leaf) (nat_lit 36283885813760) (nat_lit 43) (.node
  (.node .leaf (nat_lit 36283885813777) (nat_lit 43) .leaf) (nat_lit 36288178683904) (nat_lit 90)
  .leaf))))) (nat_lit 36288178683920) (nat_lit 91) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 36288178749456) (nat_lit 91) .leaf) (nat_lit 36292742086672) (nat_lit 67) (.node .leaf
  (nat_lit 36352604241920) (nat_lit 91) .leaf)) (nat_lit 36352604307456) (nat_lit 91) (.node
  (.node .leaf (nat_lit 36352605290496) (nat_lit 43) .leaf) (nat_lit 36421324767232) (nat_lit 43)
  .leaf)) (nat_lit 37383395344384) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  37383395414016) (nat_lit 83) .leaf) (nat_lit 37383395483648) (nat_lit 27) .leaf) (nat_lit
  37383396392960) (nat_lit 83) (.node (.node .leaf (nat_lit 37383396462592) (nat_lit 83) .leaf)
  (nat_lit 37383397441536) (nat_lit 43) .leaf))) (nat_lit 37387958747136) (nat_lit 83) (.node
  (.node (.node (.node .leaf (nat_lit 37452116918272) (nat_lit 43) .leaf) (nat_lit 52776558198784)
  (nat_lit 90) .leaf) (nat_lit 52776558198800) (nat_lit 91) (.node (.node .leaf (nat_lit
  52776558264320) (nat_lit 34) .leaf) (nat_lit 52776558264336) (nat_lit 35) .leaf)) (nat_lit
  52776558264352) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 52776558329872) (nat_lit 35)
  .leaf) (nat_lit 52776558329888) (nat_lit 11) .leaf) (nat_lit 52776558329904) (nat_lit 11) (.node
  (.node .leaf (nat_lit 52776559247376) (nat_lit 91) .leaf) (nat_lit 52780853100544) (nat_lit 90)
  .leaf)))) (nat_lit 52780853100560) (nat_lit 91) (.node (.node (.node (.node (.node .leaf
  (nat_lit 52780853166080) (nat_lit 90) .leaf) (nat_lit 52780853166096) (nat_lit 91) (.node .leaf
  (nat_lit 52780853166112) (nat_lit 11) .leaf)) (nat_lit 52780853231632) (nat_lit 35) (.node
  (.node .leaf (nat_lit 52780853231648) (nat_lit 11) .leaf) (nat_lit 52780853231664) (nat_lit 11)
  .leaf)) (nat_lit 52780853297184) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  52780853297200) (nat_lit 11) .leaf) (nat_lit 52785148067856) (nat_lit 67) .leaf) (nat_lit
  52785148067872) (nat_lit 11) (.node (.node .leaf (nat_lit 52785148133392) (nat_lit 67) .leaf)
  (nat_lit 52785148133408) (nat_lit 11) .leaf))) (nat_lit 52785148133424) (nat_lit 11) (.node
  (.node (.node (.node .leaf (nat_lit 52785148198944) (nat_lit 11) .leaf) (nat_lit 52785148198960)
  (nat_lit 11) .leaf) (nat_lit 52785148264496) (nat_lit 11) (.node (.node .leaf (nat_lit
  52845277609984) (nat_lit 90) .leaf) (nat_lit 52845277610000) (nat_lit 90) .leaf)) (nat_lit
  52845277675520) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 52845277675536) (nat_lit 91)
  .leaf) (nat_lit 52845277741056) (nat_lit 34) .leaf) (nat_lit 52845277741072) (nat_lit 35) (.node
  (.node .leaf (nat_lit 52845277806864) (nat_lit 35) .leaf) (nat_lit 52845277806880) (nat_lit 11)
  .leaf)))))) (nat_lit 52845278658560) (nat_lit 91) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 52845278658576) (nat_lit 91) .leaf) (nat_lit 52845278724096) (nat_lit 91)
  (.node .leaf (nat_lit 52845278724112) (nat_lit 91) .leaf)) (nat_lit 52845278789648) (nat_lit 35)
  (.node (.node .leaf (nat_lit 52845278789664) (nat_lit 11) .leaf) (nat_lit 52849572577280)
  (nat_lit 90) .leaf)) (nat_lit 52849572577296) (nat_lit 91) (.node (.node (.node .leaf (nat_lit
  52849572642816) (nat_lit 90) .leaf) (nat_lit 52849572642832) (nat_lit 91) .leaf) (nat_lit
  52849572708368) (nat_lit 35) (.node (.node .leaf (nat_lit 52849572708384) (nat_lit 11) .leaf)
  (nat_lit 52849572774176) (nat_lit 11) .leaf))) (nat_lit 52849573625872) (nat_lit 91) (.node
  (.node (.node (.node .leaf (nat_lit 52849573691424) (nat_lit 11) .leaf) (nat_lit 52853867544592)
  (nat_lit 67) .leaf) (nat_lit 52853867610128) (nat_lit 67) (.node (.node .leaf (nat_lit
  52853867610144) (nat_lit 11) .leaf) (nat_lit 52853867675680) (nat_lit 11) .leaf)) (nat_lit
  52913997152256) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 52913997152272) (nat_lit 75)
  .leaf) (nat_lit 52913997218048) (nat_lit 35) .leaf) (nat_lit 52913997218064) (nat_lit 35) (.node
  (.node .leaf (nat_lit 52913997283856) (nat_lit 19) .leaf) (nat_lit 52913998200832) (nat_lit 75)
  .leaf)))) (nat_lit 52913998200848) (nat_lit 75) (.node (.node (.node (.node (.node .leaf
  (nat_lit 52913998266640) (nat_lit 35) .leaf) (nat_lit 52913999249424) (nat_lit 43) (.node .leaf
  (nat_lit 52918292119552) (nat_lit 74) .leaf)) (nat_lit 52918292119568) (nat_lit 75) (.node
  (.node .leaf (nat_lit 52918292185360) (nat_lit 35) .leaf) (nat_lit 52918293168144) (nat_lit 75)
  .leaf)) (nat_lit 52922603864080) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  53876069761024) (nat_lit 90) .leaf) (nat_lit 53876069761040) (nat_lit 90) .leaf) (nat_lit
  53876069826560) (nat_lit 90) (.node (.node .leaf (nat_lit 53876069826576) (nat_lit 91) .leaf)
  (nat_lit 53876069892096) (nat_lit 34) .leaf))) (nat_lit 53876069892112) (nat_lit 35) (.node
  (.node (.node (.node .leaf (nat_lit 53876069961744) (nat_lit 35) .leaf) (nat_lit 53876069961760)
  (nat_lit 11) .leaf) (nat_lit 53876070809600) (nat_lit 91) (.node (.node .leaf (nat_lit
  53876070809616) (nat_lit 91) .leaf) (nat_lit 53876070875136) (nat_lit 91) .leaf)) (nat_lit
  53876070875152) (nat_lit 91) (.node (.node (.node .leaf (nat_lit 53876070940688) (nat_lit 35)
  .leaf) (nat_lit 53876070940704) (nat_lit 11) .leaf) (nat_lit 53880364728320) (nat_lit 90) (.node
  (.node .leaf (nat_lit 53880364728336) (nat_lit 91) .leaf) (nat_lit 53880364793856) (nat_lit 90)
  .leaf))))) (nat_lit 53880364793872) (nat_lit 91) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 53880364859408) (nat_lit 35) .leaf) (nat_lit 53880364859424) (nat_lit 11) (.node .leaf
  (nat_lit 53880364929056) (nat_lit 11) .leaf)) (nat_lit 53880365776912) (nat_lit 91) (.node
  (.node .leaf (nat_lit 53880365842464) (nat_lit 11) .leaf) (nat_lit 53884659695632) (nat_lit 67)
  .leaf)) (nat_lit 53884659761168) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  53884659761184) (nat_lit 11) .leaf) (nat_lit 53884659826720) (nat_lit 11) .leaf) (nat_lit
  53944789303296) (nat_lit 90) (.node (.node .leaf (nat_lit 53944789368832) (nat_lit 34) .leaf)
  (nat_lit 53944789438736) (nat_lit 35) .leaf))) (nat_lit 53944790286336) (nat_lit 91) (.node
  (.node (.node (.node .leaf (nat_lit 53944790351872) (nat_lit 91) .leaf) (nat_lit 53944790417424)
  (nat_lit 35) .leaf) (nat_lit 53944791400464) (nat_lit 43) (.node (.node .leaf (nat_lit
  53949084270592) (nat_lit 90) .leaf) (nat_lit 53949084336144) (nat_lit 35) .leaf)) (nat_lit
  53949084406048) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 53949085253632) (nat_lit 91)
  .leaf) (nat_lit 53949085319184) (nat_lit 91) .leaf) (nat_lit 53949085384736) (nat_lit 11) (.node
  (.node .leaf (nat_lit 53953379237904) (nat_lit 67) .leaf) (nat_lit 53953379303456) (nat_lit 11)
  .leaf)))) (nat_lit 54013509828608) (nat_lit 75) (.node (.node (.node (.node (.node .leaf
  (nat_lit 54013509894400) (nat_lit 35) .leaf) (nat_lit 54013510877184) (nat_lit 43) (.node .leaf
  (nat_lit 54017804795904) (nat_lit 75) .leaf)) (nat_lit 54017804861712) (nat_lit 35) (.node
  (.node .leaf (nat_lit 54975581454336) (nat_lit 82) .leaf) (nat_lit 54975581454352) (nat_lit 83)
  .leaf)) (nat_lit 54975581523968) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  54975581523984) (nat_lit 35) .leaf) (nat_lit 54975581593616) (nat_lit 27) .leaf) (nat_lit
  54975582502912) (nat_lit 83) (.node (.node .leaf (nat_lit 54975582502928) (nat_lit 83) .leaf)
  (nat_lit 54975582572560) (nat_lit 35) .leaf))) (nat_lit 54975583551504) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 54979876421632) (nat_lit 82) .leaf) (nat_lit 54979876421648)
  (nat_lit 83) .leaf) (nat_lit 54979876491280) (nat_lit 35) (.node (.node .leaf (nat_lit
  54979877470224) (nat_lit 83) .leaf) (nat_lit 54984439824400) (nat_lit 67) .leaf)) (nat_lit
  55044301979648) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 55044302049280) (nat_lit 35)
  .leaf) (nat_lit 55044303028224) (nat_lit 43) .leaf) (nat_lit 55048596946944) (nat_lit 83) (.node
  (.node .leaf (nat_lit 55048597016592) (nat_lit 35) .leaf) (nat_lit 55113022504960) (nat_lit 43)
  .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ55 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  1267650600228229401496703205376) (nat_lit 48) .leaf) (nat_lit 1267650600228229401496703205392)
  (nat_lit 49) .leaf) (nat_lit 1267650600228229401496703205408) (nat_lit 49) (.node .leaf (nat_lit
  1267650600228229401496703205409) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496703205424)
  (nat_lit 49) (.node (.node .leaf (nat_lit 1267650600228229401496703205425) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401496703205632) (nat_lit 49) (.node .leaf (nat_lit
  1267650600228229401496703209472) (nat_lit 49) .leaf))) (nat_lit 1267650600228229401496703270912)
  (nat_lit 49) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703270928) (nat_lit 50)
  .leaf) (nat_lit 1267650600228229401496703270944) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401496703270945) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496703270960)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401496703270961) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401496703271168) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401496703271184) (nat_lit 50) .leaf)))) (nat_lit
  1267650600228229401496703271424) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703275008) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703275024)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229401496703279104) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229401496703336480) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401496703336496) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703336497)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229401496703336720) (nat_lit 50) .leaf)))
  (nat_lit 1267650600228229401496703336736) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703336960) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703336976)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229401496703340560) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229401496703340576) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401496703340800) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496703340816)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229401496703340832) (nat_lit 50) .leaf)))))
  (nat_lit 1267650600228229401496703344640) (nat_lit 50) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229401496703344656) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496703406384) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401496703406624) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496703410464)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401496704253952) (nat_lit 49) .leaf)
  (nat_lit 1267650600228229401496704253969) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401496705302528) (nat_lit 49) .leaf))) (nat_lit 1267650600228229401496719982592)
  (nat_lit 49) (.node (.node (.node .leaf (nat_lit 1267650600228229401496971640832) (nat_lit 49)
  .leaf) (nat_lit 1267650600228229401500998172688) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401500998172704) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401500998172720)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401500998238256) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401501014949904) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401501266608144) (nat_lit 50) .leaf)))) (nat_lit
  1267650600228229401565422682112) (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401565422682368) (nat_lit 50) .leaf) (nat_lit 1267650600228229401565422682624)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229401565422748160) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229401565423730688) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229401565423730944) (nat_lit 50) .leaf) (nat_lit 1267650600228229401565424779264)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229401565439459328) (nat_lit 50) .leaf)))
  (nat_lit 1267650600228229402596214833152) (nat_lit 49) (.node (.node (.node .leaf (nat_lit
  1267650600228229402596214837248) (nat_lit 50) .leaf) (nat_lit 1267650600228229402596214841344)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229402596214906880) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229402596215881728) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229402596215885824) (nat_lit 50) .leaf) (nat_lit 1267650600228229402596216930304)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229402596483268608) (nat_lit 50) .leaf))))))
  (nat_lit 1267650600228229419088889249792) (nat_lit 49) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1267650600228229419088889249808) (nat_lit 50) .leaf) (nat_lit
  1267650600228229419088889249824) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229419088889315328) (nat_lit 50) .leaf)) (nat_lit 1267650600228229419088889315344)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419088889315360) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419088889315376) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419088889315377) (nat_lit 51) .leaf))) (nat_lit 1267650600228229419088889380896)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419088889380912) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229419088889380913) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419088889381136) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088889381152)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419088889384976) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419088889384992) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419088889385216) (nat_lit 50) .leaf)))) (nat_lit
  1267650600228229419088889385232) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229419088889385248) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889450800)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229419088889451040) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229419088889454880) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419088890298368) (nat_lit 50) .leaf) (nat_lit 1267650600228229419088890298384)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229419088890298401) (nat_lit 51) .leaf)))
  (nat_lit 1267650600228229419088890363904) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  1267650600228229419088890363920) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088890363937)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229419088891346944) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229419088891346961) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419093184217104) (nat_lit 51) .leaf) (nat_lit 1267650600228229419093184217120)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229419093184217136) (nat_lit 51) .leaf)))))
  (nat_lit 1267650600228229419093184217137) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229419093184282656) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419093184282672) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419093184348208) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419097479184432)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419097479249968) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419097495961632) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419097747619872) (nat_lit 51) .leaf))) (nat_lit 1267650600228229419157608726528)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1267650600228229419157608726544) (nat_lit 50)
  .leaf) (nat_lit 1267650600228229419157608792320) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419157608792336) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419157608858112)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419157608858128) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419157609775104) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419157609775120) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229419157609840896) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229419157609840912) (nat_lit 51) .leaf) (nat_lit 1267650600228229419157610823680)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229419157610823697) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229419161920471056) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419226329317888) (nat_lit 51) .leaf) (nat_lit 1267650600228229419226330300672)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229419226346029312) (nat_lit 51) .leaf)))
  (nat_lit 1267650600228229420188400877568) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  1267650600228229420188400877584) (nat_lit 50) .leaf) (nat_lit 1267650600228229420188400947200)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229420188400947216) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229420188401016832) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229420188401016848) (nat_lit 51) .leaf) (nat_lit 1267650600228229420188401926144)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229420188401926160) (nat_lit 51) .leaf)))))))
  (nat_lit 1267650600228229420188401995776) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1267650600228229420188401995792) (nat_lit 51) .leaf) (nat_lit
  1267650600228229420188402974720) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229420188402974737) (nat_lit 51) .leaf)) (nat_lit 1267650600228229420192964280336)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229420257122451456) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229421287913627648) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229421287914606592) (nat_lit 51) .leaf))) (nat_lit 1267650600228229421288181993472)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229436681075495216) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229436681076473905) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229436685370392624) (nat_lit 51) .leaf)) (nat_lit 1267650600228229436685370462512)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229436685371375665) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229436689665294384) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229436689665359920) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229436749794972192) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229436749795950880) (nat_lit 51) .leaf) (nat_lit 1267650600228229436749796933665)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229436754089869600) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229436754090852384) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229436758401548320) (nat_lit 51) .leaf) (nat_lit 1267650600228229436818515427856)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229436818516410640) (nat_lit 51) .leaf)))
  (nat_lit 1267650600228229436822827106576) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229437780587127072) (nat_lit 51) .leaf) (nat_lit 1267650600228229437780588105760)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229437780589084705) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229437784882024480) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229437784883003424) (nat_lit 51) .leaf) (nat_lit 1267650600228229437789445357600)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229437849307582736) (nat_lit 51) .leaf)))))
  (nat_lit 1267650600228229437849308561424) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229437853602480144) (nat_lit 51) .leaf) (nat_lit
  1267650600228229437853602550048) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229437918028038400) (nat_lit 51) .leaf)) (nat_lit 1267650600228229438880099737616)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229438880100716560) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229438884663070736) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229438948820193280) (nat_lit 51) .leaf))) (nat_lit 1267650600228229455445788660016)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229455450082578736) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229455450083557424) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229455514508136992) (nat_lit 51) .leaf)) (nat_lit 1267650600228229455514509115680)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229455518819811616) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229456545300291872) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229456545301270560) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229456549863624736) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229456614020747536) (nat_lit 51) .leaf) (nat_lit 2535301200456458802993406410768)
  (nat_lit 49) (.node .leaf (nat_lit 2535301200456458802993406410784) (nat_lit 49) .leaf))
  (nat_lit 2535301200456458802993406476320) (nat_lit 50) (.node (.node .leaf (nat_lit
  2535301200456458802993406476336) (nat_lit 50) .leaf) (nat_lit 2535301200456458802993406476560)
  (nat_lit 50) (.node .leaf (nat_lit 2535301200456458802993406476576) (nat_lit 50) .leaf)))
  (nat_lit 2535301200456458802993406480400) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  2535301200456458802993406480416) (nat_lit 50) .leaf) (nat_lit 2535301200456458802993406542128)
  (nat_lit 50) (.node .leaf (nat_lit 2535301200456458802993406542368) (nat_lit 50) .leaf))
  (nat_lit 2535301200456458802993406545968) (nat_lit 50) (.node (.node .leaf (nat_lit
  2535301200456458802993406546208) (nat_lit 50) .leaf) (nat_lit 2535301200456458802993406546448)
  (nat_lit 50) (.node .leaf (nat_lit 2535301200456458802993406550048) (nat_lit 50) .leaf))))))
  (nat_lit 2535301200456458802993406550288) (nat_lit 50) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2535301200456458802993407459328) (nat_lit 49) .leaf) (nat_lit
  2535301200456458802993407459344) (nat_lit 49) (.node .leaf (nat_lit
  2535301200456458802993407525136) (nat_lit 50) .leaf)) (nat_lit 2535301200456458802993407528976)
  (nat_lit 50) (.node (.node .leaf (nat_lit 2535301200456458802993407529216) (nat_lit 50) .leaf)
  (nat_lit 2535301200456458802993407529232) (nat_lit 50) (.node .leaf (nat_lit
  2535301200456458802993408507904) (nat_lit 49) .leaf))) (nat_lit 2535301200456458802997701378080)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 2535301200456458802997701378096) (nat_lit 50)
  .leaf) (nat_lit 2535301200456458802997701443632) (nat_lit 50) (.node .leaf (nat_lit
  2535301200456458802997718155296) (nat_lit 50) .leaf)) (nat_lit 2535301200456458802997969813536)
  (nat_lit 50) (.node (.node .leaf (nat_lit 2535301200456458803062125953552) (nat_lit 50) .leaf)
  (nat_lit 2535301200456458803062126936320) (nat_lit 50) (.node .leaf (nat_lit
  2535301200456458803062126936336) (nat_lit 50) .leaf)))) (nat_lit
  2535301200456458803062127002112) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458803062127984896) (nat_lit 50) .leaf) (nat_lit 2535301200456458803062142664976)
  (nat_lit 50) (.node .leaf (nat_lit 2535301200456458804092918112272) (nat_lit 50) .leaf))
  (nat_lit 2535301200456458804092919091200) (nat_lit 50) (.node (.node .leaf (nat_lit
  2535301200456458804092919091216) (nat_lit 50) .leaf) (nat_lit 2535301200456458804092919160832)
  (nat_lit 50) (.node .leaf (nat_lit 2535301200456458804092920139776) (nat_lit 50) .leaf)))
  (nat_lit 2535301200456458804093186478096) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  2535301200456458820585592586544) (nat_lit 51) .leaf) (nat_lit 2535301200456458820585592590384)
  (nat_lit 51) (.node .leaf (nat_lit 2535301200456458820585592590624) (nat_lit 51) .leaf))
  (nat_lit 2535301200456458820585592660528) (nat_lit 51) (.node (.node .leaf (nat_lit
  2535301200456458820585593569312) (nat_lit 51) .leaf) (nat_lit 2535301200456458820585593639200)
  (nat_lit 51) (.node .leaf (nat_lit 2535301200456458820585593639217) (nat_lit 51) .leaf)))))
  (nat_lit 2535301200456458820589887488032) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2535301200456458820589887488048) (nat_lit 51) .leaf) (nat_lit
  2535301200456458820589887553840) (nat_lit 51) (.node .leaf (nat_lit
  2535301200456458820589887557680) (nat_lit 51) .leaf)) (nat_lit 2535301200456458820589887557936)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458820654312063520) (nat_lit 51) .leaf)
  (nat_lit 2535301200456458820654313046288) (nat_lit 51) (.node .leaf (nat_lit
  2535301200456458820654313046304) (nat_lit 51) .leaf))) (nat_lit 2535301200456458820654313116176)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 2535301200456458820654313116192) (nat_lit 51)
  .leaf) (nat_lit 2535301200456458820654314094864) (nat_lit 51) (.node .leaf (nat_lit
  2535301200456458820658623742240) (nat_lit 51) .leaf)) (nat_lit 2535301200456458820658624790816)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458821685104222240) (nat_lit 51) .leaf)
  (nat_lit 2535301200456458821685105201168) (nat_lit 51) (.node .leaf (nat_lit
  2535301200456458821685105201184) (nat_lit 51) .leaf)))) (nat_lit
  2535301200456458821685105271056) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458821685105271072) (nat_lit 51) .leaf) (nat_lit 2535301200456458821685106249744)
  (nat_lit 51) (.node .leaf (nat_lit 2535301200456458821689667555360) (nat_lit 51) .leaf))
  (nat_lit 2535301200456458821689668603936) (nat_lit 51) (.node (.node .leaf (nat_lit
  2535301200456458821753825726720) (nat_lit 51) .leaf) (nat_lit 2535301200456458821753825726736)
  (nat_lit 51) (.node .leaf (nat_lit 2535301200456458839350305825328) (nat_lit 51) .leaf)))
  (nat_lit 2535301200456458839350306804017) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  2535301200456458839354885935408) (nat_lit 51) .leaf) (nat_lit 2535301200456458839419043058208)
  (nat_lit 51) (.node .leaf (nat_lit 2535301200456458840450086871328) (nat_lit 51) .leaf))
  (nat_lit 2535301200456458858115304202800) (nat_lit 51) (.node (.node .leaf (nat_lit
  3802951800684688222155328066096) (nat_lit 51) .leaf) (nat_lit 3802951800684688223186371879216)
  (nat_lit 51) (.node .leaf (nat_lit 3802951800684688223250529002016) (nat_lit 51) .leaf))))))))
theorem hP55 : tP55.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 8191) As55 tP55) = true
  :=
  by decide +kernel
theorem hQ55 : tQ55.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 143165576) (nat_lit 76)
  Et55 tP55 tQ55) = true :=
  by decide +kernel
theorem class55 : PoleClass 3 6 A55 E55 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V55 (nat_lit 76) tP55 tQ55 p l :=
  poleClass_of_checks F55 (As := As55) (nz := (nat_lit 8191)) (Es := Es55)
    (Et := Et55) (C := C55) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP55 hQ55 (by decide +kernel)
theorem codes55 : codesOk 3 6 (nat_lit 60) A55 E55 tE55 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 55. -/
def tL55 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 2) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118497) (nat_lit 2) .leaf)) (nat_lit 1118498) (nat_lit 2) (.node (.node .leaf (nat_lit 1118513)
  (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 2) (.node .leaf (nat_lit 1118738) (nat_lit 2)
  .leaf))) (nat_lit 1118753) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 1122577)
  (nat_lit 1) .leaf) (nat_lit 1122578) (nat_lit 1) .leaf) (nat_lit 1122593) (nat_lit 1) (.node
  .leaf (nat_lit 1122833) (nat_lit 2) .leaf)) (nat_lit 1184017) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1184018) (nat_lit 0) .leaf) (nat_lit 1184033) (nat_lit 0) (.node .leaf (nat_lit
  1184273) (nat_lit 1) .leaf)))) (nat_lit 1188113) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1188129) (nat_lit 0) .leaf) (nat_lit 2167057) (nat_lit 0) .leaf) (nat_lit
  2167058) (nat_lit 0) (.node .leaf (nat_lit 2167073) (nat_lit 0) .leaf)) (nat_lit 2167313)
  (nat_lit 1) (.node (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf) (nat_lit 2171169) (nat_lit
  0) (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf))) (nat_lit 2232609) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) (.node
  .leaf (nat_lit 17895699) (nat_lit 2) .leaf)) (nat_lit 17895713) (nat_lit 3) (.node (.node .leaf
  (nat_lit 17895714) (nat_lit 2) .leaf) (nat_lit 17895729) (nat_lit 2) (.node .leaf (nat_lit
  17895953) (nat_lit 3) .leaf))))) (nat_lit 17895969) (nat_lit 2) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 17899793) (nat_lit 3) .leaf) (nat_lit 17899809) (nat_lit 2) .leaf)
  (nat_lit 17961233) (nat_lit 3) (.node .leaf (nat_lit 17961249) (nat_lit 2) .leaf)) (nat_lit
  17965329) (nat_lit 1) (.node (.node .leaf (nat_lit 17965345) (nat_lit 1) .leaf) (nat_lit
  18944273) (nat_lit 3) (.node .leaf (nat_lit 18944289) (nat_lit 2) .leaf))) (nat_lit 18948369)
  (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 18948385) (nat_lit 1) .leaf) (nat_lit
  19009809) (nat_lit 1) .leaf) (nat_lit 19009825) (nat_lit 0) (.node .leaf (nat_lit 34672913)
  (nat_lit 3) .leaf)) (nat_lit 34672914) (nat_lit 3) (.node (.node .leaf (nat_lit 34672929)
  (nat_lit 3) .leaf) (nat_lit 34672930) (nat_lit 3) (.node .leaf (nat_lit 34672945) (nat_lit 3)
  .leaf)))) (nat_lit 34673169) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit
  34673185) (nat_lit 3) .leaf) (nat_lit 34677009) (nat_lit 3) .leaf) (nat_lit 34677025) (nat_lit
  3) (.node .leaf (nat_lit 34738449) (nat_lit 3) .leaf)) (nat_lit 34738465) (nat_lit 3) (.node
  (.node .leaf (nat_lit 34742545) (nat_lit 3) .leaf) (nat_lit 34742561) (nat_lit 2) (.node .leaf
  (nat_lit 35721489) (nat_lit 3) .leaf))) (nat_lit 35721505) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 35725585) (nat_lit 3) .leaf) (nat_lit 35725601) (nat_lit 2) (.node .leaf (nat_lit
  35787025) (nat_lit 3) .leaf)) (nat_lit 35787041) (nat_lit 2) (.node (.node .leaf (nat_lit
  51519777) (nat_lit 3) .leaf) (nat_lit 52502817) (nat_lit 3) (.node .leaf (nat_lit 52564257)
  (nat_lit 3) .leaf))))))
theorem labs55 : tL55.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V55 (nat_lit 76) tP55 tQ55 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 55 with their checks. -/
noncomputable def cert55 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 60), A55, E55, tE55, tL55, _, class55, codes55, labs55⟩

end QED.FourLoop.SetThree.Num.PoleAll
