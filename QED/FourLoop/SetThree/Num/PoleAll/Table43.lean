/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone56

/-!
# Classes of faces: tables of the pole orders

For the classes 89 to 89 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP89 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17)
  (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 33) (nat_lit
  10) .leaf) (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node .leaf (nat_lit
  4096) (nat_lit 25) .leaf))) (nat_lit 4112) (nat_lit 10) (.node (.node (.node (.node .leaf
  (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8208) (nat_lit
  26) (.node .leaf (nat_lit 8224) (nat_lit 10) .leaf)) (nat_lit 12288) (nat_lit 25) (.node (.node
  .leaf (nat_lit 12304) (nat_lit 26) .leaf) (nat_lit 65536) (nat_lit 33) (.node .leaf (nat_lit
  65537) (nat_lit 2) .leaf)))) (nat_lit 65552) (nat_lit 10) (.node (.node (.node (.node (.node
  .leaf (nat_lit 65553) (nat_lit 3) .leaf) (nat_lit 65568) (nat_lit 10) .leaf) (nat_lit 65569)
  (nat_lit 11) (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf)) (nat_lit 65793) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131073) (nat_lit 34)
  .leaf) (nat_lit 131088) (nat_lit 34) (.node .leaf (nat_lit 131089) (nat_lit 35) .leaf)))
  (nat_lit 131104) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 131105) (nat_lit 11)
  .leaf) (nat_lit 131328) (nat_lit 34) .leaf) (nat_lit 131329) (nat_lit 35) (.node .leaf (nat_lit
  196608) (nat_lit 33) .leaf)) (nat_lit 196609) (nat_lit 34) (.node (.node .leaf (nat_lit 196624)
  (nat_lit 34) .leaf) (nat_lit 196625) (nat_lit 35) (.node .leaf (nat_lit 16777216) (nat_lit 49)
  .leaf))))) (nat_lit 16777232) (nat_lit 10) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 16777248) (nat_lit 10) .leaf) (nat_lit 16781312) (nat_lit 26) .leaf) (nat_lit 16781328)
  (nat_lit 11) (.node .leaf (nat_lit 16781344) (nat_lit 11) .leaf)) (nat_lit 16785408) (nat_lit
  26) (.node (.node (.node .leaf (nat_lit 16785424) (nat_lit 27) .leaf) (nat_lit 16785440)
  (nat_lit 11) .leaf) (nat_lit 16789504) (nat_lit 26) (.node .leaf (nat_lit 16789520) (nat_lit 27)
  .leaf))) (nat_lit 16842752) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 16842768)
  (nat_lit 11) .leaf) (nat_lit 16842784) (nat_lit 11) .leaf) (nat_lit 16842785) (nat_lit 11)
  (.node .leaf (nat_lit 16908288) (nat_lit 34) .leaf)) (nat_lit 16908304) (nat_lit 35) (.node
  (.node .leaf (nat_lit 16908305) (nat_lit 35) .leaf) (nat_lit 16908320) (nat_lit 11) (.node .leaf
  (nat_lit 16908321) (nat_lit 11) .leaf)))) (nat_lit 16908544) (nat_lit 34) (.node (.node (.node
  (.node (.node .leaf (nat_lit 16908545) (nat_lit 35) .leaf) (nat_lit 16973824) (nat_lit 34)
  .leaf) (nat_lit 16973825) (nat_lit 34) (.node .leaf (nat_lit 16973840) (nat_lit 35) .leaf))
  (nat_lit 16973841) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 33554432) (nat_lit 49)
  .leaf) (nat_lit 33554448) (nat_lit 50) .leaf) (nat_lit 33558528) (nat_lit 50) (.node .leaf
  (nat_lit 33558544) (nat_lit 51) .leaf))) (nat_lit 33558560) (nat_lit 11) (.node (.node (.node
  (.node .leaf (nat_lit 33562624) (nat_lit 26) .leaf) (nat_lit 33562640) (nat_lit 27) .leaf)
  (nat_lit 33562656) (nat_lit 11) (.node .leaf (nat_lit 33566720) (nat_lit 26) .leaf)) (nat_lit
  33566736) (nat_lit 27) (.node (.node .leaf (nat_lit 33619968) (nat_lit 50) .leaf) (nat_lit
  33619984) (nat_lit 51) (.node .leaf (nat_lit 33620000) (nat_lit 11) .leaf)))))) (nat_lit
  33685504) (nat_lit 34) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 33685520)
  (nat_lit 35) .leaf) (nat_lit 33685536) (nat_lit 11) .leaf) (nat_lit 33685537) (nat_lit 11)
  (.node .leaf (nat_lit 33751040) (nat_lit 34) .leaf)) (nat_lit 33751056) (nat_lit 35) (.node
  (.node (.node .leaf (nat_lit 33751057) (nat_lit 35) .leaf) (nat_lit 4294967296) (nat_lit 65)
  .leaf) (nat_lit 8589934592) (nat_lit 65) (.node .leaf (nat_lit 12884901888) (nat_lit 65)
  .leaf))) (nat_lit 68719476736) (nat_lit 73) (.node (.node (.node (.node .leaf (nat_lit
  68719480832) (nat_lit 26) .leaf) (nat_lit 68719484928) (nat_lit 26) .leaf) (nat_lit 68719484944)
  (nat_lit 26) (.node .leaf (nat_lit 68719484960) (nat_lit 10) .leaf)) (nat_lit 68719489024)
  (nat_lit 26) (.node (.node .leaf (nat_lit 68719489040) (nat_lit 26) .leaf) (nat_lit 68736262144)
  (nat_lit 26) (.node .leaf (nat_lit 68736262160) (nat_lit 27) .leaf)))) (nat_lit 68736262176)
  (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 68736266240) (nat_lit 26) .leaf)
  (nat_lit 68736266256) (nat_lit 27) .leaf) (nat_lit 68753043456) (nat_lit 26) (.node .leaf
  (nat_lit 68753043472) (nat_lit 27) .leaf)) (nat_lit 73014444032) (nat_lit 66) (.node (.node
  (.node .leaf (nat_lit 77309411328) (nat_lit 66) .leaf) (nat_lit 81604378624) (nat_lit 66) .leaf)
  (nat_lit 137438953472) (nat_lit 73) (.node .leaf (nat_lit 137438957568) (nat_lit 74) .leaf)))
  (nat_lit 137438961664) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 137438965760)
  (nat_lit 26) .leaf) (nat_lit 137438965776) (nat_lit 26) .leaf) (nat_lit 137455742976) (nat_lit
  26) (.node .leaf (nat_lit 137455742992) (nat_lit 27) .leaf)) (nat_lit 141733920768) (nat_lit 74)
  (.node (.node .leaf (nat_lit 146028888064) (nat_lit 66) .leaf) (nat_lit 150323855360) (nat_lit
  66) (.node .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf))))) (nat_lit 1103806595072)
  (nat_lit 66) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1108101562368) (nat_lit
  66) .leaf) (nat_lit 1112396529664) (nat_lit 66) .leaf) (nat_lit 1181116006400) (nat_lit 66)
  (.node .leaf (nat_lit 2199023255552) (nat_lit 81) .leaf)) (nat_lit 2203318222848) (nat_lit 82)
  (.node (.node (.node .leaf (nat_lit 2207613190144) (nat_lit 66) .leaf) (nat_lit 2211908157440)
  (nat_lit 66) .leaf) (nat_lit 281474976710656) (nat_lit 97) (.node .leaf (nat_lit
  281474976776192) (nat_lit 34) .leaf))) (nat_lit 281474976841728) (nat_lit 34) (.node (.node
  (.node (.node .leaf (nat_lit 281474976907264) (nat_lit 34) .leaf) (nat_lit 281474976907265)
  (nat_lit 34) .leaf) (nat_lit 281474976907280) (nat_lit 34) (.node .leaf (nat_lit
  281474976907281) (nat_lit 35) .leaf)) (nat_lit 281474993684480) (nat_lit 34) (.node (.node .leaf
  (nat_lit 281474993684496) (nat_lit 35) .leaf) (nat_lit 281479271677952) (nat_lit 66) (.node
  .leaf (nat_lit 281483566645248) (nat_lit 66) .leaf)))) (nat_lit 281487861612544) (nat_lit 66)
  (.node (.node (.node (.node (.node .leaf (nat_lit 281556581089280) (nat_lit 66) .leaf) (nat_lit
  562949953486848) (nat_lit 98) .leaf) (nat_lit 562949953552384) (nat_lit 34) (.node .leaf
  (nat_lit 562949953617920) (nat_lit 34) .leaf)) (nat_lit 562954248388608) (nat_lit 98) (.node
  (.node .leaf (nat_lit 562954248454144) (nat_lit 98) .leaf) (nat_lit 562958543355904) (nat_lit
  66) (.node .leaf (nat_lit 562962838323200) (nat_lit 66) .leaf))) (nat_lit 72057594037927936)
  (nat_lit 113) (.node (.node (.node (.node .leaf (nat_lit 72057594037928192) (nat_lit 18) .leaf)
  (nat_lit 72057594037993472) (nat_lit 34) .leaf) (nat_lit 72057594037993728) (nat_lit 19) (.node
  .leaf (nat_lit 72057594038059008) (nat_lit 34) .leaf)) (nat_lit 72057594038059264) (nat_lit 35)
  (.node (.node .leaf (nat_lit 72057594038124544) (nat_lit 34) .leaf) (nat_lit 72057594054705152)
  (nat_lit 50) (.node .leaf (nat_lit 72057594054770688) (nat_lit 35) .leaf))))))) (nat_lit
  72057594054836224) (nat_lit 35) (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 72057594054836480) (nat_lit 35) .leaf) (nat_lit 72057594054836481) (nat_lit 35) .leaf)
  (nat_lit 72057594054901760) (nat_lit 35) (.node .leaf (nat_lit 72057594071482368) (nat_lit 50)
  .leaf)) (nat_lit 72057594071482384) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  72057594071486464) (nat_lit 50) .leaf) (nat_lit 72057594071486480) (nat_lit 51) .leaf) (nat_lit
  72057594071486496) (nat_lit 11) (.node .leaf (nat_lit 72057594071547904) (nat_lit 51) .leaf)))
  (nat_lit 72057594071547920) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  72057594071547936) (nat_lit 11) .leaf) (nat_lit 72057594071613440) (nat_lit 35) .leaf) (nat_lit
  72057594071613456) (nat_lit 35) (.node .leaf (nat_lit 72057594071613472) (nat_lit 11) .leaf))
  (nat_lit 72057594071613473) (nat_lit 11) (.node (.node .leaf (nat_lit 72057594071678976)
  (nat_lit 35) .leaf) (nat_lit 72057594071678992) (nat_lit 35) (.node .leaf (nat_lit
  72057594071678993) (nat_lit 35) .leaf)))) (nat_lit 72057598332895232) (nat_lit 66) (.node (.node
  (.node (.node (.node .leaf (nat_lit 72057602627862528) (nat_lit 66) .leaf) (nat_lit
  72057606922829824) (nat_lit 66) .leaf) (nat_lit 72057662757404672) (nat_lit 74) (.node .leaf
  (nat_lit 72057662774185984) (nat_lit 27) .leaf)) (nat_lit 72057662790967296) (nat_lit 27) (.node
  (.node (.node .leaf (nat_lit 72057662790967312) (nat_lit 27) .leaf) (nat_lit 72057662790967328)
  (nat_lit 11) .leaf) (nat_lit 72057667052371968) (nat_lit 67) (.node .leaf (nat_lit
  72057671347339264) (nat_lit 67) .leaf))) (nat_lit 72057675642306560) (nat_lit 67) (.node (.node
  (.node (.node .leaf (nat_lit 72057731476881408) (nat_lit 74) .leaf) (nat_lit 72057731476885504)
  (nat_lit 74) .leaf) (nat_lit 72057731493666816) (nat_lit 27) (.node .leaf (nat_lit
  72057731510448128) (nat_lit 27) .leaf)) (nat_lit 72057731510448144) (nat_lit 27) (.node (.node
  .leaf (nat_lit 72057735771848704) (nat_lit 75) .leaf) (nat_lit 72057740066816000) (nat_lit 67)
  (.node .leaf (nat_lit 72057744361783296) (nat_lit 67) .leaf))))) (nat_lit 72058693549555712)
  (nat_lit 82) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 72058697844523008)
  (nat_lit 67) .leaf) (nat_lit 72058702139490304) (nat_lit 67) .leaf) (nat_lit 72058706434457600)
  (nat_lit 67) (.node .leaf (nat_lit 72058770858967040) (nat_lit 67) .leaf)) (nat_lit
  72058775153934336) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 72058843873411072) (nat_lit
  67) .leaf) (nat_lit 72059793061183488) (nat_lit 82) .leaf) (nat_lit 72059797356150784) (nat_lit
  83) (.node .leaf (nat_lit 72059801651118080) (nat_lit 67) .leaf))) (nat_lit 72059805946085376)
  (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 72059874665562112) (nat_lit 67) .leaf)
  (nat_lit 72339069014638592) (nat_lit 98) .leaf) (nat_lit 72339069014704128) (nat_lit 35) (.node
  .leaf (nat_lit 72339069014769664) (nat_lit 35) .leaf)) (nat_lit 72339069014835200) (nat_lit 35)
  (.node (.node .leaf (nat_lit 72339069031546880) (nat_lit 35) .leaf) (nat_lit 72339069031612416)
  (nat_lit 35) (.node .leaf (nat_lit 72339069048389632) (nat_lit 35) .leaf)))) (nat_lit
  72339069048389648) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  72339073309605888) (nat_lit 67) .leaf) (nat_lit 72339077604573184) (nat_lit 67) .leaf) (nat_lit
  72339081899540480) (nat_lit 67) (.node .leaf (nat_lit 72339146324049920) (nat_lit 67) .leaf))
  (nat_lit 72339150619017216) (nat_lit 67) (.node (.node .leaf (nat_lit 72339219338493952)
  (nat_lit 67) .leaf) (nat_lit 72340181411168256) (nat_lit 67) (.node .leaf (nat_lit
  72620543991414784) (nat_lit 99) .leaf))) (nat_lit 72620543991480320) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 72620543991545856) (nat_lit 35) .leaf) (nat_lit 72620544008323072)
  (nat_lit 35) .leaf) (nat_lit 72620548286316544) (nat_lit 99) (.node .leaf (nat_lit
  72620548286382080) (nat_lit 99) .leaf)) (nat_lit 72620552581283840) (nat_lit 67) (.node (.node
  .leaf (nat_lit 72620556876251136) (nat_lit 67) .leaf) (nat_lit 72620625595727872) (nat_lit 67)
  (.node .leaf (nat_lit 144115188075855872) (nat_lit 113) .leaf)))))) (nat_lit 144115188075921408)
  (nat_lit 114) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  144115188075986944) (nat_lit 34) .leaf) (nat_lit 144115188076052480) (nat_lit 34) .leaf)
  (nat_lit 144115188092633088) (nat_lit 114) (.node .leaf (nat_lit 144115188092698624) (nat_lit
  115) .leaf)) (nat_lit 144115188092764160) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  144115188092829696) (nat_lit 35) .leaf) (nat_lit 144115188109410304) (nat_lit 50) .leaf)
  (nat_lit 144115188109475840) (nat_lit 51) (.node .leaf (nat_lit 144115188109541376) (nat_lit 35)
  .leaf))) (nat_lit 144115188109606912) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  144115192370823168) (nat_lit 114) .leaf) (nat_lit 144115196665790464) (nat_lit 66) .leaf)
  (nat_lit 144115256795332608) (nat_lit 114) (.node .leaf (nat_lit 144115256812109824) (nat_lit
  114) .leaf)) (nat_lit 144115256828891136) (nat_lit 51) (.node (.node .leaf (nat_lit
  144115261090299904) (nat_lit 115) .leaf) (nat_lit 144115265385267200) (nat_lit 67) (.node .leaf
  (nat_lit 144115269680234496) (nat_lit 67) .leaf)))) (nat_lit 144115325514809344) (nat_lit 74)
  (.node (.node (.node (.node (.node .leaf (nat_lit 144115325531590656) (nat_lit 75) .leaf)
  (nat_lit 144115325548371968) (nat_lit 27) .leaf) (nat_lit 144115329809776640) (nat_lit 75)
  (.node .leaf (nat_lit 144115334104743936) (nat_lit 67) .leaf)) (nat_lit 144115338399711232)
  (nat_lit 67) (.node (.node (.node .leaf (nat_lit 144116287587483648) (nat_lit 114) .leaf)
  (nat_lit 144116291882450944) (nat_lit 115) .leaf) (nat_lit 144116296177418240) (nat_lit 67)
  (.node .leaf (nat_lit 144116300472385536) (nat_lit 67) .leaf))) (nat_lit 144116360601927680)
  (nat_lit 115) (.node (.node (.node (.node .leaf (nat_lit 144116364896894976) (nat_lit 67) .leaf)
  (nat_lit 144116369191862272) (nat_lit 67) .leaf) (nat_lit 144116433616371712) (nat_lit 67)
  (.node .leaf (nat_lit 144116437911339008) (nat_lit 67) .leaf)) (nat_lit 144117387099111424)
  (nat_lit 82) (.node (.node .leaf (nat_lit 144117391394078720) (nat_lit 83) .leaf) (nat_lit
  144117395689046016) (nat_lit 67) (.node .leaf (nat_lit 144117399984013312) (nat_lit 67)
  .leaf))))) (nat_lit 144117464408522752) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 144117468703490048) (nat_lit 67) .leaf) (nat_lit 144117537422966784) (nat_lit 67)
  .leaf) (nat_lit 144396663052566528) (nat_lit 114) (.node .leaf (nat_lit 144396663052632064)
  (nat_lit 115) .leaf)) (nat_lit 144396663052697600) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 144396663052763136) (nat_lit 35) .leaf) (nat_lit 144396663069409280) (nat_lit 115)
  .leaf) (nat_lit 144396663069474816) (nat_lit 35) (.node .leaf (nat_lit 144396663069540352)
  (nat_lit 35) .leaf))) (nat_lit 144396663086252032) (nat_lit 35) (.node (.node (.node (.node
  .leaf (nat_lit 144396663086317568) (nat_lit 35) .leaf) (nat_lit 144396667347533824) (nat_lit
  115) .leaf) (nat_lit 144396671642501120) (nat_lit 67) (.node .leaf (nat_lit 144396675937468416)
  (nat_lit 67) .leaf)) (nat_lit 144396736067010560) (nat_lit 115) (.node (.node .leaf (nat_lit
  144396740361977856) (nat_lit 67) .leaf) (nat_lit 144396744656945152) (nat_lit 67) (.node .leaf
  (nat_lit 144396809081454592) (nat_lit 67) .leaf)))) (nat_lit 144396813376421888) (nat_lit 67)
  (.node (.node (.node (.node (.node .leaf (nat_lit 144397771154128896) (nat_lit 67) .leaf)
  (nat_lit 144397775449096192) (nat_lit 67) .leaf) (nat_lit 144398874960723968) (nat_lit 67)
  (.node .leaf (nat_lit 144678138029342720) (nat_lit 99) .leaf)) (nat_lit 144678138029408256)
  (nat_lit 35) (.node (.node .leaf (nat_lit 144678138029473792) (nat_lit 35) .leaf) (nat_lit
  144678138046185472) (nat_lit 35) (.node .leaf (nat_lit 144678138046251008) (nat_lit 35) .leaf)))
  (nat_lit 144678138063028224) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  144678142324244480) (nat_lit 99) .leaf) (nat_lit 144678142324310016) (nat_lit 99) .leaf)
  (nat_lit 144678146619211776) (nat_lit 67) (.node .leaf (nat_lit 144678150914179072) (nat_lit 67)
  .leaf)) (nat_lit 144678215338688512) (nat_lit 67) (.node (.node .leaf (nat_lit
  144678219633655808) (nat_lit 67) .leaf) (nat_lit 144678288353132544) (nat_lit 67) (.node .leaf
  (nat_lit 144679250425806848) (nat_lit 67) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ89 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit
  340282366920938463463374607431768211456) (nat_lit 64) .leaf) (nat_lit
  340282366920938463463374607431768211472) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463374607431768211473) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374607431768211488) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463374607431768211489) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463374607431768211712) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431768211713) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431768215552) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463374607431768215568) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374607431768215584) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431768219648) (nat_lit 65) .leaf))) (nat_lit
  340282366920938463463374607431768219664) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431768276992) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463374607431768276993) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431768277008) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374607431768277009) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431768277024) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463374607431768277025) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431768277248) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431768277249) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431768342528) (nat_lit 65) (.node .leaf (nat_lit
  340282366920938463463374607431768342529) (nat_lit 66) .leaf)))) (nat_lit
  340282366920938463463374607431768342544) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 340282366920938463463374607431768342545) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431768342561) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431768342784) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374607431768342785) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431768408064) (nat_lit 65) .leaf)) (nat_lit
  340282366920938463463374607431768408065) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431768408080) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431768408081) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431784988672) (nat_lit 65) (.node .leaf (nat_lit
  340282366920938463463374607431784988688) (nat_lit 66) .leaf))) (nat_lit
  340282366920938463463374607431784992768) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431784992784) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431784992800) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431784996864) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374607431784996880) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431784996896) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463374607431785000960) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431785000976) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431785054208) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431785054224) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463374607431785054240) (nat_lit 67) .leaf))))) (nat_lit
  340282366920938463463374607431785054241) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 340282366920938463463374607431785119744) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431785119760) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431785119761) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463374607431785119776) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431785119777) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463374607431785120000) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431785120001) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431785185280) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431785185281) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374607431785185296) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431785185297) (nat_lit 67) .leaf))) (nat_lit
  340282366920938463463374607431801769984) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431801770000) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431801774080) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431801774096) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463374607431801774112) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431801778176) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463374607431801778192) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431801831424) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431801831440) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431801835520) (nat_lit 66) (.node .leaf (nat_lit
  340282366920938463463374607431801835536) (nat_lit 67) .leaf)))) (nat_lit
  340282366920938463463374607431801835552) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 340282366920938463463374607431801896960) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431801896976) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431801896992) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463374607431801896993) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431801962496) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463374607431801962512) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431801962513) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607436063178752) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463374607440358146048) (nat_lit 65) (.node .leaf (nat_lit
  340282366920938463463374607444653113344) (nat_lit 65) .leaf))) (nat_lit
  340282366920938463463374607500487688192) (nat_lit 65) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607500487692288) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607500487696384) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607500487696400) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374607500487696416) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607500487700480) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463374607500487700496) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607500504473600) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607500504473616) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607500504473632) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463374607500504477696) (nat_lit 66) .leaf)))))) (nat_lit
  340282366920938463463374607500504477712) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 340282366920938463463374607500521254912) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607500521254928) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607504782655488) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374607509077622784) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607513372590080) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463374607569207169024) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607569207173120) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607569207177216) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607569207177232) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374607569223954432) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607569223954448) (nat_lit 67) .leaf))) (nat_lit
  340282366920938463463374607573502132224) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607573502136320) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607577797099520) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607582092066816) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374608531279839232) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463374608535574806528) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463374608539869773824) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374608544164741120) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374608612884217856) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374609630791467008) (nat_lit 65) (.node .leaf (nat_lit
  340282366920938463463374609635086434304) (nat_lit 66) .leaf)))) (nat_lit
  340282366920938463463374609639381401600) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 340282366920938463463374609643676368896) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374888906744987648) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374888906745053184) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463374888906745118720) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374888906745118721) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463374888906745118736) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374888906745118737) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374888906761895936) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374888906761895952) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463374888911039889408) (nat_lit 66) .leaf))) (nat_lit
  340282366920938463463374888911039954944) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463374888915334856704) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374888919629824000) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374888988349300736) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463375170381721829376) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463375170386016731136) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463375170390311632896) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463375170394606534656) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665025806139392) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463446665025806139648) (nat_lit 66) (.node .leaf (nat_lit
  340282366920938463463446665025806204928) (nat_lit 66) .leaf))))) (nat_lit
  340282366920938463463446665025806205184) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 340282366920938463463446665025806270464) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665025806270720) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665025806336000) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463446665025822916608) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665025822982144) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463446665025823047680) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463446665025823047936) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665025823047937) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665025823113216) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463446665025839697920) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665025839697936) (nat_lit 67) .leaf))) (nat_lit
  340282366920938463463446665025839759360) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463446665025839759376) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665025839763456) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665025839763472) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463446665025839763488) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665025839824896) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463446665025839824912) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463446665025839824928) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665025839824929) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665025839890432) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463446665025839890448) (nat_lit 67) .leaf)))) (nat_lit
  340282366920938463463446665025839890449) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 340282366920938463463446665030101106688) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665034396073984) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665038691041280) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463446665094525616128) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665094542397440) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463446665094559178752) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463446665094559178768) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665094559178784) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665098820583424) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463446665103115550720) (nat_lit 67) .leaf))) (nat_lit
  340282366920938463463446665107410518016) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463446665163245096960) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665163261878272) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665163278659584) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463446665163278659600) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665167540060160) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463446665167540064256) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463446665171835027456) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665176129994752) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446666125317767168) (nat_lit 66) (.node .leaf (nat_lit
  340282366920938463463446666129612734464) (nat_lit 67) .leaf))))))) (nat_lit
  340282366920938463463446666133907701760) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 340282366920938463463446666138202669056) (nat_lit 67) .leaf)
  (nat_lit 340282366920938463463446666202627178496) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446666206922145792) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463446666275641622528) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446667224829394944) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463446667229124362240) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463446667233419329536) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446667237714296832) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446667306433773568) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463446946500782915584) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446946500782981120) (nat_lit 67) .leaf))) (nat_lit
  340282366920938463463446946500783046656) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463446946500799758336) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446946500799823872) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446946500816601088) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463446946500816601104) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446946505077817344) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463446946505077882880) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463446946509372784640) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446946513667751936) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446946578092261376) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463446946582387228672) (nat_lit 67) .leaf)))) (nat_lit
  340282366920938463463446946651106705408) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 340282366920938463463446947613179379712) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463447227975759757312) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463447227975776534528) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463447227980054659072) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463447227984349560832) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463447227988644462592) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463447228057363939328) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722619844067328) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463518722619844132864) (nat_lit 66) (.node .leaf (nat_lit
  340282366920938463463518722619844198400) (nat_lit 66) .leaf))) (nat_lit
  340282366920938463463518722619860844544) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463518722619860910080) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722619860975616) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722619861041152) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463518722619877687296) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722619877752832) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463518722619877818368) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463518722624139034624) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463518722624155811840) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463518722688563544064) (nat_lit 66) (.node .leaf (nat_lit
  340282366920938463463518722688580321280) (nat_lit 66) .leaf))))) (nat_lit
  340282366920938463463518722688580386816) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 340282366920938463463518722688597102592) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722688597168128) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722692858511360) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463518722692875288576) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722697153478656) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463518722757299802112) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463518722757316583424) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722761577988096) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722761594769408) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463518722765872955392) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518722770167922688) (nat_lit 67) .leaf))) (nat_lit
  340282366920938463463518723719355695104) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463518723723650662400) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518723727945629696) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518723792370139136) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463518723796665106432) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518723800960073728) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463518723865384583168) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463518723869679550464) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518724818867322880) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463518724823162290176) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463518724827457257472) (nat_lit 67) .leaf)))) (nat_lit
  340282366920938463463518724831752224768) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 340282366920938463463518724896176734208) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518724900471701504) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463518724969191178240) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463519004094820843520) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519004094820909056) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463519004094820974592) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463519004094837620736) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519004094837686272) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519004094837751808) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463519004094854463488) (nat_lit 67) .leaf))) (nat_lit
  340282366920938463463519004094854529024) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463519004099115745280) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519004099115810816) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519004099132588032) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463519004103410712576) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519004167835222016) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463519004167835287552) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463519004167852064768) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519004172130189312) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519004176425156608) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463519004240849666048) (nat_lit 67) .leaf)))))) (nat_lit
  340282366920938463463519004245144633344) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 340282366920938463463519005202922340352) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519005207217307648) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519006306728935424) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463519285569797685248) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519285569814462464) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463519285569831239680) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  340282366920938463463519285574092587008) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519285574109364224) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519285578387488768) (nat_lit 67) (.node (.node .leaf (nat_lit
  340282366920938463463519285582682390528) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519285647106965504) (nat_lit 67) .leaf))) (nat_lit
  340282366920938463463519285651401867264) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463519285720121344000) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463519286682194018304) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863536422912) (nat_lit 64) (.node (.node .leaf (nat_lit
  680564733841876926926749214863536422928) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926749214863536423168) (nat_lit 65) .leaf)) (nat_lit
  680564733841876926926749214863536427008) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214863536427024) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863536488448) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926749214863536488464) (nat_lit 66) (.node .leaf (nat_lit
  680564733841876926926749214863536488465) (nat_lit 67) .leaf)))) (nat_lit
  680564733841876926926749214863536488704) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 680564733841876926926749214863536488705) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863536553984) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926749214863536553985) (nat_lit 66) (.node (.node .leaf (nat_lit
  680564733841876926926749214863536554000) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863536554001) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926749214863536554241) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214863536619520) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926749214863536619521) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863553200128) (nat_lit 65) (.node .leaf (nat_lit
  680564733841876926926749214863553204224) (nat_lit 66) .leaf))) (nat_lit
  680564733841876926926749214863553204240) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214863553208320) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863553208336) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863553265664) (nat_lit 66) (.node (.node .leaf (nat_lit
  680564733841876926926749214863553265680) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863553269760) (nat_lit 66) .leaf)) (nat_lit
  680564733841876926926749214863553269776) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214863553269792) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863553269793) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863553331200) (nat_lit 66) (.node .leaf (nat_lit
  680564733841876926926749214863553331216) (nat_lit 67) .leaf))))) (nat_lit
  680564733841876926926749214863553331217) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 680564733841876926926749214863553331233) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863553331457) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863553396736) (nat_lit 66) (.node (.node .leaf (nat_lit
  680564733841876926926749214863553396737) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863553396752) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926749214863553396753) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214863569985536) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863569985552) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863569989648) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926749214863570046976) (nat_lit 66) .leaf))) (nat_lit
  680564733841876926926749214863570046992) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214863570051072) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863570051088) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863570051104) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926749214863570108416) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863570108432) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926749214863570112512) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214863570112528) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863570112544) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863570112545) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926749214863570173952) (nat_lit 66) .leaf)))) (nat_lit
  680564733841876926926749214863570173968) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 680564733841876926926749214863570173969) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214867831390208) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926749214867831455744) (nat_lit 65) (.node (.node .leaf (nat_lit
  680564733841876926926749214872126357504) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926749214876421324800) (nat_lit 65) .leaf)) (nat_lit
  680564733841876926926749214932255899648) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214932255903744) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214932255907840) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214932255907856) (nat_lit 66) (.node .leaf (nat_lit
  680564733841876926926749214932272685056) (nat_lit 66) .leaf))) (nat_lit
  680564733841876926926749214932272685072) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214932272685088) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214932272689152) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214932272689168) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926749214932289466368) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214932289466384) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926749214936550866944) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214936550871040) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214940845834240) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214945140801536) (nat_lit 66) (.node .leaf (nat_lit
  680564733841876926926749215000975384576) (nat_lit 66) .leaf)))))))) (nat_lit
  680564733841876926926749215000975388672) (nat_lit 66) (.node (.node (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 680564733841876926926749215000975388688) (nat_lit 66) .leaf)
  (nat_lit 680564733841876926926749215000992165888) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749215000992165904) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926749215005270347776) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749215005270351872) (nat_lit 66) .leaf)) (nat_lit
  680564733841876926926749215009565310976) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749215009565315072) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749215013860278272) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749215963048050688) (nat_lit 65) (.node (.node .leaf (nat_lit
  680564733841876926926749215967343017984) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749215971637985280) (nat_lit 66) .leaf))) (nat_lit
  680564733841876926926749215975932952576) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926749216044652429312) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749217066854645760) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749217071149613056) (nat_lit 66) (.node (.node .leaf (nat_lit
  680564733841876926926749217075444580352) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749496338513264640) (nat_lit 66) .leaf)) (nat_lit
  680564733841876926926749496338513330176) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749496338513330177) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749496338513330193) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749496338530107392) (nat_lit 66) (.node .leaf (nat_lit
  680564733841876926926749496338530107408) (nat_lit 67) .leaf)))) (nat_lit
  680564733841876926926749496342808166400) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 680564733841876926926749496342808231936) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749496347103068160) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749496347103133696) (nat_lit 66) (.node (.node .leaf (nat_lit
  680564733841876926926749496351398035456) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749496420117512192) (nat_lit 66) .leaf)) (nat_lit
  680564733841876926926749777817785008128) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749777822079909888) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749777826374811648) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926821272457574350848) (nat_lit 65) (.node .leaf (nat_lit
  680564733841876926926821272457574416384) (nat_lit 66) .leaf))) (nat_lit
  680564733841876926926821272457574416640) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926821272457574481920) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926821272457574482176) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272457591128064) (nat_lit 66) (.node (.node .leaf (nat_lit
  680564733841876926926821272457591193600) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272457591259136) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926821272457591259392) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926821272457591259393) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272457591324672) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272457607974912) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926821272457607974928) (nat_lit 67) .leaf))))) (nat_lit
  680564733841876926926821272457608036352) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 680564733841876926926821272457608036368) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272457608040448) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272457608040464) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926821272457608040480) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272457608040481) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926821272457608101888) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926821272457608101904) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272457608101905) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272461869318144) (nat_lit 66) (.node (.node .leaf (nat_lit
  680564733841876926926821272461869383680) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926821272461886095360) (nat_lit 66) .leaf))) (nat_lit
  680564733841876926926821272461886160896) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926821272466164285440) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926821272526293827584) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926821272526310608896) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926821272526310674432) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272526327390208) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926821272526327390224) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926821272526327455744) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272526327455760) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272526327455776) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926821272530588794880) (nat_lit 67) .leaf)))) (nat_lit
  680564733841876926926821272530588860416) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 680564733841876926926821272530605576192) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272530605641728) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272534883762176) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926821272539178729472) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272595030089728) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926821272595046871040) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926821272595046871056) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272599308275712) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272599325057024) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926821272603603238912) (nat_lit 67) .leaf))) (nat_lit
  680564733841876926926821272603603243008) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926821272607898206208) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821273557085978624) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926821273561380945920) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926821273565675913216) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821273569970880512) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926821273634395389952) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926821273638690357248) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821273707409833984) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821274660892573696) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926821274665187540992) (nat_lit 67) .leaf)))))) (nat_lit
  680564733841876926926821274669482508288) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 680564733841876926926821274738201985024) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821553932551192576) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821553932551258112) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926821553932567969792) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821553932568035328) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926821553932584812544) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926821553932584812560) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821553936846094336) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821553936846159872) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926821553936862937088) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821553941140996096) (nat_lit 67) .leaf))) (nat_lit
  680564733841876926926821553941141061632) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926821553945435963392) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821554009860472832) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821554009860538368) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926821554014155440128) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821554082874916864) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926821555044947591168) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926821835411822936064) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821835411839713280) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821835416117837824) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926821835420412739584) (nat_lit 67) .leaf)))) (nat_lit
  680564733841876926926821835489132216320) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 680564733841876926926893330051612344320) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926893330051629121536) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893330051629187072) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926893330051645964288) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893330051646029824) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926893330120348532736) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  680564733841876926926893330120348598272) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893330120365379584) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893330120365445120) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926893330124626722816) (nat_lit 67) .leaf))) (nat_lit
  680564733841876926926893330124643500032) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926893330124643565568) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893330124660346880) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893330189084794880) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926893330193362980864) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893330193379762176) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926893330193379827712) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926893330197641166848) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893330197657948160) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893331151123906560) (nat_lit 66) (.node .leaf (nat_lit
  680564733841876926926893331151140749312) (nat_lit 67) .leaf))))) (nat_lit
  680564733841876926926893331155418873856) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 680564733841876926926893331155418939392) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893331155435716608) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893331224138350592) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926893331224155127808) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893331224155193344) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926893331228433317888) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926893331228450095104) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893331297152794624) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893331297169575936) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926893331301447761920) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893332254930501632) (nat_lit 67) .leaf))) (nat_lit
  680564733841876926926893332259225468928) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926893332327944945664) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893332332239912960) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893332400959389696) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926893611526589120512) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893611526605897728) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926893611526605963264) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926893611526622674944) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893611526622740480) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893611530884022272) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926893611530884087808) (nat_lit 67) .leaf)))) (nat_lit
  680564733841876926926893611530900799488) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 680564733841876926926893611530900865024) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893611530917642240) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893611599603499008) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926893611599620276224) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893611599620341760) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926893611599637123072) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926893611603898400768) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893611603898466304) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893611603915243520) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926893611672617877504) (nat_lit 67) .leaf))) (nat_lit
  680564733841876926926893611672634724352) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926893611676912844800) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893612634690551808) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893612634690617344) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926893612634707394560) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893612703426871296) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926893612707704995840) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926893613738497146880) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893893005860864000) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893893005877641216) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926893893005894418432) (nat_lit 67) .leaf))))))) (nat_lit
  680564733841876926926893893010155765760) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 680564733841876926926893893010172542976) (nat_lit 67) .leaf)
  (nat_lit 680564733841876926926893893078875242496) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893893078892019712) (nat_lit 67) (.node (.node .leaf (nat_lit
  680564733841876926926893893083170144256) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926893893151889620992) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926893894113962295296) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390123822295304634368) (nat_lit 64) .leaf) (nat_lit
  1020847100762815390390123822295304699904) (nat_lit 65) .leaf) (nat_lit
  1020847100762815390390123822295304765440) (nat_lit 65) (.node (.node .leaf (nat_lit
  1020847100762815390390123822295321415680) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822295321477120) (nat_lit 66) .leaf))) (nat_lit
  1020847100762815390390123822295321481216) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390123822295321481232) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390123822295321542656) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822295321542672) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390123822295321546752) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822295321546769) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390123822295321608193) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390123822295338262544) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390123822295338323984) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390123822295338328080) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390123822295338389520) (nat_lit 67) .leaf)))) (nat_lit
  1020847100762815390390123822295338389521) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390123822299599601664) (nat_lit 65) .leaf) (nat_lit
  1020847100762815390390123822299599667200) (nat_lit 65) .leaf) (nat_lit
  1020847100762815390390123822299599732736) (nat_lit 65) (.node (.node .leaf (nat_lit
  1020847100762815390390123822299616382976) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822299616444416) (nat_lit 66) .leaf)) (nat_lit
  1020847100762815390390123822299616448512) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390123822299616448528) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390123822299616509952) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822299616509968) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390123822299616514048) (nat_lit 66) .leaf))) (nat_lit
  1020847100762815390390123822299616514064) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390123822299616514065) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390123822303894568960) (nat_lit 65) .leaf) (nat_lit
  1020847100762815390390123822303894634496) (nat_lit 65) (.node (.node .leaf (nat_lit
  1020847100762815390390123822308189536256) (nat_lit 65) .leaf) (nat_lit
  1020847100762815390390123822364024115200) (nat_lit 66) .leaf)) (nat_lit
  1020847100762815390390123822364040896512) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390123822364040896528) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390123822364040962048) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822364040962064) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390123822364057743376) (nat_lit 67) .leaf))))) (nat_lit
  1020847100762815390390123822368319078400) (nat_lit 66) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1020847100762815390390123822368319082496) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822368319148032) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822368335863808) (nat_lit 66) (.node (.node .leaf (nat_lit
  1020847100762815390390123822368335863824) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390123822368335929344) (nat_lit 66) .leaf)) (nat_lit
  1020847100762815390390123822368335929360) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390123822372614045696) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822372614049792) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822372614111232) (nat_lit 66) (.node (.node .leaf (nat_lit
  1020847100762815390390123822372614115328) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822376909012992) (nat_lit 66) .leaf))) (nat_lit
  1020847100762815390390123822437038563328) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390123822437055344640) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822437055344656) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390123822441333526528) (nat_lit 66) (.node (.node .leaf (nat_lit
  1020847100762815390390123822441333530624) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123822445628493824) (nat_lit 66) .leaf)) (nat_lit
  1020847100762815390390123823399111229440) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390123823403406196736) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123823407701164032) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390123823476420640768) (nat_lit 66) (.node .leaf (nat_lit
  1020847100762815390390124103774576443392) (nat_lit 66) .leaf)))) (nat_lit
  1020847100762815390390124103774576508929) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390124103774593286144) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390124103774593286161) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390124103778871345152) (nat_lit 66) (.node (.node .leaf (nat_lit
  1020847100762815390390124103778871410688) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390124103783166312448) (nat_lit 66) .leaf)) (nat_lit
  1020847100762815390390124103851885789184) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390195879889359405056) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879889359470592) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879889376251904) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390195879889376251920) (nat_lit 67) .leaf))) (nat_lit
  1020847100762815390390195879889376317440) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390195879889376317457) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879893637595136) (nat_lit 66) .leaf) (nat_lit
  1020847100762815390390195879893654372352) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390195879893654437888) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879893671219200) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390195879893671219216) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390195879958078885888) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879958095667200) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879958095667216) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390195879958095732736) (nat_lit 67) .leaf)))))) (nat_lit
  1020847100762815390390195879958095732752) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1020847100762815390390195879962357006336) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879962357071872) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879962373787648) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390195879962373853184) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879962373918720) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390195879962373918977) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390195879962390634496) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879962390634512) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879962390700032) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390195879962390700048) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879962390700065) (nat_lit 67) .leaf))) (nat_lit
  1020847100762815390390195879966651973632) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390195879966652039168) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195879966668820480) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195880031093268480) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390195880031110115328) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195880031110115344) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390195880035371454464) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390195880035388235776) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195880035388301312) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195880039666421760) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390195880993149157376) (nat_lit 67) .leaf)))) (nat_lit
  1020847100762815390390195880993166000128) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390195880997444124672) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195880997444190208) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195880997460967424) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390195881066163601408) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195881066180382720) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390195881066180448256) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390195881070458568704) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195881139178049536) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390195882096955752448) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390195882101250719744) (nat_lit 67) .leaf))) (nat_lit
  1020847100762815390390195882169970196480) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390196161368614371328) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390196161368631148544) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390196161368631214080) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390196161368647995392) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390196161368647995408) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390196161372909273088) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390196161372909338624) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390196161372926115840) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390196161441628749824) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390196161441628815360) (nat_lit 67) .leaf))))) (nat_lit
  1020847100762815390390196161441645596672) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1020847100762815390390196161445923717120) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390196161514643197952) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390196162476715868160) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390196442847886114816) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390196442847902892032) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390196442852181016576) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390196442920900493312) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390267937552133656576) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390267937625148039168) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390267938655923404800) (nat_lit 67) .leaf))) (nat_lit
  1020847100762815390390267938655940251648) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390267938728937787392) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390267938728954634240) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390267939759729999872) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390267939832744382464) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390268219031388553216) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390268219031405334528) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390268219031405400064) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390268219104402935808) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390268219104419782656) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390268220135195082752) (nat_lit 67) .leaf)))) (nat_lit
  1020847100762815390390268220135195148288) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1020847100762815390390268220135211929600) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390268220203931410432) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390268220208209530880) (nat_lit 67) (.node (.node .leaf (nat_lit
  1020847100762815390390268221239001677824) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390268500510660296704) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390268500510677078016) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1020847100762815390390268500583674679296) (nat_lit 67) .leaf) (nat_lit
  1020847100762815390390268501614466826240) (nat_lit 67) .leaf) (nat_lit
  1361129467683753853853570487394158911504) (nat_lit 67) (.node .leaf (nat_lit
  1361129467683753853853570487467156512768) (nat_lit 67) .leaf))) (nat_lit
  1361129467683753853853570487467173359632) (nat_lit 67) (.node (.node (.node (.node .leaf
  (nat_lit 1361129467683753853853570488497948659712) (nat_lit 67) .leaf) (nat_lit
  1361129467683753853853570488497965506576) (nat_lit 67) .leaf) (nat_lit
  1361129467683753853853570488570963107840) (nat_lit 67) (.node (.node .leaf (nat_lit
  1361129467683753853853570768873413808128) (nat_lit 67) .leaf) (nat_lit
  1361129467683753853853570768873430654993) (nat_lit 67) .leaf)) (nat_lit
  1361129467683753853853570768946428256256) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1361129467683753853853570769977220403200) (nat_lit 67) .leaf) (nat_lit
  1361129467683753853853642827635699621888) (nat_lit 67) .leaf) (nat_lit
  1361129467683753853853642828739506216960) (nat_lit 67) (.node .leaf (nat_lit
  1361129467683753853853643109114971365376) (nat_lit 67) .leaf)))))))))
theorem hP89 : tP89.all (stepPk (nat_lit 42255020007607646716556773512) (nat_lit 65535) As89 tP89)
  = true :=
  by decide +kernel
theorem hQ89 : tQ89.all (stepQk (nat_lit 42255020007607646716556773512) (nat_lit 36650387592)
  (nat_lit 96) Et89 tP89 tQ89) = true :=
  by decide +kernel
theorem class89 : PoleClass 3 8 A89 E89 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V89
  (nat_lit 96) tP89 tQ89 p l :=
  poleClass_of_checks F89 (As := As89) (nz := (nat_lit 65535)) (Es := Es89)
    (Et := Et89) (C := C89) (mk := (nat_lit
      1754757202165042501326129287150347225885360351149197323022044868536951800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP89 hQ89 (by decide +kernel)
theorem codes89 : codesOk 3 8 (nat_lit 166) A89 E89 tE89 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 89. -/
def tL89 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  286331153) (nat_lit 0) .leaf)
  (nat_lit 286331154) (nat_lit 2) .leaf) (nat_lit 286331169) (nat_lit 0) (.node (.node .leaf
  (nat_lit 286331185) (nat_lit 0) .leaf) (nat_lit 286331409) (nat_lit 0) .leaf)) (nat_lit
  286335249) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 286335505) (nat_lit 1) .leaf)
  (nat_lit 286396689) (nat_lit 2) .leaf) (nat_lit 287379729) (nat_lit 0) (.node (.node .leaf
  (nat_lit 287379745) (nat_lit 0) .leaf) (nat_lit 287379985) (nat_lit 0) .leaf))) (nat_lit
  303108369) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 303108385) (nat_lit 0) .leaf)
  (nat_lit 303108625) (nat_lit 0) .leaf) (nat_lit 303112465) (nat_lit 2) (.node (.node .leaf
  (nat_lit 304156945) (nat_lit 0) .leaf) (nat_lit 554766609) (nat_lit 0) .leaf)) (nat_lit
  554766865) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 571543825) (nat_lit 0) .leaf)
  (nat_lit 4581298449) (nat_lit 0) .leaf) (nat_lit 4581298450) (nat_lit 2) (.node .leaf (nat_lit
  4581298465) (nat_lit 0) .leaf)))) (nat_lit 4581298705) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 4581302545) (nat_lit 1) .leaf) (nat_lit 4581302801) (nat_lit 1) .leaf)
  (nat_lit 4581363985) (nat_lit 2) (.node (.node .leaf (nat_lit 4582347025) (nat_lit 0) .leaf)
  (nat_lit 4582347281) (nat_lit 0) .leaf)) (nat_lit 4582351121) (nat_lit 1) (.node (.node (.node
  .leaf (nat_lit 4598075665) (nat_lit 0) .leaf) (nat_lit 4598075921) (nat_lit 0) .leaf) (nat_lit
  4598079761) (nat_lit 2) (.node .leaf (nat_lit 4599124241) (nat_lit 0) .leaf))) (nat_lit
  4849733905) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 4849734161) (nat_lit 0)
  .leaf) (nat_lit 4849738001) (nat_lit 1) .leaf) (nat_lit 4850782481) (nat_lit 0) (.node (.node
  .leaf (nat_lit 4866511121) (nat_lit 0) .leaf) (nat_lit 8876265745) (nat_lit 3) .leaf)) (nat_lit
  8876265746) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 8876265761) (nat_lit 2) .leaf)
  (nat_lit 8876266001) (nat_lit 2) .leaf) (nat_lit 8876269841) (nat_lit 3) (.node .leaf (nat_lit
  8876270097) (nat_lit 2) .leaf))))) (nat_lit 8876331281) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 8877314321) (nat_lit 1) .leaf) (nat_lit 8877314577) (nat_lit 1)
  .leaf) (nat_lit 8877318417) (nat_lit 1) (.node (.node .leaf (nat_lit 8893042961) (nat_lit 1)
  .leaf) (nat_lit 8893043217) (nat_lit 1) .leaf)) (nat_lit 8893047057) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 8894091537) (nat_lit 1) .leaf) (nat_lit 9144701201) (nat_lit 0) .leaf)
  (nat_lit 9144701457) (nat_lit 0) (.node (.node .leaf (nat_lit 9144705297) (nat_lit 1) .leaf)
  (nat_lit 9145749777) (nat_lit 0) .leaf))) (nat_lit 9161478417) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 13171233041) (nat_lit 3) .leaf) (nat_lit 13171233042) (nat_lit 3) .leaf)
  (nat_lit 13171233057) (nat_lit 3) (.node (.node .leaf (nat_lit 13171233297) (nat_lit 3) .leaf)
  (nat_lit 13171237137) (nat_lit 3) .leaf)) (nat_lit 13171237393) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 13171298577) (nat_lit 3) .leaf) (nat_lit 13172281617) (nat_lit 3) .leaf) (nat_lit
  13172281873) (nat_lit 2) (.node .leaf (nat_lit 13172285713) (nat_lit 3) .leaf)))) (nat_lit
  13188010257) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 13188010513) (nat_lit
  2) .leaf) (nat_lit 13188014353) (nat_lit 3) .leaf) (nat_lit 13189058833) (nat_lit 1) (.node
  (.node .leaf (nat_lit 13439668497) (nat_lit 3) .leaf) (nat_lit 13439668753) (nat_lit 2) .leaf))
  (nat_lit 13439672593) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 13440717073) (nat_lit 1)
  .leaf) (nat_lit 13456445713) (nat_lit 1) .leaf) (nat_lit 17466204689) (nat_lit 3) (.node .leaf
  (nat_lit 17467248913) (nat_lit 3) .leaf))) (nat_lit 17467249169) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 17467253009) (nat_lit 3) .leaf) (nat_lit 17482977553) (nat_lit 3)
  .leaf) (nat_lit 17482977809) (nat_lit 3) (.node (.node .leaf (nat_lit 17482981649) (nat_lit 3)
  .leaf) (nat_lit 17484026129) (nat_lit 3) .leaf)) (nat_lit 17734635793) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 17734636049) (nat_lit 3) .leaf) (nat_lit 17734639889) (nat_lit 3) .leaf)
  (nat_lit 17735684369) (nat_lit 3) (.node .leaf (nat_lit 17751413009) (nat_lit 3) .leaf))))))
theorem labs89 : tL89.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V89 (nat_lit 96)
  tP89 tQ89 (v % 8) (decL 8 y)) = true :=
  by decide +kernel
/-- The tables of the class 89 with their checks. -/
noncomputable def cert89 : ClassCert 3 :=
  ⟨(nat_lit 8), (nat_lit 166), A89, E89, tE89, tL89, _, class89, codes89, labs89⟩

end QED.FourLoop.SetThree.Num.PoleAll
