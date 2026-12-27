/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone14
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone15

/-!
# Classes of faces: tables of the pole orders

For the classes 39 to 40 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP39 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 3) (nat_lit
  1) (.node (.node .leaf (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit
  18) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 256)
  (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf)) (nat_lit 258) (nat_lit 2) (.node
  (.node .leaf (nat_lit 259) (nat_lit 2) .leaf) (nat_lit 512) (nat_lit 17) .leaf))) (nat_lit 513)
  (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 514) (nat_lit 2) .leaf) (nat_lit 515)
  (nat_lit 2) (.node .leaf (nat_lit 768) (nat_lit 17) .leaf)) (nat_lit 769) (nat_lit 18) (.node
  (.node .leaf (nat_lit 770) (nat_lit 2) .leaf) (nat_lit 771) (nat_lit 2) .leaf)) (nat_lit 4096)
  (nat_lit 25) (.node (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 4098)
  (nat_lit 2) (.node .leaf (nat_lit 4099) (nat_lit 2) .leaf)) (nat_lit 8192) (nat_lit 25) (.node
  (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf) (nat_lit 8194) (nat_lit 2) .leaf)))) (nat_lit
  8195) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)
  (nat_lit 65537) (nat_lit 2) (.node .leaf (nat_lit 65538) (nat_lit 2) .leaf)) (nat_lit 65539)
  (nat_lit 2) (.node (.node .leaf (nat_lit 65540) (nat_lit 2) .leaf) (nat_lit 65552) (nat_lit 10)
  .leaf)) (nat_lit 65553) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 65792) (nat_lit 18)
  .leaf) (nat_lit 65793) (nat_lit 3) (.node .leaf (nat_lit 65794) (nat_lit 3) .leaf)) (nat_lit
  65795) (nat_lit 3) (.node (.node .leaf (nat_lit 65796) (nat_lit 3) .leaf) (nat_lit 66048)
  (nat_lit 18) .leaf))) (nat_lit 66049) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit
  66050) (nat_lit 3) .leaf) (nat_lit 66051) (nat_lit 3) (.node .leaf (nat_lit 66052) (nat_lit 3)
  .leaf)) (nat_lit 66304) (nat_lit 18) (.node (.node .leaf (nat_lit 66305) (nat_lit 19) .leaf)
  (nat_lit 66306) (nat_lit 3) .leaf)) (nat_lit 66307) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 66308) (nat_lit 3) .leaf) (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 69633) (nat_lit
  3) (.node (.node .leaf (nat_lit 69634) (nat_lit 3) .leaf) (nat_lit 69635) (nat_lit 3) .leaf)))))
  (nat_lit 69636) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 73728)
  (nat_lit 26) .leaf) (nat_lit 73729) (nat_lit 27) (.node .leaf (nat_lit 73730) (nat_lit 3)
  .leaf)) (nat_lit 73731) (nat_lit 3) (.node (.node .leaf (nat_lit 73732) (nat_lit 3) .leaf)
  (nat_lit 131072) (nat_lit 33) .leaf)) (nat_lit 131073) (nat_lit 34) (.node (.node (.node .leaf
  (nat_lit 131074) (nat_lit 2) .leaf) (nat_lit 131075) (nat_lit 2) (.node .leaf (nat_lit 131076)
  (nat_lit 2) .leaf)) (nat_lit 131088) (nat_lit 34) (.node (.node .leaf (nat_lit 131089) (nat_lit
  35) .leaf) (nat_lit 131328) (nat_lit 34) .leaf))) (nat_lit 131329) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 131330) (nat_lit 3) .leaf) (nat_lit 131331) (nat_lit 3) (.node
  .leaf (nat_lit 131332) (nat_lit 3) .leaf)) (nat_lit 131584) (nat_lit 18) (.node (.node .leaf
  (nat_lit 131585) (nat_lit 19) .leaf) (nat_lit 131586) (nat_lit 3) .leaf)) (nat_lit 131587)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 131588) (nat_lit 3) .leaf) (nat_lit 131840)
  (nat_lit 18) .leaf) (nat_lit 131841) (nat_lit 19) (.node (.node .leaf (nat_lit 131842) (nat_lit
  3) .leaf) (nat_lit 131843) (nat_lit 3) .leaf)))) (nat_lit 131844) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit 135169) (nat_lit 35)
  (.node .leaf (nat_lit 135170) (nat_lit 3) .leaf)) (nat_lit 135171) (nat_lit 3) (.node (.node
  .leaf (nat_lit 135172) (nat_lit 3) .leaf) (nat_lit 135424) (nat_lit 34) .leaf)) (nat_lit 135425)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 135426) (nat_lit 3) .leaf) (nat_lit 135427)
  (nat_lit 3) (.node .leaf (nat_lit 135428) (nat_lit 3) .leaf)) (nat_lit 139264) (nat_lit 26)
  (.node (.node .leaf (nat_lit 139265) (nat_lit 27) .leaf) (nat_lit 139266) (nat_lit 3) .leaf)))
  (nat_lit 139267) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 139268) (nat_lit 3)
  .leaf) (nat_lit 196609) (nat_lit 34) (.node .leaf (nat_lit 196610) (nat_lit 2) .leaf)) (nat_lit
  196611) (nat_lit 2) (.node (.node .leaf (nat_lit 196864) (nat_lit 34) .leaf) (nat_lit 196865)
  (nat_lit 35) .leaf)) (nat_lit 196866) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 196867)
  (nat_lit 3) .leaf) (nat_lit 196868) (nat_lit 3) .leaf) (nat_lit 197120) (nat_lit 18) (.node
  (.node .leaf (nat_lit 197121) (nat_lit 19) .leaf) (nat_lit 197122) (nat_lit 3) .leaf))))))
  (nat_lit 197123) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  197124) (nat_lit 3) .leaf) (nat_lit 197377) (nat_lit 19) (.node .leaf (nat_lit 197378) (nat_lit
  3) .leaf)) (nat_lit 197379) (nat_lit 3) (.node (.node .leaf (nat_lit 197380) (nat_lit 3) .leaf)
  (nat_lit 200704) (nat_lit 34) .leaf)) (nat_lit 200705) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 200706) (nat_lit 3) .leaf) (nat_lit 200707) (nat_lit 3) (.node .leaf (nat_lit 200960)
  (nat_lit 34) .leaf)) (nat_lit 200961) (nat_lit 35) (.node (.node .leaf (nat_lit 200962) (nat_lit
  3) .leaf) (nat_lit 200963) (nat_lit 3) .leaf))) (nat_lit 200964) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 201217) (nat_lit 19) .leaf) (nat_lit 201218) (nat_lit 3) (.node
  .leaf (nat_lit 201219) (nat_lit 3) .leaf)) (nat_lit 201220) (nat_lit 3) (.node (.node .leaf
  (nat_lit 204801) (nat_lit 27) .leaf) (nat_lit 204802) (nat_lit 3) .leaf)) (nat_lit 204803)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 205057) (nat_lit 27) .leaf) (nat_lit 205058)
  (nat_lit 3) (.node .leaf (nat_lit 205059) (nat_lit 3) .leaf)) (nat_lit 205060) (nat_lit 3)
  (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10)
  .leaf)))) (nat_lit 1048608) (nat_lit 10) (.node (.node (.node (.node (.node .leaf (nat_lit
  1048832) (nat_lit 18) .leaf) (nat_lit 1049088) (nat_lit 18) (.node .leaf (nat_lit 2097152)
  (nat_lit 41) .leaf)) (nat_lit 2097168) (nat_lit 42) (.node (.node .leaf (nat_lit 2097408)
  (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf)) (nat_lit 268435456) (nat_lit 57)
  (.node (.node (.node .leaf (nat_lit 268435472) (nat_lit 10) .leaf) (nat_lit 268435712) (nat_lit
  18) (.node .leaf (nat_lit 268435968) (nat_lit 18) .leaf)) (nat_lit 268436224) (nat_lit 18)
  (.node (.node .leaf (nat_lit 268436225) (nat_lit 18) .leaf) (nat_lit 268501760) (nat_lit 18)
  .leaf))) (nat_lit 268501761) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 285212672)
  (nat_lit 50) .leaf) (nat_lit 536871168) (nat_lit 58) (.node .leaf (nat_lit 536871424) (nat_lit
  18) .leaf)) (nat_lit 536871680) (nat_lit 18) (.node (.node .leaf (nat_lit 553648384) (nat_lit
  58) .leaf) (nat_lit 4294967296) (nat_lit 65) .leaf)) (nat_lit 4294971392) (nat_lit 26) (.node
  (.node (.node .leaf (nat_lit 4294975488) (nat_lit 26) .leaf) (nat_lit 4294975489) (nat_lit 26)
  .leaf) (nat_lit 4295041024) (nat_lit 26) (.node (.node .leaf (nat_lit 4295041025) (nat_lit 27)
  .leaf) (nat_lit 4296015872) (nat_lit 42) .leaf))))) (nat_lit 4297064448) (nat_lit 42) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 4297064464) (nat_lit 42) .leaf) (nat_lit
  4311744512) (nat_lit 50) (.node .leaf (nat_lit 8589938688) (nat_lit 66) .leaf)) (nat_lit
  8589942784) (nat_lit 26) (.node (.node .leaf (nat_lit 8590983168) (nat_lit 66) .leaf) (nat_lit
  8590987264) (nat_lit 66) .leaf)) (nat_lit 8592031744) (nat_lit 42) (.node (.node (.node .leaf
  (nat_lit 8606711808) (nat_lit 66) .leaf) (nat_lit 68719476736) (nat_lit 73) (.node .leaf
  (nat_lit 68719476752) (nat_lit 10) .leaf)) (nat_lit 68719476992) (nat_lit 18) (.node (.node
  .leaf (nat_lit 68719477248) (nat_lit 18) .leaf) (nat_lit 68719477504) (nat_lit 18) .leaf)))
  (nat_lit 68719542272) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 68719542288)
  (nat_lit 11) .leaf) (nat_lit 68719542528) (nat_lit 19) (.node .leaf (nat_lit 68719542784)
  (nat_lit 19) .leaf)) (nat_lit 68719543040) (nat_lit 19) (.node (.node .leaf (nat_lit
  68719607808) (nat_lit 34) .leaf) (nat_lit 68719607809) (nat_lit 34) .leaf)) (nat_lit
  68719607810) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 68719607824) (nat_lit 35) .leaf)
  (nat_lit 68719607825) (nat_lit 35) .leaf) (nat_lit 68719608064) (nat_lit 35) (.node (.node .leaf
  (nat_lit 68719608065) (nat_lit 35) .leaf) (nat_lit 68719608066) (nat_lit 3) .leaf)))) (nat_lit
  68719608320) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit 68719608321)
  (nat_lit 19) .leaf) (nat_lit 68719608322) (nat_lit 3) (.node .leaf (nat_lit 68719608576)
  (nat_lit 19) .leaf)) (nat_lit 68719608577) (nat_lit 19) (.node (.node .leaf (nat_lit
  68719608578) (nat_lit 3) .leaf) (nat_lit 68719611904) (nat_lit 34) .leaf)) (nat_lit 68719611905)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 68719611906) (nat_lit 3) .leaf) (nat_lit
  68719612160) (nat_lit 35) (.node .leaf (nat_lit 68719612161) (nat_lit 35) .leaf)) (nat_lit
  68719612162) (nat_lit 3) (.node (.node .leaf (nat_lit 68719673345) (nat_lit 34) .leaf) (nat_lit
  68719673346) (nat_lit 2) .leaf))) (nat_lit 68719673347) (nat_lit 2) (.node (.node (.node (.node
  .leaf (nat_lit 68719673600) (nat_lit 35) .leaf) (nat_lit 68719673601) (nat_lit 35) (.node .leaf
  (nat_lit 68719673602) (nat_lit 3) .leaf)) (nat_lit 68719673603) (nat_lit 3) (.node (.node .leaf
  (nat_lit 68719673604) (nat_lit 3) .leaf) (nat_lit 68719673856) (nat_lit 19) .leaf)) (nat_lit
  68719673857) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 68719673858) (nat_lit 3) .leaf)
  (nat_lit 68719673859) (nat_lit 3) .leaf) (nat_lit 68719673860) (nat_lit 3) (.node (.node .leaf
  (nat_lit 68719674112) (nat_lit 19) .leaf) (nat_lit 68719674113) (nat_lit 19) .leaf)))))))
  (nat_lit 68719674114) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 68719674115) (nat_lit 3) .leaf) (nat_lit 68719674116) (nat_lit 3) (.node .leaf (nat_lit
  68719677440) (nat_lit 34) .leaf)) (nat_lit 68719677441) (nat_lit 35) (.node (.node .leaf
  (nat_lit 68719677442) (nat_lit 3) .leaf) (nat_lit 68719677443) (nat_lit 3) .leaf)) (nat_lit
  68719677696) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 68719677697) (nat_lit 35) .leaf)
  (nat_lit 68719677698) (nat_lit 3) (.node .leaf (nat_lit 68719677699) (nat_lit 3) .leaf))
  (nat_lit 68719677700) (nat_lit 3) (.node (.node .leaf (nat_lit 68719677952) (nat_lit 19) .leaf)
  (nat_lit 68719677953) (nat_lit 19) .leaf))) (nat_lit 68719677954) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 68719677955) (nat_lit 3) .leaf) (nat_lit 68719677956) (nat_lit 3)
  (.node .leaf (nat_lit 68719681537) (nat_lit 27) .leaf)) (nat_lit 68719681538) (nat_lit 3) (.node
  (.node .leaf (nat_lit 68719681539) (nat_lit 3) .leaf) (nat_lit 68719681792) (nat_lit 27) .leaf))
  (nat_lit 68719681793) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 68719681794) (nat_lit 3)
  .leaf) (nat_lit 68719681795) (nat_lit 3) (.node .leaf (nat_lit 68719681796) (nat_lit 3) .leaf))
  (nat_lit 68720525312) (nat_lit 42) (.node (.node .leaf (nat_lit 68720525328) (nat_lit 11) .leaf)
  (nat_lit 68720525568) (nat_lit 19) .leaf)))) (nat_lit 68720525824) (nat_lit 19) (.node (.node
  (.node (.node (.node .leaf (nat_lit 68721573888) (nat_lit 42) .leaf) (nat_lit 68721573904)
  (nat_lit 43) (.node .leaf (nat_lit 68721574144) (nat_lit 43) .leaf)) (nat_lit 68987912192)
  (nat_lit 58) (.node (.node .leaf (nat_lit 68987912208) (nat_lit 11) .leaf) (nat_lit 68987912448)
  (nat_lit 19) .leaf)) (nat_lit 68987912704) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  68987912960) (nat_lit 19) .leaf) (nat_lit 68987978240) (nat_lit 19) (.node .leaf (nat_lit
  68987978496) (nat_lit 19) .leaf)) (nat_lit 68988044032) (nat_lit 19) (.node (.node .leaf
  (nat_lit 68988044033) (nat_lit 19) .leaf) (nat_lit 69256347904) (nat_lit 59) .leaf))) (nat_lit
  69256348160) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 69256348416) (nat_lit 19)
  .leaf) (nat_lit 69256413952) (nat_lit 19) (.node .leaf (nat_lit 69273125120) (nat_lit 59)
  .leaf)) (nat_lit 73014444032) (nat_lit 66) (.node (.node .leaf (nat_lit 73014513664) (nat_lit
  27) .leaf) (nat_lit 73014583296) (nat_lit 27) .leaf)) (nat_lit 73014583297) (nat_lit 27) (.node
  (.node (.node .leaf (nat_lit 73015492608) (nat_lit 43) .leaf) (nat_lit 73016541184) (nat_lit 43)
  .leaf) (nat_lit 73016541200) (nat_lit 43) (.node (.node .leaf (nat_lit 73299656704) (nat_lit 51)
  .leaf) (nat_lit 77309415424) (nat_lit 66) .leaf))))) (nat_lit 77309485056) (nat_lit 27) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 77310459904) (nat_lit 67) .leaf) (nat_lit
  77310464000) (nat_lit 67) (.node .leaf (nat_lit 77311508480) (nat_lit 43) .leaf)) (nat_lit
  77326188544) (nat_lit 66) (.node (.node .leaf (nat_lit 137438953472) (nat_lit 73) .leaf)
  (nat_lit 137438953728) (nat_lit 74) .leaf)) (nat_lit 137438953984) (nat_lit 18) (.node (.node
  (.node .leaf (nat_lit 137439019008) (nat_lit 74) .leaf) (nat_lit 137439019024) (nat_lit 75)
  (.node .leaf (nat_lit 137439019264) (nat_lit 75) .leaf)) (nat_lit 137439019520) (nat_lit 19)
  (.node (.node .leaf (nat_lit 137439019776) (nat_lit 19) .leaf) (nat_lit 137439084544) (nat_lit
  34) .leaf))) (nat_lit 137439084560) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  137439084800) (nat_lit 35) .leaf) (nat_lit 137439085056) (nat_lit 19) (.node .leaf (nat_lit
  137439085312) (nat_lit 19) .leaf)) (nat_lit 137439150336) (nat_lit 35) (.node (.node .leaf
  (nat_lit 137439150592) (nat_lit 19) .leaf) (nat_lit 137439150848) (nat_lit 19) .leaf)) (nat_lit
  137439154432) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 137439154688) (nat_lit 19) .leaf)
  (nat_lit 137440002048) (nat_lit 74) .leaf) (nat_lit 137440002064) (nat_lit 75) (.node (.node
  .leaf (nat_lit 137440002304) (nat_lit 75) .leaf) (nat_lit 137440002560) (nat_lit 19) .leaf))))
  (nat_lit 137440067584) (nat_lit 74) (.node (.node (.node (.node (.node .leaf (nat_lit
  137440067600) (nat_lit 75) .leaf) (nat_lit 137440067840) (nat_lit 75) (.node .leaf (nat_lit
  137440068096) (nat_lit 19) .leaf)) (nat_lit 137441050624) (nat_lit 42) (.node (.node .leaf
  (nat_lit 137441050640) (nat_lit 43) .leaf) (nat_lit 137441050880) (nat_lit 43) .leaf)) (nat_lit
  137707388928) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 137707388944) (nat_lit 75) .leaf)
  (nat_lit 137707389184) (nat_lit 75) (.node .leaf (nat_lit 137707389440) (nat_lit 19) .leaf))
  (nat_lit 137707389696) (nat_lit 19) (.node (.node .leaf (nat_lit 137707454720) (nat_lit 75)
  .leaf) (nat_lit 137707454976) (nat_lit 19) .leaf))) (nat_lit 137707455232) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 137707520512) (nat_lit 19) .leaf) (nat_lit 137707520768)
  (nat_lit 19) (.node .leaf (nat_lit 137707586304) (nat_lit 19) .leaf)) (nat_lit 137975824640)
  (nat_lit 59) (.node (.node .leaf (nat_lit 137975824896) (nat_lit 19) .leaf) (nat_lit
  137975825152) (nat_lit 19) .leaf)) (nat_lit 137975890432) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 137975890688) (nat_lit 19) .leaf) (nat_lit 137975956224) (nat_lit 19) .leaf)
  (nat_lit 141733920768) (nat_lit 74) (.node (.node .leaf (nat_lit 141733921024) (nat_lit 74)
  .leaf) (nat_lit 141733986304) (nat_lit 74) .leaf)))))) (nat_lit 141733986560) (nat_lit 75)
  (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 141734055936) (nat_lit 35)
  .leaf) (nat_lit 141734056192) (nat_lit 35) (.node .leaf (nat_lit 141734125824) (nat_lit 27)
  .leaf)) (nat_lit 141734969344) (nat_lit 75) (.node (.node .leaf (nat_lit 141734969600) (nat_lit
  75) .leaf) (nat_lit 141735034880) (nat_lit 75) .leaf)) (nat_lit 141735035136) (nat_lit 75)
  (.node (.node (.node .leaf (nat_lit 141736017920) (nat_lit 43) .leaf) (nat_lit 141736017936)
  (nat_lit 43) (.node .leaf (nat_lit 141736018176) (nat_lit 43) .leaf)) (nat_lit 142002356224)
  (nat_lit 74) (.node (.node .leaf (nat_lit 142002356480) (nat_lit 75) .leaf) (nat_lit
  142002422016) (nat_lit 75) .leaf))) (nat_lit 142287569152) (nat_lit 59) (.node (.node (.node
  (.node .leaf (nat_lit 146028888064) (nat_lit 66) .leaf) (nat_lit 146028957696) (nat_lit 67)
  (.node .leaf (nat_lit 146029027328) (nat_lit 27) .leaf)) (nat_lit 146029936640) (nat_lit 67)
  (.node (.node .leaf (nat_lit 146030006272) (nat_lit 67) .leaf) (nat_lit 146030985216) (nat_lit
  43) .leaf)) (nat_lit 146314100736) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  206158495744) (nat_lit 74) .leaf) (nat_lit 206158496000) (nat_lit 75) (.node .leaf (nat_lit
  206158561280) (nat_lit 34) .leaf)) (nat_lit 206158561536) (nat_lit 35) (.node (.node .leaf
  (nat_lit 206158561792) (nat_lit 19) .leaf) (nat_lit 206158627072) (nat_lit 35) .leaf))))
  (nat_lit 206158627328) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  206158627584) (nat_lit 19) .leaf) (nat_lit 206159544320) (nat_lit 74) (.node .leaf (nat_lit
  206159544576) (nat_lit 75) .leaf)) (nat_lit 206159610112) (nat_lit 35) (.node (.node .leaf
  (nat_lit 206159610368) (nat_lit 19) .leaf) (nat_lit 206160593152) (nat_lit 43) .leaf)) (nat_lit
  206426865664) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 206426865920) (nat_lit 75) .leaf)
  (nat_lit 206426931200) (nat_lit 74) (.node .leaf (nat_lit 206426931456) (nat_lit 75) .leaf))
  (nat_lit 206426931712) (nat_lit 19) (.node (.node .leaf (nat_lit 206426996992) (nat_lit 35)
  .leaf) (nat_lit 206426997248) (nat_lit 19) .leaf))) (nat_lit 206426997504) (nat_lit 19) (.node
  (.node (.node (.node .leaf (nat_lit 206427062784) (nat_lit 19) .leaf) (nat_lit 206427063040)
  (nat_lit 19) (.node .leaf (nat_lit 206427914496) (nat_lit 75) .leaf)) (nat_lit 206427980032)
  (nat_lit 75) (.node (.node .leaf (nat_lit 206427980288) (nat_lit 19) .leaf) (nat_lit
  206695301376) (nat_lit 59) .leaf)) (nat_lit 206695301632) (nat_lit 19) (.node (.node (.node
  .leaf (nat_lit 206695366912) (nat_lit 59) .leaf) (nat_lit 206695367168) (nat_lit 19) .leaf)
  (nat_lit 206695367424) (nat_lit 19) (.node (.node .leaf (nat_lit 206695432704) (nat_lit 19)
  .leaf) (nat_lit 206695432960) (nat_lit 19) .leaf))))) (nat_lit 206695498496) (nat_lit 19) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 210453397504) (nat_lit 74) .leaf) (nat_lit
  210453397760) (nat_lit 74) (.node .leaf (nat_lit 210453463040) (nat_lit 74) .leaf)) (nat_lit
  210453463296) (nat_lit 75) (.node (.node .leaf (nat_lit 210453528576) (nat_lit 34) .leaf)
  (nat_lit 210453528832) (nat_lit 35) .leaf)) (nat_lit 210453598464) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 210453598720) (nat_lit 19) .leaf) (nat_lit 210454446080) (nat_lit 75)
  (.node .leaf (nat_lit 210454446336) (nat_lit 75) .leaf)) (nat_lit 210454511616) (nat_lit 75)
  (.node (.node .leaf (nat_lit 210454511872) (nat_lit 75) .leaf) (nat_lit 210454577152) (nat_lit
  35) .leaf))) (nat_lit 210454577408) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  210454577664) (nat_lit 19) .leaf) (nat_lit 210455560192) (nat_lit 43) (.node .leaf (nat_lit
  210455560448) (nat_lit 43) .leaf)) (nat_lit 210721832960) (nat_lit 74) (.node (.node .leaf
  (nat_lit 210721833216) (nat_lit 75) .leaf) (nat_lit 210721898496) (nat_lit 74) .leaf)) (nat_lit
  210721898752) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 210721964288) (nat_lit 35) .leaf)
  (nat_lit 210721964544) (nat_lit 19) .leaf) (nat_lit 210722034176) (nat_lit 19) (.node (.node
  .leaf (nat_lit 210722881536) (nat_lit 75) .leaf) (nat_lit 210722881792) (nat_lit 75) .leaf))))
  (nat_lit 210722947072) (nat_lit 75) (.node (.node (.node (.node (.node .leaf (nat_lit
  210722947328) (nat_lit 75) .leaf) (nat_lit 210722947584) (nat_lit 19) (.node .leaf (nat_lit
  210723012864) (nat_lit 35) .leaf)) (nat_lit 210723013120) (nat_lit 19) (.node (.node .leaf
  (nat_lit 210990268672) (nat_lit 59) .leaf) (nat_lit 210990334208) (nat_lit 59) .leaf)) (nat_lit
  210990334464) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 210990400000) (nat_lit 19) .leaf)
  (nat_lit 214748430336) (nat_lit 66) (.node .leaf (nat_lit 214748430592) (nat_lit 67) .leaf))
  (nat_lit 214748499968) (nat_lit 35) (.node (.node .leaf (nat_lit 214748500224) (nat_lit 35)
  .leaf) (nat_lit 214748569856) (nat_lit 27) .leaf))) (nat_lit 214749478912) (nat_lit 67) (.node
  (.node (.node (.node .leaf (nat_lit 214749479168) (nat_lit 67) .leaf) (nat_lit 214749548544)
  (nat_lit 35) (.node .leaf (nat_lit 214749548800) (nat_lit 35) .leaf)) (nat_lit 214750527488)
  (nat_lit 43) (.node (.node .leaf (nat_lit 214750527744) (nat_lit 43) .leaf) (nat_lit
  215016865792) (nat_lit 66) .leaf)) (nat_lit 215016866048) (nat_lit 67) (.node (.node (.node
  .leaf (nat_lit 215016935680) (nat_lit 35) .leaf) (nat_lit 215017914368) (nat_lit 67) .leaf)
  (nat_lit 215017914624) (nat_lit 67) (.node (.node .leaf (nat_lit 215017984256) (nat_lit 35)
  .leaf) (nat_lit 215302078720) (nat_lit 59) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ39 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  4951760157141521099596496896) (nat_lit 48) .leaf) (nat_lit 4951760157141521099596496897)
  (nat_lit 49) .leaf) (nat_lit 4951760157141521099596496912) (nat_lit 49) (.node .leaf (nat_lit
  4951760157141521099596497152) (nat_lit 49) .leaf)) (nat_lit 4951760157141521099596497153)
  (nat_lit 50) (.node (.node .leaf (nat_lit 4951760157141521099596497168) (nat_lit 49) .leaf)
  (nat_lit 4951760157141521099596497408) (nat_lit 49) (.node .leaf (nat_lit
  4951760157141521099596497409) (nat_lit 50) .leaf))) (nat_lit 4951760157141521099596497664)
  (nat_lit 49) (.node (.node (.node .leaf (nat_lit 4951760157141521099596497665) (nat_lit 50)
  .leaf) (nat_lit 4951760157141521099596500992) (nat_lit 49) (.node .leaf (nat_lit
  4951760157141521099596500993) (nat_lit 50) .leaf)) (nat_lit 4951760157141521099596562432)
  (nat_lit 49) (.node (.node .leaf (nat_lit 4951760157141521099596562433) (nat_lit 50) .leaf)
  (nat_lit 4951760157141521099596562448) (nat_lit 50) (.node .leaf (nat_lit
  4951760157141521099596562449) (nat_lit 51) .leaf)))) (nat_lit 4951760157141521099596562688)
  (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit 4951760157141521099596562689)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521099596562690) (nat_lit 51) .leaf) (nat_lit
  4951760157141521099596562704) (nat_lit 50) (.node .leaf (nat_lit 4951760157141521099596562705)
  (nat_lit 51) .leaf)) (nat_lit 4951760157141521099596562944) (nat_lit 50) (.node (.node .leaf
  (nat_lit 4951760157141521099596562945) (nat_lit 51) .leaf) (nat_lit
  4951760157141521099596562946) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596563200)
  (nat_lit 50) .leaf))) (nat_lit 4951760157141521099596563201) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 4951760157141521099596563202) (nat_lit 51) .leaf) (nat_lit
  4951760157141521099596566528) (nat_lit 50) (.node .leaf (nat_lit 4951760157141521099596566529)
  (nat_lit 51) .leaf)) (nat_lit 4951760157141521099596566530) (nat_lit 51) (.node (.node .leaf
  (nat_lit 4951760157141521099596566784) (nat_lit 50) .leaf) (nat_lit
  4951760157141521099596566785) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596566786)
  (nat_lit 51) .leaf))))) (nat_lit 4951760157141521099596570624) (nat_lit 50) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 4951760157141521099596570625) (nat_lit 51) .leaf) (nat_lit
  4951760157141521099596628224) (nat_lit 50) .leaf) (nat_lit 4951760157141521099596628225)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596628241) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521099596628480) (nat_lit 50) (.node (.node .leaf (nat_lit
  4951760157141521099596628481) (nat_lit 51) .leaf) (nat_lit 4951760157141521099596628482)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596628483) (nat_lit 51) .leaf))) (nat_lit
  4951760157141521099596628484) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  4951760157141521099596628736) (nat_lit 50) .leaf) (nat_lit 4951760157141521099596628737)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596628738) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521099596628739) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521099596628740) (nat_lit 51) .leaf) (nat_lit 4951760157141521099596632320)
  (nat_lit 50) (.node .leaf (nat_lit 4951760157141521099596632321) (nat_lit 51) .leaf)))) (nat_lit
  4951760157141521099596632322) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521099596632323) (nat_lit 51) .leaf) (nat_lit 4951760157141521099596632324)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521099596632576) (nat_lit 50) (.node .leaf (nat_lit
  4951760157141521099596632577) (nat_lit 51) .leaf)) (nat_lit 4951760157141521099596632578)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521099596632579) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521099596632580) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521099596636416) (nat_lit 50) .leaf))) (nat_lit 4951760157141521099596636417)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 4951760157141521099596636418) (nat_lit 51)
  .leaf) (nat_lit 4951760157141521099596636419) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521099596636420) (nat_lit 51) .leaf)) (nat_lit 4951760157141521099596698115)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521099596698116) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521099596698371) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521099596698372) (nat_lit 51) .leaf)))))) (nat_lit 4951760157141521099596702211)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521099596702212) (nat_lit 51) .leaf) (nat_lit 4951760157141521099597545472)
  (nat_lit 49) .leaf) (nat_lit 4951760157141521099597545488) (nat_lit 50) (.node .leaf (nat_lit
  4951760157141521099597545504) (nat_lit 50) .leaf)) (nat_lit 4951760157141521099597545728)
  (nat_lit 49) (.node (.node .leaf (nat_lit 4951760157141521099597545744) (nat_lit 50) .leaf)
  (nat_lit 4951760157141521099597545984) (nat_lit 50) (.node .leaf (nat_lit
  4951760157141521099597546240) (nat_lit 50) .leaf))) (nat_lit 4951760157141521099598594048)
  (nat_lit 49) (.node (.node (.node .leaf (nat_lit 4951760157141521099598594304) (nat_lit 50)
  .leaf) (nat_lit 4951760157141521099598594560) (nat_lit 50) (.node .leaf (nat_lit
  4951760157141521099864932608) (nat_lit 50) .leaf)) (nat_lit 4951760157141521099864932864)
  (nat_lit 50) (.node (.node .leaf (nat_lit 4951760157141521099864933120) (nat_lit 50) .leaf)
  (nat_lit 4951760157141521099864998656) (nat_lit 50) (.node .leaf (nat_lit
  4951760157141521099864998657) (nat_lit 51) .leaf)))) (nat_lit 4951760157141521099881709824)
  (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit 4951760157141521103891464192)
  (nat_lit 49) .leaf) (nat_lit 4951760157141521103891468288) (nat_lit 50) .leaf) (nat_lit
  4951760157141521103891472384) (nat_lit 50) (.node .leaf (nat_lit 4951760157141521103891472385)
  (nat_lit 50) .leaf)) (nat_lit 4951760157141521103891537920) (nat_lit 50) (.node (.node .leaf
  (nat_lit 4951760157141521103891537921) (nat_lit 51) .leaf) (nat_lit
  4951760157141521103892512768) (nat_lit 50) (.node .leaf (nat_lit 4951760157141521103892516864)
  (nat_lit 50) .leaf))) (nat_lit 4951760157141521103893561344) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 4951760157141521103908241408) (nat_lit 50) .leaf) (nat_lit
  4951760157141521168315973888) (nat_lit 50) (.node .leaf (nat_lit 4951760157141521168315974144)
  (nat_lit 50) .leaf)) (nat_lit 4951760157141521168315974400) (nat_lit 50) (.node (.node .leaf
  (nat_lit 4951760157141521168316039424) (nat_lit 51) .leaf) (nat_lit
  4951760157141521168316039440) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316039680)
  (nat_lit 51) .leaf))))) (nat_lit 4951760157141521168316039936) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 4951760157141521168316104960) (nat_lit 51) .leaf) (nat_lit
  4951760157141521168316104961) (nat_lit 51) .leaf) (nat_lit 4951760157141521168316104976)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316104977) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521168316105216) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521168316105217) (nat_lit 51) .leaf) (nat_lit 4951760157141521168316105218)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316105472) (nat_lit 51) .leaf))) (nat_lit
  4951760157141521168316105473) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  4951760157141521168316105474) (nat_lit 51) .leaf) (nat_lit 4951760157141521168316109056)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316109057) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521168316109058) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521168316109312) (nat_lit 51) .leaf) (nat_lit 4951760157141521168316109313)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316109314) (nat_lit 51) .leaf)))) (nat_lit
  4951760157141521168316174850) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521168316174851) (nat_lit 51) .leaf) (nat_lit 4951760157141521168316174852)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316175106) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521168316175107) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521168316175108) (nat_lit 51) .leaf) (nat_lit 4951760157141521168316178946)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316178947) (nat_lit 51) .leaf))) (nat_lit
  4951760157141521168316178948) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  4951760157141521168317022208) (nat_lit 50) .leaf) (nat_lit 4951760157141521168317022224)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168317022464) (nat_lit 50) .leaf)) (nat_lit
  4951760157141521168317022480) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521168317022720) (nat_lit 51) .leaf) (nat_lit 4951760157141521168317022976)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168317087744) (nat_lit 50) .leaf)))))))
  (nat_lit 4951760157141521168317087760) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 4951760157141521168317088000) (nat_lit 51) .leaf) (nat_lit
  4951760157141521168317088016) (nat_lit 51) .leaf) (nat_lit 4951760157141521168317088256)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168317088512) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521168318070784) (nat_lit 50) (.node (.node .leaf (nat_lit
  4951760157141521168318070800) (nat_lit 51) .leaf) (nat_lit 4951760157141521168318071040)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168318071056) (nat_lit 51) .leaf))) (nat_lit
  4951760157141521168318071296) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  4951760157141521168584409344) (nat_lit 51) .leaf) (nat_lit 4951760157141521168584409360)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168584409600) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521168584409856) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521168584475136) (nat_lit 51) .leaf) (nat_lit 4951760157141521168584475392)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168584540928) (nat_lit 51) .leaf)))) (nat_lit
  4951760157141521168584540929) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521168852845056) (nat_lit 51) .leaf) (nat_lit 4951760157141521168852845312)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521168852910848) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521168869622272) (nat_lit 51) .leaf)) (nat_lit 4951760157141521172610941184)
  (nat_lit 50) (.node (.node .leaf (nat_lit 4951760157141521172611010816) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521172611080448) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521172611080449) (nat_lit 51) .leaf))) (nat_lit 4951760157141521172611989504)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 4951760157141521172611989760) (nat_lit 51)
  .leaf) (nat_lit 4951760157141521172612059136) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521172612059392) (nat_lit 51) .leaf)) (nat_lit 4951760157141521172613038080)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521172613038096) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521172613038336) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521172896153856) (nat_lit 51) .leaf))))) (nat_lit 4951760157141521176907030528)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521176908009472) (nat_lit 51) .leaf) (nat_lit 4951760157141521176923738112)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521237035651584) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521237035651840) (nat_lit 51) .leaf)) (nat_lit 4951760157141521237036630288)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521237036630528) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521237036630784) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521237037613328) (nat_lit 51) .leaf))) (nat_lit 4951760157141521237037613568)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 4951760157141521237304017408) (nat_lit 51)
  .leaf) (nat_lit 4951760157141521237304017664) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521237304087296) (nat_lit 51) .leaf)) (nat_lit 4951760157141521237305000208)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521237305000448) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521237305000704) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521237572387328) (nat_lit 51) .leaf)))) (nat_lit 4951760157141521237572387584)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 4951760157141521237572453120) (nat_lit
  51) .leaf) (nat_lit 4951760157141521241330622976) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521241331601664) (nat_lit 51) .leaf)) (nat_lit 4951760157141521241331601920)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521241332580368) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521241332580608) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521241332580864) (nat_lit 51) .leaf))) (nat_lit 4951760157141521241598988800)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 4951760157141521241599967488) (nat_lit 51)
  .leaf) (nat_lit 4951760157141521241599967744) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521241600037376) (nat_lit 51) .leaf)) (nat_lit 4951760157141521241884131840)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521245626573056) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521245627551744) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521245627552000) (nat_lit 51) .leaf)))))) (nat_lit 4951760157141521245911716096)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521310319579648) (nat_lit 51) .leaf) (nat_lit 4951760157141521310319579904)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521310320558592) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521310586966784) (nat_lit 51) .leaf)) (nat_lit 4951760157141521310587945472)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521310587945728) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521314614551040) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521314615529728) (nat_lit 51) .leaf))) (nat_lit 4951760157141521314615529984)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 4951760157141521314899694080) (nat_lit 51)
  .leaf) (nat_lit 9903520314283042199192994304) (nat_lit 49) (.node .leaf (nat_lit
  9903520314283042199192994560) (nat_lit 49) .leaf)) (nat_lit 9903520314283042199193059840)
  (nat_lit 50) (.node (.node .leaf (nat_lit 9903520314283042199193059841) (nat_lit 51) .leaf)
  (nat_lit 9903520314283042199193060096) (nat_lit 50) (.node .leaf (nat_lit
  9903520314283042199193060097) (nat_lit 51) .leaf)))) (nat_lit 9903520314283042199193063936)
  (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit 9903520314283042199193063937)
  (nat_lit 51) .leaf) (nat_lit 9903520314283042199193129473) (nat_lit 51) .leaf) (nat_lit
  9903520314283042199193129729) (nat_lit 51) (.node .leaf (nat_lit 9903520314283042199193133569)
  (nat_lit 51) .leaf)) (nat_lit 9903520314283042199194042624) (nat_lit 49) (.node (.node .leaf
  (nat_lit 9903520314283042199194042880) (nat_lit 49) .leaf) (nat_lit
  9903520314283042199194043136) (nat_lit 50) (.node .leaf (nat_lit 9903520314283042199194108416)
  (nat_lit 50) .leaf))) (nat_lit 9903520314283042199194108417) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 9903520314283042199194108672) (nat_lit 50) .leaf) (nat_lit
  9903520314283042199194108673) (nat_lit 51) (.node .leaf (nat_lit 9903520314283042199194112256)
  (nat_lit 50) .leaf)) (nat_lit 9903520314283042199194112257) (nat_lit 51) (.node (.node .leaf
  (nat_lit 9903520314283042199194112512) (nat_lit 50) .leaf) (nat_lit
  9903520314283042199194112513) (nat_lit 51) (.node .leaf (nat_lit 9903520314283042199195091200)
  (nat_lit 49) .leaf))))) (nat_lit 9903520314283042199195091456) (nat_lit 50) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 9903520314283042203489014016) (nat_lit 50) .leaf) (nat_lit
  9903520314283042203489083648) (nat_lit 50) .leaf) (nat_lit 9903520314283042203489083649)
  (nat_lit 51) (.node .leaf (nat_lit 9903520314283042203490062336) (nat_lit 50) .leaf)) (nat_lit
  9903520314283042203490062592) (nat_lit 50) (.node (.node .leaf (nat_lit
  9903520314283042267912606464) (nat_lit 51) .leaf) (nat_lit 9903520314283042267912606465)
  (nat_lit 51) (.node .leaf (nat_lit 9903520314283042267912676099) (nat_lit 51) .leaf))) (nat_lit
  9903520314283042267912676100) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  9903520314283042267913585152) (nat_lit 51) .leaf) (nat_lit 9903520314283042267913585408)
  (nat_lit 51) (.node .leaf (nat_lit 9903520314283042267913654784) (nat_lit 51) .leaf)) (nat_lit
  9903520314283042267913654785) (nat_lit 51) (.node (.node .leaf (nat_lit
  9903520314283042267913654801) (nat_lit 51) .leaf) (nat_lit 9903520314283042267913655040)
  (nat_lit 51) (.node .leaf (nat_lit 9903520314283042267913655041) (nat_lit 51) .leaf)))) (nat_lit
  9903520314283042267914633728) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  9903520314283042267914633984) (nat_lit 51) .leaf) (nat_lit 9903520314283042268181041921)
  (nat_lit 51) (.node .leaf (nat_lit 9903520314283042268182020864) (nat_lit 51) .leaf)) (nat_lit
  9903520314283042272208556544) (nat_lit 51) (.node (.node .leaf (nat_lit
  9903520314283042272208626176) (nat_lit 51) .leaf) (nat_lit 9903520314283042272208626177)
  (nat_lit 51) (.node .leaf (nat_lit 9903520314283042272209604864) (nat_lit 51) .leaf))) (nat_lit
  9903520314283042272209605120) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  9903520314283042272493769216) (nat_lit 51) .leaf) (nat_lit 9903520314283042341197582864)
  (nat_lit 51) (.node .leaf (nat_lit 9903520314283042341197583104) (nat_lit 51) .leaf)) (nat_lit
  9903520314283042341481747200) (nat_lit 51) (.node (.node .leaf (nat_lit
  9903520314283042345509331456) (nat_lit 51) .leaf) (nat_lit 9903520314283042414497309440)
  (nat_lit 51) (.node .leaf (nat_lit 14855280471424563371806171905) (nat_lit 51) .leaf))))))))
theorem hP39 : tP39.all (stepPk (nat_lit 157412216095654840456) (nat_lit 2047) As39 tP39) = true :=
  by decide +kernel
theorem hQ39 : tQ39.all (stepQk (nat_lit 157412216095654840456) (nat_lit 143165576) (nat_lit 68)
  Et39 tP39 tQ39) = true :=
  by decide +kernel
theorem class39 : PoleClass 3 6 A39 E39 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V39 (nat_lit 68) tP39 tQ39 p l :=
  poleClass_of_checks F39 (As := As39) (nz := (nat_lit 2047)) (Es := Es39)
    (Et := Et39) (C := C39) (mk := (nat_lit 1486337164665566081771673940372138214195227490509816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP39 hQ39 (by decide +kernel)
theorem codes39 : codesOk 3 6 (nat_lit 48) A39 E39 tE39 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 39. -/
def tL39 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf)) (nat_lit 1118498) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  1118513) (nat_lit 3) .leaf) (nat_lit 1118737) (nat_lit 1) .leaf) (nat_lit 1118738) (nat_lit 2)
  (.node .leaf (nat_lit 1118753) (nat_lit 2) .leaf))) (nat_lit 1118993) (nat_lit 1) (.node (.node
  (.node (.node .leaf (nat_lit 1119009) (nat_lit 2) .leaf) (nat_lit 1122577) (nat_lit 1) .leaf)
  (nat_lit 1122578) (nat_lit 2) (.node .leaf (nat_lit 1122593) (nat_lit 2) .leaf)) (nat_lit
  1122833) (nat_lit 1) (.node (.node .leaf (nat_lit 1126673) (nat_lit 1) .leaf) (nat_lit 1184017)
  (nat_lit 1) (.node .leaf (nat_lit 1184018) (nat_lit 2) .leaf)))) (nat_lit 1184033) (nat_lit 2)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1184273) (nat_lit 1) .leaf) (nat_lit 1188113)
  (nat_lit 1) .leaf) (nat_lit 2167057) (nat_lit 0) (.node .leaf (nat_lit 2167058) (nat_lit 1)
  .leaf)) (nat_lit 2167073) (nat_lit 1) (.node (.node .leaf (nat_lit 2167313) (nat_lit 0) .leaf)
  (nat_lit 2167329) (nat_lit 1) (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf))) (nat_lit
  17895697) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf)
  (nat_lit 17895699) (nat_lit 3) .leaf) (nat_lit 17895713) (nat_lit 3) (.node .leaf (nat_lit
  17895714) (nat_lit 3) .leaf)) (nat_lit 17895729) (nat_lit 3) (.node (.node .leaf (nat_lit
  17895953) (nat_lit 3) .leaf) (nat_lit 17895954) (nat_lit 3) (.node .leaf (nat_lit 17895969)
  (nat_lit 3) .leaf))))) (nat_lit 17896209) (nat_lit 2) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 17896225) (nat_lit 2) .leaf) (nat_lit 17899793) (nat_lit 3) .leaf) (nat_lit
  17899794) (nat_lit 3) (.node .leaf (nat_lit 17899809) (nat_lit 3) .leaf)) (nat_lit 17900049)
  (nat_lit 1) (.node (.node .leaf (nat_lit 17903889) (nat_lit 2) .leaf) (nat_lit 17961233)
  (nat_lit 3) (.node .leaf (nat_lit 17961249) (nat_lit 3) .leaf))) (nat_lit 18026769) (nat_lit 2)
  (.node (.node (.node (.node .leaf (nat_lit 18944273) (nat_lit 3) .leaf) (nat_lit 18944289)
  (nat_lit 3) .leaf) (nat_lit 18944529) (nat_lit 1) (.node .leaf (nat_lit 18944545) (nat_lit 2)
  .leaf)) (nat_lit 18948369) (nat_lit 1) (.node (.node .leaf (nat_lit 18948625) (nat_lit 1) .leaf)
  (nat_lit 19009809) (nat_lit 2) (.node .leaf (nat_lit 34672913) (nat_lit 3) .leaf)))) (nat_lit
  34672915) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 34672930) (nat_lit 3)
  .leaf) (nat_lit 34673169) (nat_lit 3) .leaf) (nat_lit 34673185) (nat_lit 3) (.node .leaf
  (nat_lit 34673425) (nat_lit 3) .leaf)) (nat_lit 34673441) (nat_lit 3) (.node (.node .leaf
  (nat_lit 34677009) (nat_lit 3) .leaf) (nat_lit 34677025) (nat_lit 3) (.node .leaf (nat_lit
  34677265) (nat_lit 3) .leaf))) (nat_lit 34738449) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 34738465) (nat_lit 3) .leaf) (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit 35721505)
  (nat_lit 3) (.node .leaf (nat_lit 35721745) (nat_lit 3) .leaf)) (nat_lit 35721761) (nat_lit 3)
  (.node (.node .leaf (nat_lit 35725585) (nat_lit 3) .leaf) (nat_lit 35725841) (nat_lit 1) (.node
  .leaf (nat_lit 52498977) (nat_lit 3) .leaf))))))
theorem labs39 : tL39.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V39 (nat_lit 68) tP39 tQ39 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 39 with their checks. -/
noncomputable def cert39 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 48), A39, E39, tE39, tL39, _, class39, codes39, labs39⟩

/-- The orders for the states without numerators. -/
def tP40 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2)
  (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10) (.node .leaf
  (nat_lit 34) (nat_lit 2) .leaf))) (nat_lit 48) (nat_lit 9) (.node (.node (.node .leaf (nat_lit
  49) (nat_lit 10) .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2)
  .leaf)) (nat_lit 258) (nat_lit 2) (.node (.node .leaf (nat_lit 274) (nat_lit 2) .leaf) (nat_lit
  4096) (nat_lit 25) (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf)))) (nat_lit 4112) (nat_lit 10)
  (.node (.node (.node (.node .leaf (nat_lit 4113) (nat_lit 3) .leaf) (nat_lit 4114) (nat_lit 3)
  (.node .leaf (nat_lit 4128) (nat_lit 10) .leaf)) (nat_lit 4129) (nat_lit 11) (.node (.node .leaf
  (nat_lit 4130) (nat_lit 3) .leaf) (nat_lit 4352) (nat_lit 18) (.node .leaf (nat_lit 4353)
  (nat_lit 3) .leaf))) (nat_lit 4354) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4370)
  (nat_lit 3) .leaf) (nat_lit 4387) (nat_lit 3) (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf))
  (nat_lit 8193) (nat_lit 26) (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit
  8209) (nat_lit 27) (.node .leaf (nat_lit 8449) (nat_lit 27) .leaf))))) (nat_lit 12288) (nat_lit
  25) (.node (.node (.node (.node (.node .leaf (nat_lit 12289) (nat_lit 26) .leaf) (nat_lit 65536)
  (nat_lit 33) (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf)) (nat_lit 1048576) (nat_lit 41)
  (.node (.node .leaf (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 16777216) (nat_lit 49) (.node
  .leaf (nat_lit 16777232) (nat_lit 10) .leaf))) (nat_lit 16777248) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 16777264) (nat_lit 10) .leaf) (nat_lit 16781312) (nat_lit 26) (.node .leaf
  (nat_lit 16781328) (nat_lit 11) .leaf)) (nat_lit 16781344) (nat_lit 11) (.node (.node .leaf
  (nat_lit 16781345) (nat_lit 11) .leaf) (nat_lit 16781361) (nat_lit 11) (.node .leaf (nat_lit
  16781362) (nat_lit 3) .leaf)))) (nat_lit 16785408) (nat_lit 26) (.node (.node (.node (.node
  .leaf (nat_lit 16785424) (nat_lit 27) .leaf) (nat_lit 16785425) (nat_lit 27) (.node .leaf
  (nat_lit 16785441) (nat_lit 11) .leaf)) (nat_lit 16785665) (nat_lit 27) (.node (.node .leaf
  (nat_lit 16789504) (nat_lit 26) .leaf) (nat_lit 16789505) (nat_lit 26) (.node .leaf (nat_lit
  16789520) (nat_lit 27) .leaf))) (nat_lit 16789521) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 16842752) (nat_lit 34) .leaf) (nat_lit 16842768) (nat_lit 11) (.node .leaf (nat_lit
  16842784) (nat_lit 11) .leaf)) (nat_lit 17825792) (nat_lit 42) (.node (.node .leaf (nat_lit
  17825808) (nat_lit 11) .leaf) (nat_lit 17825824) (nat_lit 11) .leaf))))) (nat_lit 18874368)
  (nat_lit 42) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 18874384) (nat_lit 43)
  .leaf) (nat_lit 33558528) (nat_lit 50) (.node .leaf (nat_lit 33558544) (nat_lit 51) .leaf))
  (nat_lit 33562624) (nat_lit 26) (.node (.node .leaf (nat_lit 33562640) (nat_lit 27) .leaf)
  (nat_lit 33562656) (nat_lit 11) (.node .leaf (nat_lit 33562657) (nat_lit 11) .leaf))) (nat_lit
  33566720) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 33566736) (nat_lit 27) .leaf)
  (nat_lit 33566737) (nat_lit 27) (.node .leaf (nat_lit 33619968) (nat_lit 50) .leaf)) (nat_lit
  33619984) (nat_lit 51) (.node (.node .leaf (nat_lit 33624064) (nat_lit 50) .leaf) (nat_lit
  33624080) (nat_lit 51) (.node .leaf (nat_lit 33624096) (nat_lit 11) .leaf)))) (nat_lit 34603008)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 34603024) (nat_lit 51) .leaf) (nat_lit
  34607104) (nat_lit 50) (.node .leaf (nat_lit 34607120) (nat_lit 51) .leaf)) (nat_lit 34607136)
  (nat_lit 11) (.node (.node .leaf (nat_lit 35651584) (nat_lit 42) .leaf) (nat_lit 35651600)
  (nat_lit 43) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf))) (nat_lit 268435712) (nat_lit
  18) (.node (.node (.node .leaf (nat_lit 536870912) (nat_lit 57) .leaf) (nat_lit 68719476736)
  (nat_lit 73) (.node .leaf (nat_lit 1099511627776) (nat_lit 81) .leaf)) (nat_lit 1099511631872)
  (nat_lit 26) (.node (.node .leaf (nat_lit 1099511635968) (nat_lit 26) .leaf) (nat_lit
  1099511640064) (nat_lit 26) (.node .leaf (nat_lit 1099511640065) (nat_lit 26) .leaf)))))
  (nat_lit 1099511640081) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit
  1099528417280) (nat_lit 26) .leaf) (nat_lit 1099528417296) (nat_lit 27) (.node .leaf (nat_lit
  1103806595072) (nat_lit 66) .leaf)) (nat_lit 1168231104512) (nat_lit 74) (.node (.node .leaf
  (nat_lit 2199023259648) (nat_lit 82) .leaf) (nat_lit 2199023263744) (nat_lit 26) (.node .leaf
  (nat_lit 2199023267840) (nat_lit 26) .leaf))) (nat_lit 2203318226944) (nat_lit 82) (.node (.node
  (.node .leaf (nat_lit 2267742736384) (nat_lit 82) .leaf) (nat_lit 17592186044416) (nat_lit 89)
  (.node .leaf (nat_lit 17592186109952) (nat_lit 34) .leaf)) (nat_lit 17592454479872) (nat_lit 58)
  (.node (.node .leaf (nat_lit 17592722915328) (nat_lit 58) .leaf) (nat_lit 17596481011712)
  (nat_lit 66) (.node .leaf (nat_lit 281474976710656) (nat_lit 97) .leaf)))) (nat_lit
  281474977759232) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 281474978807808)
  (nat_lit 42) .leaf) (nat_lit 281474978807824) (nat_lit 42) (.node .leaf (nat_lit
  281474995585024) (nat_lit 42) .leaf)) (nat_lit 281474995585040) (nat_lit 43) (.node (.node .leaf
  (nat_lit 281475245146112) (nat_lit 58) .leaf) (nat_lit 281475513581568) (nat_lit 58) (.node
  .leaf (nat_lit 281543696187392) (nat_lit 74) .leaf))) (nat_lit 562949954469888) (nat_lit 98)
  (.node (.node (.node .leaf (nat_lit 562949955518464) (nat_lit 42) .leaf) (nat_lit
  562950221856768) (nat_lit 98) (.node .leaf (nat_lit 562950222905344) (nat_lit 98) .leaf))
  (nat_lit 562950490292224) (nat_lit 58) (.node (.node .leaf (nat_lit 563018672898048) (nat_lit
  98) .leaf) (nat_lit 4503599627370496) (nat_lit 105) .leaf)))))) (nat_lit 4503599627374592)
  (nat_lit 26) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4503599627378688)
  (nat_lit 26) .leaf) (nat_lit 4503599627378944) (nat_lit 26) (.node .leaf (nat_lit
  4503599644147712) (nat_lit 50) .leaf)) (nat_lit 4503599644151808) (nat_lit 27) (.node (.node
  .leaf (nat_lit 4503599644155904) (nat_lit 27) .leaf) (nat_lit 4503599644156160) (nat_lit 27)
  (.node .leaf (nat_lit 4503599644156161) (nat_lit 27) .leaf))) (nat_lit 4503599644160000)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 4503599660929024) (nat_lit 51) .leaf) (nat_lit
  4503599660929040) (nat_lit 51) (.node .leaf (nat_lit 4503599660933120) (nat_lit 27) .leaf))
  (nat_lit 4503599660933136) (nat_lit 27) (.node (.node .leaf (nat_lit 4503599660933152) (nat_lit
  11) .leaf) (nat_lit 4503599660933153) (nat_lit 11) (.node .leaf (nat_lit 4503599660937216)
  (nat_lit 27) .leaf)))) (nat_lit 4503599660937232) (nat_lit 27) (.node (.node (.node (.node .leaf
  (nat_lit 4503599660937233) (nat_lit 27) .leaf) (nat_lit 4503599660990464) (nat_lit 50) (.node
  .leaf (nat_lit 4503599660990480) (nat_lit 51) .leaf)) (nat_lit 4503599660994560) (nat_lit 51)
  (.node (.node .leaf (nat_lit 4503599660994576) (nat_lit 51) .leaf) (nat_lit 4503599660994592)
  (nat_lit 11) (.node .leaf (nat_lit 4503599661973504) (nat_lit 50) .leaf))) (nat_lit
  4503599661973520) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 4503599661977600) (nat_lit
  51) .leaf) (nat_lit 4503599661977616) (nat_lit 51) (.node .leaf (nat_lit 4503599661977632)
  (nat_lit 11) .leaf)) (nat_lit 4503599895805952) (nat_lit 58) (.node (.node .leaf (nat_lit
  4503599895810304) (nat_lit 19) .leaf) (nat_lit 4503600164241408) (nat_lit 58) (.node .leaf
  (nat_lit 4504699138998272) (nat_lit 82) .leaf))))) (nat_lit 4504699139002368) (nat_lit 27)
  (.node (.node (.node (.node (.node .leaf (nat_lit 4504699139006464) (nat_lit 27) .leaf) (nat_lit
  4504699139010560) (nat_lit 27) (.node .leaf (nat_lit 4504699155783680) (nat_lit 27) .leaf))
  (nat_lit 4504699155787776) (nat_lit 27) (.node (.node .leaf (nat_lit 4504699172564992) (nat_lit
  27) .leaf) (nat_lit 4504699172565008) (nat_lit 27) (.node .leaf (nat_lit 4505798650630144)
  (nat_lit 83) .leaf))) (nat_lit 4505798650634240) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 4505798650638336) (nat_lit 27) .leaf) (nat_lit 4505798667415552) (nat_lit 27) (.node
  .leaf (nat_lit 4505802945597440) (nat_lit 83) .leaf)) (nat_lit 4505867370106880) (nat_lit 83)
  (.node (.node .leaf (nat_lit 4521191813414912) (nat_lit 90) .leaf) (nat_lit 4521191830257664)
  (nat_lit 35) (.node .leaf (nat_lit 4521192081850368) (nat_lit 59) .leaf)))) (nat_lit
  4521192350285824) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 4522295620009984)
  (nat_lit 67) .leaf) (nat_lit 4785074604081152) (nat_lit 98) (.node .leaf (nat_lit
  4785074621906944) (nat_lit 43) .leaf)) (nat_lit 4785074639732736) (nat_lit 43) (.node (.node
  .leaf (nat_lit 4785074639732752) (nat_lit 43) .leaf) (nat_lit 4785074872516608) (nat_lit 59)
  (.node .leaf (nat_lit 4785075140952064) (nat_lit 59) .leaf))) (nat_lit 4786242835185664)
  (nat_lit 75) (.node (.node (.node .leaf (nat_lit 4802667326996480) (nat_lit 59) .leaf) (nat_lit
  5066549581840384) (nat_lit 98) (.node .leaf (nat_lit 5066549599666176) (nat_lit 43) .leaf))
  (nat_lit 5066549849227264) (nat_lit 99) (.node (.node .leaf (nat_lit 5066549850275840) (nat_lit
  99) .leaf) (nat_lit 5066550117662720) (nat_lit 59) .leaf))))) (nat_lit 5066618300268544)
  (nat_lit 98) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 9007199254745088) (nat_lit
  106) .leaf) (nat_lit 9007199271518208) (nat_lit 106) (.node .leaf (nat_lit 9007199271522304)
  (nat_lit 107) .leaf)) (nat_lit 9007199271526400) (nat_lit 27) (.node (.node .leaf (nat_lit
  9007199288299520) (nat_lit 51) .leaf) (nat_lit 9007199288303616) (nat_lit 27) (.node .leaf
  (nat_lit 9007199288307712) (nat_lit 27) .leaf))) (nat_lit 9007199523176448) (nat_lit 106) (.node
  (.node (.node .leaf (nat_lit 9007199523180544) (nat_lit 106) .leaf) (nat_lit 9007199539957760)
  (nat_lit 107) (.node .leaf (nat_lit 9008298766368768) (nat_lit 106) .leaf)) (nat_lit
  9008298766372864) (nat_lit 107) (.node (.node .leaf (nat_lit 9008298766376960) (nat_lit 27)
  .leaf) (nat_lit 9008298783150080) (nat_lit 107) (.node .leaf (nat_lit 9008298783154176) (nat_lit
  27) .leaf)))) (nat_lit 9008298783158272) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  9008298799931392) (nat_lit 27) .leaf) (nat_lit 9008298799935488) (nat_lit 27) (.node .leaf
  (nat_lit 9009398278000640) (nat_lit 83) .leaf)) (nat_lit 9009398278004736) (nat_lit 27) (.node
  (.node .leaf (nat_lit 9009398278008832) (nat_lit 27) .leaf) (nat_lit 9009398294781952) (nat_lit
  27) (.node .leaf (nat_lit 9009398294786048) (nat_lit 27) .leaf))) (nat_lit 9009398311563264)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 9024791457562624) (nat_lit 106) .leaf) (nat_lit
  9024791457566720) (nat_lit 107) (.node .leaf (nat_lit 9024791474405376) (nat_lit 51) .leaf))
  (nat_lit 9024791474409472) (nat_lit 51) (.node (.node .leaf (nat_lit 9024791709220864) (nat_lit
  107) .leaf) (nat_lit 9024791709224960) (nat_lit 107) .leaf)))) (nat_lit 9024791725998080)
  (nat_lit 107) (.node (.node (.node (.node (.node .leaf (nat_lit 9024791726002176) (nat_lit 107)
  .leaf) (nat_lit 9024791977656320) (nat_lit 59) (.node .leaf (nat_lit 9025890952413184) (nat_lit
  106) .leaf)) (nat_lit 9025890952417280) (nat_lit 107) (.node (.node .leaf (nat_lit
  9025890969194496) (nat_lit 107) .leaf) (nat_lit 9026994759012352) (nat_lit 83) (.node .leaf
  (nat_lit 9288674231451648) (nat_lit 106) .leaf))) (nat_lit 9288674248228864) (nat_lit 106)
  (.node (.node (.node .leaf (nat_lit 9288674248232960) (nat_lit 107) .leaf) (nat_lit
  9288674266054656) (nat_lit 51) (.node .leaf (nat_lit 9288674266058752) (nat_lit 51) .leaf))
  (nat_lit 9288674499887104) (nat_lit 107) (.node (.node .leaf (nat_lit 9288674499891200) (nat_lit
  107) .leaf) (nat_lit 9288674516664320) (nat_lit 107) (.node .leaf (nat_lit 9288674516668416)
  (nat_lit 107) .leaf)))) (nat_lit 9288674768322560) (nat_lit 59) (.node (.node (.node (.node
  .leaf (nat_lit 9289773743079424) (nat_lit 106) .leaf) (nat_lit 9289773743083520) (nat_lit 107)
  (.node .leaf (nat_lit 9289773759860736) (nat_lit 107) .leaf)) (nat_lit 9290941974188032)
  (nat_lit 83) (.node (.node .leaf (nat_lit 9306266685931520) (nat_lit 107) .leaf) (nat_lit
  9306266702708736) (nat_lit 107) (.node .leaf (nat_lit 9306266954366976) (nat_lit 59) .leaf)))
  (nat_lit 9570149225988096) (nat_lit 99) (.node (.node (.node .leaf (nat_lit 9570149243813888)
  (nat_lit 43) .leaf) (nat_lit 9570149476597760) (nat_lit 99) (.node .leaf (nat_lit
  9570149494423552) (nat_lit 99) .leaf)) (nat_lit 9570149745033216) (nat_lit 59) (.node (.node
  .leaf (nat_lit 9571317439266816) (nat_lit 99) .leaf) (nat_lit 9587741931077632) (nat_lit 59)
  .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ40 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020576256) (nat_lit 48) .leaf) (nat_lit
  324518553658426726783156020580352) (nat_lit 49) (.node .leaf (nat_lit
  324518553658426726783156020584448) (nat_lit 49) .leaf)) (nat_lit
  324518553658426726783156037357568) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783156037357584) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156037361664) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783156037361680) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156037361681) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156037365761) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156037419008) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426726783156037419024) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156037423104) (nat_lit 50) .leaf))) (nat_lit
  324518553658426726783156037423120) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156038402048) (nat_lit 50) .leaf) (nat_lit
  324518553658426726783156038402064) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426726783156038406144) (nat_lit 50) .leaf)) (nat_lit
  324518553658426726783156038406160) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156054142992) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156054142993) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726783156054204432) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156055187472) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156055248912) (nat_lit 51) .leaf) (nat_lit
  324518553658426726783156056231952) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426726783156289011712) (nat_lit 49) .leaf) (nat_lit
  324518553658426726784255532208128) (nat_lit 50) .leaf)))) (nat_lit
  324518553658426726784255532212224) (nat_lit 50) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726784255532216321) (nat_lit 50) .leaf) (nat_lit
  324518553658426726784255548993536) (nat_lit 50) (.node .leaf (nat_lit
  324518553658426726784255548993553) (nat_lit 51) .leaf)) (nat_lit
  324518553658426726784324251684864) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426727064630998335488) (nat_lit 50) .leaf) (nat_lit
  324518553658426727064631016161280) (nat_lit 50) .leaf)) (nat_lit
  324518553658426727064631016161296) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426727064631265722368) (nat_lit 50) .leaf) (nat_lit
  324518553658426727064631266770944) (nat_lit 50) .leaf) (nat_lit
  324518553658426727064699716763648) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426731286755664728064) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755664732160) (nat_lit 51) .leaf))) (nat_lit
  324518553658426731286755681513472) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426731286755681513489) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755681574912) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731286755681574928) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755682557952) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731286755682557968) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755682619392) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731286755682619408) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731286755682623504) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755682623521) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755916386304) (nat_lit 50) (.node (.node .leaf (nat_lit
  324518553658426731286755933163520) (nat_lit 51) .leaf) (nat_lit
  324518553658426731286755933167873) (nat_lit 51) .leaf))))) (nat_lit
  324518553658426731287855159578624) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426731287855159582720) (nat_lit 51) .leaf) (nat_lit
  324518553658426731287855176359936) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731287855176364032) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731287855193141248) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731287855193141264) (nat_lit 51) .leaf) (nat_lit
  324518553658426731288954671214592) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731288954687991808) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731288958966177792) (nat_lit 51) .leaf) (nat_lit
  324518553658426731289023390687232) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304347850838016) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731304348102426624) (nat_lit 51) .leaf) (nat_lit
  324518553658426731304348102430720) (nat_lit 51) .leaf))) (nat_lit
  324518553658426731304348119269376) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426731304348370862080) (nat_lit 51) .leaf) (nat_lit
  324518553658426731305451640590336) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426731568230642487296) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731568230660313088) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731568230660313104) (nat_lit 51) .leaf) (nat_lit
  324518553658426731568230893092864) (nat_lit 51) .leaf)) (nat_lit
  324518553658426731568230893096960) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426731568230910918656) (nat_lit 51) .leaf) (nat_lit
  324518553658426731568230910922752) (nat_lit 51) .leaf) (nat_lit
  324518553658426731568231161528320) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426731569398855766016) (nat_lit 51) .leaf) (nat_lit
  324518553658426731585823347572736) (nat_lit 51) .leaf)))) (nat_lit
  324518553658426731849705888677888) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426731849706139287552) (nat_lit 51) .leaf) (nat_lit
  324518553658426731849774590328832) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426735791454820511744) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735792554315362304) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426735792554332139520) (nat_lit 51) .leaf) (nat_lit
  324518553658426735809047006617600) (nat_lit 51) .leaf)) (nat_lit
  324518553658426735809047258210304) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  324518553658426735810150796369920) (nat_lit 51) .leaf) (nat_lit
  324518553658426736071830555074560) (nat_lit 51) .leaf) (nat_lit
  324518553658426736072929798266880) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426736072930048876544) (nat_lit 51) .leaf) (nat_lit
  324518553658426736074098011545600) (nat_lit 51) .leaf))) (nat_lit
  324518553658426736089422741180416) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426736089422991724544) (nat_lit 51) .leaf) (nat_lit
  324518553658426736090522234916864) (nat_lit 51) (.node .leaf (nat_lit
  324518553658426736090522252812288) (nat_lit 51) .leaf)) (nat_lit
  324518553658426736353305532829696) (nat_lit 51) (.node (.node .leaf (nat_lit
  324518553658426736353305783439360) (nat_lit 51) .leaf) (nat_lit
  324518553658426736354473746108416) (nat_lit 51) .leaf)) (nat_lit
  324518553658426736370897969479680) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  649037107316853458071011214831633) (nat_lit 51) .leaf) (nat_lit
  649037107316853458351386949394448) (nat_lit 51) .leaf) (nat_lit
  649037107316853458352555162607616) (nat_lit 51) (.node (.node .leaf (nat_lit
  649037107316853462874850799464448) (nat_lit 51) .leaf) (nat_lit
  649037107316853463155222239059968) (nat_lit 51) .leaf))))))
theorem hP40 : tP40.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 32767) As40 tP40) =
  true :=
  by decide +kernel
theorem hQ40 : tQ40.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 143165576) (nat_lit
  84) Et40 tP40 tQ40) = true :=
  by decide +kernel
theorem class40 : PoleClass 3 6 A40 E40 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V40 (nat_lit 84) tP40 tQ40 p l :=
  poleClass_of_checks F40 (As := As40) (nz := (nat_lit 32767)) (Es := Es40)
    (Et := Et40) (C := C40) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP40 hQ40 (by decide +kernel)
theorem codes40 : codesOk 3 6 (nat_lit 48) A40 E40 tE40 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 40. -/
def tL40 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit 1118498)
  (nat_lit 3) .leaf)) (nat_lit 1118737) (nat_lit 3) (.node (.node .leaf (nat_lit 1118738) (nat_lit
  3) .leaf) (nat_lit 1122577) (nat_lit 1) (.node .leaf (nat_lit 1122578) (nat_lit 3) .leaf)))
  (nat_lit 1122593) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 1122833) (nat_lit 3)
  .leaf) (nat_lit 1184017) (nat_lit 0) .leaf) (nat_lit 1184018) (nat_lit 2) (.node .leaf (nat_lit
  1184273) (nat_lit 2) .leaf)) (nat_lit 1188113) (nat_lit 0) (.node (.node .leaf (nat_lit 1249553)
  (nat_lit 0) .leaf) (nat_lit 2167057) (nat_lit 0) (.node .leaf (nat_lit 2167058) (nat_lit 2)
  .leaf)))) (nat_lit 2167073) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit
  2167313) (nat_lit 2) .leaf) (nat_lit 2171153) (nat_lit 0) .leaf) (nat_lit 17895697) (nat_lit 3)
  (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf)) (nat_lit 17895713) (nat_lit 3) (.node (.node
  .leaf (nat_lit 17895953) (nat_lit 3) .leaf) (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit
  17899809) (nat_lit 3) .leaf))) (nat_lit 18944273) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 18944289) (nat_lit 3) .leaf) (nat_lit 18948369) (nat_lit 1) (.node .leaf (nat_lit
  34677009) (nat_lit 3) .leaf)) (nat_lit 34677025) (nat_lit 3) (.node (.node .leaf (nat_lit
  35721489) (nat_lit 3) .leaf) (nat_lit 35721505) (nat_lit 3) (.node .leaf (nat_lit 35725585)
  (nat_lit 3) .leaf)))))
theorem labs40 : tL40.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V40 (nat_lit 84) tP40 tQ40 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 40 with their checks. -/
noncomputable def cert40 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 48), A40, E40, tE40, tL40, _, class40, codes40, labs40⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
