/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone17
public import QED.FourLoop.SetThree.Num.PoleAll.Cone18

/-!
# Classes of faces: tables of the pole orders

For the classes 46 to 47 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP46 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 3) (nat_lit
  1) (.node (.node .leaf (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) (.node .leaf
  (nat_lit 18) (nat_lit 2) .leaf))) (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf (nat_lit
  256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node .leaf (nat_lit 258) (nat_lit 2)
  .leaf)) (nat_lit 259) (nat_lit 2) (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit
  513) (nat_lit 18) .leaf))) (nat_lit 514) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit
  515) (nat_lit 2) .leaf) (nat_lit 768) (nat_lit 17) (.node .leaf (nat_lit 769) (nat_lit 18)
  .leaf)) (nat_lit 770) (nat_lit 2) (.node (.node .leaf (nat_lit 771) (nat_lit 2) .leaf) (nat_lit
  4096) (nat_lit 25) .leaf)) (nat_lit 4097) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4098)
  (nat_lit 2) .leaf) (nat_lit 4099) (nat_lit 2) (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf))
  (nat_lit 8193) (nat_lit 26) (.node (.node .leaf (nat_lit 8194) (nat_lit 2) .leaf) (nat_lit 8195)
  (nat_lit 2) .leaf)))) (nat_lit 65536) (nat_lit 33) (.node (.node (.node (.node (.node .leaf
  (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 65538) (nat_lit 2) (.node .leaf (nat_lit 65539)
  (nat_lit 2) .leaf)) (nat_lit 65540) (nat_lit 2) (.node (.node .leaf (nat_lit 65552) (nat_lit 10)
  .leaf) (nat_lit 65553) (nat_lit 3) (.node .leaf (nat_lit 65554) (nat_lit 3) .leaf))) (nat_lit
  65792) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 65793) (nat_lit 3) .leaf) (nat_lit
  65794) (nat_lit 3) (.node .leaf (nat_lit 65795) (nat_lit 3) .leaf)) (nat_lit 65796) (nat_lit 3)
  (.node (.node .leaf (nat_lit 66048) (nat_lit 18) .leaf) (nat_lit 66049) (nat_lit 19) .leaf)))
  (nat_lit 66050) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 66051) (nat_lit 3) .leaf)
  (nat_lit 66052) (nat_lit 3) (.node .leaf (nat_lit 66304) (nat_lit 18) .leaf)) (nat_lit 66305)
  (nat_lit 19) (.node (.node .leaf (nat_lit 66306) (nat_lit 3) .leaf) (nat_lit 66307) (nat_lit 3)
  .leaf)) (nat_lit 66308) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 69632) (nat_lit 26)
  .leaf) (nat_lit 69633) (nat_lit 3) (.node .leaf (nat_lit 69634) (nat_lit 3) .leaf)) (nat_lit
  69635) (nat_lit 3) (.node (.node .leaf (nat_lit 69636) (nat_lit 3) .leaf) (nat_lit 73728)
  (nat_lit 26) .leaf))))) (nat_lit 73729) (nat_lit 27) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 73730) (nat_lit 3) .leaf) (nat_lit 73731) (nat_lit 3) (.node .leaf (nat_lit
  73732) (nat_lit 3) .leaf)) (nat_lit 131072) (nat_lit 33) (.node (.node .leaf (nat_lit 131073)
  (nat_lit 34) .leaf) (nat_lit 131074) (nat_lit 2) (.node .leaf (nat_lit 131075) (nat_lit 2)
  .leaf))) (nat_lit 131076) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 131088) (nat_lit 34)
  .leaf) (nat_lit 131089) (nat_lit 35) (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf)) (nat_lit
  131329) (nat_lit 35) (.node (.node .leaf (nat_lit 131330) (nat_lit 3) .leaf) (nat_lit 131331)
  (nat_lit 3) .leaf))) (nat_lit 131332) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  131584) (nat_lit 18) .leaf) (nat_lit 131585) (nat_lit 19) (.node .leaf (nat_lit 131586) (nat_lit
  3) .leaf)) (nat_lit 131587) (nat_lit 3) (.node (.node .leaf (nat_lit 131588) (nat_lit 3) .leaf)
  (nat_lit 131840) (nat_lit 18) .leaf)) (nat_lit 131841) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 131842) (nat_lit 3) .leaf) (nat_lit 131843) (nat_lit 3) (.node .leaf (nat_lit 131844)
  (nat_lit 3) .leaf)) (nat_lit 135168) (nat_lit 34) (.node (.node .leaf (nat_lit 135169) (nat_lit
  35) .leaf) (nat_lit 135170) (nat_lit 3) .leaf)))) (nat_lit 135171) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 135172) (nat_lit 3) .leaf) (nat_lit 135424) (nat_lit 34)
  (.node .leaf (nat_lit 135425) (nat_lit 35) .leaf)) (nat_lit 135426) (nat_lit 3) (.node (.node
  .leaf (nat_lit 135427) (nat_lit 3) .leaf) (nat_lit 135428) (nat_lit 3) .leaf)) (nat_lit 139264)
  (nat_lit 26) (.node (.node (.node .leaf (nat_lit 139265) (nat_lit 27) .leaf) (nat_lit 139266)
  (nat_lit 3) (.node .leaf (nat_lit 139267) (nat_lit 3) .leaf)) (nat_lit 139268) (nat_lit 3)
  (.node (.node .leaf (nat_lit 196609) (nat_lit 34) .leaf) (nat_lit 196610) (nat_lit 2) .leaf)))
  (nat_lit 196611) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 196864) (nat_lit 34)
  .leaf) (nat_lit 196865) (nat_lit 35) (.node .leaf (nat_lit 196866) (nat_lit 3) .leaf)) (nat_lit
  196867) (nat_lit 3) (.node (.node .leaf (nat_lit 196868) (nat_lit 3) .leaf) (nat_lit 197120)
  (nat_lit 18) .leaf)) (nat_lit 197121) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 197122)
  (nat_lit 3) .leaf) (nat_lit 197123) (nat_lit 3) (.node .leaf (nat_lit 197124) (nat_lit 3)
  .leaf)) (nat_lit 197377) (nat_lit 19) (.node (.node .leaf (nat_lit 197378) (nat_lit 3) .leaf)
  (nat_lit 197379) (nat_lit 3) .leaf)))))) (nat_lit 197380) (nat_lit 3) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 200704) (nat_lit 34) .leaf) (nat_lit 200705) (nat_lit
  35) (.node .leaf (nat_lit 200706) (nat_lit 3) .leaf)) (nat_lit 200707) (nat_lit 3) (.node (.node
  .leaf (nat_lit 200960) (nat_lit 34) .leaf) (nat_lit 200961) (nat_lit 35) (.node .leaf (nat_lit
  200962) (nat_lit 3) .leaf))) (nat_lit 200963) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  200964) (nat_lit 3) .leaf) (nat_lit 201217) (nat_lit 19) (.node .leaf (nat_lit 201218) (nat_lit
  3) .leaf)) (nat_lit 201219) (nat_lit 3) (.node (.node .leaf (nat_lit 201220) (nat_lit 3) .leaf)
  (nat_lit 204801) (nat_lit 27) .leaf))) (nat_lit 204802) (nat_lit 3) (.node (.node (.node (.node
  .leaf (nat_lit 204803) (nat_lit 3) .leaf) (nat_lit 205057) (nat_lit 27) (.node .leaf (nat_lit
  205058) (nat_lit 3) .leaf)) (nat_lit 205059) (nat_lit 3) (.node (.node .leaf (nat_lit 205060)
  (nat_lit 3) .leaf) (nat_lit 1048576) (nat_lit 41) .leaf)) (nat_lit 1048592) (nat_lit 10) (.node
  (.node (.node .leaf (nat_lit 1048608) (nat_lit 10) .leaf) (nat_lit 1048832) (nat_lit 18) (.node
  .leaf (nat_lit 1049088) (nat_lit 18) .leaf)) (nat_lit 2097152) (nat_lit 41) (.node (.node .leaf
  (nat_lit 2097168) (nat_lit 42) .leaf) (nat_lit 2097408) (nat_lit 42) .leaf)))) (nat_lit
  16777216) (nat_lit 49) (.node (.node (.node (.node (.node .leaf (nat_lit 268435456) (nat_lit 57)
  .leaf) (nat_lit 268435472) (nat_lit 10) (.node .leaf (nat_lit 268435712) (nat_lit 18) .leaf))
  (nat_lit 268435968) (nat_lit 18) (.node (.node .leaf (nat_lit 268436224) (nat_lit 18) .leaf)
  (nat_lit 268436225) (nat_lit 18) (.node .leaf (nat_lit 268501760) (nat_lit 18) .leaf))) (nat_lit
  268501761) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 268501762) (nat_lit 3) .leaf)
  (nat_lit 285212672) (nat_lit 50) (.node .leaf (nat_lit 536871168) (nat_lit 58) .leaf)) (nat_lit
  536871424) (nat_lit 18) (.node (.node .leaf (nat_lit 536871680) (nat_lit 18) .leaf) (nat_lit
  553648384) (nat_lit 58) .leaf))) (nat_lit 4294967296) (nat_lit 65) (.node (.node (.node (.node
  .leaf (nat_lit 4294971392) (nat_lit 26) .leaf) (nat_lit 4294975488) (nat_lit 26) (.node .leaf
  (nat_lit 4294975489) (nat_lit 26) .leaf)) (nat_lit 4295041024) (nat_lit 26) (.node (.node .leaf
  (nat_lit 4295041025) (nat_lit 27) .leaf) (nat_lit 4295041026) (nat_lit 3) .leaf)) (nat_lit
  4296015872) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 4297064448) (nat_lit 42) .leaf)
  (nat_lit 4297064464) (nat_lit 42) (.node .leaf (nat_lit 4311744512) (nat_lit 50) .leaf))
  (nat_lit 8589938688) (nat_lit 66) (.node (.node .leaf (nat_lit 8589942784) (nat_lit 26) .leaf)
  (nat_lit 8590983168) (nat_lit 66) .leaf))))) (nat_lit 8590987264) (nat_lit 66) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 8592031744) (nat_lit 42) .leaf) (nat_lit 8606711808)
  (nat_lit 66) (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf)) (nat_lit 68719476752)
  (nat_lit 10) (.node (.node .leaf (nat_lit 68719476992) (nat_lit 18) .leaf) (nat_lit 68719477248)
  (nat_lit 18) (.node .leaf (nat_lit 68719477504) (nat_lit 18) .leaf))) (nat_lit 68719542272)
  (nat_lit 34) (.node (.node (.node .leaf (nat_lit 68719542288) (nat_lit 11) .leaf) (nat_lit
  68719542528) (nat_lit 19) (.node .leaf (nat_lit 68719542784) (nat_lit 19) .leaf)) (nat_lit
  68719543040) (nat_lit 19) (.node (.node .leaf (nat_lit 68719607808) (nat_lit 34) .leaf) (nat_lit
  68719607809) (nat_lit 34) .leaf))) (nat_lit 68719607810) (nat_lit 2) (.node (.node (.node (.node
  .leaf (nat_lit 68719607824) (nat_lit 35) .leaf) (nat_lit 68719607825) (nat_lit 35) (.node .leaf
  (nat_lit 68719608064) (nat_lit 35) .leaf)) (nat_lit 68719608065) (nat_lit 35) (.node (.node
  .leaf (nat_lit 68719608066) (nat_lit 3) .leaf) (nat_lit 68719608320) (nat_lit 19) .leaf))
  (nat_lit 68719608321) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 68719608322) (nat_lit 3)
  .leaf) (nat_lit 68719608576) (nat_lit 19) (.node .leaf (nat_lit 68719608577) (nat_lit 19)
  .leaf)) (nat_lit 68719608578) (nat_lit 3) (.node (.node .leaf (nat_lit 68719611904) (nat_lit 34)
  .leaf) (nat_lit 68719611905) (nat_lit 35) .leaf)))) (nat_lit 68719611906) (nat_lit 3) (.node
  (.node (.node (.node (.node .leaf (nat_lit 68719612160) (nat_lit 35) .leaf) (nat_lit
  68719612161) (nat_lit 35) (.node .leaf (nat_lit 68719612162) (nat_lit 3) .leaf)) (nat_lit
  68719673345) (nat_lit 34) (.node (.node .leaf (nat_lit 68719673346) (nat_lit 2) .leaf) (nat_lit
  68719673347) (nat_lit 2) .leaf)) (nat_lit 68719673600) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 68719673601) (nat_lit 35) .leaf) (nat_lit 68719673602) (nat_lit 3) (.node .leaf
  (nat_lit 68719673603) (nat_lit 3) .leaf)) (nat_lit 68719673604) (nat_lit 3) (.node (.node .leaf
  (nat_lit 68719673856) (nat_lit 19) .leaf) (nat_lit 68719673857) (nat_lit 19) .leaf))) (nat_lit
  68719673858) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 68719673859) (nat_lit 3)
  .leaf) (nat_lit 68719673860) (nat_lit 3) (.node .leaf (nat_lit 68719674112) (nat_lit 19) .leaf))
  (nat_lit 68719674113) (nat_lit 19) (.node (.node .leaf (nat_lit 68719674114) (nat_lit 3) .leaf)
  (nat_lit 68719674115) (nat_lit 3) .leaf)) (nat_lit 68719674116) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 68719677440) (nat_lit 34) .leaf) (nat_lit 68719677441) (nat_lit 35) (.node .leaf
  (nat_lit 68719677442) (nat_lit 3) .leaf)) (nat_lit 68719677443) (nat_lit 3) (.node (.node .leaf
  (nat_lit 68719677696) (nat_lit 35) .leaf) (nat_lit 68719677697) (nat_lit 35) .leaf)))))))
  (nat_lit 68719677698) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 68719677699) (nat_lit 3) .leaf) (nat_lit 68719677700) (nat_lit 3) (.node .leaf (nat_lit
  68719677952) (nat_lit 19) .leaf)) (nat_lit 68719677953) (nat_lit 19) (.node (.node .leaf
  (nat_lit 68719677954) (nat_lit 3) .leaf) (nat_lit 68719677955) (nat_lit 3) (.node .leaf (nat_lit
  68719677956) (nat_lit 3) .leaf))) (nat_lit 68719681537) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 68719681538) (nat_lit 3) .leaf) (nat_lit 68719681539) (nat_lit 3) (.node .leaf (nat_lit
  68719681792) (nat_lit 27) .leaf)) (nat_lit 68719681793) (nat_lit 27) (.node (.node .leaf
  (nat_lit 68719681794) (nat_lit 3) .leaf) (nat_lit 68719681795) (nat_lit 3) .leaf))) (nat_lit
  68719681796) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 68720525312) (nat_lit 42)
  .leaf) (nat_lit 68720525328) (nat_lit 11) (.node .leaf (nat_lit 68720525568) (nat_lit 19)
  .leaf)) (nat_lit 68720525824) (nat_lit 19) (.node (.node .leaf (nat_lit 68721573888) (nat_lit
  42) .leaf) (nat_lit 68721573904) (nat_lit 43) .leaf)) (nat_lit 68721574144) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 68987912192) (nat_lit 58) .leaf) (nat_lit 68987912208) (nat_lit 11)
  (.node .leaf (nat_lit 68987912448) (nat_lit 19) .leaf)) (nat_lit 68987912704) (nat_lit 19)
  (.node (.node .leaf (nat_lit 68987912960) (nat_lit 19) .leaf) (nat_lit 68987978240) (nat_lit 19)
  .leaf)))) (nat_lit 68987978496) (nat_lit 19) (.node (.node (.node (.node (.node .leaf (nat_lit
  68988044032) (nat_lit 19) .leaf) (nat_lit 68988044033) (nat_lit 19) (.node .leaf (nat_lit
  68988044034) (nat_lit 3) .leaf)) (nat_lit 69256347904) (nat_lit 59) (.node (.node .leaf (nat_lit
  69256348160) (nat_lit 19) .leaf) (nat_lit 69256348416) (nat_lit 19) (.node .leaf (nat_lit
  69256413952) (nat_lit 19) .leaf))) (nat_lit 69273125120) (nat_lit 59) (.node (.node (.node .leaf
  (nat_lit 73014444032) (nat_lit 66) .leaf) (nat_lit 73014513664) (nat_lit 27) (.node .leaf
  (nat_lit 73014583296) (nat_lit 27) .leaf)) (nat_lit 73014583297) (nat_lit 27) (.node (.node
  .leaf (nat_lit 73014583298) (nat_lit 3) .leaf) (nat_lit 73015492608) (nat_lit 43) .leaf)))
  (nat_lit 73016541184) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 73016541200)
  (nat_lit 43) .leaf) (nat_lit 73299656704) (nat_lit 51) (.node .leaf (nat_lit 77309415424)
  (nat_lit 66) .leaf)) (nat_lit 77309485056) (nat_lit 27) (.node (.node .leaf (nat_lit
  77310459904) (nat_lit 67) .leaf) (nat_lit 77310464000) (nat_lit 67) .leaf)) (nat_lit
  77311508480) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 77326188544) (nat_lit 66) .leaf)
  (nat_lit 137438953472) (nat_lit 73) (.node .leaf (nat_lit 137438953728) (nat_lit 74) .leaf))
  (nat_lit 137438953984) (nat_lit 18) (.node (.node .leaf (nat_lit 137439019008) (nat_lit 74)
  .leaf) (nat_lit 137439019024) (nat_lit 75) .leaf))))) (nat_lit 137439019264) (nat_lit 75) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 137439019520) (nat_lit 19) .leaf) (nat_lit
  137439019776) (nat_lit 19) (.node .leaf (nat_lit 137439084544) (nat_lit 34) .leaf)) (nat_lit
  137439084560) (nat_lit 35) (.node (.node .leaf (nat_lit 137439084800) (nat_lit 35) .leaf)
  (nat_lit 137439085056) (nat_lit 19) (.node .leaf (nat_lit 137439085312) (nat_lit 19) .leaf)))
  (nat_lit 137439150081) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 137439150336) (nat_lit
  35) .leaf) (nat_lit 137439150337) (nat_lit 35) (.node .leaf (nat_lit 137439150338) (nat_lit 3)
  .leaf)) (nat_lit 137439150592) (nat_lit 19) (.node (.node .leaf (nat_lit 137439150593) (nat_lit
  19) .leaf) (nat_lit 137439150594) (nat_lit 3) .leaf))) (nat_lit 137439150848) (nat_lit 19)
  (.node (.node (.node (.node .leaf (nat_lit 137439150849) (nat_lit 19) .leaf) (nat_lit
  137439150850) (nat_lit 3) (.node .leaf (nat_lit 137439154176) (nat_lit 34) .leaf)) (nat_lit
  137439154177) (nat_lit 35) (.node (.node .leaf (nat_lit 137439154432) (nat_lit 35) .leaf)
  (nat_lit 137439154433) (nat_lit 35) .leaf)) (nat_lit 137439154434) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 137439154688) (nat_lit 19) .leaf) (nat_lit 137439154689) (nat_lit 19)
  (.node .leaf (nat_lit 137439154690) (nat_lit 3) .leaf)) (nat_lit 137440002048) (nat_lit 74)
  (.node (.node .leaf (nat_lit 137440002064) (nat_lit 75) .leaf) (nat_lit 137440002304) (nat_lit
  75) .leaf)))) (nat_lit 137440002560) (nat_lit 19) (.node (.node (.node (.node (.node .leaf
  (nat_lit 137440067584) (nat_lit 74) .leaf) (nat_lit 137440067600) (nat_lit 75) (.node .leaf
  (nat_lit 137440067840) (nat_lit 75) .leaf)) (nat_lit 137440068096) (nat_lit 19) (.node (.node
  .leaf (nat_lit 137441050624) (nat_lit 42) .leaf) (nat_lit 137441050640) (nat_lit 43) .leaf))
  (nat_lit 137441050880) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 137707388928) (nat_lit
  74) .leaf) (nat_lit 137707388944) (nat_lit 75) (.node .leaf (nat_lit 137707389184) (nat_lit 75)
  .leaf)) (nat_lit 137707389440) (nat_lit 19) (.node (.node .leaf (nat_lit 137707389696) (nat_lit
  19) .leaf) (nat_lit 137707454720) (nat_lit 75) .leaf))) (nat_lit 137707454976) (nat_lit 19)
  (.node (.node (.node (.node .leaf (nat_lit 137707455232) (nat_lit 19) .leaf) (nat_lit
  137707520512) (nat_lit 19) (.node .leaf (nat_lit 137707520768) (nat_lit 19) .leaf)) (nat_lit
  137707586304) (nat_lit 19) (.node (.node .leaf (nat_lit 137707586305) (nat_lit 19) .leaf)
  (nat_lit 137707586306) (nat_lit 3) .leaf)) (nat_lit 137975824640) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 137975824896) (nat_lit 19) .leaf) (nat_lit 137975825152) (nat_lit 19)
  (.node .leaf (nat_lit 137975890432) (nat_lit 19) .leaf)) (nat_lit 137975890688) (nat_lit 19)
  (.node (.node .leaf (nat_lit 137975956224) (nat_lit 19) .leaf) (nat_lit 141733920768) (nat_lit
  74) .leaf)))))) (nat_lit 141733921024) (nat_lit 74) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 141733986304) (nat_lit 74) .leaf) (nat_lit 141733986560) (nat_lit 75)
  (.node .leaf (nat_lit 141734055936) (nat_lit 35) .leaf)) (nat_lit 141734056192) (nat_lit 35)
  (.node (.node .leaf (nat_lit 141734125569) (nat_lit 27) .leaf) (nat_lit 141734125824) (nat_lit
  27) (.node .leaf (nat_lit 141734125825) (nat_lit 27) .leaf))) (nat_lit 141734125826) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 141734969344) (nat_lit 75) .leaf) (nat_lit 141734969600)
  (nat_lit 75) (.node .leaf (nat_lit 141735034880) (nat_lit 75) .leaf)) (nat_lit 141735035136)
  (nat_lit 75) (.node (.node .leaf (nat_lit 141736017920) (nat_lit 43) .leaf) (nat_lit
  141736017936) (nat_lit 43) .leaf))) (nat_lit 141736018176) (nat_lit 43) (.node (.node (.node
  (.node .leaf (nat_lit 142002356224) (nat_lit 74) .leaf) (nat_lit 142002356480) (nat_lit 75)
  (.node .leaf (nat_lit 142002422016) (nat_lit 75) .leaf)) (nat_lit 142287569152) (nat_lit 59)
  (.node (.node .leaf (nat_lit 146028888064) (nat_lit 66) .leaf) (nat_lit 146028957696) (nat_lit
  67) .leaf)) (nat_lit 146029027328) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  146029936640) (nat_lit 67) .leaf) (nat_lit 146030006272) (nat_lit 67) (.node .leaf (nat_lit
  146030985216) (nat_lit 43) .leaf)) (nat_lit 146314100736) (nat_lit 67) (.node (.node .leaf
  (nat_lit 206158495744) (nat_lit 74) .leaf) (nat_lit 206158496000) (nat_lit 75) .leaf))))
  (nat_lit 206158561280) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit
  206158561536) (nat_lit 35) .leaf) (nat_lit 206158561792) (nat_lit 19) (.node .leaf (nat_lit
  206158627072) (nat_lit 35) .leaf)) (nat_lit 206158627328) (nat_lit 19) (.node (.node .leaf
  (nat_lit 206158627584) (nat_lit 19) .leaf) (nat_lit 206159544320) (nat_lit 74) .leaf)) (nat_lit
  206159544576) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 206159610112) (nat_lit 35) .leaf)
  (nat_lit 206159610368) (nat_lit 19) (.node .leaf (nat_lit 206160593152) (nat_lit 43) .leaf))
  (nat_lit 206426865664) (nat_lit 74) (.node (.node .leaf (nat_lit 206426865920) (nat_lit 75)
  .leaf) (nat_lit 206426931200) (nat_lit 74) .leaf))) (nat_lit 206426931456) (nat_lit 75) (.node
  (.node (.node (.node .leaf (nat_lit 206426931712) (nat_lit 19) .leaf) (nat_lit 206426996992)
  (nat_lit 35) (.node .leaf (nat_lit 206426997248) (nat_lit 19) .leaf)) (nat_lit 206426997504)
  (nat_lit 19) (.node (.node .leaf (nat_lit 206427062784) (nat_lit 19) .leaf) (nat_lit
  206427063040) (nat_lit 19) .leaf)) (nat_lit 206427914496) (nat_lit 75) (.node (.node (.node
  .leaf (nat_lit 206427980032) (nat_lit 75) .leaf) (nat_lit 206427980288) (nat_lit 19) (.node
  .leaf (nat_lit 206695301376) (nat_lit 59) .leaf)) (nat_lit 206695301632) (nat_lit 19) (.node
  (.node .leaf (nat_lit 206695366912) (nat_lit 59) .leaf) (nat_lit 206695367168) (nat_lit 19)
  .leaf))))) (nat_lit 206695367424) (nat_lit 19) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 206695432704) (nat_lit 19) .leaf) (nat_lit 206695432960) (nat_lit 19) (.node .leaf
  (nat_lit 206695498496) (nat_lit 19) .leaf)) (nat_lit 210453397504) (nat_lit 74) (.node (.node
  .leaf (nat_lit 210453397760) (nat_lit 74) .leaf) (nat_lit 210453463040) (nat_lit 74) (.node
  .leaf (nat_lit 210453463296) (nat_lit 75) .leaf))) (nat_lit 210453528576) (nat_lit 34) (.node
  (.node (.node .leaf (nat_lit 210453528832) (nat_lit 35) .leaf) (nat_lit 210453598464) (nat_lit
  35) (.node .leaf (nat_lit 210453598720) (nat_lit 19) .leaf)) (nat_lit 210454446080) (nat_lit 75)
  (.node (.node .leaf (nat_lit 210454446336) (nat_lit 75) .leaf) (nat_lit 210454511616) (nat_lit
  75) .leaf))) (nat_lit 210454511872) (nat_lit 75) (.node (.node (.node (.node .leaf (nat_lit
  210454577152) (nat_lit 35) .leaf) (nat_lit 210454577408) (nat_lit 35) (.node .leaf (nat_lit
  210454577664) (nat_lit 19) .leaf)) (nat_lit 210455560192) (nat_lit 43) (.node (.node .leaf
  (nat_lit 210455560448) (nat_lit 43) .leaf) (nat_lit 210721832960) (nat_lit 74) .leaf)) (nat_lit
  210721833216) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 210721898496) (nat_lit 74) .leaf)
  (nat_lit 210721898752) (nat_lit 75) (.node .leaf (nat_lit 210721964288) (nat_lit 35) .leaf))
  (nat_lit 210721964544) (nat_lit 19) (.node (.node .leaf (nat_lit 210722034176) (nat_lit 19)
  .leaf) (nat_lit 210722881536) (nat_lit 75) .leaf)))) (nat_lit 210722881792) (nat_lit 75) (.node
  (.node (.node (.node (.node .leaf (nat_lit 210722947072) (nat_lit 75) .leaf) (nat_lit
  210722947328) (nat_lit 75) (.node .leaf (nat_lit 210722947584) (nat_lit 19) .leaf)) (nat_lit
  210723012864) (nat_lit 35) (.node (.node .leaf (nat_lit 210723013120) (nat_lit 19) .leaf)
  (nat_lit 210990268672) (nat_lit 59) .leaf)) (nat_lit 210990334208) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 210990334464) (nat_lit 19) .leaf) (nat_lit 210990400000) (nat_lit 19)
  (.node .leaf (nat_lit 214748430336) (nat_lit 66) .leaf)) (nat_lit 214748430592) (nat_lit 67)
  (.node (.node .leaf (nat_lit 214748499968) (nat_lit 35) .leaf) (nat_lit 214748500224) (nat_lit
  35) .leaf))) (nat_lit 214748569856) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  214749478912) (nat_lit 67) .leaf) (nat_lit 214749479168) (nat_lit 67) (.node .leaf (nat_lit
  214749548544) (nat_lit 35) .leaf)) (nat_lit 214749548800) (nat_lit 35) (.node (.node .leaf
  (nat_lit 214750527488) (nat_lit 43) .leaf) (nat_lit 214750527744) (nat_lit 43) .leaf)) (nat_lit
  215016865792) (nat_lit 66) (.node (.node (.node .leaf (nat_lit 215016866048) (nat_lit 67) .leaf)
  (nat_lit 215016935680) (nat_lit 35) (.node .leaf (nat_lit 215017914368) (nat_lit 67) .leaf))
  (nat_lit 215017914624) (nat_lit 67) (.node (.node .leaf (nat_lit 215017984256) (nat_lit 35)
  .leaf) (nat_lit 215302078720) (nat_lit 59) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ46 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  4951760157141521099596496896) (nat_lit 48) .leaf) (nat_lit 4951760157141521099596496897)
  (nat_lit 49) .leaf) (nat_lit 4951760157141521099596496912) (nat_lit 49) (.node .leaf (nat_lit
  4951760157141521099596497152) (nat_lit 49) .leaf)) (nat_lit 4951760157141521099596497153)
  (nat_lit 50) (.node (.node .leaf (nat_lit 4951760157141521099596497168) (nat_lit 49) .leaf)
  (nat_lit 4951760157141521099596497408) (nat_lit 49) (.node .leaf (nat_lit
  4951760157141521099596497409) (nat_lit 50) .leaf))) (nat_lit 4951760157141521099596497664)
  (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit 4951760157141521099596497665) (nat_lit
  50) .leaf) (nat_lit 4951760157141521099596500992) (nat_lit 49) .leaf) (nat_lit
  4951760157141521099596500993) (nat_lit 50) (.node .leaf (nat_lit 4951760157141521099596562432)
  (nat_lit 49) .leaf)) (nat_lit 4951760157141521099596562433) (nat_lit 50) (.node (.node .leaf
  (nat_lit 4951760157141521099596562448) (nat_lit 50) .leaf) (nat_lit
  4951760157141521099596562449) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596562688)
  (nat_lit 50) .leaf)))) (nat_lit 4951760157141521099596562689) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4951760157141521099596562690) (nat_lit 51) .leaf) (nat_lit
  4951760157141521099596562704) (nat_lit 50) .leaf) (nat_lit 4951760157141521099596562705)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596562706) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521099596562944) (nat_lit 50) (.node (.node .leaf (nat_lit
  4951760157141521099596562945) (nat_lit 51) .leaf) (nat_lit 4951760157141521099596562946)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596563200) (nat_lit 50) .leaf))) (nat_lit
  4951760157141521099596563201) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521099596563202) (nat_lit 51) .leaf) (nat_lit 4951760157141521099596566528)
  (nat_lit 50) .leaf) (nat_lit 4951760157141521099596566529) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521099596566530) (nat_lit 51) .leaf)) (nat_lit 4951760157141521099596566784)
  (nat_lit 50) (.node (.node .leaf (nat_lit 4951760157141521099596566785) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521099596566786) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521099596570624) (nat_lit 50) .leaf))))) (nat_lit 4951760157141521099596570625)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521099596628224) (nat_lit 50) .leaf) (nat_lit 4951760157141521099596628225)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521099596628241) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521099596628480) (nat_lit 50) .leaf)) (nat_lit 4951760157141521099596628481)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521099596628482) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521099596628483) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521099596628484) (nat_lit 51) .leaf))) (nat_lit 4951760157141521099596628736)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 4951760157141521099596628737) (nat_lit
  51) .leaf) (nat_lit 4951760157141521099596628738) (nat_lit 51) .leaf) (nat_lit
  4951760157141521099596628739) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596628740)
  (nat_lit 51) .leaf)) (nat_lit 4951760157141521099596632320) (nat_lit 50) (.node (.node .leaf
  (nat_lit 4951760157141521099596632321) (nat_lit 51) .leaf) (nat_lit
  4951760157141521099596632322) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596632323)
  (nat_lit 51) .leaf)))) (nat_lit 4951760157141521099596632324) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4951760157141521099596632576) (nat_lit 50) .leaf) (nat_lit
  4951760157141521099596632577) (nat_lit 51) .leaf) (nat_lit 4951760157141521099596632578)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596632579) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521099596632580) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521099596636416) (nat_lit 50) .leaf) (nat_lit 4951760157141521099596636417)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521099596636418) (nat_lit 51) .leaf))) (nat_lit
  4951760157141521099596636419) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521099596636420) (nat_lit 51) .leaf) (nat_lit 4951760157141521099596698115)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521099596698116) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521099596698371) (nat_lit 51) .leaf)) (nat_lit 4951760157141521099596698372)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521099596702211) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521099596702212) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521099597545472) (nat_lit 49) .leaf)))))) (nat_lit 4951760157141521099597545488)
  (nat_lit 50) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521099597545504) (nat_lit 50) .leaf) (nat_lit 4951760157141521099597545728)
  (nat_lit 49) .leaf) (nat_lit 4951760157141521099597545744) (nat_lit 50) (.node .leaf (nat_lit
  4951760157141521099597545984) (nat_lit 50) .leaf)) (nat_lit 4951760157141521099597546240)
  (nat_lit 50) (.node (.node .leaf (nat_lit 4951760157141521099598594048) (nat_lit 49) .leaf)
  (nat_lit 4951760157141521099598594304) (nat_lit 50) (.node .leaf (nat_lit
  4951760157141521099598594560) (nat_lit 50) .leaf))) (nat_lit 4951760157141521099864932608)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 4951760157141521099864932864) (nat_lit
  50) .leaf) (nat_lit 4951760157141521099864933120) (nat_lit 50) .leaf) (nat_lit
  4951760157141521099864998656) (nat_lit 50) (.node .leaf (nat_lit 4951760157141521099864998657)
  (nat_lit 51) .leaf)) (nat_lit 4951760157141521099881709824) (nat_lit 50) (.node (.node .leaf
  (nat_lit 4951760157141521103891464192) (nat_lit 49) .leaf) (nat_lit
  4951760157141521103891468288) (nat_lit 50) (.node .leaf (nat_lit 4951760157141521103891472384)
  (nat_lit 50) .leaf)))) (nat_lit 4951760157141521103891472385) (nat_lit 50) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4951760157141521103891537920) (nat_lit 50) .leaf) (nat_lit
  4951760157141521103891537921) (nat_lit 51) .leaf) (nat_lit 4951760157141521103892512768)
  (nat_lit 50) (.node .leaf (nat_lit 4951760157141521103892516864) (nat_lit 50) .leaf)) (nat_lit
  4951760157141521103893561344) (nat_lit 50) (.node (.node .leaf (nat_lit
  4951760157141521103908241408) (nat_lit 50) .leaf) (nat_lit 4951760157141521168315973888)
  (nat_lit 50) (.node .leaf (nat_lit 4951760157141521168315974144) (nat_lit 50) .leaf))) (nat_lit
  4951760157141521168315974400) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521168316039424) (nat_lit 51) .leaf) (nat_lit 4951760157141521168316039440)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521168316039680) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521168316039936) (nat_lit 51) .leaf)) (nat_lit 4951760157141521168316104960)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521168316104961) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521168316104976) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521168316104977) (nat_lit 51) .leaf))))) (nat_lit 4951760157141521168316105216)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521168316105217) (nat_lit 51) .leaf) (nat_lit 4951760157141521168316105218)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521168316105472) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521168316105473) (nat_lit 51) .leaf)) (nat_lit 4951760157141521168316105474)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521168316109056) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521168316109057) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521168316109058) (nat_lit 51) .leaf))) (nat_lit 4951760157141521168316109312)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 4951760157141521168316109313) (nat_lit
  51) .leaf) (nat_lit 4951760157141521168316109314) (nat_lit 51) .leaf) (nat_lit
  4951760157141521168316174849) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316174850)
  (nat_lit 51) .leaf)) (nat_lit 4951760157141521168316174851) (nat_lit 51) (.node (.node .leaf
  (nat_lit 4951760157141521168316174852) (nat_lit 51) .leaf) (nat_lit
  4951760157141521168316175105) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316175106)
  (nat_lit 51) .leaf)))) (nat_lit 4951760157141521168316175107) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4951760157141521168316175108) (nat_lit 51) .leaf) (nat_lit
  4951760157141521168316178945) (nat_lit 51) .leaf) (nat_lit 4951760157141521168316178946)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168316178947) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521168316178948) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521168317022208) (nat_lit 50) .leaf) (nat_lit 4951760157141521168317022224)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168317022464) (nat_lit 50) .leaf))) (nat_lit
  4951760157141521168317022480) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  4951760157141521168317022720) (nat_lit 51) .leaf) (nat_lit 4951760157141521168317022976)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168317087744) (nat_lit 50) .leaf)) (nat_lit
  4951760157141521168317087760) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521168317088000) (nat_lit 51) .leaf) (nat_lit 4951760157141521168317088016)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168317088256) (nat_lit 51) .leaf)))))))
  (nat_lit 4951760157141521168317088512) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 4951760157141521168318070784) (nat_lit 50) .leaf) (nat_lit
  4951760157141521168318070800) (nat_lit 51) .leaf) (nat_lit 4951760157141521168318071040)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168318071056) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521168318071296) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521168584409344) (nat_lit 51) .leaf) (nat_lit 4951760157141521168584409360)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521168584409600) (nat_lit 51) .leaf))) (nat_lit
  4951760157141521168584409856) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521168584475136) (nat_lit 51) .leaf) (nat_lit 4951760157141521168584475392)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521168584540928) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521168584540929) (nat_lit 51) .leaf)) (nat_lit 4951760157141521168584540930)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521168852845056) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521168852845312) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521168852910848) (nat_lit 51) .leaf)))) (nat_lit 4951760157141521168869622272)
  (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit 4951760157141521172610941184)
  (nat_lit 50) .leaf) (nat_lit 4951760157141521172611010816) (nat_lit 51) .leaf) (nat_lit
  4951760157141521172611080448) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521172611080449)
  (nat_lit 51) .leaf)) (nat_lit 4951760157141521172611080450) (nat_lit 51) (.node (.node .leaf
  (nat_lit 4951760157141521172611989504) (nat_lit 51) .leaf) (nat_lit
  4951760157141521172611989760) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521172612059136)
  (nat_lit 51) .leaf))) (nat_lit 4951760157141521172612059392) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141521172613038080) (nat_lit 51) .leaf) (nat_lit
  4951760157141521172613038096) (nat_lit 51) .leaf) (nat_lit 4951760157141521172613038336)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521172896153856) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521176907030528) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521176908009472) (nat_lit 51) .leaf) (nat_lit 4951760157141521176923738112)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521237035651584) (nat_lit 51) .leaf)))))
  (nat_lit 4951760157141521237035651585) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 4951760157141521237035651586) (nat_lit 51) .leaf) (nat_lit
  4951760157141521237035651840) (nat_lit 51) .leaf) (nat_lit 4951760157141521237035651841)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521237035651842) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521237036630288) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521237036630528) (nat_lit 51) .leaf) (nat_lit 4951760157141521237036630784)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521237037613328) (nat_lit 51) .leaf))) (nat_lit
  4951760157141521237037613568) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521237304017408) (nat_lit 51) .leaf) (nat_lit 4951760157141521237304017664)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521237304087296) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521237304087297) (nat_lit 51) .leaf)) (nat_lit 4951760157141521237304087298)
  (nat_lit 51) (.node (.node .leaf (nat_lit 4951760157141521237305000208) (nat_lit 51) .leaf)
  (nat_lit 4951760157141521237305000448) (nat_lit 51) (.node .leaf (nat_lit
  4951760157141521237305000704) (nat_lit 51) .leaf)))) (nat_lit 4951760157141521237572387328)
  (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit 4951760157141521237572387584)
  (nat_lit 51) .leaf) (nat_lit 4951760157141521237572453120) (nat_lit 51) .leaf) (nat_lit
  4951760157141521241330622976) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521241330622977)
  (nat_lit 51) .leaf)) (nat_lit 4951760157141521241330622978) (nat_lit 51) (.node (.node .leaf
  (nat_lit 4951760157141521241331601664) (nat_lit 51) .leaf) (nat_lit
  4951760157141521241331601920) (nat_lit 51) (.node .leaf (nat_lit 4951760157141521241332580368)
  (nat_lit 51) .leaf))) (nat_lit 4951760157141521241332580608) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141521241332580864) (nat_lit 51) .leaf) (nat_lit
  4951760157141521241598988800) (nat_lit 51) .leaf) (nat_lit 4951760157141521241599967488)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521241599967744) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521241600037376) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521241884131840) (nat_lit 51) .leaf) (nat_lit 4951760157141521245626573056)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521245627551744) (nat_lit 51) .leaf))))))
  (nat_lit 4951760157141521245627552000) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 4951760157141521245911716096) (nat_lit 51) .leaf) (nat_lit
  4951760157141521310319579648) (nat_lit 51) .leaf) (nat_lit 4951760157141521310319579904)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521310320558592) (nat_lit 51) .leaf)) (nat_lit
  4951760157141521310586966784) (nat_lit 51) (.node (.node .leaf (nat_lit
  4951760157141521310587945472) (nat_lit 51) .leaf) (nat_lit 4951760157141521310587945728)
  (nat_lit 51) (.node .leaf (nat_lit 4951760157141521314614551040) (nat_lit 51) .leaf))) (nat_lit
  4951760157141521314615529728) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  4951760157141521314615529984) (nat_lit 51) .leaf) (nat_lit 4951760157141521314899694080)
  (nat_lit 51) .leaf) (nat_lit 9903520314283042199192994304) (nat_lit 49) (.node .leaf (nat_lit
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
  (.node .leaf (nat_lit 9903520314283042199194108672) (nat_lit 50) .leaf) (nat_lit
  9903520314283042199194108673) (nat_lit 51) .leaf) (nat_lit 9903520314283042199194112256)
  (nat_lit 50) (.node .leaf (nat_lit 9903520314283042199194112257) (nat_lit 51) .leaf)) (nat_lit
  9903520314283042199194112512) (nat_lit 50) (.node (.node .leaf (nat_lit
  9903520314283042199194112513) (nat_lit 51) .leaf) (nat_lit 9903520314283042199195091200)
  (nat_lit 49) (.node .leaf (nat_lit 9903520314283042199195091456) (nat_lit 50) .leaf)))))
  (nat_lit 9903520314283042203489014016) (nat_lit 50) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 9903520314283042203489083648) (nat_lit 50) .leaf) (nat_lit
  9903520314283042203489083649) (nat_lit 51) .leaf) (nat_lit 9903520314283042203490062336)
  (nat_lit 50) (.node .leaf (nat_lit 9903520314283042203490062592) (nat_lit 50) .leaf)) (nat_lit
  9903520314283042267912606464) (nat_lit 51) (.node (.node .leaf (nat_lit
  9903520314283042267912606465) (nat_lit 51) .leaf) (nat_lit 9903520314283042267912676099)
  (nat_lit 51) (.node .leaf (nat_lit 9903520314283042267912676100) (nat_lit 51) .leaf))) (nat_lit
  9903520314283042267913585152) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  9903520314283042267913585408) (nat_lit 51) .leaf) (nat_lit 9903520314283042267913654784)
  (nat_lit 51) .leaf) (nat_lit 9903520314283042267913654785) (nat_lit 51) (.node .leaf (nat_lit
  9903520314283042267913654801) (nat_lit 51) .leaf)) (nat_lit 9903520314283042267913655040)
  (nat_lit 51) (.node (.node .leaf (nat_lit 9903520314283042267913655041) (nat_lit 51) .leaf)
  (nat_lit 9903520314283042267913655042) (nat_lit 51) (.node .leaf (nat_lit
  9903520314283042267914633728) (nat_lit 51) .leaf)))) (nat_lit 9903520314283042267914633984)
  (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit 9903520314283042268181041921)
  (nat_lit 51) .leaf) (nat_lit 9903520314283042268182020864) (nat_lit 51) .leaf) (nat_lit
  9903520314283042272208556544) (nat_lit 51) (.node .leaf (nat_lit 9903520314283042272208626176)
  (nat_lit 51) .leaf)) (nat_lit 9903520314283042272208626177) (nat_lit 51) (.node (.node .leaf
  (nat_lit 9903520314283042272209604864) (nat_lit 51) .leaf) (nat_lit
  9903520314283042272209605120) (nat_lit 51) (.node .leaf (nat_lit 9903520314283042272493769216)
  (nat_lit 51) .leaf))) (nat_lit 9903520314283042341196604161) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 9903520314283042341196604162) (nat_lit 51) .leaf) (nat_lit
  9903520314283042341197582864) (nat_lit 51) (.node .leaf (nat_lit 9903520314283042341197583104)
  (nat_lit 51) .leaf)) (nat_lit 9903520314283042341481747200) (nat_lit 51) (.node (.node .leaf
  (nat_lit 9903520314283042345509331456) (nat_lit 51) .leaf) (nat_lit
  9903520314283042414497309440) (nat_lit 51) (.node .leaf (nat_lit 14855280471424563371806171905)
  (nat_lit 51) .leaf))))))))
theorem hP46 : tP46.all (stepPk (nat_lit 157412216095654840456) (nat_lit 2047) As46 tP46) = true :=
  by decide +kernel
theorem hQ46 : tQ46.all (stepQk (nat_lit 157412216095654840456) (nat_lit 143165576) (nat_lit 68)
  Et46 tP46 tQ46) = true :=
  by decide +kernel
theorem class46 : PoleClass 3 6 A46 E46 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V46 (nat_lit 68) tP46 tQ46 p l :=
  poleClass_of_checks F46 (As := As46) (nz := (nat_lit 2047)) (Es := Es46)
    (Et := Et46) (C := C46) (mk := (nat_lit 1486337164665566081771673940372138214195227490509816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP46 hQ46 (by decide +kernel)
theorem codes46 : codesOk 3 6 (nat_lit 48) A46 E46 tE46 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 46. -/
def tL46 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) (.node (.node .leaf (nat_lit
  1118497) (nat_lit 3) .leaf) (nat_lit 1118498) (nat_lit 3) .leaf)) (nat_lit 1118513) (nat_lit 3)
  (.node (.node (.node .leaf (nat_lit 1118737) (nat_lit 1) .leaf) (nat_lit 1118738) (nat_lit 2)
  .leaf) (nat_lit 1118753) (nat_lit 2) (.node .leaf (nat_lit 1118993) (nat_lit 1) .leaf)))
  (nat_lit 1119009) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 1122577) (nat_lit 1)
  .leaf) (nat_lit 1122578) (nat_lit 2) .leaf) (nat_lit 1122593) (nat_lit 2) (.node .leaf (nat_lit
  1122833) (nat_lit 1) .leaf)) (nat_lit 1126673) (nat_lit 1) (.node (.node (.node .leaf (nat_lit
  1184017) (nat_lit 1) .leaf) (nat_lit 1184018) (nat_lit 2) .leaf) (nat_lit 1184033) (nat_lit 2)
  (.node .leaf (nat_lit 1184273) (nat_lit 1) .leaf)))) (nat_lit 1188113) (nat_lit 1) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1249553) (nat_lit 1) .leaf) (nat_lit 2167057) (nat_lit 0)
  .leaf) (nat_lit 2167058) (nat_lit 1) (.node .leaf (nat_lit 2167073) (nat_lit 1) .leaf)) (nat_lit
  2167313) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2167329) (nat_lit 1) .leaf) (nat_lit
  2171153) (nat_lit 0) .leaf) (nat_lit 2232593) (nat_lit 1) (.node .leaf (nat_lit 3215633)
  (nat_lit 0) .leaf))) (nat_lit 17895697) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  17895698) (nat_lit 3) .leaf) (nat_lit 17895699) (nat_lit 3) .leaf) (nat_lit 17895713) (nat_lit
  3) (.node .leaf (nat_lit 17895714) (nat_lit 3) .leaf)) (nat_lit 17895729) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 17895953) (nat_lit 3) .leaf) (nat_lit 17895954) (nat_lit 3) .leaf)
  (nat_lit 17895969) (nat_lit 3) (.node .leaf (nat_lit 17896209) (nat_lit 2) .leaf))))) (nat_lit
  17896225) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17899793)
  (nat_lit 3) .leaf) (nat_lit 17899794) (nat_lit 3) .leaf) (nat_lit 17899809) (nat_lit 3) (.node
  (.node .leaf (nat_lit 17900049) (nat_lit 1) .leaf) (nat_lit 17903889) (nat_lit 2) .leaf))
  (nat_lit 17961233) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17961234) (nat_lit 3) .leaf)
  (nat_lit 17961249) (nat_lit 3) .leaf) (nat_lit 17961489) (nat_lit 2) (.node .leaf (nat_lit
  17965329) (nat_lit 1) .leaf))) (nat_lit 18026769) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 18944273) (nat_lit 3) .leaf) (nat_lit 18944289) (nat_lit 3) .leaf) (nat_lit 18944529)
  (nat_lit 1) (.node .leaf (nat_lit 18944545) (nat_lit 2) .leaf)) (nat_lit 18948369) (nat_lit 1)
  (.node (.node (.node .leaf (nat_lit 18948625) (nat_lit 1) .leaf) (nat_lit 19009809) (nat_lit 2)
  .leaf) (nat_lit 34672913) (nat_lit 3) (.node .leaf (nat_lit 34672914) (nat_lit 3) .leaf))))
  (nat_lit 34672915) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 34672929)
  (nat_lit 3) .leaf) (nat_lit 34672930) (nat_lit 3) .leaf) (nat_lit 34673169) (nat_lit 3) (.node
  .leaf (nat_lit 34673170) (nat_lit 3) .leaf)) (nat_lit 34673185) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 34673425) (nat_lit 3) .leaf) (nat_lit 34673441) (nat_lit 3) .leaf) (nat_lit
  34677009) (nat_lit 3) (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf))) (nat_lit 34677265)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 34738449) (nat_lit 3) .leaf) (nat_lit
  34738465) (nat_lit 3) .leaf) (nat_lit 35721489) (nat_lit 3) (.node .leaf (nat_lit 35721505)
  (nat_lit 3) .leaf)) (nat_lit 35721745) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 35721761)
  (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) .leaf) (nat_lit 35725841) (nat_lit 1) (.node
  .leaf (nat_lit 52498977) (nat_lit 3) .leaf))))))
theorem labs46 : tL46.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V46 (nat_lit 68) tP46 tQ46 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 46 with their checks. -/
noncomputable def cert46 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 48), A46, E46, tE46, tL46, _, class46, codes46, labs46⟩

/-- The orders for the states without numerators. -/
def tP47 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17)
  (nat_lit 2) .leaf)) (nat_lit 33) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 256) (nat_lit
  17) .leaf) (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 274) (nat_lit 2) (.node .leaf (nat_lit 512)
  (nat_lit 17) .leaf))) (nat_lit 513) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 514)
  (nat_lit 2) .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4112) (nat_lit 10) (.node .leaf
  (nat_lit 4129) (nat_lit 10) .leaf)) (nat_lit 4130) (nat_lit 2) (.node (.node .leaf (nat_lit
  8192) (nat_lit 25) .leaf) (nat_lit 8208) (nat_lit 26) (.node .leaf (nat_lit 8224) (nat_lit 10)
  .leaf)))) (nat_lit 12288) (nat_lit 25) (.node (.node (.node (.node (.node .leaf (nat_lit 12304)
  (nat_lit 26) .leaf) (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 1048576) (nat_lit 41) (.node
  .leaf (nat_lit 1048832) (nat_lit 18) .leaf)) (nat_lit 1052672) (nat_lit 26) (.node (.node (.node
  .leaf (nat_lit 1056768) (nat_lit 26) .leaf) (nat_lit 1056784) (nat_lit 26) .leaf) (nat_lit
  1060864) (nat_lit 26) (.node .leaf (nat_lit 1060880) (nat_lit 26) .leaf))) (nat_lit 1114112)
  (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 1179648) (nat_lit 34) .leaf) (nat_lit
  2097152) (nat_lit 41) .leaf) (nat_lit 2097408) (nat_lit 42) (.node .leaf (nat_lit 2101248)
  (nat_lit 42) .leaf)) (nat_lit 2105344) (nat_lit 26) (.node (.node .leaf (nat_lit 2109440)
  (nat_lit 26) .leaf) (nat_lit 2109456) (nat_lit 26) (.node .leaf (nat_lit 2162688) (nat_lit 42)
  .leaf))))) (nat_lit 2166784) (nat_lit 42) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 2228224) (nat_lit 34) .leaf) (nat_lit 3149824) (nat_lit 42) .leaf) (nat_lit 3153920)
  (nat_lit 26) (.node .leaf (nat_lit 3158016) (nat_lit 26) .leaf)) (nat_lit 3215360) (nat_lit 42)
  (.node (.node (.node .leaf (nat_lit 3219456) (nat_lit 26) .leaf) (nat_lit 3280896) (nat_lit 34)
  .leaf) (nat_lit 16777216) (nat_lit 49) (.node .leaf (nat_lit 16777217) (nat_lit 2) .leaf)))
  (nat_lit 16777232) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 16777233) (nat_lit 3)
  .leaf) (nat_lit 16777234) (nat_lit 3) .leaf) (nat_lit 16777249) (nat_lit 11) (.node .leaf
  (nat_lit 16777250) (nat_lit 3) .leaf)) (nat_lit 16777472) (nat_lit 18) (.node (.node .leaf
  (nat_lit 16781345) (nat_lit 11) .leaf) (nat_lit 16781346) (nat_lit 3) (.node .leaf (nat_lit
  268435456) (nat_lit 57) .leaf)))) (nat_lit 4294967296) (nat_lit 65) (.node (.node (.node (.node
  (.node .leaf (nat_lit 4294967552) (nat_lit 18) .leaf) (nat_lit 4294971392) (nat_lit 26) .leaf)
  (nat_lit 4294975488) (nat_lit 26) (.node .leaf (nat_lit 4294979584) (nat_lit 26) .leaf))
  (nat_lit 4294979600) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 4296028160) (nat_lit 26)
  .leaf) (nat_lit 4563402752) (nat_lit 58) .leaf) (nat_lit 8589938688) (nat_lit 66) (.node .leaf
  (nat_lit 8589942784) (nat_lit 26) .leaf))) (nat_lit 8589946880) (nat_lit 26) (.node (.node
  (.node (.node .leaf (nat_lit 8858374144) (nat_lit 66) .leaf) (nat_lit 68719476736) (nat_lit 73)
  .leaf) (nat_lit 68719542272) (nat_lit 34) (.node .leaf (nat_lit 68719607808) (nat_lit 34)
  .leaf)) (nat_lit 68720656384) (nat_lit 34) (.node (.node .leaf (nat_lit 68736253952) (nat_lit
  50) .leaf) (nat_lit 68753031168) (nat_lit 50) (.node .leaf (nat_lit 68753031184) (nat_lit 50)
  .leaf)))))) (nat_lit 68753031424) (nat_lit 50) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 68987912192) (nat_lit 58) .leaf) (nat_lit 137439019008) (nat_lit 74) .leaf)
  (nat_lit 137439084544) (nat_lit 34) (.node .leaf (nat_lit 137455730688) (nat_lit 74) .leaf))
  (nat_lit 137455796224) (nat_lit 74) (.node (.node (.node .leaf (nat_lit 137472507904) (nat_lit
  50) .leaf) (nat_lit 137707388928) (nat_lit 74) .leaf) (nat_lit 1099511627776) (nat_lit 81)
  (.node .leaf (nat_lit 1099511628032) (nat_lit 18) .leaf))) (nat_lit 1099511631872) (nat_lit 26)
  (.node (.node (.node (.node .leaf (nat_lit 1099511635968) (nat_lit 26) .leaf) (nat_lit
  1099511635984) (nat_lit 26) .leaf) (nat_lit 1099511640080) (nat_lit 26) (.node .leaf (nat_lit
  1099512676352) (nat_lit 42) .leaf)) (nat_lit 1099512676608) (nat_lit 19) (.node (.node .leaf
  (nat_lit 1099512680448) (nat_lit 27) .leaf) (nat_lit 1099512684544) (nat_lit 27) (.node .leaf
  (nat_lit 1099512684560) (nat_lit 27) .leaf)))) (nat_lit 1099512688640) (nat_lit 27) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1099512688656) (nat_lit 27) .leaf) (nat_lit
  1099513724928) (nat_lit 42) .leaf) (nat_lit 1099513725184) (nat_lit 43) (.node .leaf (nat_lit
  1099513729024) (nat_lit 43) .leaf)) (nat_lit 1099513733120) (nat_lit 27) (.node (.node (.node
  .leaf (nat_lit 1099513737216) (nat_lit 27) .leaf) (nat_lit 1099513737232) (nat_lit 27) .leaf)
  (nat_lit 1099513790464) (nat_lit 42) (.node .leaf (nat_lit 1099513794560) (nat_lit 43) .leaf)))
  (nat_lit 1099514777600) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 1099514781696)
  (nat_lit 27) .leaf) (nat_lit 1099514785792) (nat_lit 27) .leaf) (nat_lit 1099514843136) (nat_lit
  43) (.node .leaf (nat_lit 1099514847232) (nat_lit 27) .leaf)) (nat_lit 1099514908672) (nat_lit
  35) (.node (.node .leaf (nat_lit 1099528404992) (nat_lit 50) .leaf) (nat_lit 1099528405248)
  (nat_lit 19) (.node .leaf (nat_lit 1099528409104) (nat_lit 11) .leaf))))) (nat_lit
  1099545182208) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1099545182224) (nat_lit 50) .leaf) (nat_lit 1099545182464) (nat_lit 51) .leaf) (nat_lit
  1103806595072) (nat_lit 66) (.node .leaf (nat_lit 1103806595328) (nat_lit 19) .leaf)) (nat_lit
  1103806599168) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1103806603264) (nat_lit 27)
  .leaf) (nat_lit 1103806607360) (nat_lit 27) .leaf) (nat_lit 1103806607376) (nat_lit 27) (.node
  .leaf (nat_lit 1103807651840) (nat_lit 27) .leaf))) (nat_lit 1103807655936) (nat_lit 27) (.node
  (.node (.node (.node .leaf (nat_lit 1103808704512) (nat_lit 27) .leaf) (nat_lit 1108101566464)
  (nat_lit 67) .leaf) (nat_lit 1108101570560) (nat_lit 27) (.node .leaf (nat_lit 1108101574656)
  (nat_lit 27) .leaf)) (nat_lit 1108102623232) (nat_lit 27) (.node (.node .leaf (nat_lit
  1108370001920) (nat_lit 67) .leaf) (nat_lit 1168231104512) (nat_lit 74) (.node .leaf (nat_lit
  1168232218624) (nat_lit 35) .leaf)))) (nat_lit 1168233332736) (nat_lit 35) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1168247881728) (nat_lit 51) .leaf) (nat_lit 1168264658944) (nat_lit
  51) .leaf) (nat_lit 1168264658960) (nat_lit 51) (.node .leaf (nat_lit 1168264659200) (nat_lit
  51) .leaf)) (nat_lit 1172794507264) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1236950646784) (nat_lit 74) .leaf) (nat_lit 1236951760896) (nat_lit 35) .leaf) (nat_lit
  1236967358464) (nat_lit 75) (.node .leaf (nat_lit 1236967424000) (nat_lit 75) .leaf))) (nat_lit
  1236984135680) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 1237219016704) (nat_lit
  74) .leaf) (nat_lit 2199023255552) (nat_lit 81) .leaf) (nat_lit 2199023259648) (nat_lit 82)
  (.node .leaf (nat_lit 2199023263744) (nat_lit 26) .leaf)) (nat_lit 2199024304128) (nat_lit 82)
  (.node (.node .leaf (nat_lit 2199024304384) (nat_lit 83) .leaf) (nat_lit 2199024308224) (nat_lit
  83) (.node .leaf (nat_lit 2199024312320) (nat_lit 27) .leaf))))))) (nat_lit 2199024316432)
  (nat_lit 27) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  2199025352704) (nat_lit 42) .leaf) (nat_lit 2199025352960) (nat_lit 43) .leaf) (nat_lit
  2199025356800) (nat_lit 43) (.node .leaf (nat_lit 2199025360896) (nat_lit 27) .leaf)) (nat_lit
  2199025364992) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 2199025365008) (nat_lit 27)
  .leaf) (nat_lit 2199026405376) (nat_lit 43) .leaf) (nat_lit 2199026409472) (nat_lit 27) (.node
  .leaf (nat_lit 2199026413568) (nat_lit 27) .leaf))) (nat_lit 2199026470912) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 2199026475008) (nat_lit 27) .leaf) (nat_lit 2199040032768)
  (nat_lit 82) .leaf) (nat_lit 2199040033024) (nat_lit 83) (.node .leaf (nat_lit 2199040036864)
  (nat_lit 82) .leaf)) (nat_lit 2199040040976) (nat_lit 27) (.node (.node .leaf (nat_lit
  2199041081344) (nat_lit 82) .leaf) (nat_lit 2199041081600) (nat_lit 83) (.node .leaf (nat_lit
  2199041085440) (nat_lit 83) .leaf)))) (nat_lit 2199041089552) (nat_lit 27) (.node (.node (.node
  (.node (.node .leaf (nat_lit 2199056809984) (nat_lit 50) .leaf) (nat_lit 2199056810240) (nat_lit
  51) .leaf) (nat_lit 2199056814096) (nat_lit 51) (.node .leaf (nat_lit 2203318222848) (nat_lit
  82) .leaf)) (nat_lit 2203318223104) (nat_lit 83) (.node (.node (.node .leaf (nat_lit
  2203318226944) (nat_lit 83) .leaf) (nat_lit 2203318231040) (nat_lit 27) .leaf) (nat_lit
  2203318235152) (nat_lit 27) (.node .leaf (nat_lit 2203319275520) (nat_lit 83) .leaf))) (nat_lit
  2203319279616) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 2203319283712) (nat_lit
  27) .leaf) (nat_lit 2203320328192) (nat_lit 27) .leaf) (nat_lit 2203320332288) (nat_lit 27)
  (.node .leaf (nat_lit 2203321380864) (nat_lit 27) .leaf)) (nat_lit 2207613194240) (nat_lit 67)
  (.node (.node .leaf (nat_lit 2207613198336) (nat_lit 27) .leaf) (nat_lit 2207613202432) (nat_lit
  27) (.node .leaf (nat_lit 2207614246912) (nat_lit 27) .leaf))))) (nat_lit 2207614251008)
  (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2207615299584) (nat_lit
  27) .leaf) (nat_lit 2267742732288) (nat_lit 82) .leaf) (nat_lit 2267742736384) (nat_lit 82)
  (.node .leaf (nat_lit 2267743780864) (nat_lit 82) .leaf)) (nat_lit 2267743784960) (nat_lit 83)
  (.node (.node (.node .leaf (nat_lit 2267744894976) (nat_lit 43) .leaf) (nat_lit 2267744899072)
  (nat_lit 43) .leaf) (nat_lit 2267746013184) (nat_lit 35) (.node .leaf (nat_lit 2267759509504)
  (nat_lit 83) .leaf))) (nat_lit 2267759513600) (nat_lit 83) (.node (.node (.node (.node .leaf
  (nat_lit 2267760558080) (nat_lit 83) .leaf) (nat_lit 2267760562176) (nat_lit 83) .leaf) (nat_lit
  2267776286720) (nat_lit 51) (.node .leaf (nat_lit 2267776286976) (nat_lit 51) .leaf)) (nat_lit
  2267776290832) (nat_lit 51) (.node (.node .leaf (nat_lit 2272037699584) (nat_lit 82) .leaf)
  (nat_lit 2272037703680) (nat_lit 83) (.node .leaf (nat_lit 2272038752256) (nat_lit 83) .leaf))))
  (nat_lit 2276601106432) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit
  2336462209024) (nat_lit 74) .leaf) (nat_lit 2336463323136) (nat_lit 75) .leaf) (nat_lit
  2336464437248) (nat_lit 35) (.node .leaf (nat_lit 2336478986240) (nat_lit 75) .leaf)) (nat_lit
  2336480100352) (nat_lit 75) (.node (.node (.node .leaf (nat_lit 2336495763456) (nat_lit 51)
  .leaf) (nat_lit 2341025611776) (nat_lit 75) .leaf) (nat_lit 3298535931904) (nat_lit 82) (.node
  .leaf (nat_lit 3298535936000) (nat_lit 83) .leaf))) (nat_lit 3298536980480) (nat_lit 42) (.node
  (.node (.node (.node .leaf (nat_lit 3298536984576) (nat_lit 43) .leaf) (nat_lit 3298536988672)
  (nat_lit 27) .leaf) (nat_lit 3298538033152) (nat_lit 43) (.node .leaf (nat_lit 3298538037248)
  (nat_lit 27) .leaf)) (nat_lit 3298538041344) (nat_lit 27) (.node (.node .leaf (nat_lit
  3298552709120) (nat_lit 82) .leaf) (nat_lit 3298552713216) (nat_lit 83) (.node .leaf (nat_lit
  3298553761792) (nat_lit 43) .leaf)))))) (nat_lit 3298553765888) (nat_lit 27) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 3298569490432) (nat_lit 51) .leaf) (nat_lit
  3302829850624) (nat_lit 82) .leaf) (nat_lit 3302829854720) (nat_lit 83) (.node .leaf (nat_lit
  3302830899200) (nat_lit 82) .leaf)) (nat_lit 3302830903296) (nat_lit 83) (.node (.node (.node
  .leaf (nat_lit 3302830907392) (nat_lit 27) .leaf) (nat_lit 3302831951872) (nat_lit 43) .leaf)
  (nat_lit 3302831955968) (nat_lit 27) (.node .leaf (nat_lit 3302831960064) (nat_lit 27) .leaf)))
  (nat_lit 3302833004544) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 3302833008640)
  (nat_lit 27) .leaf) (nat_lit 3302846631936) (nat_lit 83) .leaf) (nat_lit 3302847680512) (nat_lit
  83) (.node .leaf (nat_lit 3302847684608) (nat_lit 27) .leaf)) (nat_lit 3307124822016) (nat_lit
  67) (.node (.node .leaf (nat_lit 3307124826112) (nat_lit 27) .leaf) (nat_lit 3307125870592)
  (nat_lit 67) (.node .leaf (nat_lit 3307125874688) (nat_lit 27) .leaf)))) (nat_lit 3307125878784)
  (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit 3307126923264) (nat_lit 27)
  .leaf) (nat_lit 3307126927360) (nat_lit 27) .leaf) (nat_lit 3307127975936) (nat_lit 27) (.node
  .leaf (nat_lit 3367254360064) (nat_lit 82) .leaf)) (nat_lit 3367254364160) (nat_lit 82) (.node
  (.node (.node .leaf (nat_lit 3367255408640) (nat_lit 82) .leaf) (nat_lit 3367255412736) (nat_lit
  83) .leaf) (nat_lit 3367256457216) (nat_lit 42) (.node .leaf (nat_lit 3367256461312) (nat_lit
  43) .leaf))) (nat_lit 3367257575424) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit
  3367257579520) (nat_lit 27) .leaf) (nat_lit 3367271137280) (nat_lit 83) .leaf) (nat_lit
  3367271141376) (nat_lit 83) (.node .leaf (nat_lit 3367272185856) (nat_lit 83) .leaf)) (nat_lit
  3367272189952) (nat_lit 83) (.node (.node .leaf (nat_lit 3367273234432) (nat_lit 43) .leaf)
  (nat_lit 3367273238528) (nat_lit 43) (.node .leaf (nat_lit 3367273242624) (nat_lit 27)
  .leaf))))) (nat_lit 3367288963072) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 3367288967168) (nat_lit 51) .leaf) (nat_lit 3371549327360) (nat_lit 82) .leaf) (nat_lit
  3371549331456) (nat_lit 83) (.node .leaf (nat_lit 3371550375936) (nat_lit 82) .leaf)) (nat_lit
  3371550380032) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 3371551428608) (nat_lit 43)
  .leaf) (nat_lit 3371551432704) (nat_lit 27) .leaf) (nat_lit 3371552546816) (nat_lit 27) (.node
  .leaf (nat_lit 3371566104576) (nat_lit 83) .leaf))) (nat_lit 3371566108672) (nat_lit 83) (.node
  (.node (.node (.node .leaf (nat_lit 3371567153152) (nat_lit 83) .leaf) (nat_lit 3371567157248)
  (nat_lit 83) .leaf) (nat_lit 3371567161344) (nat_lit 27) (.node .leaf (nat_lit 3371568205824)
  (nat_lit 43) .leaf)) (nat_lit 3371568209920) (nat_lit 27) (.node (.node .leaf (nat_lit
  3375844298752) (nat_lit 67) .leaf) (nat_lit 3375845347328) (nat_lit 67) (.node .leaf (nat_lit
  3375845351424) (nat_lit 27) .leaf)))) (nat_lit 3375846400000) (nat_lit 27) (.node (.node (.node
  (.node (.node .leaf (nat_lit 3435974885376) (nat_lit 74) .leaf) (nat_lit 3435974889472) (nat_lit
  75) .leaf) (nat_lit 3435975999488) (nat_lit 43) (.node .leaf (nat_lit 3435976003584) (nat_lit
  43) .leaf)) (nat_lit 3435977117696) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  3435991662592) (nat_lit 75) .leaf) (nat_lit 3435991666688) (nat_lit 75) .leaf) (nat_lit
  3435992776704) (nat_lit 43) (.node .leaf (nat_lit 3435992780800) (nat_lit 43) .leaf))) (nat_lit
  3436008439808) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 3436008443904) (nat_lit
  51) .leaf) (nat_lit 3440269852672) (nat_lit 74) .leaf) (nat_lit 3440269856768) (nat_lit 75)
  (.node .leaf (nat_lit 3440270970880) (nat_lit 43) .leaf)) (nat_lit 3440286629888) (nat_lit 75)
  (.node (.node .leaf (nat_lit 3440286633984) (nat_lit 75) .leaf) (nat_lit 3440287748096) (nat_lit
  43) (.node .leaf (nat_lit 3444833259520) (nat_lit 67) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ47 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264337593543950336)
  (nat_lit 48) .leaf) (nat_lit 79228162514264337593543954432) (nat_lit 49) (.node .leaf (nat_lit
  79228162514264337593543958528) (nat_lit 49) .leaf)) (nat_lit 79228162514264337593545003008)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337593545007104) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337593545011200) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264337593545064448) (nat_lit 50) .leaf))) (nat_lit 79228162514264337593545068544)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 79228162514264337593546055680) (nat_lit 50)
  .leaf) (nat_lit 79228162514264337593546059776) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264337593546117120) (nat_lit 50) .leaf)) (nat_lit 79228162514264337593546121216)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337593546182656) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337593560735778) (nat_lit 51) .leaf))) (nat_lit
  79228162514264337597838921728) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  79228162514264337597838925824) (nat_lit 50) .leaf) (nat_lit 79228162514264337597838929920)
  (nat_lit 50) (.node .leaf (nat_lit 79228162514264337597839978496) (nat_lit 50) .leaf)) (nat_lit
  79228162514264337598107357184) (nat_lit 50) (.node (.node .leaf (nat_lit
  79228162514264337662263492608) (nat_lit 50) .leaf) (nat_lit 79228162514264337662264606720)
  (nat_lit 50) (.node .leaf (nat_lit 79228162514264337662280204288) (nat_lit 50) .leaf))) (nat_lit
  79228162514264337662280269824) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  79228162514264337662531862528) (nat_lit 50) .leaf) (nat_lit 79228162514264338693056630784)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693056631040) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338693056634880) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338693056638992) (nat_lit 51) .leaf) (nat_lit 79228162514264338693057679616)
  (nat_lit 51) .leaf)))) (nat_lit 79228162514264338693057683456) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 79228162514264338693057687552) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693057687568) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693057744896)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693057748992) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338693058797568) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693058801664) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693058863104)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264338693072355584) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338693072359424) (nat_lit 50) .leaf) (nat_lit
  79228162514264338693072359680) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693072363536)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693073404160) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338693073408000) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693073408256) (nat_lit 51) .leaf))) (nat_lit 79228162514264338693073412112)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264338697350549504) (nat_lit
  51) .leaf) (nat_lit 79228162514264338697350549760) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264338697350553600) (nat_lit 51) .leaf)) (nat_lit 79228162514264338697350557712)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338697351602176) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338697351606272) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264338697352654848) (nat_lit 51) .leaf))) (nat_lit 79228162514264338701645520896)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264338701645524992) (nat_lit 51)
  .leaf) (nat_lit 79228162514264338701646573568) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264338701913956352) (nat_lit 51) .leaf)) (nat_lit 79228162514264338761776173056)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338761777287168) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338761791832064) (nat_lit 51) .leaf))))) (nat_lit
  79228162514264338761791836160) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 79228162514264338761792946176) (nat_lit 51) .leaf) (nat_lit
  79228162514264338761792950272) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338761808609280)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338761808609536) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338761808613392) (nat_lit 51) .leaf) (nat_lit
  79228162514264338766338461696) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338830512488448)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264338830528151552) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338830779809792) (nat_lit 51) .leaf) (nat_lit
  79228162514264339792570425344) (nat_lit 51) (.node .leaf (nat_lit 79228162514264339792570429440)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264339792586084608) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264339792586088448) (nat_lit 51) .leaf) (nat_lit
  79228162514264339792586092560) (nat_lit 51) .leaf))) (nat_lit 79228162514264339792601813248)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264339792601817104) (nat_lit
  51) .leaf) (nat_lit 79228162514264339796864278528) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264339796864282624) (nat_lit 51) .leaf)) (nat_lit 79228162514264339796865396736)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264339796880003328) (nat_lit 51) .leaf)
  (nat_lit 79228162514264339796880007168) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264339796880011280) (nat_lit 51) .leaf))) (nat_lit 79228162514264339801158197248)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264339801158201344) (nat_lit 51)
  .leaf) (nat_lit 79228162514264339801159249920) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264339861289967616) (nat_lit 51) .leaf)) (nat_lit 79228162514264339861305626624)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264339861305630720) (nat_lit 51) .leaf)
  (nat_lit 79228162514264339861321285888) (nat_lit 51) .leaf)))) (nat_lit
  79228162514264339861321289728) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264339861321293840) (nat_lit 51) .leaf) (nat_lit 79228162514264339865583820800)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339865599479808) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339865599483904) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264339865600598016) (nat_lit 51) .leaf) (nat_lit 79228162514264339870146109440)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339930025168896) (nat_lit 51) .leaf))) (nat_lit
  79228162514264339930040827904) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264339930040832000) (nat_lit 51) .leaf) (nat_lit 79228162514264339934587457536)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264340965113274368) (nat_lit 51) .leaf)) (nat_lit
  79228162514264340965113278464) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264340965128937472) (nat_lit 51) .leaf) (nat_lit 79228162514264340969391468544)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264340969407127552) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264340969407131648) (nat_lit 51) .leaf) (nat_lit
  79228162514264341033832816640) (nat_lit 51) (.node .leaf (nat_lit 79228162514264341033848475648)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264341033848479744) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264341038395105280) (nat_lit 51) .leaf) (nat_lit
  158456325028528676290896670720) (nat_lit 51) (.node .leaf (nat_lit
  158456325028528676355338018816) (nat_lit 51) .leaf))) (nat_lit 158456325028528676359900307456)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 158456325028528677459145666560) (nat_lit 51)
  .leaf) (nat_lit 158456325028528677459161325824) (nat_lit 51) (.node .leaf (nat_lit
  158456325028528677459161329680) (nat_lit 51) .leaf)) (nat_lit 158456325028528677463707955200)
  (nat_lit 51) (.node (.node .leaf (nat_lit 158456325028528677528149303296) (nat_lit 51) .leaf)
  (nat_lit 158456325028528678631956951040) (nat_lit 51) .leaf))))))
theorem hP47 : tP47.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As47 tP47) = true
  :=
  by decide +kernel
theorem hQ47 : tQ47.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et47 tP47 tQ47) = true :=
  by decide +kernel
theorem class47 : PoleClass 3 6 A47 E47 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V47 (nat_lit 72) tP47 tQ47 p l :=
  poleClass_of_checks F47 (As := As47) (nz := (nat_lit 4095)) (Es := Es47)
    (Et := Et47) (C := C47) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP47 hQ47 (by decide +kernel)
theorem codes47 : codesOk 3 6 (nat_lit 49) A47 E47 tE47 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 47. -/
def tL47 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) (.node .leaf (nat_lit 1118483) (nat_lit 2) .leaf)) (nat_lit 1118497)
  (nat_lit 2) (.node (.node .leaf (nat_lit 1118498) (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit
  2) .leaf)) (nat_lit 1118738) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1118753) (nat_lit
  2) .leaf) (nat_lit 1118993) (nat_lit 2) .leaf) (nat_lit 1122577) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1122578) (nat_lit 1) .leaf) (nat_lit 1122593) (nat_lit 1) .leaf))) (nat_lit 1122833)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 1126673) (nat_lit 1) .leaf) (nat_lit
  1184017) (nat_lit 1) (.node .leaf (nat_lit 1184018) (nat_lit 1) .leaf)) (nat_lit 1184033)
  (nat_lit 1) (.node (.node .leaf (nat_lit 1184273) (nat_lit 2) .leaf) (nat_lit 1188113) (nat_lit
  1) .leaf)) (nat_lit 1249553) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 2167057) (nat_lit
  0) .leaf) (nat_lit 2167058) (nat_lit 0) .leaf) (nat_lit 2167073) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2167074) (nat_lit 0) .leaf) (nat_lit 2167313) (nat_lit 2) .leaf)))) (nat_lit 2171153)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 2171154) (nat_lit 0) .leaf)
  (nat_lit 2232593) (nat_lit 2) (.node .leaf (nat_lit 3215633) (nat_lit 0) .leaf)) (nat_lit
  3215634) (nat_lit 0) (.node (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit
  17895698) (nat_lit 3) .leaf)) (nat_lit 17895713) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  17895953) (nat_lit 3) .leaf) (nat_lit 17896209) (nat_lit 3) .leaf) (nat_lit 17899793) (nat_lit
  3) (.node (.node .leaf (nat_lit 17899809) (nat_lit 2) .leaf) (nat_lit 17961233) (nat_lit 3)
  .leaf))) (nat_lit 18944273) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 18944289)
  (nat_lit 2) .leaf) (nat_lit 18948369) (nat_lit 1) .leaf) (nat_lit 34672913) (nat_lit 3) (.node
  (.node .leaf (nat_lit 34672914) (nat_lit 3) .leaf) (nat_lit 34673169) (nat_lit 3) .leaf))
  (nat_lit 34677009) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf)
  (nat_lit 34738449) (nat_lit 3) .leaf) (nat_lit 35721489) (nat_lit 3) (.node (.node .leaf
  (nat_lit 35721505) (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) .leaf)))))
theorem labs47 : tL47.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V47 (nat_lit 72) tP47 tQ47 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 47 with their checks. -/
noncomputable def cert47 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 49), A47, E47, tE47, tL47, _, class47, codes47, labs47⟩

end QED.FourLoop.SetThree.Num.PoleAll
