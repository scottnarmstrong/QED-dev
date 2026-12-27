/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone11
public import QED.FourLoop.SetThree.Num.PoleAll.Cone12

/-!
# Classes of faces: tables of the pole orders

For the classes 33 to 36 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP33 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9)
  (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) (.node .leaf
  (nat_lit 33) (nat_lit 10) .leaf))) (nat_lit 48) (nat_lit 9) (.node (.node (.node .leaf (nat_lit
  256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) (.node .leaf (nat_lit 258) (nat_lit 2)
  .leaf)) (nat_lit 259) (nat_lit 2) (.node (.node .leaf (nat_lit 272) (nat_lit 10) .leaf) (nat_lit
  273) (nat_lit 3) (.node .leaf (nat_lit 274) (nat_lit 3) .leaf)))) (nat_lit 288) (nat_lit 10)
  (.node (.node (.node (.node .leaf (nat_lit 289) (nat_lit 11) .leaf) (nat_lit 290) (nat_lit 3)
  (.node .leaf (nat_lit 304) (nat_lit 10) .leaf)) (nat_lit 512) (nat_lit 17) (.node (.node .leaf
  (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514) (nat_lit 2) (.node .leaf (nat_lit 515) (nat_lit
  2) .leaf))) (nat_lit 516) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 528) (nat_lit 18)
  .leaf) (nat_lit 529) (nat_lit 19) (.node .leaf (nat_lit 530) (nat_lit 3) .leaf)) (nat_lit 545)
  (nat_lit 11) (.node (.node .leaf (nat_lit 546) (nat_lit 3) .leaf) (nat_lit 769) (nat_lit 18)
  (.node .leaf (nat_lit 770) (nat_lit 2) .leaf))))) (nat_lit 771) (nat_lit 2) (.node (.node (.node
  (.node (.node .leaf (nat_lit 772) (nat_lit 2) .leaf) (nat_lit 784) (nat_lit 18) (.node .leaf
  (nat_lit 785) (nat_lit 19) .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit
  4097) (nat_lit 2) .leaf) (nat_lit 4098) (nat_lit 2) (.node .leaf (nat_lit 4099) (nat_lit 2)
  .leaf))) (nat_lit 4352) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 4353) (nat_lit 3)
  .leaf) (nat_lit 4354) (nat_lit 3) (.node .leaf (nat_lit 4355) (nat_lit 3) .leaf)) (nat_lit 4356)
  (nat_lit 3) (.node (.node .leaf (nat_lit 4608) (nat_lit 18) .leaf) (nat_lit 4609) (nat_lit 19)
  (.node .leaf (nat_lit 4610) (nat_lit 3) .leaf)))) (nat_lit 4611) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 4612) (nat_lit 3) .leaf) (nat_lit 4865) (nat_lit 19) (.node .leaf
  (nat_lit 4866) (nat_lit 3) .leaf)) (nat_lit 4867) (nat_lit 3) (.node (.node .leaf (nat_lit 4868)
  (nat_lit 3) .leaf) (nat_lit 8192) (nat_lit 25) (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf)))
  (nat_lit 8194) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 8195) (nat_lit 2) .leaf) (nat_lit
  8196) (nat_lit 2) (.node .leaf (nat_lit 8448) (nat_lit 26) .leaf)) (nat_lit 8449) (nat_lit 27)
  (.node (.node .leaf (nat_lit 8450) (nat_lit 3) .leaf) (nat_lit 8451) (nat_lit 3) .leaf)))))
  (nat_lit 8452) (nat_lit 3) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 8704)
  (nat_lit 18) .leaf) (nat_lit 8705) (nat_lit 19) (.node .leaf (nat_lit 8706) (nat_lit 3) .leaf))
  (nat_lit 8707) (nat_lit 3) (.node (.node .leaf (nat_lit 8708) (nat_lit 3) .leaf) (nat_lit 12288)
  (nat_lit 25) (.node .leaf (nat_lit 12289) (nat_lit 26) .leaf))) (nat_lit 12290) (nat_lit 2)
  (.node (.node (.node .leaf (nat_lit 12291) (nat_lit 2) .leaf) (nat_lit 12292) (nat_lit 2) (.node
  .leaf (nat_lit 12544) (nat_lit 26) .leaf)) (nat_lit 12545) (nat_lit 27) (.node (.node .leaf
  (nat_lit 12546) (nat_lit 3) .leaf) (nat_lit 12547) (nat_lit 3) (.node .leaf (nat_lit 12548)
  (nat_lit 3) .leaf)))) (nat_lit 65536) (nat_lit 33) (.node (.node (.node (.node .leaf (nat_lit
  65552) (nat_lit 10) .leaf) (nat_lit 69632) (nat_lit 26) (.node .leaf (nat_lit 73728) (nat_lit
  26) .leaf)) (nat_lit 131072) (nat_lit 33) (.node (.node .leaf (nat_lit 131088) (nat_lit 34)
  .leaf) (nat_lit 135168) (nat_lit 34) (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf)))
  (nat_lit 1048592) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 1052672) (nat_lit 26) .leaf)
  (nat_lit 1056768) (nat_lit 26) (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf)) (nat_lit
  2097168) (nat_lit 42) (.node (.node .leaf (nat_lit 2101248) (nat_lit 42) .leaf) (nat_lit
  16777216) (nat_lit 49) (.node .leaf (nat_lit 16777232) (nat_lit 10) .leaf))))) (nat_lit
  16777248) (nat_lit 10) (.node (.node (.node (.node (.node .leaf (nat_lit 16777264) (nat_lit 10)
  .leaf) (nat_lit 16777472) (nat_lit 18) (.node .leaf (nat_lit 16777488) (nat_lit 11) .leaf))
  (nat_lit 16777504) (nat_lit 11) (.node (.node .leaf (nat_lit 16777520) (nat_lit 11) .leaf)
  (nat_lit 16777536) (nat_lit 11) (.node .leaf (nat_lit 16777728) (nat_lit 18) .leaf))) (nat_lit
  16777729) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 16777730) (nat_lit 2) .leaf) (nat_lit
  16777744) (nat_lit 19) (.node .leaf (nat_lit 16777745) (nat_lit 19) .leaf)) (nat_lit 16777746)
  (nat_lit 3) (.node (.node .leaf (nat_lit 16777760) (nat_lit 11) .leaf) (nat_lit 16777761)
  (nat_lit 11) (.node .leaf (nat_lit 16777762) (nat_lit 3) .leaf)))) (nat_lit 16777984) (nat_lit
  18) (.node (.node (.node (.node .leaf (nat_lit 16777985) (nat_lit 18) .leaf) (nat_lit 16777986)
  (nat_lit 2) (.node .leaf (nat_lit 16777987) (nat_lit 2) .leaf)) (nat_lit 16777988) (nat_lit 2)
  (.node (.node .leaf (nat_lit 16778000) (nat_lit 19) .leaf) (nat_lit 16778001) (nat_lit 19)
  (.node .leaf (nat_lit 16778016) (nat_lit 11) .leaf))) (nat_lit 16781312) (nat_lit 26) (.node
  (.node (.node .leaf (nat_lit 16781568) (nat_lit 19) .leaf) (nat_lit 16781824) (nat_lit 19)
  (.node .leaf (nat_lit 16781825) (nat_lit 19) .leaf)) (nat_lit 16781826) (nat_lit 3) (.node
  (.node .leaf (nat_lit 16782080) (nat_lit 19) .leaf) (nat_lit 16782081) (nat_lit 19) .leaf))))))
  (nat_lit 16782082) (nat_lit 3) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  16782083) (nat_lit 3) .leaf) (nat_lit 16782084) (nat_lit 3) (.node .leaf (nat_lit 16785408)
  (nat_lit 26) .leaf)) (nat_lit 16785664) (nat_lit 27) (.node (.node .leaf (nat_lit 16785920)
  (nat_lit 19) .leaf) (nat_lit 16785921) (nat_lit 19) (.node .leaf (nat_lit 16785922) (nat_lit 3)
  .leaf))) (nat_lit 16789504) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 16789760) (nat_lit
  27) .leaf) (nat_lit 16842752) (nat_lit 34) (.node .leaf (nat_lit 16842768) (nat_lit 11) .leaf))
  (nat_lit 16842784) (nat_lit 11) (.node (.node .leaf (nat_lit 16846848) (nat_lit 27) .leaf)
  (nat_lit 16850944) (nat_lit 27) (.node .leaf (nat_lit 16908288) (nat_lit 34) .leaf)))) (nat_lit
  16908304) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 16908320) (nat_lit 11) .leaf)
  (nat_lit 16912384) (nat_lit 35) (.node .leaf (nat_lit 17825792) (nat_lit 42) .leaf)) (nat_lit
  17825808) (nat_lit 11) (.node (.node .leaf (nat_lit 17825824) (nat_lit 11) .leaf) (nat_lit
  17829888) (nat_lit 27) (.node .leaf (nat_lit 17833984) (nat_lit 27) .leaf))) (nat_lit 18874368)
  (nat_lit 42) (.node (.node (.node .leaf (nat_lit 18874384) (nat_lit 43) .leaf) (nat_lit
  18874400) (nat_lit 11) (.node .leaf (nat_lit 18878464) (nat_lit 43) .leaf)) (nat_lit 33554432)
  (nat_lit 49) (.node (.node .leaf (nat_lit 33554448) (nat_lit 50) .leaf) (nat_lit 33554688)
  (nat_lit 50) (.node .leaf (nat_lit 33554704) (nat_lit 51) .leaf))))) (nat_lit 33554720) (nat_lit
  11) (.node (.node (.node (.node (.node .leaf (nat_lit 33554944) (nat_lit 18) .leaf) (nat_lit
  33554960) (nat_lit 19) (.node .leaf (nat_lit 33554976) (nat_lit 11) .leaf)) (nat_lit 33555200)
  (nat_lit 18) (.node (.node .leaf (nat_lit 33555201) (nat_lit 18) .leaf) (nat_lit 33555202)
  (nat_lit 2) (.node .leaf (nat_lit 33555216) (nat_lit 19) .leaf))) (nat_lit 33555217) (nat_lit
  19) (.node (.node (.node .leaf (nat_lit 33555232) (nat_lit 11) .leaf) (nat_lit 33558528)
  (nat_lit 50) (.node .leaf (nat_lit 33558784) (nat_lit 51) .leaf)) (nat_lit 33559040) (nat_lit
  19) (.node (.node .leaf (nat_lit 33559296) (nat_lit 19) .leaf) (nat_lit 33559297) (nat_lit 19)
  (.node .leaf (nat_lit 33559298) (nat_lit 3) .leaf)))) (nat_lit 33562880) (nat_lit 27) (.node
  (.node (.node (.node .leaf (nat_lit 33563136) (nat_lit 19) .leaf) (nat_lit 33619968) (nat_lit
  50) (.node .leaf (nat_lit 33619984) (nat_lit 51) .leaf)) (nat_lit 33620000) (nat_lit 11) (.node
  (.node .leaf (nat_lit 33620224) (nat_lit 50) .leaf) (nat_lit 33620240) (nat_lit 51) (.node .leaf
  (nat_lit 33620256) (nat_lit 11) .leaf))) (nat_lit 33624064) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 33624320) (nat_lit 51) .leaf) (nat_lit 33628160) (nat_lit 27) (.node .leaf
  (nat_lit 33628416) (nat_lit 27) .leaf)) (nat_lit 33685504) (nat_lit 34) (.node (.node .leaf
  (nat_lit 33685520) (nat_lit 35) .leaf) (nat_lit 33685536) (nat_lit 11) .leaf))))) (nat_lit
  33689600) (nat_lit 35) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 34603008)
  (nat_lit 50) .leaf) (nat_lit 34603024) (nat_lit 51) (.node .leaf (nat_lit 34603040) (nat_lit 11)
  .leaf)) (nat_lit 34603264) (nat_lit 50) (.node (.node .leaf (nat_lit 34603280) (nat_lit 51)
  .leaf) (nat_lit 34603296) (nat_lit 11) (.node .leaf (nat_lit 34607104) (nat_lit 51) .leaf)))
  (nat_lit 34607360) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 34611200) (nat_lit 27)
  .leaf) (nat_lit 34611456) (nat_lit 27) (.node .leaf (nat_lit 35651584) (nat_lit 42) .leaf))
  (nat_lit 35651600) (nat_lit 43) (.node (.node .leaf (nat_lit 35651616) (nat_lit 11) .leaf)
  (nat_lit 35655680) (nat_lit 43) (.node .leaf (nat_lit 50331904) (nat_lit 50) .leaf)))) (nat_lit
  50331920) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 50332160) (nat_lit 18) .leaf)
  (nat_lit 50332176) (nat_lit 19) (.node .leaf (nat_lit 50332416) (nat_lit 18) .leaf)) (nat_lit
  50332432) (nat_lit 19) (.node (.node .leaf (nat_lit 50332448) (nat_lit 11) .leaf) (nat_lit
  50336000) (nat_lit 51) (.node .leaf (nat_lit 50336256) (nat_lit 19) .leaf))) (nat_lit 50336512)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 50397184) (nat_lit 50) .leaf) (nat_lit
  50397200) (nat_lit 51) (.node .leaf (nat_lit 50397440) (nat_lit 50) .leaf)) (nat_lit 50397456)
  (nat_lit 51) (.node (.node .leaf (nat_lit 50397696) (nat_lit 18) .leaf) (nat_lit 50397712)
  (nat_lit 19) .leaf)))) (nat_lit 50397728) (nat_lit 11) (.node (.node (.node (.node (.node .leaf
  (nat_lit 50401536) (nat_lit 51) .leaf) (nat_lit 50401792) (nat_lit 19) (.node .leaf (nat_lit
  50462736) (nat_lit 35) .leaf)) (nat_lit 50462976) (nat_lit 34) (.node (.node .leaf (nat_lit
  50462992) (nat_lit 35) .leaf) (nat_lit 50463008) (nat_lit 11) (.node .leaf (nat_lit 50467072)
  (nat_lit 35) .leaf))) (nat_lit 51380224) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  51380240) (nat_lit 51) .leaf) (nat_lit 51380480) (nat_lit 50) (.node .leaf (nat_lit 51380496)
  (nat_lit 51) .leaf)) (nat_lit 51380736) (nat_lit 18) (.node (.node .leaf (nat_lit 51380752)
  (nat_lit 19) .leaf) (nat_lit 51380768) (nat_lit 11) (.node .leaf (nat_lit 51384576) (nat_lit 51)
  .leaf)))) (nat_lit 51384832) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 51445776)
  (nat_lit 51) .leaf) (nat_lit 51446016) (nat_lit 50) (.node .leaf (nat_lit 51446032) (nat_lit 51)
  .leaf)) (nat_lit 51446048) (nat_lit 11) (.node (.node .leaf (nat_lit 51446272) (nat_lit 18)
  .leaf) (nat_lit 51446288) (nat_lit 19) (.node .leaf (nat_lit 51446304) (nat_lit 11) .leaf)))
  (nat_lit 51450112) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 51450368) (nat_lit 19)
  .leaf) (nat_lit 52428816) (nat_lit 43) (.node .leaf (nat_lit 52429056) (nat_lit 42) .leaf))
  (nat_lit 52429072) (nat_lit 43) (.node (.node .leaf (nat_lit 52429088) (nat_lit 11) .leaf)
  (nat_lit 52433152) (nat_lit 43) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ33 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  1208925819614629174710545) (nat_lit 51) .leaf) (nat_lit 1208925819614629174710802) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629174714368) (nat_lit 49) (.node .leaf (nat_lit
  1208925819614629174714624) (nat_lit 50) .leaf)) (nat_lit 1208925819614629174714625) (nat_lit 51)
  (.node (.node .leaf (nat_lit 1208925819614629174714626) (nat_lit 51) .leaf) (nat_lit
  1208925819614629174714881) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629174714882)
  (nat_lit 51) .leaf))) (nat_lit 1208925819614629174714883) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 1208925819614629174714884) (nat_lit 51) .leaf) (nat_lit
  1208925819614629174715140) (nat_lit 51) .leaf) (nat_lit 1208925819614629174718464) (nat_lit 49)
  (.node .leaf (nat_lit 1208925819614629174718465) (nat_lit 50) .leaf)) (nat_lit
  1208925819614629174718466) (nat_lit 50) (.node (.node .leaf (nat_lit 1208925819614629174718720)
  (nat_lit 50) .leaf) (nat_lit 1208925819614629174718721) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629174718722) (nat_lit 51) .leaf)))) (nat_lit 1208925819614629174718723) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614629174718724) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629174718978) (nat_lit 51) .leaf) (nat_lit
  1208925819614629174718979) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629174718980)
  (nat_lit 51) .leaf)) (nat_lit 1208925819614629174779904) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1208925819614629174784000) (nat_lit 50) .leaf) (nat_lit 1208925819614629175762944)
  (nat_lit 50) (.node .leaf (nat_lit 1208925819614629175767040) (nat_lit 50) .leaf))) (nat_lit
  1208925819614629191487744) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  1208925819614629191487760) (nat_lit 51) .leaf) (nat_lit 1208925819614629191488000) (nat_lit 50)
  .leaf) (nat_lit 1208925819614629191488001) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629191488002) (nat_lit 51) .leaf)) (nat_lit 1208925819614629191488016) (nat_lit 51)
  (.node (.node .leaf (nat_lit 1208925819614629191488017) (nat_lit 51) .leaf) (nat_lit
  1208925819614629191488034) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629191488257)
  (nat_lit 51) .leaf))))) (nat_lit 1208925819614629191488259) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 1208925819614629191488260) (nat_lit 51) .leaf) (nat_lit
  1208925819614629191488273) (nat_lit 51) .leaf) (nat_lit 1208925819614629191491840) (nat_lit 51)
  (.node .leaf (nat_lit 1208925819614629191492096) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629191492097) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629191492098)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629191492354) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629191492355) (nat_lit 51) .leaf))) (nat_lit 1208925819614629191492356) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 1208925819614629191495936) (nat_lit 51) .leaf)
  (nat_lit 1208925819614629191496192) (nat_lit 51) .leaf) (nat_lit 1208925819614629191496193)
  (nat_lit 51) (.node .leaf (nat_lit 1208925819614629191496194) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629191553024) (nat_lit 50) (.node (.node .leaf (nat_lit 1208925819614629191553040)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629191553280) (nat_lit 50) (.node .leaf (nat_lit
  1208925819614629191553296) (nat_lit 51) .leaf)))) (nat_lit 1208925819614629191557120) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614629191557376) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629191561216) (nat_lit 51) .leaf) (nat_lit
  1208925819614629191561472) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629191618560)
  (nat_lit 50) .leaf)) (nat_lit 1208925819614629191618576) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1208925819614629191622656) (nat_lit 51) .leaf) (nat_lit 1208925819614629192536064)
  (nat_lit 50) (.node .leaf (nat_lit 1208925819614629192536080) (nat_lit 51) .leaf))) (nat_lit
  1208925819614629192536320) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  1208925819614629192536336) (nat_lit 51) .leaf) (nat_lit 1208925819614629192540160) (nat_lit 51)
  (.node .leaf (nat_lit 1208925819614629192540416) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629192544256) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629192544512)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629193584640) (nat_lit 50) (.node .leaf (nat_lit
  1208925819614629193584656) (nat_lit 51) .leaf)))))) (nat_lit 1208925819614629193588736) (nat_lit
  51) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614629208261392)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629208261393) (nat_lit 51) .leaf) (nat_lit
  1208925819614629208265472) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629208265473)
  (nat_lit 51) .leaf)) (nat_lit 1208925819614629208265474) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1208925819614629208265488) (nat_lit 51) .leaf) (nat_lit 1208925819614629208265489)
  (nat_lit 51) (.node .leaf (nat_lit 1208925819614629208265504) (nat_lit 51) .leaf))) (nat_lit
  1208925819614629208269568) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1208925819614629208269569) (nat_lit 51) .leaf) (nat_lit 1208925819614629208269570) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629208326672) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629208330752) (nat_lit 51) .leaf)) (nat_lit 1208925819614629208330768) (nat_lit 51)
  (.node (.node .leaf (nat_lit 1208925819614629208330784) (nat_lit 51) .leaf) (nat_lit
  1208925819614629208334848) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629208338944)
  (nat_lit 51) .leaf)))) (nat_lit 1208925819614629208391952) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1208925819614629208396032) (nat_lit 51) .leaf) (nat_lit
  1208925819614629208396048) (nat_lit 51) .leaf) (nat_lit 1208925819614629208396064) (nat_lit 51)
  (.node .leaf (nat_lit 1208925819614629208400128) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629209309712) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629209313792)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629209313808) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629209313824) (nat_lit 51) .leaf))) (nat_lit 1208925819614629209317888) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 1208925819614629209321984) (nat_lit 51) .leaf) (nat_lit
  1208925819614629209374992) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629209379072)
  (nat_lit 50) .leaf)) (nat_lit 1208925819614629209379088) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1208925819614629209379104) (nat_lit 51) .leaf) (nat_lit 1208925819614629209379344)
  (nat_lit 51) (.node .leaf (nat_lit 1208925819614629209379360) (nat_lit 51) .leaf))))) (nat_lit
  1208925819614629209383168) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1208925819614629209383424) (nat_lit 51) .leaf) (nat_lit 1208925819614629209387264) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629210358032) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629210362112) (nat_lit 51) .leaf)) (nat_lit 1208925819614629210362128) (nat_lit 51)
  (.node (.node .leaf (nat_lit 1208925819614629210362144) (nat_lit 51) .leaf) (nat_lit
  1208925819614629210366208) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629226152736)
  (nat_lit 51) .leaf))) (nat_lit 1208925819614629226156800) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 1208925819614629226156816) (nat_lit 51) .leaf) (nat_lit
  1208925819614629226156832) (nat_lit 51) .leaf) (nat_lit 1208925819614629226160896) (nat_lit 51)
  (.node .leaf (nat_lit 1208925819614629226218016) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629226222080) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629226222096)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629226222112) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629226226176) (nat_lit 51) .leaf)))) (nat_lit 1208925819614629227201056) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614629227205120) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629227205136) (nat_lit 51) .leaf) (nat_lit
  1208925819614629227205152) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629227209216)
  (nat_lit 51) .leaf)) (nat_lit 2417851639229258366202628) (nat_lit 51) (.node (.node .leaf
  (nat_lit 2417851639229258366267905) (nat_lit 51) .leaf) (nat_lit 2417851639229258367250945)
  (nat_lit 51) (.node .leaf (nat_lit 2417851639229258367316224) (nat_lit 51) .leaf))) (nat_lit
  2417851639229258384089873) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  2417851639229258384093954) (nat_lit 51) .leaf) (nat_lit 2417851639229258384155152) (nat_lit 51)
  (.node .leaf (nat_lit 2417851639229258384159232) (nat_lit 51) .leaf)) (nat_lit
  2417851639229258385138192) (nat_lit 51) (.node (.node .leaf (nat_lit 2417851639229258385142272)
  (nat_lit 51) .leaf) (nat_lit 2417851639229258401981216) (nat_lit 51) (.node .leaf (nat_lit
  2417851639229258401985280) (nat_lit 51) .leaf)))))))
theorem hP33 : tP33.all (stepPk (nat_lit 38430716820228232) (nat_lit 255) As33 tP33) = true :=
  by decide +kernel
theorem hQ33 : tQ33.all (stepQk (nat_lit 38430716820228232) (nat_lit 143165576) (nat_lit 56) Et33
  tP33 tQ33) = true :=
  by decide +kernel
theorem class33 : PoleClass 3 6 A33 E33 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V33 (nat_lit 56) tP33 tQ33 p l :=
  poleClass_of_checks F33 (As := As33) (nz := (nat_lit 255)) (Es := Es33)
    (Et := Et33) (C := C33) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP33 hQ33 (by decide +kernel)
theorem codes33 : codesOk 3 6 (nat_lit 35) A33 E33 tE33 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 33. -/
def tL33 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) (.node .leaf (nat_lit 1118483) (nat_lit 3) .leaf)) (nat_lit 1118497)
  (nat_lit 3) (.node (.node .leaf (nat_lit 1118498) (nat_lit 3) .leaf) (nat_lit 1118513) (nat_lit
  3) .leaf)) (nat_lit 1118737) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1118738) (nat_lit
  3) .leaf) (nat_lit 1118993) (nat_lit 3) .leaf) (nat_lit 1122577) (nat_lit 3) (.node (.node .leaf
  (nat_lit 1122578) (nat_lit 3) .leaf) (nat_lit 1122593) (nat_lit 3) .leaf))) (nat_lit 1184017)
  (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 1184033) (nat_lit 2) .leaf) (nat_lit
  1184273) (nat_lit 1) (.node .leaf (nat_lit 1188113) (nat_lit 1) .leaf)) (nat_lit 2167057)
  (nat_lit 1) (.node (.node .leaf (nat_lit 2167073) (nat_lit 2) .leaf) (nat_lit 2171153) (nat_lit
  1) .leaf)) (nat_lit 2171169) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 2232593) (nat_lit
  1) .leaf) (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) (.node (.node
  .leaf (nat_lit 17895713) (nat_lit 3) .leaf) (nat_lit 17895729) (nat_lit 3) .leaf)))) (nat_lit
  17895953) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 17895954) (nat_lit 3)
  .leaf) (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit 17899809) (nat_lit 3) .leaf))
  (nat_lit 17899825) (nat_lit 3) (.node (.node .leaf (nat_lit 17961233) (nat_lit 3) .leaf)
  (nat_lit 17961249) (nat_lit 3) .leaf)) (nat_lit 17965329) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 18944273) (nat_lit 3) .leaf) (nat_lit 18944289) (nat_lit 3) .leaf) (nat_lit 18948369)
  (nat_lit 3) (.node (.node .leaf (nat_lit 18948385) (nat_lit 3) .leaf) (nat_lit 19009809)
  (nat_lit 1) .leaf))) (nat_lit 34672913) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  34672914) (nat_lit 3) .leaf) (nat_lit 34672915) (nat_lit 3) .leaf) (nat_lit 34673169) (nat_lit
  3) (.node (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf) (nat_lit 34738449) (nat_lit 3)
  .leaf)) (nat_lit 34738465) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 34742545) (nat_lit 3)
  .leaf) (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit 35721505) (nat_lit 3) (.node (.node .leaf
  (nat_lit 35725585) (nat_lit 3) .leaf) (nat_lit 35787025) (nat_lit 3) .leaf)))))
theorem labs33 : tL33.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V33 (nat_lit 56) tP33 tQ33 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 33 with their checks. -/
noncomputable def cert33 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 35), A33, E33, tE33, tL33, _, class33, codes33, labs33⟩

/-- The orders for the states without numerators. -/
def tP34 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1)
  (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2) (.node (.node .leaf
  (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 33) (nat_lit 10) (.node .leaf (nat_lit 34) (nat_lit 2)
  .leaf))) (nat_lit 48) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 49) (nat_lit 10) .leaf)
  (nat_lit 50) (nat_lit 2) (.node .leaf (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit 257) (nat_lit
  2) (.node (.node .leaf (nat_lit 272) (nat_lit 10) .leaf) (nat_lit 273) (nat_lit 3) (.node .leaf
  (nat_lit 274) (nat_lit 3) .leaf)))) (nat_lit 288) (nat_lit 10) (.node (.node (.node (.node .leaf
  (nat_lit 289) (nat_lit 11) .leaf) (nat_lit 290) (nat_lit 3) (.node .leaf (nat_lit 4096) (nat_lit
  25) .leaf)) (nat_lit 4112) (nat_lit 10) (.node (.node .leaf (nat_lit 4128) (nat_lit 10) .leaf)
  (nat_lit 1048576) (nat_lit 41) (.node .leaf (nat_lit 1048592) (nat_lit 10) .leaf))) (nat_lit
  1048608) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 1048832) (nat_lit 18) .leaf) (nat_lit
  1048848) (nat_lit 11) (.node .leaf (nat_lit 1048864) (nat_lit 11) .leaf)) (nat_lit 1052672)
  (nat_lit 26) (.node (.node .leaf (nat_lit 1052688) (nat_lit 11) .leaf) (nat_lit 1052704)
  (nat_lit 11) .leaf))))
/-- The orders for the states with numerators. -/
def tQ34 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit
  75557863725914323419168) (nat_lit 49) .leaf) (nat_lit
  75557863725914323419169) (nat_lit 50) .leaf) (nat_lit 75557863725914323419425) (nat_lit 51)
  (.node .leaf (nat_lit 75557863725914323419442) (nat_lit 51) .leaf)) (nat_lit
  75557863725914323423264) (nat_lit 50) (.node (.node .leaf (nat_lit 75557863725914323423280)
  (nat_lit 50) .leaf) (nat_lit 75557863725914324472096) (nat_lit 51) (.node .leaf (nat_lit
  75557863725914324472112) (nat_lit 51) .leaf)))
theorem hP34 : tP34.all (stepPk (nat_lit 2401919801264264) (nat_lit 127) As34 tP34) = true :=
  by decide +kernel
theorem hQ34 : tQ34.all (stepQk (nat_lit 2401919801264264) (nat_lit 143165576) (nat_lit 52) Et34
  tP34 tQ34) = true :=
  by decide +kernel
theorem class34 : PoleClass 3 6 A34 E34 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V34 (nat_lit 52) tP34 tQ34 p l :=
  poleClass_of_checks F34 (As := As34) (nz := (nat_lit 127)) (Es := Es34)
    (Et := Et34) (C := C34) (mk := (nat_lit 1351815776311528754169261392573515162616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP34 hQ34 (by decide +kernel)
theorem codes34 : codesOk 3 6 (nat_lit 36) A34 E34 tE34 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 34. -/
def tL34 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 1) .leaf) (nat_lit 1118482)
  (nat_lit 2) (.node .leaf (nat_lit 1118497) (nat_lit 1) .leaf)) (nat_lit 1118737) (nat_lit 1)
  (.node (.node .leaf (nat_lit 1118993) (nat_lit 1) .leaf) (nat_lit 1122577) (nat_lit 2) (.node
  .leaf (nat_lit 1122833) (nat_lit 2) .leaf))) (nat_lit 1184017) (nat_lit 1) (.node (.node (.node
  .leaf (nat_lit 1184273) (nat_lit 1) .leaf) (nat_lit 1188113) (nat_lit 2) (.node .leaf (nat_lit
  1249553) (nat_lit 1) .leaf)) (nat_lit 2167057) (nat_lit 1) (.node (.node .leaf (nat_lit 2167313)
  (nat_lit 1) .leaf) (nat_lit 2171153) (nat_lit 2) .leaf))) (nat_lit 2171409) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 2232593) (nat_lit 1) .leaf) (nat_lit 2232849) (nat_lit 1)
  (.node .leaf (nat_lit 2236689) (nat_lit 2) .leaf)) (nat_lit 17895697) (nat_lit 3) (.node (.node
  .leaf (nat_lit 17895698) (nat_lit 3) .leaf) (nat_lit 17895713) (nat_lit 2) .leaf)) (nat_lit
  18944273) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 18944529) (nat_lit 2) .leaf) (nat_lit
  18948369) (nat_lit 3) (.node .leaf (nat_lit 18948625) (nat_lit 2) .leaf)) (nat_lit 19009809)
  (nat_lit 1) (.node (.node .leaf (nat_lit 19010065) (nat_lit 1) .leaf) (nat_lit 19013905)
  (nat_lit 2) .leaf))))
theorem labs34 : tL34.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V34 (nat_lit 52) tP34 tQ34 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 34 with their checks. -/
noncomputable def cert34 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 36), A34, E34, tE34, tL34, _, class34, codes34, labs34⟩

/-- The orders for the states without numerators. -/
def tP35 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9)
  .leaf)) (nat_lit 17) (nat_lit 2) (.node (.node .leaf (nat_lit 18) (nat_lit 2) .leaf) (nat_lit
  256) (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 258) (nat_lit 2)
  (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node
  .leaf (nat_lit 514) (nat_lit 2) .leaf)) (nat_lit 768) (nat_lit 17) (.node (.node .leaf (nat_lit
  769) (nat_lit 18) .leaf) (nat_lit 4096) (nat_lit 25) (.node .leaf (nat_lit 4112) (nat_lit 10)
  .leaf)))) (nat_lit 4352) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 4608) (nat_lit
  18) .leaf) (nat_lit 4864) (nat_lit 18) (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf)) (nat_lit
  8208) (nat_lit 26) (.node (.node .leaf (nat_lit 8448) (nat_lit 26) .leaf) (nat_lit 8704)
  (nat_lit 18) (.node .leaf (nat_lit 12288) (nat_lit 25) .leaf))) (nat_lit 12304) (nat_lit 26)
  (.node (.node (.node .leaf (nat_lit 12544) (nat_lit 26) .leaf) (nat_lit 65536) (nat_lit 33)
  (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf)) (nat_lit 69632) (nat_lit 26) (.node (.node
  .leaf (nat_lit 73728) (nat_lit 26) .leaf) (nat_lit 131072) (nat_lit 33) (.node .leaf (nat_lit
  131073) (nat_lit 34) .leaf))))) (nat_lit 135168) (nat_lit 34) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048577) (nat_lit 2) (.node .leaf (nat_lit
  1048578) (nat_lit 2) .leaf)) (nat_lit 1048592) (nat_lit 10) (.node (.node .leaf (nat_lit
  1048832) (nat_lit 18) .leaf) (nat_lit 1048833) (nat_lit 3) (.node .leaf (nat_lit 1048834)
  (nat_lit 3) .leaf))) (nat_lit 1049088) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 1049089)
  (nat_lit 19) .leaf) (nat_lit 1049090) (nat_lit 3) (.node .leaf (nat_lit 1049344) (nat_lit 18)
  .leaf)) (nat_lit 1049345) (nat_lit 19) (.node (.node .leaf (nat_lit 1049346) (nat_lit 3) .leaf)
  (nat_lit 1052672) (nat_lit 26) (.node .leaf (nat_lit 1052688) (nat_lit 11) .leaf)))) (nat_lit
  1052928) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 1053184) (nat_lit 19) .leaf)
  (nat_lit 1053440) (nat_lit 19) (.node .leaf (nat_lit 1056768) (nat_lit 26) .leaf)) (nat_lit
  1056784) (nat_lit 27) (.node (.node .leaf (nat_lit 1057024) (nat_lit 27) .leaf) (nat_lit
  1057280) (nat_lit 19) (.node .leaf (nat_lit 1060864) (nat_lit 26) .leaf))) (nat_lit 1061120)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1114112) (nat_lit 34) .leaf) (nat_lit 1114113)
  (nat_lit 3) (.node .leaf (nat_lit 1114114) (nat_lit 3) .leaf)) (nat_lit 1118208) (nat_lit 27)
  (.node (.node .leaf (nat_lit 1122304) (nat_lit 27) .leaf) (nat_lit 1179648) (nat_lit 34) (.node
  .leaf (nat_lit 1179649) (nat_lit 35) .leaf)))))) (nat_lit 1179650) (nat_lit 3) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 1183744) (nat_lit 35) .leaf) (nat_lit 2097152)
  (nat_lit 41) .leaf) (nat_lit 2097153) (nat_lit 42) (.node .leaf (nat_lit 2097154) (nat_lit 2)
  .leaf)) (nat_lit 2097168) (nat_lit 42) (.node (.node .leaf (nat_lit 2097408) (nat_lit 42) .leaf)
  (nat_lit 2097409) (nat_lit 43) (.node .leaf (nat_lit 2097410) (nat_lit 3) .leaf))) (nat_lit
  2097664) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 2097665) (nat_lit 19) .leaf) (nat_lit
  2097666) (nat_lit 3) (.node .leaf (nat_lit 2097920) (nat_lit 18) .leaf)) (nat_lit 2097921)
  (nat_lit 19) (.node (.node .leaf (nat_lit 2097922) (nat_lit 3) .leaf) (nat_lit 2101248) (nat_lit
  42) (.node .leaf (nat_lit 2101264) (nat_lit 43) .leaf)))) (nat_lit 2101504) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 2101760) (nat_lit 19) .leaf) (nat_lit 2102016) (nat_lit 19)
  (.node .leaf (nat_lit 2105344) (nat_lit 26) .leaf)) (nat_lit 2105600) (nat_lit 27) (.node (.node
  .leaf (nat_lit 2105856) (nat_lit 19) .leaf) (nat_lit 2162688) (nat_lit 42) (.node .leaf (nat_lit
  2162689) (nat_lit 43) .leaf))) (nat_lit 2162690) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  2162944) (nat_lit 42) .leaf) (nat_lit 2162945) (nat_lit 43) (.node .leaf (nat_lit 2162946)
  (nat_lit 3) .leaf)) (nat_lit 2166784) (nat_lit 43) (.node (.node .leaf (nat_lit 2167040)
  (nat_lit 43) .leaf) (nat_lit 2170880) (nat_lit 27) (.node .leaf (nat_lit 2171136) (nat_lit 27)
  .leaf))))) (nat_lit 2228224) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit
  2228225) (nat_lit 35) .leaf) (nat_lit 2228226) (nat_lit 3) (.node .leaf (nat_lit 2232320)
  (nat_lit 35) .leaf)) (nat_lit 3145729) (nat_lit 42) (.node (.node .leaf (nat_lit 3145984)
  (nat_lit 42) .leaf) (nat_lit 3145985) (nat_lit 43) (.node .leaf (nat_lit 3145986) (nat_lit 3)
  .leaf))) (nat_lit 3146240) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 3146241) (nat_lit
  19) .leaf) (nat_lit 3146242) (nat_lit 3) (.node .leaf (nat_lit 3146496) (nat_lit 18) .leaf))
  (nat_lit 3146497) (nat_lit 19) (.node (.node .leaf (nat_lit 3146498) (nat_lit 3) .leaf) (nat_lit
  3150080) (nat_lit 43) (.node .leaf (nat_lit 3150336) (nat_lit 19) .leaf)))) (nat_lit 3150592)
  (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 3211264) (nat_lit 42) .leaf) (nat_lit
  3211265) (nat_lit 43) (.node .leaf (nat_lit 3211520) (nat_lit 42) .leaf)) (nat_lit 3211521)
  (nat_lit 43) (.node (.node .leaf (nat_lit 3211522) (nat_lit 3) .leaf) (nat_lit 3211776) (nat_lit
  18) (.node .leaf (nat_lit 3211777) (nat_lit 19) .leaf))) (nat_lit 3211778) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 3215616) (nat_lit 43) .leaf) (nat_lit 3215872) (nat_lit 19) (.node
  .leaf (nat_lit 3276801) (nat_lit 35) .leaf)) (nat_lit 3277056) (nat_lit 34) (.node (.node .leaf
  (nat_lit 3277057) (nat_lit 35) .leaf) (nat_lit 3277058) (nat_lit 3) (.node .leaf (nat_lit
  3281152) (nat_lit 35) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ35 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914323423489)
  (nat_lit 50) .leaf) (nat_lit 75557863725914323423745) (nat_lit 50) .leaf) (nat_lit
  75557863725914323427328) (nat_lit 49) (.node (.node .leaf (nat_lit 75557863725914323427584)
  (nat_lit 50) .leaf) (nat_lit 75557863725914323427840) (nat_lit 50) .leaf)) (nat_lit
  75557863725914323431424) (nat_lit 49) (.node (.node (.node .leaf (nat_lit
  75557863725914323431440) (nat_lit 50) .leaf) (nat_lit 75557863725914323431680) (nat_lit 50)
  .leaf) (nat_lit 75557863725914323431696) (nat_lit 50) (.node (.node .leaf (nat_lit
  75557863725914323431936) (nat_lit 50) .leaf) (nat_lit 75557863725914323492864) (nat_lit 50)
  .leaf))) (nat_lit 75557863725914323496960) (nat_lit 50) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914324472064) (nat_lit 50) .leaf) (nat_lit 75557863725914324472065) (nat_lit
  51) .leaf) (nat_lit 75557863725914324472320) (nat_lit 50) (.node (.node .leaf (nat_lit
  75557863725914324472321) (nat_lit 51) .leaf) (nat_lit 75557863725914324472322) (nat_lit 51)
  .leaf)) (nat_lit 75557863725914324472576) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  75557863725914324472577) (nat_lit 51) .leaf) (nat_lit 75557863725914324475920) (nat_lit 51)
  .leaf) (nat_lit 75557863725914324476160) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914324476176) (nat_lit 51) .leaf) (nat_lit 75557863725914324476416) (nat_lit 51)
  .leaf)))) (nat_lit 75557863725914324476672) (nat_lit 51) (.node (.node (.node (.node (.node
  .leaf (nat_lit 75557863725914324480016) (nat_lit 51) .leaf) (nat_lit 75557863725914324480256)
  (nat_lit 51) .leaf) (nat_lit 75557863725914324480272) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914324480512) (nat_lit 51) .leaf) (nat_lit 75557863725914324537344) (nat_lit 50)
  .leaf)) (nat_lit 75557863725914324537345) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914324537600) (nat_lit 50) .leaf) (nat_lit 75557863725914324537601) (nat_lit 51)
  .leaf) (nat_lit 75557863725914324541440) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914324541696) (nat_lit 51) .leaf) (nat_lit 75557863725914324545536) (nat_lit 51)
  .leaf))) (nat_lit 75557863725914324545792) (nat_lit 51) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914324602880) (nat_lit 50) .leaf) (nat_lit 75557863725914324602881) (nat_lit
  51) .leaf) (nat_lit 75557863725914324606976) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914325516801) (nat_lit 51) .leaf) (nat_lit 75557863725914325517057) (nat_lit 51)
  .leaf)) (nat_lit 75557863725914325520656) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914325520896) (nat_lit 51) .leaf) (nat_lit 75557863725914325520897) (nat_lit 51)
  .leaf) (nat_lit 75557863725914325520898) (nat_lit 51) (.node .leaf (nat_lit
  75557863725914325521152) (nat_lit 51) .leaf))))) (nat_lit 75557863725914325521153) (nat_lit 51)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 75557863725914325521154) (nat_lit 51)
  .leaf) (nat_lit 75557863725914325524752) (nat_lit 51) .leaf) (nat_lit 75557863725914325524992)
  (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914325525248) (nat_lit 51) .leaf) (nat_lit
  75557863725914325529088) (nat_lit 51) .leaf)) (nat_lit 75557863725914325582081) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 75557863725914325582337) (nat_lit 51) .leaf) (nat_lit
  75557863725914325586176) (nat_lit 50) .leaf) (nat_lit 75557863725914325586177) (nat_lit 51)
  (.node (.node .leaf (nat_lit 75557863725914325586178) (nat_lit 51) .leaf) (nat_lit
  75557863725914325586432) (nat_lit 51) .leaf))) (nat_lit 75557863725914325586433) (nat_lit 51)
  (.node (.node (.node (.node .leaf (nat_lit 75557863725914325586434) (nat_lit 51) .leaf) (nat_lit
  75557863725914325590272) (nat_lit 51) .leaf) (nat_lit 75557863725914325590528) (nat_lit 51)
  (.node (.node .leaf (nat_lit 75557863725914325594368) (nat_lit 51) .leaf) (nat_lit
  75557863725914325594624) (nat_lit 51) .leaf)) (nat_lit 75557863725914325647617) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 75557863725914325651712) (nat_lit 51) .leaf) (nat_lit
  75557863725914325651713) (nat_lit 51) .leaf) (nat_lit 75557863725914325651714) (nat_lit 51)
  (.node .leaf (nat_lit 75557863725914325655808) (nat_lit 51) .leaf)))) (nat_lit
  75557863725914326630914) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914326631170) (nat_lit 51) .leaf) (nat_lit 75557863725914326635008) (nat_lit 51)
  .leaf) (nat_lit 75557863725914326635009) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914326635010) (nat_lit 51) .leaf) (nat_lit 75557863725914326635264) (nat_lit 51)
  .leaf)) (nat_lit 75557863725914326635265) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914326635266) (nat_lit 51) .leaf) (nat_lit 75557863725914326639104) (nat_lit 51)
  .leaf) (nat_lit 75557863725914326639360) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914326696450) (nat_lit 51) .leaf) (nat_lit 75557863725914326700544) (nat_lit 51)
  .leaf))) (nat_lit 75557863725914326700545) (nat_lit 51) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914326700546) (nat_lit 51) .leaf) (nat_lit 75557863725914326704640) (nat_lit
  51) .leaf) (nat_lit 151115727451828647965184) (nat_lit 51) (.node (.node .leaf (nat_lit
  151115727451828649009921) (nat_lit 51) .leaf) (nat_lit 151115727451828649013776) (nat_lit 51)
  .leaf)) (nat_lit 151115727451828649014016) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  151115727451828649075201) (nat_lit 51) .leaf) (nat_lit 151115727451828649079296) (nat_lit 51)
  .leaf) (nat_lit 151115727451828650124034) (nat_lit 51) (.node .leaf (nat_lit
  151115727451828650128128) (nat_lit 51) .leaf))))))
theorem hP35 : tP35.all (stepPk (nat_lit 2401919801264264) (nat_lit 127) As35 tP35) = true :=
  by decide +kernel
theorem hQ35 : tQ35.all (stepQk (nat_lit 2401919801264264) (nat_lit 143165576) (nat_lit 52) Et35
  tP35 tQ35) = true :=
  by decide +kernel
theorem class35 : PoleClass 3 6 A35 E35 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V35 (nat_lit 52) tP35 tQ35 p l :=
  poleClass_of_checks F35 (As := As35) (nz := (nat_lit 127)) (Es := Es35)
    (Et := Et35) (C := C35) (mk := (nat_lit 1351815776311528754169261392573515162616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP35 hQ35 (by decide +kernel)
theorem codes35 : codesOk 3 6 (nat_lit 37) A35 E35 tE35 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 35. -/
def tL35 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) .leaf) (nat_lit 1118497) (nat_lit 2) (.node .leaf (nat_lit 1118513)
  (nat_lit 2) .leaf)) (nat_lit 1118737) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1118738)
  (nat_lit 2) .leaf) (nat_lit 1122577) (nat_lit 3) .leaf) (nat_lit 1122578) (nat_lit 2) (.node
  .leaf (nat_lit 1122593) (nat_lit 2) .leaf))) (nat_lit 1184017) (nat_lit 2) (.node (.node (.node
  (.node .leaf (nat_lit 1184273) (nat_lit 2) .leaf) (nat_lit 2167057) (nat_lit 1) .leaf) (nat_lit
  2167073) (nat_lit 1) (.node .leaf (nat_lit 2171153) (nat_lit 1) .leaf)) (nat_lit 17895697)
  (nat_lit 3) (.node (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf) (nat_lit 17895713)
  (nat_lit 3) (.node .leaf (nat_lit 17895729) (nat_lit 2) .leaf)))) (nat_lit 17895953) (nat_lit 3)
  (.node (.node (.node (.node (.node .leaf (nat_lit 17895954) (nat_lit 3) .leaf) (nat_lit
  17899793) (nat_lit 3) .leaf) (nat_lit 17899809) (nat_lit 3) (.node .leaf (nat_lit 17899825)
  (nat_lit 2) .leaf)) (nat_lit 17961233) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 18944273)
  (nat_lit 3) .leaf) (nat_lit 18944289) (nat_lit 2) .leaf) (nat_lit 18948369) (nat_lit 3) (.node
  .leaf (nat_lit 18948385) (nat_lit 2) .leaf))) (nat_lit 34672913) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 34672914) (nat_lit 3) .leaf) (nat_lit 34672929) (nat_lit 3) .leaf)
  (nat_lit 34673169) (nat_lit 3) (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf)) (nat_lit
  34738449) (nat_lit 3) (.node (.node .leaf (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit
  35721505) (nat_lit 3) (.node .leaf (nat_lit 35725585) (nat_lit 3) .leaf)))))
theorem labs35 : tL35.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V35 (nat_lit 52) tP35 tQ35 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 35 with their checks. -/
noncomputable def cert35 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 37), A35, E35, tE35, tL35, _, class35, codes35, labs35⟩

/-- The orders for the states without numerators. -/
def tP36 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit
  34) (nat_lit 2) (.node .leaf (nat_lit 48) (nat_lit 9) .leaf))) (nat_lit 49) (nat_lit 10) (.node
  (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257) (nat_lit 2) .leaf)
  (nat_lit 258) (nat_lit 2) (.node .leaf (nat_lit 274) (nat_lit 2) .leaf)) (nat_lit 4096) (nat_lit
  25) (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128) (nat_lit 10) (.node
  .leaf (nat_lit 4129) (nat_lit 10) .leaf)))) (nat_lit 4144) (nat_lit 10) (.node (.node (.node
  (.node (.node .leaf (nat_lit 4145) (nat_lit 10) .leaf) (nat_lit 4146) (nat_lit 2) .leaf)
  (nat_lit 4161) (nat_lit 10) (.node .leaf (nat_lit 4162) (nat_lit 2) .leaf)) (nat_lit 8192)
  (nat_lit 25) (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8224) (nat_lit 10)
  (.node .leaf (nat_lit 12304) (nat_lit 26) .leaf))) (nat_lit 65536) (nat_lit 33) (.node (.node
  (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 65552) (nat_lit 10) .leaf)
  (nat_lit 65553) (nat_lit 3) (.node .leaf (nat_lit 65554) (nat_lit 3) .leaf)) (nat_lit 65568)
  (nat_lit 10) (.node (.node .leaf (nat_lit 65569) (nat_lit 11) .leaf) (nat_lit 65570) (nat_lit 3)
  (.node .leaf (nat_lit 65584) (nat_lit 10) .leaf))))) (nat_lit 65585) (nat_lit 11) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 65586) (nat_lit 3) .leaf) (nat_lit 65792) (nat_lit
  18) .leaf) (nat_lit 65793) (nat_lit 3) (.node .leaf (nat_lit 65794) (nat_lit 3) .leaf)) (nat_lit
  65810) (nat_lit 3) (.node (.node .leaf (nat_lit 65827) (nat_lit 3) .leaf) (nat_lit 69632)
  (nat_lit 26) (.node .leaf (nat_lit 69648) (nat_lit 11) .leaf))) (nat_lit 69664) (nat_lit 11)
  (.node (.node (.node (.node .leaf (nat_lit 69665) (nat_lit 11) .leaf) (nat_lit 69680) (nat_lit
  11) .leaf) (nat_lit 69681) (nat_lit 11) (.node .leaf (nat_lit 69682) (nat_lit 3) .leaf))
  (nat_lit 69697) (nat_lit 11) (.node (.node .leaf (nat_lit 69698) (nat_lit 3) .leaf) (nat_lit
  69699) (nat_lit 3) (.node .leaf (nat_lit 73728) (nat_lit 26) .leaf)))) (nat_lit 73744) (nat_lit
  27) (.node (.node (.node (.node (.node .leaf (nat_lit 73760) (nat_lit 11) .leaf) (nat_lit 77840)
  (nat_lit 27) .leaf) (nat_lit 131072) (nat_lit 33) (.node .leaf (nat_lit 131073) (nat_lit 34)
  .leaf)) (nat_lit 131088) (nat_lit 34) (.node (.node .leaf (nat_lit 131089) (nat_lit 35) .leaf)
  (nat_lit 131105) (nat_lit 11) (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf))) (nat_lit
  131329) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit
  135184) (nat_lit 35) (.node .leaf (nat_lit 135200) (nat_lit 11) .leaf)) (nat_lit 135201)
  (nat_lit 11) (.node (.node .leaf (nat_lit 139264) (nat_lit 26) .leaf) (nat_lit 139280) (nat_lit
  27) (.node .leaf (nat_lit 196608) (nat_lit 33) .leaf)))))) (nat_lit 196609) (nat_lit 34) (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 196624) (nat_lit 34) .leaf) (nat_lit
  196625) (nat_lit 35) .leaf) (nat_lit 200704) (nat_lit 34) (.node .leaf (nat_lit 200720) (nat_lit
  35) .leaf)) (nat_lit 1048576) (nat_lit 41) (.node (.node .leaf (nat_lit 1114112) (nat_lit 34)
  .leaf) (nat_lit 1179648) (nat_lit 34) (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf)))
  (nat_lit 2162688) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49)
  .leaf) (nat_lit 16777472) (nat_lit 18) .leaf) (nat_lit 16781312) (nat_lit 26) (.node .leaf
  (nat_lit 16785408) (nat_lit 26) .leaf)) (nat_lit 16785424) (nat_lit 26) (.node (.node .leaf
  (nat_lit 16785440) (nat_lit 10) .leaf) (nat_lit 16789504) (nat_lit 26) (.node .leaf (nat_lit
  16789520) (nat_lit 26) .leaf)))) (nat_lit 16842752) (nat_lit 34) (.node (.node (.node (.node
  (.node .leaf (nat_lit 16843008) (nat_lit 19) .leaf) (nat_lit 16846848) (nat_lit 27) .leaf)
  (nat_lit 16850944) (nat_lit 27) (.node .leaf (nat_lit 16850960) (nat_lit 27) .leaf)) (nat_lit
  16850976) (nat_lit 11) (.node (.node .leaf (nat_lit 16855040) (nat_lit 27) .leaf) (nat_lit
  16855056) (nat_lit 27) (.node .leaf (nat_lit 16908288) (nat_lit 34) .leaf))) (nat_lit 16912384)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 16916480) (nat_lit 27) .leaf) (nat_lit
  16916496) (nat_lit 27) (.node .leaf (nat_lit 16973824) (nat_lit 34) .leaf)) (nat_lit 16977920)
  (nat_lit 35) (.node (.node .leaf (nat_lit 17825792) (nat_lit 42) .leaf) (nat_lit 17891328)
  (nat_lit 35) (.node .leaf (nat_lit 17956864) (nat_lit 35) .leaf))))) (nat_lit 18874368) (nat_lit
  42) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 18939904) (nat_lit 43) .leaf)
  (nat_lit 33554432) (nat_lit 49) .leaf) (nat_lit 33558528) (nat_lit 50) (.node .leaf (nat_lit
  33562624) (nat_lit 26) .leaf)) (nat_lit 33566720) (nat_lit 26) (.node (.node .leaf (nat_lit
  33566736) (nat_lit 26) .leaf) (nat_lit 33619968) (nat_lit 50) (.node .leaf (nat_lit 33624064)
  (nat_lit 51) .leaf))) (nat_lit 33628160) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  33632256) (nat_lit 27) .leaf) (nat_lit 33632272) (nat_lit 27) .leaf) (nat_lit 33685504) (nat_lit
  34) (.node .leaf (nat_lit 33689600) (nat_lit 35) .leaf)) (nat_lit 33693696) (nat_lit 27) (.node
  (.node .leaf (nat_lit 34603008) (nat_lit 50) .leaf) (nat_lit 34607104) (nat_lit 50) (.node .leaf
  (nat_lit 34668544) (nat_lit 51) .leaf)))) (nat_lit 34672640) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 34734080) (nat_lit 35) .leaf) (nat_lit 34738176) (nat_lit 35)
  .leaf) (nat_lit 35651584) (nat_lit 42) (.node .leaf (nat_lit 35717120) (nat_lit 43) .leaf))
  (nat_lit 50335744) (nat_lit 50) (.node (.node .leaf (nat_lit 50339840) (nat_lit 26) .leaf)
  (nat_lit 50343936) (nat_lit 26) (.node .leaf (nat_lit 50401280) (nat_lit 51) .leaf))) (nat_lit
  50405376) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 50409472) (nat_lit 27) .leaf)
  (nat_lit 51384320) (nat_lit 50) (.node .leaf (nat_lit 51388416) (nat_lit 26) .leaf)) (nat_lit
  51449856) (nat_lit 51) (.node (.node .leaf (nat_lit 51453952) (nat_lit 27) .leaf) (nat_lit
  52432896) (nat_lit 42) (.node .leaf (nat_lit 52498432) (nat_lit 43) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ36 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1208925819614629174775825)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629174779937) (nat_lit 51) .leaf) (nat_lit
  1208925819614629174837248) (nat_lit 49) (.node .leaf (nat_lit 1208925819614629174841344)
  (nat_lit 50) .leaf)) (nat_lit 1208925819614629174841360) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 1208925819614629174841361) (nat_lit 51) .leaf) (nat_lit 1208925819614629174845456)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629174845473) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629174902784) (nat_lit 49) .leaf))) (nat_lit 1208925819614629174902785) (nat_lit
  50) (.node (.node (.node (.node .leaf (nat_lit 1208925819614629174902801) (nat_lit 51) .leaf)
  (nat_lit 1208925819614629174906880) (nat_lit 50) .leaf) (nat_lit 1208925819614629174906896)
  (nat_lit 51) (.node .leaf (nat_lit 1208925819614629174906897) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629174910992) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629175885824)
  (nat_lit 50) .leaf) (nat_lit 1208925819614629175951360) (nat_lit 50) (.node .leaf (nat_lit
  1208925819614629191553024) (nat_lit 50) .leaf)))) (nat_lit 1208925819614629191557120) (nat_lit
  50) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614629191557136) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629191561232) (nat_lit 51) .leaf) (nat_lit
  1208925819614629191618560) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629191618817)
  (nat_lit 51) .leaf)) (nat_lit 1208925819614629191622656) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 1208925819614629191622672) (nat_lit 51) .leaf) (nat_lit 1208925819614629191622689)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629191626768) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629191684096) (nat_lit 51) .leaf))) (nat_lit 1208925819614629191688192) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 1208925819614629191688208) (nat_lit 51) .leaf)
  (nat_lit 1208925819614629192597504) (nat_lit 50) .leaf) (nat_lit 1208925819614629192601600)
  (nat_lit 50) (.node .leaf (nat_lit 1208925819614629192663040) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629192667136) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629192728576)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629192732672) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629193646080) (nat_lit 50) .leaf))))) (nat_lit 1208925819614629193711616) (nat_lit
  51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614629208268800) (nat_lit
  50) .leaf) (nat_lit 1208925819614629208272896) (nat_lit 50) .leaf) (nat_lit
  1208925819614629208272912) (nat_lit 50) (.node .leaf (nat_lit 1208925819614629208334336)
  (nat_lit 51) .leaf)) (nat_lit 1208925819614629208338432) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 1208925819614629208338448) (nat_lit 51) .leaf) (nat_lit 1208925819614629208399872)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629208403968) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629208403984) (nat_lit 51) .leaf))) (nat_lit 1208925819614629208465408) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 1208925819614629209313280) (nat_lit 50) .leaf)
  (nat_lit 1208925819614629209317376) (nat_lit 50) .leaf) (nat_lit 1208925819614629209378816)
  (nat_lit 50) (.node .leaf (nat_lit 1208925819614629209382912) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629209444352) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629209448448)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629209509888) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629209513984) (nat_lit 51) .leaf)))) (nat_lit 1208925819614629210361856) (nat_lit
  50) (.node (.node (.node (.node (.node .leaf (nat_lit 1208925819614629210427392) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629210492928) (nat_lit 51) .leaf) (nat_lit
  1208925819614629226094592) (nat_lit 50) (.node .leaf (nat_lit 1208925819614629226098688)
  (nat_lit 50) .leaf)) (nat_lit 1208925819614629226160128) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 1208925819614629226164224) (nat_lit 51) .leaf) (nat_lit 1208925819614629226225664)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629226229760) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629227143168) (nat_lit 50) .leaf))) (nat_lit 1208925819614629227208704) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 1208925819614629227274240) (nat_lit 51) .leaf)
  (nat_lit 2417851639229258367442961) (nat_lit 51) .leaf) (nat_lit 2417851639229258384158736)
  (nat_lit 51) (.node .leaf (nat_lit 2417851639229258384224272) (nat_lit 51) .leaf)) (nat_lit
  2417851639229258385203200) (nat_lit 51) (.node (.node .leaf (nat_lit 2417851639229258385268736)
  (nat_lit 51) .leaf) (nat_lit 2417851639229258401984512) (nat_lit 51) (.node .leaf (nat_lit
  2417851639229258402050048) (nat_lit 51) .leaf))))))
theorem hP36 : tP36.all (stepPk (nat_lit 38430716820228232) (nat_lit 255) As36 tP36) = true :=
  by decide +kernel
theorem hQ36 : tQ36.all (stepQk (nat_lit 38430716820228232) (nat_lit 143165576) (nat_lit 56) Et36
  tP36 tQ36) = true :=
  by decide +kernel
theorem class36 : PoleClass 3 6 A36 E36 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V36 (nat_lit 56) tP36 tQ36 p l :=
  poleClass_of_checks F36 (As := As36) (nz := (nat_lit 255)) (Es := Es36)
    (Et := Et36) (C := C36) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP36 hQ36 (by decide +kernel)
theorem codes36 : codesOk 3 6 (nat_lit 37) A36 E36 tE36 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 36. -/
def tL36 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) (.node .leaf (nat_lit 1118497)
  (nat_lit 3) .leaf)) (nat_lit 1118513) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1118737)
  (nat_lit 2) .leaf) (nat_lit 1122577) (nat_lit 2) .leaf) (nat_lit 1122578) (nat_lit 2) (.node
  .leaf (nat_lit 1122593) (nat_lit 2) .leaf))) (nat_lit 1184017) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 1184018) (nat_lit 3) .leaf) (nat_lit 2167057) (nat_lit 1) .leaf) (nat_lit
  2167073) (nat_lit 3) (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf)) (nat_lit 2171169)
  (nat_lit 2) (.node (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698)
  (nat_lit 3) (.node .leaf (nat_lit 17895713) (nat_lit 3) .leaf)))) (nat_lit 17895729) (nat_lit 3)
  (.node (.node (.node (.node (.node .leaf (nat_lit 17895953) (nat_lit 3) .leaf) (nat_lit
  17899793) (nat_lit 3) .leaf) (nat_lit 17899809) (nat_lit 3) (.node .leaf (nat_lit 17899825)
  (nat_lit 3) .leaf)) (nat_lit 17961233) (nat_lit 3) (.node (.node .leaf (nat_lit 18944273)
  (nat_lit 3) .leaf) (nat_lit 18944289) (nat_lit 3) (.node .leaf (nat_lit 18948369) (nat_lit 2)
  .leaf))) (nat_lit 18948385) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 34672913)
  (nat_lit 3) .leaf) (nat_lit 34672929) (nat_lit 3) .leaf) (nat_lit 34673169) (nat_lit 3) (.node
  .leaf (nat_lit 34677009) (nat_lit 3) .leaf)) (nat_lit 34677025) (nat_lit 3) (.node (.node .leaf
  (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit 35721505) (nat_lit 3) (.node .leaf (nat_lit
  35725585) (nat_lit 3) .leaf)))))
theorem labs36 : tL36.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V36 (nat_lit 56) tP36 tQ36 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 36 with their checks. -/
noncomputable def cert36 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 37), A36, E36, tE36, tL36, _, class36, codes36, labs36⟩

end QED.FourLoop.SetThree.Num.PoleAll
