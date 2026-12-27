/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone39
public import QED.FourLoop.SetThree.Num.PoleAll.Cone40
public import QED.FourLoop.SetThree.Num.PoleAll.Cone41

/-!
# Classes of faces: tables of the pole orders

For the classes 72 to 74 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP72 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit
  9) .leaf)) (nat_lit 17) (nat_lit 2) (.node (.node .leaf (nat_lit 18) (nat_lit 2) .leaf) (nat_lit
  256) (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 258) (nat_lit 2)
  (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node
  .leaf (nat_lit 4096) (nat_lit 25) .leaf)) (nat_lit 4097) (nat_lit 2) (.node (.node .leaf
  (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 8192) (nat_lit 25) (.node .leaf (nat_lit 8193)
  (nat_lit 26) .leaf)))) (nat_lit 8194) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit
  12288) (nat_lit 25) .leaf) (nat_lit 12289) (nat_lit 26) (.node .leaf (nat_lit 65536) (nat_lit
  33) .leaf)) (nat_lit 65537) (nat_lit 2) (.node (.node .leaf (nat_lit 65538) (nat_lit 2) .leaf)
  (nat_lit 65552) (nat_lit 10) (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf))) (nat_lit 65793)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 65794) (nat_lit 3) .leaf) (nat_lit 66048)
  (nat_lit 18) (.node .leaf (nat_lit 66049) (nat_lit 19) .leaf)) (nat_lit 66050) (nat_lit 3)
  (.node (.node .leaf (nat_lit 66304) (nat_lit 18) .leaf) (nat_lit 66305) (nat_lit 19) (.node
  .leaf (nat_lit 69632) (nat_lit 26) .leaf))))) (nat_lit 69633) (nat_lit 3) (.node (.node (.node
  (.node (.node .leaf (nat_lit 69634) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit 26) (.node .leaf
  (nat_lit 73729) (nat_lit 27) .leaf)) (nat_lit 73730) (nat_lit 3) (.node (.node .leaf (nat_lit
  77824) (nat_lit 26) .leaf) (nat_lit 77825) (nat_lit 27) (.node .leaf (nat_lit 131072) (nat_lit
  33) .leaf))) (nat_lit 131073) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 131074) (nat_lit
  2) .leaf) (nat_lit 131328) (nat_lit 34) (.node .leaf (nat_lit 131329) (nat_lit 35) .leaf))
  (nat_lit 131330) (nat_lit 3) (.node (.node .leaf (nat_lit 131584) (nat_lit 18) .leaf) (nat_lit
  131585) (nat_lit 19) (.node .leaf (nat_lit 131586) (nat_lit 3) .leaf)))) (nat_lit 131840)
  (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 131841) (nat_lit 19) .leaf) (nat_lit
  135168) (nat_lit 34) (.node .leaf (nat_lit 135169) (nat_lit 35) .leaf)) (nat_lit 135170)
  (nat_lit 3) (.node (.node .leaf (nat_lit 135424) (nat_lit 34) .leaf) (nat_lit 135425) (nat_lit
  35) (.node .leaf (nat_lit 135426) (nat_lit 3) .leaf))) (nat_lit 139264) (nat_lit 26) (.node
  (.node (.node .leaf (nat_lit 139265) (nat_lit 27) .leaf) (nat_lit 139266) (nat_lit 3) (.node
  .leaf (nat_lit 143360) (nat_lit 26) .leaf)) (nat_lit 143361) (nat_lit 27) (.node (.node .leaf
  (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10) (.node .leaf (nat_lit
  1052672) (nat_lit 26) .leaf)))))) (nat_lit 1056768) (nat_lit 26) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit 2097168) (nat_lit 42) (.node
  .leaf (nat_lit 2101248) (nat_lit 42) .leaf)) (nat_lit 3145728) (nat_lit 41) (.node (.node .leaf
  (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 33554432) (nat_lit 49) (.node .leaf (nat_lit
  268435456) (nat_lit 57) .leaf))) (nat_lit 268435712) (nat_lit 18) (.node (.node (.node .leaf
  (nat_lit 268435968) (nat_lit 18) .leaf) (nat_lit 268435969) (nat_lit 18) (.node .leaf (nat_lit
  268435970) (nat_lit 2) .leaf)) (nat_lit 268436224) (nat_lit 18) (.node (.node .leaf (nat_lit
  268436225) (nat_lit 18) .leaf) (nat_lit 268501504) (nat_lit 18) (.node .leaf (nat_lit 268501505)
  (nat_lit 19) .leaf)))) (nat_lit 268501506) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 268501760) (nat_lit 18) .leaf) (nat_lit 268501761) (nat_lit 19) (.node .leaf (nat_lit
  268567296) (nat_lit 18) .leaf)) (nat_lit 268567297) (nat_lit 19) (.node (.node .leaf (nat_lit
  269484032) (nat_lit 42) .leaf) (nat_lit 270532608) (nat_lit 42) (.node .leaf (nat_lit 270532624)
  (nat_lit 42) .leaf))) (nat_lit 271581184) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  285212672) (nat_lit 50) .leaf) (nat_lit 301989888) (nat_lit 50) (.node .leaf (nat_lit 536870912)
  (nat_lit 57) .leaf)) (nat_lit 536871168) (nat_lit 58) (.node (.node .leaf (nat_lit 536871424)
  (nat_lit 18) .leaf) (nat_lit 536871680) (nat_lit 18) (.node .leaf (nat_lit 536871681) (nat_lit
  18) .leaf))))) (nat_lit 536937216) (nat_lit 18) (.node (.node (.node (.node (.node .leaf
  (nat_lit 536937217) (nat_lit 19) .leaf) (nat_lit 537919488) (nat_lit 58) (.node .leaf (nat_lit
  537919744) (nat_lit 58) .leaf)) (nat_lit 538968064) (nat_lit 42) (.node (.node .leaf (nat_lit
  540016640) (nat_lit 42) .leaf) (nat_lit 553648128) (nat_lit 58) (.node .leaf (nat_lit 570425344)
  (nat_lit 50) .leaf))) (nat_lit 4294967296) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  4294971392) (nat_lit 26) .leaf) (nat_lit 4294975488) (nat_lit 26) (.node .leaf (nat_lit
  4294979584) (nat_lit 26) .leaf)) (nat_lit 4294979585) (nat_lit 26) (.node (.node .leaf (nat_lit
  4295045120) (nat_lit 26) .leaf) (nat_lit 4295045121) (nat_lit 27) (.node .leaf (nat_lit
  4311744512) (nat_lit 50) .leaf)))) (nat_lit 4328521728) (nat_lit 50) (.node (.node (.node (.node
  .leaf (nat_lit 4596957184) (nat_lit 50) .leaf) (nat_lit 8589934592) (nat_lit 65) (.node .leaf
  (nat_lit 8589938688) (nat_lit 66) .leaf)) (nat_lit 8589942784) (nat_lit 26) (.node (.node .leaf
  (nat_lit 8589946880) (nat_lit 26) .leaf) (nat_lit 8606711808) (nat_lit 66) (.node .leaf (nat_lit
  8606715904) (nat_lit 66) .leaf))) (nat_lit 8623489024) (nat_lit 50) (.node (.node (.node .leaf
  (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit 68719476752) (nat_lit 10) (.node .leaf
  (nat_lit 68719480832) (nat_lit 26) .leaf)) (nat_lit 68719484928) (nat_lit 26) (.node (.node
  .leaf (nat_lit 68719489024) (nat_lit 26) .leaf) (nat_lit 68719542272) (nat_lit 34) (.node .leaf
  (nat_lit 68719542288) (nat_lit 11) .leaf))))))) (nat_lit 68719546368) (nat_lit 27) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 68719550464) (nat_lit 27) .leaf)
  (nat_lit 68719554560) (nat_lit 27) .leaf) (nat_lit 68719607808) (nat_lit 34) (.node .leaf
  (nat_lit 68719607809) (nat_lit 34) .leaf)) (nat_lit 68719607810) (nat_lit 2) (.node (.node .leaf
  (nat_lit 68719608064) (nat_lit 34) .leaf) (nat_lit 68719608065) (nat_lit 35) (.node .leaf
  (nat_lit 68719608066) (nat_lit 3) .leaf))) (nat_lit 68719611904) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 68719611905) (nat_lit 35) .leaf) (nat_lit 68719611906) (nat_lit 3) (.node
  .leaf (nat_lit 68719612160) (nat_lit 35) .leaf)) (nat_lit 68719612161) (nat_lit 35) (.node
  (.node .leaf (nat_lit 68719612162) (nat_lit 3) .leaf) (nat_lit 68719616000) (nat_lit 27) (.node
  .leaf (nat_lit 68719616001) (nat_lit 27) .leaf)))) (nat_lit 68719616002) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 68719620096) (nat_lit 27) .leaf) (nat_lit 68719620097)
  (nat_lit 27) (.node .leaf (nat_lit 68720525312) (nat_lit 42) .leaf)) (nat_lit 68720525328)
  (nat_lit 11) (.node (.node .leaf (nat_lit 68720529408) (nat_lit 27) .leaf) (nat_lit 68720533504)
  (nat_lit 27) (.node .leaf (nat_lit 68721573888) (nat_lit 42) .leaf))) (nat_lit 68721573904)
  (nat_lit 43) (.node (.node (.node .leaf (nat_lit 68721577984) (nat_lit 43) .leaf) (nat_lit
  68722622464) (nat_lit 42) (.node .leaf (nat_lit 68987912192) (nat_lit 58) .leaf)) (nat_lit
  68987977984) (nat_lit 19) (.node (.node .leaf (nat_lit 68988043776) (nat_lit 19) .leaf) (nat_lit
  68988043777) (nat_lit 19) (.node .leaf (nat_lit 68988043778) (nat_lit 3) .leaf))))) (nat_lit
  68988960768) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 68990009344)
  (nat_lit 43) .leaf) (nat_lit 68990009360) (nat_lit 43) (.node .leaf (nat_lit 68991057920)
  (nat_lit 43) .leaf)) (nat_lit 69256347648) (nat_lit 58) (.node (.node .leaf (nat_lit
  69256347904) (nat_lit 58) .leaf) (nat_lit 69256413696) (nat_lit 19) (.node .leaf (nat_lit
  69256479488) (nat_lit 19) .leaf))) (nat_lit 69256479489) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 69257396224) (nat_lit 59) .leaf) (nat_lit 69257396480) (nat_lit 59) (.node .leaf
  (nat_lit 69258444800) (nat_lit 43) .leaf)) (nat_lit 69259493376) (nat_lit 43) (.node (.node
  .leaf (nat_lit 69273124864) (nat_lit 58) .leaf) (nat_lit 73014444032) (nat_lit 66) (.node .leaf
  (nat_lit 73014448128) (nat_lit 27) .leaf)))) (nat_lit 73014452224) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 73014456320) (nat_lit 27) .leaf) (nat_lit 73014517760) (nat_lit 27)
  (.node .leaf (nat_lit 73014521856) (nat_lit 27) .leaf)) (nat_lit 73014587392) (nat_lit 27)
  (.node (.node .leaf (nat_lit 73014587393) (nat_lit 27) .leaf) (nat_lit 73299656704) (nat_lit 51)
  (.node .leaf (nat_lit 73584869376) (nat_lit 51) .leaf))) (nat_lit 77309411328) (nat_lit 66)
  (.node (.node (.node .leaf (nat_lit 77309415424) (nat_lit 67) .leaf) (nat_lit 77309419520)
  (nat_lit 27) (.node .leaf (nat_lit 77309423616) (nat_lit 27) .leaf)) (nat_lit 77309489152)
  (nat_lit 27) (.node (.node .leaf (nat_lit 77326188544) (nat_lit 66) .leaf) (nat_lit 77326192640)
  (nat_lit 67) (.node .leaf (nat_lit 77611401216) (nat_lit 51) .leaf)))))) (nat_lit 137438953472)
  (nat_lit 73) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 137438957568) (nat_lit 74)
  .leaf) (nat_lit 137438961664) (nat_lit 26) (.node .leaf (nat_lit 137438965760) (nat_lit 26)
  .leaf)) (nat_lit 137439019008) (nat_lit 74) (.node (.node .leaf (nat_lit 137439023104) (nat_lit
  75) .leaf) (nat_lit 137439027200) (nat_lit 27) (.node .leaf (nat_lit 137439031296) (nat_lit 27)
  .leaf))) (nat_lit 137439084544) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 137439088640)
  (nat_lit 35) .leaf) (nat_lit 137439092736) (nat_lit 27) (.node .leaf (nat_lit 137439096832)
  (nat_lit 27) .leaf)) (nat_lit 137440002048) (nat_lit 74) (.node (.node .leaf (nat_lit
  137440006144) (nat_lit 75) .leaf) (nat_lit 137440010240) (nat_lit 27) (.node .leaf (nat_lit
  137440067584) (nat_lit 74) .leaf)))) (nat_lit 137440071680) (nat_lit 75) (.node (.node (.node
  (.node .leaf (nat_lit 137440075776) (nat_lit 27) .leaf) (nat_lit 137441050624) (nat_lit 42)
  (.node .leaf (nat_lit 137441054720) (nat_lit 43) .leaf)) (nat_lit 137442099200) (nat_lit 42)
  (.node (.node .leaf (nat_lit 137707388928) (nat_lit 74) .leaf) (nat_lit 137707393024) (nat_lit
  74) (.node .leaf (nat_lit 137707454464) (nat_lit 74) .leaf))) (nat_lit 137707458560) (nat_lit
  75) (.node (.node (.node .leaf (nat_lit 137707520256) (nat_lit 35) .leaf) (nat_lit 137707524352)
  (nat_lit 35) (.node .leaf (nat_lit 137708437504) (nat_lit 75) .leaf)) (nat_lit 137708441600)
  (nat_lit 75) (.node (.node .leaf (nat_lit 137708503040) (nat_lit 75) .leaf) (nat_lit
  137708507136) (nat_lit 75) (.node .leaf (nat_lit 137709486080) (nat_lit 43) .leaf))))) (nat_lit
  137709490176) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit 137710534656)
  (nat_lit 43) .leaf) (nat_lit 137975824384) (nat_lit 58) (.node .leaf (nat_lit 137975890176)
  (nat_lit 59) .leaf)) (nat_lit 137975955968) (nat_lit 19) (.node (.node .leaf (nat_lit
  137976872960) (nat_lit 59) .leaf) (nat_lit 137976938752) (nat_lit 59) (.node .leaf (nat_lit
  137977921536) (nat_lit 43) .leaf))) (nat_lit 137978970112) (nat_lit 43) (.node (.node (.node
  .leaf (nat_lit 141733920768) (nat_lit 74) .leaf) (nat_lit 141733924864) (nat_lit 75) (.node
  .leaf (nat_lit 141733928960) (nat_lit 27) .leaf)) (nat_lit 141733933056) (nat_lit 27) (.node
  (.node .leaf (nat_lit 141733990400) (nat_lit 75) .leaf) (nat_lit 141733994496) (nat_lit 27)
  (.node .leaf (nat_lit 141733998592) (nat_lit 27) .leaf)))) (nat_lit 141734060032) (nat_lit 27)
  (.node (.node (.node (.node .leaf (nat_lit 141734064128) (nat_lit 27) .leaf) (nat_lit
  142002356224) (nat_lit 74) (.node .leaf (nat_lit 142002360320) (nat_lit 75) .leaf)) (nat_lit
  142002425856) (nat_lit 75) (.node (.node .leaf (nat_lit 142287568896) (nat_lit 59) .leaf)
  (nat_lit 146028888064) (nat_lit 66) (.node .leaf (nat_lit 146028892160) (nat_lit 67) .leaf)))
  (nat_lit 146028896256) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 146028900352) (nat_lit
  27) .leaf) (nat_lit 146028961792) (nat_lit 27) (.node .leaf (nat_lit 146028965888) (nat_lit 27)
  .leaf)) (nat_lit 146029031424) (nat_lit 27) (.node (.node .leaf (nat_lit 146314100736) (nat_lit
  67) .leaf) (nat_lit 146314104832) (nat_lit 67) (.node .leaf (nat_lit 146599313408) (nat_lit 51)
  .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ72 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit
  1267650600228229401496703205376) (nat_lit 56) .leaf) (nat_lit 1267650600228229401496703205377)
  (nat_lit 57) (.node .leaf (nat_lit 1267650600228229401496703205392) (nat_lit 57) .leaf))
  (nat_lit 1267650600228229401496703205632) (nat_lit 57) (.node (.node .leaf (nat_lit
  1267650600228229401496703205633) (nat_lit 58) .leaf) (nat_lit 1267650600228229401496703209472)
  (nat_lit 57) .leaf)) (nat_lit 1267650600228229401496703209473) (nat_lit 58) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496703213568) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496703213569) (nat_lit 58) .leaf) (nat_lit 1267650600228229401496703217664)
  (nat_lit 57) (.node (.node .leaf (nat_lit 1267650600228229401496703217665) (nat_lit 58) .leaf)
  (nat_lit 1267650600228229401496703270912) (nat_lit 57) .leaf))) (nat_lit
  1267650600228229401496703270913) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703270928) (nat_lit 58) .leaf) (nat_lit 1267650600228229401496703271168)
  (nat_lit 58) (.node .leaf (nat_lit 1267650600228229401496703271169) (nat_lit 59) .leaf))
  (nat_lit 1267650600228229401496703271170) (nat_lit 59) (.node (.node .leaf (nat_lit
  1267650600228229401496703271424) (nat_lit 58) .leaf) (nat_lit 1267650600228229401496703271425)
  (nat_lit 59) .leaf)) (nat_lit 1267650600228229401496703275008) (nat_lit 58) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496703275009) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401496703275010) (nat_lit 59) .leaf) (nat_lit 1267650600228229401496703275264)
  (nat_lit 58) (.node (.node .leaf (nat_lit 1267650600228229401496703275265) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401496703275266) (nat_lit 59) .leaf)))) (nat_lit
  1267650600228229401496703279104) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703279105) (nat_lit 59) .leaf) (nat_lit 1267650600228229401496703279106)
  (nat_lit 59) (.node .leaf (nat_lit 1267650600228229401496703283200) (nat_lit 58) .leaf))
  (nat_lit 1267650600228229401496703283201) (nat_lit 59) (.node (.node .leaf (nat_lit
  1267650600228229401496703336704) (nat_lit 58) .leaf) (nat_lit 1267650600228229401496703336705)
  (nat_lit 59) .leaf)) (nat_lit 1267650600228229401496703336960) (nat_lit 58) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496703336961) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401496703337217) (nat_lit 59) .leaf) (nat_lit 1267650600228229401496703340544)
  (nat_lit 58) (.node (.node .leaf (nat_lit 1267650600228229401496703340545) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401496703340800) (nat_lit 58) .leaf))) (nat_lit
  1267650600228229401496703340801) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703340802) (nat_lit 59) .leaf) (nat_lit 1267650600228229401496703341056)
  (nat_lit 58) (.node .leaf (nat_lit 1267650600228229401496703341057) (nat_lit 59) .leaf))
  (nat_lit 1267650600228229401496703341058) (nat_lit 59) (.node (.node .leaf (nat_lit
  1267650600228229401496703344640) (nat_lit 58) .leaf) (nat_lit 1267650600228229401496703344641)
  (nat_lit 59) .leaf)) (nat_lit 1267650600228229401496703344896) (nat_lit 58) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496703344897) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401496703344898) (nat_lit 59) .leaf) (nat_lit 1267650600228229401496703348736)
  (nat_lit 58) (.node (.node .leaf (nat_lit 1267650600228229401496703348737) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401496704253952) (nat_lit 57) .leaf))))) (nat_lit
  1267650600228229401496704253968) (nat_lit 58) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229401496704258048) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496704262144) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496704266240) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401496705302528)
  (nat_lit 57) (.node (.node .leaf (nat_lit 1267650600228229401496705302544) (nat_lit 58) .leaf)
  (nat_lit 1267650600228229401496705306624) (nat_lit 58) .leaf)) (nat_lit
  1267650600228229401496705310720) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1267650600228229401496706351104) (nat_lit 57) .leaf) (nat_lit 1267650600228229401496706355200)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401496719982592) (nat_lit 57) (.node (.node .leaf
  (nat_lit 1267650600228229401496971640832) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401496971641088) (nat_lit 58) .leaf))) (nat_lit 1267650600228229401496971641344)
  (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401496971641345)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401496971706880) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401496971706881) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401496971706882)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401496971707136) (nat_lit 58) .leaf)
  (nat_lit 1267650600228229401496971707137) (nat_lit 59) .leaf)) (nat_lit
  1267650600228229401496971772672) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1267650600228229401496971772673) (nat_lit 59) .leaf) (nat_lit 1267650600228229401496972689408)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401496972689664) (nat_lit 58) (.node (.node .leaf
  (nat_lit 1267650600228229401496973737984) (nat_lit 58) .leaf) (nat_lit
  1267650600228229401496973738000) (nat_lit 58) .leaf)))) (nat_lit
  1267650600228229401496974786560) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496988418048) (nat_lit 58) .leaf) (nat_lit 1267650600228229401497005195264)
  (nat_lit 58) (.node .leaf (nat_lit 1267650600228229401497240076800) (nat_lit 58) .leaf))
  (nat_lit 1267650600228229401497240077056) (nat_lit 58) (.node (.node .leaf (nat_lit
  1267650600228229401497240077057) (nat_lit 58) .leaf) (nat_lit 1267650600228229401497240142592)
  (nat_lit 58) .leaf)) (nat_lit 1267650600228229401497240142593) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401497241125120) (nat_lit 58) .leaf) (nat_lit
  1267650600228229401497241125376) (nat_lit 58) .leaf) (nat_lit 1267650600228229401497242173440)
  (nat_lit 58) (.node (.node .leaf (nat_lit 1267650600228229401497242173696) (nat_lit 58) .leaf)
  (nat_lit 1267650600228229401497243222016) (nat_lit 58) .leaf))) (nat_lit
  1267650600228229401497256853760) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401497257902080) (nat_lit 58) .leaf) (nat_lit 1267650600228229401497257902336)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401497273630720) (nat_lit 58) (.node (.node .leaf
  (nat_lit 1267650600228229401500998172672) (nat_lit 57) .leaf) (nat_lit
  1267650600228229401500998176768) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401500998180864)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 1267650600228229401500998184960) (nat_lit 58)
  .leaf) (nat_lit 1267650600228229401500998184961) (nat_lit 58) .leaf) (nat_lit
  1267650600228229401500998250496) (nat_lit 58) (.node (.node .leaf (nat_lit
  1267650600228229401500998250497) (nat_lit 59) .leaf) (nat_lit 1267650600228229401501014949888)
  (nat_lit 58) .leaf)))))) (nat_lit 1267650600228229401501014953984) (nat_lit 58) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401501031727104) (nat_lit 58)
  .leaf) (nat_lit 1267650600228229401501300162560) (nat_lit 58) (.node .leaf (nat_lit
  1267650600228229401505293144064) (nat_lit 58) .leaf)) (nat_lit 1267650600228229401505293148160)
  (nat_lit 58) (.node (.node .leaf (nat_lit 1267650600228229401505293152256) (nat_lit 58) .leaf)
  (nat_lit 1267650600228229401505309921280) (nat_lit 58) .leaf)) (nat_lit
  1267650600228229401505309925376) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  1267650600228229401505326698496) (nat_lit 58) .leaf) (nat_lit 1267650600228229401565422682112)
  (nat_lit 57) .leaf) (nat_lit 1267650600228229401565422686208) (nat_lit 58) (.node (.node .leaf
  (nat_lit 1267650600228229401565422690304) (nat_lit 58) .leaf) (nat_lit
  1267650600228229401565422694400) (nat_lit 58) .leaf))) (nat_lit 1267650600228229401565422747648)
  (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401565422751744)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401565422755840) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401565422759936) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401565422813440)
  (nat_lit 58) (.node (.node .leaf (nat_lit 1267650600228229401565422813441) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401565422817280) (nat_lit 59) .leaf)) (nat_lit
  1267650600228229401565422817281) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1267650600228229401565422817536) (nat_lit 59) .leaf) (nat_lit 1267650600228229401565422817537)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401565422817538) (nat_lit 59) (.node (.node .leaf
  (nat_lit 1267650600228229401565422821376) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401565422821377) (nat_lit 59) .leaf)))) (nat_lit
  1267650600228229401565422821632) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401565422821633) (nat_lit 59) .leaf) (nat_lit 1267650600228229401565422821634)
  (nat_lit 59) (.node .leaf (nat_lit 1267650600228229401565422825472) (nat_lit 59) .leaf))
  (nat_lit 1267650600228229401565422825473) (nat_lit 59) (.node (.node .leaf (nat_lit
  1267650600228229401565423730688) (nat_lit 58) .leaf) (nat_lit 1267650600228229401565423730704)
  (nat_lit 59) .leaf)) (nat_lit 1267650600228229401565423734784) (nat_lit 58) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401565423738880) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401565423742976) (nat_lit 59) .leaf) (nat_lit 1267650600228229401565423796224)
  (nat_lit 58) (.node (.node .leaf (nat_lit 1267650600228229401565423796240) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401565423800320) (nat_lit 59) .leaf))) (nat_lit
  1267650600228229401565423804416) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401565423808512) (nat_lit 59) .leaf) (nat_lit 1267650600228229401565424779264)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401565424779280) (nat_lit 59) (.node (.node .leaf
  (nat_lit 1267650600228229401565424783360) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401565424787456) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401565425827840)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 1267650600228229401565425831936) (nat_lit 59)
  .leaf) (nat_lit 1267650600228229401565691117568) (nat_lit 58) .leaf) (nat_lit
  1267650600228229401565691121664) (nat_lit 58) (.node (.node .leaf (nat_lit
  1267650600228229401565691183360) (nat_lit 59) .leaf) (nat_lit 1267650600228229401565691187456)
  (nat_lit 59) .leaf))))) (nat_lit 1267650600228229401565691249152) (nat_lit 59) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401565691249153) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401565691253248) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401565691253249) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401565691253250)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401565692166144) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401565692170240) (nat_lit 59) .leaf)) (nat_lit
  1267650600228229401565692231936) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1267650600228229401565692236032) (nat_lit 59) .leaf) (nat_lit 1267650600228229401565693214720)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401565693214736) (nat_lit 59) (.node (.node .leaf
  (nat_lit 1267650600228229401565693218816) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401565694263296) (nat_lit 59) .leaf))) (nat_lit 1267650600228229401565694267392)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401565959619072)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401565959684864) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401565959684865) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401565960601856)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401565960667648) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401565961650176) (nat_lit 59) .leaf)) (nat_lit
  1267650600228229401565961650432) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1267650600228229401565962698752) (nat_lit 59) .leaf) (nat_lit 1267650600228229401565976330496)
  (nat_lit 58) .leaf) (nat_lit 1267650600228229401565977378816) (nat_lit 59) (.node (.node .leaf
  (nat_lit 1267650600228229401565977379072) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401569717649408) (nat_lit 58) .leaf)))) (nat_lit
  1267650600228229401569717653504) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401569717657600) (nat_lit 59) .leaf) (nat_lit 1267650600228229401569717661696)
  (nat_lit 59) (.node .leaf (nat_lit 1267650600228229401569717723136) (nat_lit 59) .leaf))
  (nat_lit 1267650600228229401569717727232) (nat_lit 59) (.node (.node .leaf (nat_lit
  1267650600228229401569717792768) (nat_lit 59) .leaf) (nat_lit 1267650600228229401569717792769)
  (nat_lit 59) .leaf)) (nat_lit 1267650600228229401570002862080) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401570002866176) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401570288074752) (nat_lit 59) .leaf) (nat_lit 1267650600228229401574012620800)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401574012624896) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401574012628992) (nat_lit 59) .leaf))) (nat_lit
  1267650600228229401574012694528) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401574029398016) (nat_lit 59) .leaf) (nat_lit 1267650600228229401574029402112)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401574314610688) (nat_lit 59) (.node (.node .leaf
  (nat_lit 1267650600228229401634142294016) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401634142298112) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401634142302208)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 1267650600228229401634143277056) (nat_lit 59)
  .leaf) (nat_lit 1267650600228229401634143281152) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401634143285248) (nat_lit 59) (.node (.node .leaf (nat_lit
  1267650600228229401634143342592) (nat_lit 59) .leaf) (nat_lit 1267650600228229401634143346688)
  (nat_lit 59) .leaf))))))) (nat_lit 1267650600228229401634143350784) (nat_lit 59) (.node (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401634144260096)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401634144264192) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401634144325632) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401634144329728)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401634145308672) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401634410729728) (nat_lit 59) .leaf)) (nat_lit
  1267650600228229401634410733824) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1267650600228229401634411708416) (nat_lit 59) .leaf) (nat_lit 1267650600228229401634411712512)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401634411716608) (nat_lit 59) (.node (.node .leaf
  (nat_lit 1267650600228229401634411778304) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401634411782400) (nat_lit 59) .leaf))) (nat_lit 1267650600228229401634412691456)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 1267650600228229401634412695552)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401634412699648) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401634412756992) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401634412761088)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401634412765184) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401634413740032) (nat_lit 59) .leaf)) (nat_lit
  1267650600228229401634413744128) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1267650600228229401634679165440) (nat_lit 59) .leaf) (nat_lit 1267650600228229401634680144128)
  (nat_lit 59) .leaf) (nat_lit 1267650600228229401634680148224) (nat_lit 59) (.node (.node .leaf
  (nat_lit 1267650600228229401634680214016) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401634681126912) (nat_lit 59) .leaf)))) (nat_lit
  1267650600228229401634681131008) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401634681192704) (nat_lit 59) .leaf) (nat_lit 1267650600228229401634681196800)
  (nat_lit 59) (.node .leaf (nat_lit 1267650600228229401634682175488) (nat_lit 59) .leaf))
  (nat_lit 1267650600228229401634682179584) (nat_lit 59) (.node (.node .leaf (nat_lit
  1267650600228229401638437195776) (nat_lit 59) .leaf) (nat_lit 1267650600228229401638437199872)
  (nat_lit 59) .leaf)) (nat_lit 1267650600228229401638437203968) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401638437265408) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401638437269504) (nat_lit 59) .leaf) (nat_lit 1267650600228229401638438178816)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401638438182912) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401638438187008) (nat_lit 59) .leaf))) (nat_lit
  1267650600228229401638705631232) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401638705635328) (nat_lit 59) .leaf) (nat_lit 1267650600228229401638705701120)
  (nat_lit 59) (.node .leaf (nat_lit 1267650600228229401638706610176) (nat_lit 59) .leaf))
  (nat_lit 1267650600228229401638706614272) (nat_lit 59) (.node (.node .leaf (nat_lit
  1267650600228229401638706618368) (nat_lit 59) .leaf) (nat_lit 1267650600228229401638706679808)
  (nat_lit 59) .leaf)) (nat_lit 1267650600228229401638706683904) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401638990844160) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401638991822848) (nat_lit 59) .leaf) (nat_lit 1267650600228229401638991826944)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401638991892736) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401642732097536) (nat_lit 59) .leaf))))) (nat_lit
  1267650600228229401642732101632) (nat_lit 59) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1267650600228229401642732105728) (nat_lit 59) .leaf) (nat_lit
  1267650600228229401642732167168) (nat_lit 59) (.node .leaf (nat_lit
  1267650600228229401642732171264) (nat_lit 59) .leaf)) (nat_lit 1267650600228229401642732236800)
  (nat_lit 59) (.node (.node .leaf (nat_lit 1267650600228229401643017310208) (nat_lit 59) .leaf)
  (nat_lit 1267650600228229401643017314304) (nat_lit 59) .leaf)) (nat_lit
  1267650600228229401643017379840) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  1267650600228229401643302522880) (nat_lit 59) .leaf) (nat_lit 2535301200456458802993406414848)
  (nat_lit 57) .leaf) (nat_lit 2535301200456458802993406418944) (nat_lit 57) (.node (.node .leaf
  (nat_lit 2535301200456458802993406423040) (nat_lit 57) .leaf) (nat_lit
  2535301200456458802993406480640) (nat_lit 58) .leaf))) (nat_lit 2535301200456458802993406480641)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 2535301200456458802993406484480)
  (nat_lit 58) .leaf) (nat_lit 2535301200456458802993406484481) (nat_lit 59) (.node .leaf (nat_lit
  2535301200456458802993406484736) (nat_lit 58) .leaf)) (nat_lit 2535301200456458802993406484737)
  (nat_lit 59) (.node (.node .leaf (nat_lit 2535301200456458802993406488576) (nat_lit 58) .leaf)
  (nat_lit 2535301200456458802993406488577) (nat_lit 59) .leaf)) (nat_lit
  2535301200456458802993406546433) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2535301200456458802993406550273) (nat_lit 59) .leaf) (nat_lit 2535301200456458802993406550529)
  (nat_lit 59) .leaf) (nat_lit 2535301200456458802993406554369) (nat_lit 59) (.node (.node .leaf
  (nat_lit 2535301200456458802993407463424) (nat_lit 57) .leaf) (nat_lit
  2535301200456458802993407467520) (nat_lit 57) .leaf)))) (nat_lit
  2535301200456458802993407471616) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458802993407529216) (nat_lit 58) .leaf) (nat_lit 2535301200456458802993407529217)
  (nat_lit 59) (.node .leaf (nat_lit 2535301200456458802993407533056) (nat_lit 58) .leaf))
  (nat_lit 2535301200456458802993407533057) (nat_lit 59) (.node (.node .leaf (nat_lit
  2535301200456458802993407533312) (nat_lit 58) .leaf) (nat_lit 2535301200456458802993407533313)
  (nat_lit 59) .leaf)) (nat_lit 2535301200456458802993407537152) (nat_lit 58) (.node (.node (.node
  .leaf (nat_lit 2535301200456458802993407537153) (nat_lit 59) .leaf) (nat_lit
  2535301200456458802993408512000) (nat_lit 57) .leaf) (nat_lit 2535301200456458802993408516096)
  (nat_lit 58) (.node (.node .leaf (nat_lit 2535301200456458802993409560576) (nat_lit 58) .leaf)
  (nat_lit 2535301200456458802993674916352) (nat_lit 58) .leaf))) (nat_lit
  2535301200456458802993674916353) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458802993674982145) (nat_lit 59) .leaf) (nat_lit 2535301200456458802993675895040)
  (nat_lit 58) .leaf) (nat_lit 2535301200456458802993675899136) (nat_lit 58) (.node (.node .leaf
  (nat_lit 2535301200456458802993675960832) (nat_lit 58) .leaf) (nat_lit
  2535301200456458802993675960833) (nat_lit 59) .leaf)) (nat_lit 2535301200456458802993675964928)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 2535301200456458802993675964929) (nat_lit 59)
  .leaf) (nat_lit 2535301200456458802993676943360) (nat_lit 58) .leaf) (nat_lit
  2535301200456458802993676943616) (nat_lit 58) (.node (.node .leaf (nat_lit
  2535301200456458802993676947456) (nat_lit 58) .leaf) (nat_lit 2535301200456458802993676947712)
  (nat_lit 58) .leaf)))))) (nat_lit 2535301200456458802993677991936) (nat_lit 58) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 2535301200456458802993677996032) (nat_lit 58)
  .leaf) (nat_lit 2535301200456458802993691627776) (nat_lit 58) (.node .leaf (nat_lit
  2535301200456458802993692672000) (nat_lit 58) .leaf)) (nat_lit 2535301200456458802993692676096)
  (nat_lit 58) (.node (.node .leaf (nat_lit 2535301200456458802993692676352) (nat_lit 58) .leaf)
  (nat_lit 2535301200456458802993944396544) (nat_lit 58) .leaf)) (nat_lit
  2535301200456458802993944396545) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2535301200456458802993945379328) (nat_lit 58) .leaf) (nat_lit 2535301200456458802993946427648)
  (nat_lit 58) .leaf) (nat_lit 2535301200456458802993961107968) (nat_lit 58) (.node (.node .leaf
  (nat_lit 2535301200456458802993962156288) (nat_lit 58) .leaf) (nat_lit
  2535301200456458802993977884928) (nat_lit 58) .leaf))) (nat_lit 2535301200456458802997701386240)
  (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 2535301200456458802997701390336)
  (nat_lit 58) .leaf) (nat_lit 2535301200456458802997701455872) (nat_lit 58) (.node .leaf (nat_lit
  2535301200456458802997701455873) (nat_lit 59) .leaf)) (nat_lit 2535301200456458802997718159360)
  (nat_lit 58) (.node (.node .leaf (nat_lit 2535301200456458802997718163456) (nat_lit 58) .leaf)
  (nat_lit 2535301200456458802998003372032) (nat_lit 58) .leaf)) (nat_lit
  2535301200456458803062126027008) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2535301200456458803062126027009) (nat_lit 59) .leaf) (nat_lit 2535301200456458803062126031104)
  (nat_lit 59) .leaf) (nat_lit 2535301200456458803062126031105) (nat_lit 59) (.node (.node .leaf
  (nat_lit 2535301200456458803062127009792) (nat_lit 59) .leaf) (nat_lit
  2535301200456458803062127013888) (nat_lit 59) .leaf)))) (nat_lit
  2535301200456458803062127075584) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458803062127075585) (nat_lit 59) .leaf) (nat_lit 2535301200456458803062127079680)
  (nat_lit 59) (.node .leaf (nat_lit 2535301200456458803062127079681) (nat_lit 59) .leaf))
  (nat_lit 2535301200456458803062127992832) (nat_lit 59) (.node (.node .leaf (nat_lit
  2535301200456458803062127996928) (nat_lit 59) .leaf) (nat_lit 2535301200456458803062128058368)
  (nat_lit 59) .leaf)) (nat_lit 2535301200456458803062128062464) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 2535301200456458803062129041408) (nat_lit 59) .leaf) (nat_lit
  2535301200456458803062394462720) (nat_lit 59) .leaf) (nat_lit 2535301200456458803062394462721)
  (nat_lit 59) (.node (.node .leaf (nat_lit 2535301200456458803062395441408) (nat_lit 59) .leaf)
  (nat_lit 2535301200456458803062395445504) (nat_lit 59) .leaf))) (nat_lit
  2535301200456458803062395507200) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458803062395507201) (nat_lit 59) .leaf) (nat_lit 2535301200456458803062395511296)
  (nat_lit 59) .leaf) (nat_lit 2535301200456458803062395511297) (nat_lit 59) (.node (.node .leaf
  (nat_lit 2535301200456458803062395511298) (nat_lit 59) .leaf) (nat_lit
  2535301200456458803062396424192) (nat_lit 59) .leaf)) (nat_lit 2535301200456458803062396428288)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 2535301200456458803062396489984) (nat_lit 59)
  .leaf) (nat_lit 2535301200456458803062396490000) (nat_lit 59) .leaf) (nat_lit
  2535301200456458803062396494080) (nat_lit 59) (.node (.node .leaf (nat_lit
  2535301200456458803062397472768) (nat_lit 59) .leaf) (nat_lit 2535301200456458803062397476864)
  (nat_lit 59) .leaf))))) (nat_lit 2535301200456458803062663942912) (nat_lit 59) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 2535301200456458803062663942913) (nat_lit 59) .leaf)
  (nat_lit 2535301200456458803062664921600) (nat_lit 59) (.node .leaf (nat_lit
  2535301200456458803062664925696) (nat_lit 59) .leaf)) (nat_lit 2535301200456458803062665904384)
  (nat_lit 59) (.node (.node .leaf (nat_lit 2535301200456458803062665908480) (nat_lit 59) .leaf)
  (nat_lit 2535301200456458803062680654336) (nat_lit 59) .leaf)) (nat_lit
  2535301200456458803062681633024) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2535301200456458803062681637120) (nat_lit 59) .leaf) (nat_lit 2535301200456458803062681702912)
  (nat_lit 59) .leaf) (nat_lit 2535301200456458803066420928512) (nat_lit 59) (.node (.node .leaf
  (nat_lit 2535301200456458803066420932608) (nat_lit 59) .leaf) (nat_lit
  2535301200456458803066420998400) (nat_lit 59) .leaf))) (nat_lit 2535301200456458803066420998401)
  (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 2535301200456458803066421911552)
  (nat_lit 59) .leaf) (nat_lit 2535301200456458803066421915648) (nat_lit 59) (.node .leaf (nat_lit
  2535301200456458803066706141440) (nat_lit 59) .leaf)) (nat_lit 2535301200456458803066707120128)
  (nat_lit 59) (.node (.node .leaf (nat_lit 2535301200456458803066707124224) (nat_lit 59) .leaf)
  (nat_lit 2535301200456458803066707190016) (nat_lit 59) .leaf)) (nat_lit
  2535301200456458803066992333056) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  2535301200456458803070732607488) (nat_lit 59) .leaf) (nat_lit 2535301200456458803070732611584)
  (nat_lit 59) .leaf) (nat_lit 2535301200456458803070732677120) (nat_lit 59) (.node (.node .leaf
  (nat_lit 2535301200456458803071017820160) (nat_lit 59) .leaf) (nat_lit
  2535301200456458803131116036352) (nat_lit 59) .leaf)))) (nat_lit
  2535301200456458803131116040448) (nat_lit 59) (.node (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458803131117019136) (nat_lit 59) .leaf) (nat_lit 2535301200456458803131384472064)
  (nat_lit 59) (.node .leaf (nat_lit 2535301200456458803131385450752) (nat_lit 59) .leaf))
  (nat_lit 2535301200456458803131385454848) (nat_lit 59) (.node (.node .leaf (nat_lit
  2535301200456458803135409955072) (nat_lit 59) .leaf) (nat_lit 2535301200456458803135409959168)
  (nat_lit 59) .leaf)) (nat_lit 2535301200456458803135410937856) (nat_lit 59) (.node (.node (.node
  .leaf (nat_lit 2535301200456458803135410941952) (nat_lit 59) .leaf) (nat_lit
  2535301200456458803135695168000) (nat_lit 59) .leaf) (nat_lit 2535301200456458803135696146688)
  (nat_lit 59) (.node (.node .leaf (nat_lit 2535301200456458803135696150784) (nat_lit 59) .leaf)
  (nat_lit 2535301200456458803135696216576) (nat_lit 59) .leaf))) (nat_lit
  2535301200456458803139720655104) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  2535301200456458803139721633792) (nat_lit 59) .leaf) (nat_lit 2535301200456458803139721637888)
  (nat_lit 59) .leaf) (nat_lit 2535301200456458803140006846720) (nat_lit 59) (.node (.node .leaf
  (nat_lit 3802951800684688204559099769345) (nat_lit 59) .leaf) (nat_lit
  3802951800684688204559384978177) (nat_lit 59) .leaf)) (nat_lit 3802951800684688204559385960960)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 3802951800684688204563410465281) (nat_lit 59)
  .leaf) (nat_lit 3802951800684688204563411448064) (nat_lit 59) .leaf) (nat_lit
  3802951800684688204563696656896) (nat_lit 59) (.node (.node .leaf (nat_lit
  3802951800684688204632400474624) (nat_lit 59) .leaf) (nat_lit 3802951800684688204636711170560)
  (nat_lit 59) .leaf))))))))
theorem hP72 : tP72.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 2047) As72 tP72) = true
  :=
  by decide +kernel
theorem hQ72 : tQ72.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 2290649224) (nat_lit 72)
  Et72 tP72 tQ72) = true :=
  by decide +kernel
theorem class72 : PoleClass 3 7 A72 E72 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V72 (nat_lit 72) tP72 tQ72 p l
  :=
  poleClass_of_checks F72 (As := As72) (nz := (nat_lit 2047)) (Es := Es72)
    (Et := Et72) (C := C72) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP72 hQ72 (by decide +kernel)
theorem codes72 : codesOk 3 7 (nat_lit 89) A72 E72 tE72 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 72. -/
def tL72 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 0) .leaf) (nat_lit
  17895698) (nat_lit 1) (.node .leaf (nat_lit 17895713) (nat_lit 0) .leaf)) (nat_lit 17895714)
  (nat_lit 1) (.node (.node .leaf (nat_lit 17895953) (nat_lit 0) .leaf) (nat_lit 17895954)
  (nat_lit 1) .leaf)) (nat_lit 17899793) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 17900049)
  (nat_lit 1) .leaf) (nat_lit 17961233) (nat_lit 0) .leaf) (nat_lit 17961489) (nat_lit 0) (.node
  (.node .leaf (nat_lit 18944273) (nat_lit 1) .leaf) (nat_lit 18944274) (nat_lit 2) .leaf)))
  (nat_lit 34672913) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 34672914) (nat_lit 1)
  .leaf) (nat_lit 34673169) (nat_lit 0) (.node .leaf (nat_lit 286331153) (nat_lit 3) .leaf))
  (nat_lit 286331154) (nat_lit 3) (.node (.node .leaf (nat_lit 286331169) (nat_lit 2) .leaf)
  (nat_lit 286331409) (nat_lit 2) .leaf)) (nat_lit 286335249) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 286335505) (nat_lit 2) .leaf) (nat_lit 286396689) (nat_lit 1) .leaf) (nat_lit
  286396945) (nat_lit 1) (.node (.node .leaf (nat_lit 286400785) (nat_lit 2) .leaf) (nat_lit
  287379729) (nat_lit 2) .leaf)))) (nat_lit 303108369) (nat_lit 1) (.node (.node (.node (.node
  (.node .leaf (nat_lit 303108625) (nat_lit 0) .leaf) (nat_lit 303112465) (nat_lit 2) (.node .leaf
  (nat_lit 303173905) (nat_lit 1) .leaf)) (nat_lit 554766609) (nat_lit 3) (.node (.node .leaf
  (nat_lit 554766610) (nat_lit 3) .leaf) (nat_lit 554766625) (nat_lit 3) .leaf)) (nat_lit
  554766865) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 554770705) (nat_lit 3) .leaf)
  (nat_lit 554770961) (nat_lit 3) .leaf) (nat_lit 554832145) (nat_lit 3) (.node (.node .leaf
  (nat_lit 554832401) (nat_lit 2) .leaf) (nat_lit 554836241) (nat_lit 3) .leaf))) (nat_lit
  555815185) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 571543825) (nat_lit 3) .leaf)
  (nat_lit 571544081) (nat_lit 2) (.node .leaf (nat_lit 571547921) (nat_lit 3) .leaf)) (nat_lit
  571609361) (nat_lit 1) (.node (.node .leaf (nat_lit 823206417) (nat_lit 3) .leaf) (nat_lit
  823267601) (nat_lit 3) .leaf)) (nat_lit 823267857) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 823271697) (nat_lit 3) .leaf) (nat_lit 839979281) (nat_lit 3) .leaf) (nat_lit
  839979537) (nat_lit 3) (.node (.node .leaf (nat_lit 839983377) (nat_lit 3) .leaf) (nat_lit
  840044817) (nat_lit 3) .leaf)))))
theorem labs72 : tL72.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V72 (nat_lit 72) tP72 tQ72 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 72 with their checks. -/
noncomputable def cert72 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 89), A72, E72, tE72, tL72, _, class72, codes72, labs72⟩

/-- The orders for the states without numerators. -/
def tP73 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node
  .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9)
  (.node (.node (.node .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 34) (nat_lit 2) (.node
  .leaf (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit 272) (nat_lit 10) (.node (.node .leaf (nat_lit
  512) (nat_lit 17) .leaf) (nat_lit 4096) (nat_lit 25) .leaf))) (nat_lit 4097) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2)
  (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf)) (nat_lit 1048577) (nat_lit 2) (.node (.node
  .leaf (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 1048593) (nat_lit 3) .leaf)) (nat_lit
  1048594) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1048608) (nat_lit 10) .leaf) (nat_lit
  1048609) (nat_lit 11) .leaf) (nat_lit 1048610) (nat_lit 3) (.node (.node .leaf (nat_lit 1052672)
  (nat_lit 26) .leaf) (nat_lit 1052673) (nat_lit 3) .leaf)))) (nat_lit 1114112) (nat_lit 34)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 3) .leaf) (nat_lit
  68719476736) (nat_lit 73) (.node .leaf (nat_lit 68719476992) (nat_lit 18) .leaf)) (nat_lit
  68719477248) (nat_lit 18) (.node (.node .leaf (nat_lit 68719480832) (nat_lit 26) .leaf) (nat_lit
  1099511627776) (nat_lit 81) .leaf)) (nat_lit 1099511628032) (nat_lit 18) (.node (.node (.node
  .leaf (nat_lit 1099511628288) (nat_lit 18) .leaf) (nat_lit 1099511693312) (nat_lit 34) (.node
  .leaf (nat_lit 17592186044416) (nat_lit 89) .leaf)) (nat_lit 17592186044432) (nat_lit 10) (.node
  (.node .leaf (nat_lit 17592186044448) (nat_lit 10) .leaf) (nat_lit 17592186044672) (nat_lit 18)
  .leaf))) (nat_lit 17592186044688) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit
  17592186044928) (nat_lit 18) .leaf) (nat_lit 17592187092992) (nat_lit 42) (.node .leaf (nat_lit
  17592187093008) (nat_lit 11) .leaf)) (nat_lit 17592187093024) (nat_lit 11) (.node (.node .leaf
  (nat_lit 17660905521152) (nat_lit 74) .leaf) (nat_lit 17660905521408) (nat_lit 19) .leaf))
  (nat_lit 17660905521664) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 17660906573824)
  (nat_lit 27) .leaf) (nat_lit 18691697672192) (nat_lit 82) .leaf) (nat_lit 18691697672448)
  (nat_lit 19) (.node (.node .leaf (nat_lit 18691697672704) (nat_lit 19) .leaf) (nat_lit
  18691698786304) (nat_lit 35) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ73 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020576256)
  (nat_lit 56) .leaf) (nat_lit 324518553658426726783156020576257) (nat_lit 57) (.node .leaf
  (nat_lit 324518553658426726783156020576272) (nat_lit 57) .leaf)) (nat_lit
  324518553658426726783156020576273) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783156020576288) (nat_lit 57) .leaf) (nat_lit
  324518553658426726783156020576289) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156020576512) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020576528) (nat_lit 57) .leaf) (nat_lit
  324518553658426726783156020576544) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020576768) (nat_lit 57) (.node (.node .leaf (nat_lit
  324518553658426726783156020576784) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020580352) (nat_lit 57) .leaf))) (nat_lit
  324518553658426726783156020580353) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020641792) (nat_lit 57) .leaf) (nat_lit
  324518553658426726783156020641793) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783156021624848) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783156021624849) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726783156021624864) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156021624865) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726783156021624866) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156021628944) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156021628945) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783156021690384) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783156021690385) (nat_lit 59) .leaf) (nat_lit
  324518553658426726783224740053248) (nat_lit 58) .leaf)))) (nat_lit
  324518553658426726783224740053504) (nat_lit 58) (.node (.node (.node (.node (.node .leaf
  (nat_lit 324518553658426726783224740057344) (nat_lit 58) .leaf) (nat_lit
  324518553658426726784255532204288) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726784255532204544) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726784255532269824) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726800748206620944) (nat_lit 58) .leaf) (nat_lit
  324518553658426726800748206620960) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800748206621200) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726800748207669280) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748207669520) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748207669536) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800816926097680) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800816926097920) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726800816926097936) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726800816927150352) (nat_lit 59) .leaf) (nat_lit
  324518553658426726801847718248720) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726801847718248960) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726801847718248976) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726801847719362832) (nat_lit 59) .leaf) (nat_lit
  649037107316853453566312041152800) (nat_lit 57) .leaf)) (nat_lit
  649037107316853453566312041153040) (nat_lit 57) (.node (.node (.node .leaf (nat_lit
  649037107316853453566312041153056) (nat_lit 58) .leaf) (nat_lit
  649037107316853453566312042205473) (nat_lit 59) .leaf) (nat_lit
  649037107316853453566312042266913) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453583972947726880) (nat_lit 59) .leaf) (nat_lit
  649037107316853453585003739939360) (nat_lit 59) .leaf)))))
theorem hP73 : tP73.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 8191) As73 tP73) =
  true :=
  by decide +kernel
theorem hQ73 : tQ73.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 2290649224) (nat_lit
  80) Et73 tP73 tQ73) = true :=
  by decide +kernel
theorem class73 : PoleClass 3 7 A73 E73 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V73 (nat_lit 80) tP73 tQ73 p l
  :=
  poleClass_of_checks F73 (As := As73) (nz := (nat_lit 8191)) (Es := Es73)
    (Et := Et73) (C := C73) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP73 hQ73 (by decide +kernel)
theorem codes73 : codesOk 3 7 (nat_lit 91) A73 E73 tE73 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 73. -/
def tL73 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17895697)
  (nat_lit 1) .leaf) (nat_lit
  17895698) (nat_lit 1) .leaf) (nat_lit 17895713) (nat_lit 1) (.node (.node .leaf (nat_lit
  17895953) (nat_lit 2) .leaf) (nat_lit 17895954) (nat_lit 2) .leaf)) (nat_lit 17899793) (nat_lit
  2) (.node (.node (.node .leaf (nat_lit 17899809) (nat_lit 2) .leaf) (nat_lit 17961233) (nat_lit
  1) .leaf) (nat_lit 17961249) (nat_lit 1) (.node (.node .leaf (nat_lit 17965329) (nat_lit 2)
  .leaf) (nat_lit 18944273) (nat_lit 0) .leaf))) (nat_lit 18944289) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 18948369) (nat_lit 1) .leaf) (nat_lit 19009809) (nat_lit 0) .leaf)
  (nat_lit 34672913) (nat_lit 0) (.node (.node .leaf (nat_lit 34672929) (nat_lit 0) .leaf)
  (nat_lit 34677009) (nat_lit 1) .leaf)) (nat_lit 34738449) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 35721489) (nat_lit 0) .leaf) (nat_lit 286331153) (nat_lit 3) .leaf) (nat_lit 286331154)
  (nat_lit 2) (.node (.node .leaf (nat_lit 286331169) (nat_lit 2) .leaf) (nat_lit 286331409)
  (nat_lit 3) .leaf)))) (nat_lit 286335249) (nat_lit 3) (.node (.node (.node (.node (.node .leaf
  (nat_lit 286335265) (nat_lit 2) .leaf) (nat_lit 286396689) (nat_lit 1) .leaf) (nat_lit
  286396705) (nat_lit 1) (.node (.node .leaf (nat_lit 286400785) (nat_lit 2) .leaf) (nat_lit
  287379729) (nat_lit 1) .leaf)) (nat_lit 287379745) (nat_lit 1) (.node (.node (.node .leaf
  (nat_lit 287383825) (nat_lit 2) .leaf) (nat_lit 287445265) (nat_lit 1) .leaf) (nat_lit
  303108369) (nat_lit 1) (.node (.node .leaf (nat_lit 303108385) (nat_lit 1) .leaf) (nat_lit
  303112465) (nat_lit 2) .leaf))) (nat_lit 303173905) (nat_lit 1) (.node (.node (.node (.node
  .leaf (nat_lit 304156945) (nat_lit 1) .leaf) (nat_lit 555815185) (nat_lit 3) .leaf) (nat_lit
  555815201) (nat_lit 2) (.node (.node .leaf (nat_lit 555819281) (nat_lit 3) .leaf) (nat_lit
  555880721) (nat_lit 1) .leaf)) (nat_lit 571543825) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 571543841) (nat_lit 2) .leaf) (nat_lit 571547921) (nat_lit 3) .leaf) (nat_lit
  571609361) (nat_lit 1) (.node .leaf (nat_lit 572592401) (nat_lit 1) .leaf)))))
theorem labs73 : tL73.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V73 (nat_lit 80) tP73 tQ73 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 73 with their checks. -/
noncomputable def cert73 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 91), A73, E73, tE73, tL73, _, class73, codes73, labs73⟩

/-- The orders for the states without numerators. -/
def tP74 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2) .leaf))
  (nat_lit 18) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit
  256) (nat_lit 17) .leaf) (nat_lit 272) (nat_lit 10) (.node .leaf (nat_lit 512) (nat_lit 17)
  .leaf))) (nat_lit 4096) (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 1048576)
  (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 1048608) (nat_lit 10) (.node
  .leaf (nat_lit 1052672) (nat_lit 26) .leaf)) (nat_lit 68719476736) (nat_lit 73) (.node (.node
  .leaf (nat_lit 68719476992) (nat_lit 18) .leaf) (nat_lit 68719477248) (nat_lit 18) (.node .leaf
  (nat_lit 68719480832) (nat_lit 26) .leaf)))) (nat_lit 1099511627776) (nat_lit 81) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1099511628032) (nat_lit 18) .leaf) (nat_lit 1099511628288)
  (nat_lit 18) .leaf) (nat_lit 17592186044416) (nat_lit 89) (.node .leaf (nat_lit 17592186044432)
  (nat_lit 10) .leaf)) (nat_lit 17592186044448) (nat_lit 10) (.node (.node (.node .leaf (nat_lit
  17592186044672) (nat_lit 18) .leaf) (nat_lit 17592186044688) (nat_lit 11) .leaf) (nat_lit
  17592186044928) (nat_lit 18) (.node .leaf (nat_lit 17592187092992) (nat_lit 42) .leaf)))
  (nat_lit 17592187093008) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 17592187093024)
  (nat_lit 11) .leaf) (nat_lit 17660905521152) (nat_lit 74) .leaf) (nat_lit 17660905521408)
  (nat_lit 19) (.node .leaf (nat_lit 17660905521664) (nat_lit 19) .leaf)) (nat_lit 17660906573824)
  (nat_lit 27) (.node (.node .leaf (nat_lit 18691697672192) (nat_lit 82) .leaf) (nat_lit
  18691697672448) (nat_lit 19) (.node .leaf (nat_lit 18691697672704) (nat_lit 19) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ74 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726783156020576272) (nat_lit
  57) .leaf) (nat_lit 324518553658426726783156020576288) (nat_lit 57) (.node .leaf (nat_lit
  324518553658426726783156020576512) (nat_lit 57) .leaf)) (nat_lit
  324518553658426726783156020576528) (nat_lit 57) (.node (.node .leaf (nat_lit
  324518553658426726783156020576544) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156020576768) (nat_lit 57) (.node .leaf (nat_lit
  324518553658426726783156020576784) (nat_lit 58) .leaf))) (nat_lit
  324518553658426726783156021624848) (nat_lit 58) (.node (.node (.node .leaf (nat_lit
  324518553658426726783156021624864) (nat_lit 58) .leaf) (nat_lit
  324518553658426726783156021628944) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726783224740053248) (nat_lit 58) .leaf)) (nat_lit
  324518553658426726783224740053504) (nat_lit 58) (.node (.node .leaf (nat_lit
  324518553658426726783224740057344) (nat_lit 58) .leaf) (nat_lit
  324518553658426726784255532204288) (nat_lit 58) (.node .leaf (nat_lit
  324518553658426726784255532204544) (nat_lit 58) .leaf)))) (nat_lit
  324518553658426726800748206620944) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit
  324518553658426726800748206620960) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800748206621200) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800748207669280) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726800748207669520) (nat_lit 59) (.node (.node .leaf (nat_lit
  324518553658426726800748207669536) (nat_lit 59) .leaf) (nat_lit
  324518553658426726800816926097680) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726800816926097920) (nat_lit 59) .leaf))) (nat_lit
  324518553658426726800816926097936) (nat_lit 59) (.node (.node (.node .leaf (nat_lit
  324518553658426726800816927150352) (nat_lit 59) .leaf) (nat_lit
  324518553658426726801847718248720) (nat_lit 59) (.node .leaf (nat_lit
  324518553658426726801847718248960) (nat_lit 59) .leaf)) (nat_lit
  324518553658426726801847718248976) (nat_lit 59) (.node (.node .leaf (nat_lit
  649037107316853453583972947726880) (nat_lit 59) .leaf) (nat_lit
  649037107316853453585003739873824) (nat_lit 59) .leaf))))
theorem hP74 : tP74.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 8191) As74 tP74) =
  true :=
  by decide +kernel
theorem hQ74 : tQ74.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 2290649224) (nat_lit
  80) Et74 tP74 tQ74) = true :=
  by decide +kernel
theorem class74 : PoleClass 3 7 A74 E74 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V74 (nat_lit 80) tP74 tQ74 p l
  :=
  poleClass_of_checks F74 (As := As74) (nz := (nat_lit 8191)) (Es := Es74)
    (Et := Et74) (C := C74) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP74 hQ74 (by decide +kernel)
theorem codes74 : codesOk 3 7 (nat_lit 93) A74 E74 tE74 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 74. -/
def tL74 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 17895697) (nat_lit 1)
  .leaf) (nat_lit 17895698)
  (nat_lit 2) (.node .leaf (nat_lit 17895713) (nat_lit 2) .leaf)) (nat_lit 17899793) (nat_lit 1)
  (.node (.node .leaf (nat_lit 17961233) (nat_lit 1) .leaf) (nat_lit 18944273) (nat_lit 0) (.node
  .leaf (nat_lit 34672913) (nat_lit 0) .leaf))) (nat_lit 286331153) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 286335249) (nat_lit 2) .leaf) (nat_lit 286396689) (nat_lit 1) (.node .leaf
  (nat_lit 287379729) (nat_lit 1) .leaf)) (nat_lit 303108369) (nat_lit 1) (.node (.node .leaf
  (nat_lit 555815185) (nat_lit 3) .leaf) (nat_lit 571543825) (nat_lit 3) .leaf)))
theorem labs74 : tL74.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V74 (nat_lit 80) tP74 tQ74 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 74 with their checks. -/
noncomputable def cert74 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 93), A74, E74, tE74, tL74, _, class74, codes74, labs74⟩

end QED.FourLoop.SetThree.Num.PoleAll
