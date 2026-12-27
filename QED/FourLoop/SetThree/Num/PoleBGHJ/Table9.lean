/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone11
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone12

/-!
# Classes of faces: tables of the pole orders

For the classes 32 to 34 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP32 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf) (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node (.node .leaf
  (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit 4129) (nat_lit
  10) (.node .leaf (nat_lit 8192) (nat_lit 25) .leaf))) (nat_lit 8208) (nat_lit 26) (.node (.node
  (.node (.node .leaf (nat_lit 8224) (nat_lit 10) .leaf) (nat_lit 12304) (nat_lit 26) .leaf)
  (nat_lit 65536) (nat_lit 33) (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf)) (nat_lit 65552)
  (nat_lit 10) (.node (.node (.node .leaf (nat_lit 65553) (nat_lit 3) .leaf) (nat_lit 65569)
  (nat_lit 11) .leaf) (nat_lit 65792) (nat_lit 18) (.node .leaf (nat_lit 65793) (nat_lit 3)
  .leaf)))) (nat_lit 69632) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 69648)
  (nat_lit 11) .leaf) (nat_lit 69664) (nat_lit 11) .leaf) (nat_lit 69665) (nat_lit 11) (.node
  (.node .leaf (nat_lit 73728) (nat_lit 26) .leaf) (nat_lit 73744) (nat_lit 27) .leaf)) (nat_lit
  73760) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit
  131073) (nat_lit 34) .leaf) (nat_lit 131088) (nat_lit 34) (.node .leaf (nat_lit 131089) (nat_lit
  35) .leaf))) (nat_lit 131105) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 131328)
  (nat_lit 34) .leaf) (nat_lit 131329) (nat_lit 35) .leaf) (nat_lit 135168) (nat_lit 34) (.node
  .leaf (nat_lit 135184) (nat_lit 35) .leaf)) (nat_lit 135200) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 135201) (nat_lit 11) .leaf) (nat_lit 196608) (nat_lit 33) .leaf) (nat_lit 196609)
  (nat_lit 34) (.node .leaf (nat_lit 196624) (nat_lit 34) .leaf))))) (nat_lit 196625) (nat_lit 35)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit
  1114112) (nat_lit 34) .leaf) (nat_lit 1179648) (nat_lit 34) (.node (.node .leaf (nat_lit
  2097152) (nat_lit 41) .leaf) (nat_lit 2162688) (nat_lit 42) .leaf)) (nat_lit 16777216) (nat_lit
  49) (.node (.node (.node .leaf (nat_lit 16777472) (nat_lit 18) .leaf) (nat_lit 16781312)
  (nat_lit 26) .leaf) (nat_lit 16785408) (nat_lit 26) (.node .leaf (nat_lit 16785424) (nat_lit 26)
  .leaf))) (nat_lit 16785440) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 16789504)
  (nat_lit 26) .leaf) (nat_lit 16789520) (nat_lit 26) .leaf) (nat_lit 16842752) (nat_lit 34)
  (.node .leaf (nat_lit 16843008) (nat_lit 19) .leaf)) (nat_lit 16846848) (nat_lit 27) (.node
  (.node (.node .leaf (nat_lit 16850944) (nat_lit 27) .leaf) (nat_lit 16850960) (nat_lit 27)
  .leaf) (nat_lit 16850976) (nat_lit 11) (.node .leaf (nat_lit 16908288) (nat_lit 34) .leaf))))
  (nat_lit 16912384) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit 17825792)
  (nat_lit 42) .leaf) (nat_lit 17891328) (nat_lit 35) .leaf) (nat_lit 17956864) (nat_lit 35)
  (.node .leaf (nat_lit 18874368) (nat_lit 42) .leaf)) (nat_lit 18939904) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 33554432) (nat_lit 49) .leaf) (nat_lit 33558528) (nat_lit 50)
  .leaf) (nat_lit 33562624) (nat_lit 26) (.node .leaf (nat_lit 33566720) (nat_lit 26) .leaf)))
  (nat_lit 33566736) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 33619968) (nat_lit
  50) .leaf) (nat_lit 33624064) (nat_lit 51) .leaf) (nat_lit 33628160) (nat_lit 27) (.node .leaf
  (nat_lit 34603008) (nat_lit 50) .leaf)) (nat_lit 34607104) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 34668544) (nat_lit 51) .leaf) (nat_lit 34672640) (nat_lit 51) .leaf) (nat_lit
  35651584) (nat_lit 42) (.node .leaf (nat_lit 35717120) (nat_lit 43) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ32 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1208925819614629174775825) (nat_lit 51)
  .leaf) (nat_lit 1208925819614629174779937) (nat_lit 51) (.node .leaf (nat_lit
  1208925819614629174837248) (nat_lit 49) .leaf)) (nat_lit 1208925819614629174841344) (nat_lit 50)
  (.node (.node .leaf (nat_lit 1208925819614629174841360) (nat_lit 51) .leaf) (nat_lit
  1208925819614629174841361) (nat_lit 51) .leaf)) (nat_lit 1208925819614629174845456) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 1208925819614629174845473) (nat_lit 51) .leaf) (nat_lit
  1208925819614629174902784) (nat_lit 49) (.node .leaf (nat_lit 1208925819614629174902785)
  (nat_lit 50) .leaf)) (nat_lit 1208925819614629174902801) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1208925819614629174906880) (nat_lit 50) .leaf) (nat_lit 1208925819614629174906896)
  (nat_lit 51) .leaf))) (nat_lit 1208925819614629174906897) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 1208925819614629175885824) (nat_lit 50) .leaf) (nat_lit
  1208925819614629175951360) (nat_lit 50) (.node .leaf (nat_lit 1208925819614629191553024)
  (nat_lit 50) .leaf)) (nat_lit 1208925819614629191557120) (nat_lit 50) (.node (.node .leaf
  (nat_lit 1208925819614629191557136) (nat_lit 51) .leaf) (nat_lit 1208925819614629191561232)
  (nat_lit 51) .leaf)) (nat_lit 1208925819614629191618560) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 1208925819614629191618817) (nat_lit 51) .leaf) (nat_lit 1208925819614629191622656)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629191622672) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1208925819614629191622689) (nat_lit 51) .leaf) (nat_lit 1208925819614629191684096)
  (nat_lit 51) .leaf)))) (nat_lit 1208925819614629192597504) (nat_lit 50) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1208925819614629192601600) (nat_lit 50) .leaf) (nat_lit
  1208925819614629192663040) (nat_lit 51) (.node .leaf (nat_lit 1208925819614629192667136)
  (nat_lit 51) .leaf)) (nat_lit 1208925819614629192728576) (nat_lit 51) (.node (.node .leaf
  (nat_lit 1208925819614629192732672) (nat_lit 51) .leaf) (nat_lit 1208925819614629193646080)
  (nat_lit 50) .leaf)) (nat_lit 1208925819614629193711616) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 1208925819614629208268800) (nat_lit 50) .leaf) (nat_lit 1208925819614629208272896)
  (nat_lit 50) (.node .leaf (nat_lit 1208925819614629208272912) (nat_lit 50) .leaf)) (nat_lit
  1208925819614629208334336) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629208338432)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629208338448) (nat_lit 51) .leaf))) (nat_lit
  1208925819614629209313280) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  1208925819614629209317376) (nat_lit 50) .leaf) (nat_lit 1208925819614629209378816) (nat_lit 50)
  (.node .leaf (nat_lit 1208925819614629209382912) (nat_lit 51) .leaf)) (nat_lit
  1208925819614629209444352) (nat_lit 51) (.node (.node .leaf (nat_lit 1208925819614629209448448)
  (nat_lit 51) .leaf) (nat_lit 1208925819614629210361856) (nat_lit 50) .leaf)) (nat_lit
  1208925819614629210427392) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1208925819614629210492928) (nat_lit 51) .leaf) (nat_lit 2417851639229258367442961) (nat_lit 51)
  .leaf) (nat_lit 2417851639229258384158736) (nat_lit 51) (.node (.node .leaf (nat_lit
  2417851639229258385203200) (nat_lit 51) .leaf) (nat_lit 2417851639229258385268736) (nat_lit 51)
  .leaf)))))
theorem hP32 : tP32.all (stepPk (nat_lit 38430716820228232) (nat_lit 255) As32 tP32) = true :=
  by decide +kernel
theorem hQ32 : tQ32.all (stepQk (nat_lit 38430716820228232) (nat_lit 143165576) (nat_lit 56) Et32
  tP32 tQ32) = true :=
  by decide +kernel
theorem class32 : PoleClass 3 6 A32 E32 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V32 (nat_lit 56) tP32 tQ32 p l :=
  poleClass_of_checks F32 (As := As32) (nz := (nat_lit 255)) (Es := Es32)
    (Et := Et32) (C := C32) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP32 hQ32 (by decide +kernel)
theorem codes32 : codesOk 3 6 (nat_lit 37) A32 E32 tE32 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 32. -/
def tL32 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit 1118482)
  (nat_lit 3) (.node .leaf (nat_lit 1118497) (nat_lit 3) .leaf)) (nat_lit 1118513) (nat_lit 3)
  (.node (.node .leaf (nat_lit 1118737) (nat_lit 2) .leaf) (nat_lit 1122577) (nat_lit 2) (.node
  .leaf (nat_lit 1122578) (nat_lit 2) .leaf))) (nat_lit 1122593) (nat_lit 2) (.node (.node (.node
  .leaf (nat_lit 1184017) (nat_lit 3) .leaf) (nat_lit 2167057) (nat_lit 1) (.node .leaf (nat_lit
  2167073) (nat_lit 3) .leaf)) (nat_lit 2171153) (nat_lit 0) (.node (.node .leaf (nat_lit 2171169)
  (nat_lit 2) .leaf) (nat_lit 17895697) (nat_lit 3) (.node .leaf (nat_lit 17895698) (nat_lit 3)
  .leaf)))) (nat_lit 17895713) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 17895729)
  (nat_lit 3) .leaf) (nat_lit 17895953) (nat_lit 3) (.node .leaf (nat_lit 17899793) (nat_lit 3)
  .leaf)) (nat_lit 17899809) (nat_lit 3) (.node (.node .leaf (nat_lit 17899825) (nat_lit 3) .leaf)
  (nat_lit 17961233) (nat_lit 3) (.node .leaf (nat_lit 18944273) (nat_lit 3) .leaf))) (nat_lit
  18944289) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 18948369) (nat_lit 2) .leaf) (nat_lit
  18948385) (nat_lit 3) (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf)) (nat_lit 35721489)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35721505) (nat_lit 3) .leaf) (nat_lit 35725585)
  (nat_lit 3) .leaf))))
theorem labs32 : tL32.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V32 (nat_lit 56) tP32 tQ32 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 32 with their checks. -/
noncomputable def cert32 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 37), A32, E32, tE32, tL32, _, class32, codes32, labs32⟩

/-- The orders for the states without numerators. -/
def tP33 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 256) (nat_lit 17) .leaf))
  (nat_lit 257) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 258) (nat_lit 2) .leaf) (nat_lit
  512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) (.node .leaf (nat_lit 514) (nat_lit 2)
  .leaf))) (nat_lit 768) (nat_lit 17) (.node (.node (.node (.node .leaf (nat_lit 769) (nat_lit 18)
  .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4112) (nat_lit 10) (.node .leaf (nat_lit
  4352) (nat_lit 18) .leaf)) (nat_lit 4608) (nat_lit 18) (.node (.node .leaf (nat_lit 8192)
  (nat_lit 25) .leaf) (nat_lit 8208) (nat_lit 26) (.node .leaf (nat_lit 8448) (nat_lit 26)
  .leaf)))) (nat_lit 12288) (nat_lit 25) (.node (.node (.node (.node (.node .leaf (nat_lit 65536)
  (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 69632) (nat_lit 26) (.node .leaf
  (nat_lit 73728) (nat_lit 26) .leaf)) (nat_lit 131072) (nat_lit 33) (.node (.node (.node .leaf
  (nat_lit 131073) (nat_lit 34) .leaf) (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit 1048576)
  (nat_lit 41) (.node .leaf (nat_lit 1048577) (nat_lit 2) .leaf))) (nat_lit 1048578) (nat_lit 2)
  (.node (.node (.node (.node .leaf (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 1048832)
  (nat_lit 18) .leaf) (nat_lit 1048833) (nat_lit 3) (.node .leaf (nat_lit 1048834) (nat_lit 3)
  .leaf)) (nat_lit 1049088) (nat_lit 18) (.node (.node .leaf (nat_lit 1049089) (nat_lit 19) .leaf)
  (nat_lit 1049090) (nat_lit 3) (.node .leaf (nat_lit 1049344) (nat_lit 18) .leaf))))) (nat_lit
  1049345) (nat_lit 19) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1052672) (nat_lit
  26) .leaf) (nat_lit 1052688) (nat_lit 11) .leaf) (nat_lit 1052928) (nat_lit 19) (.node .leaf
  (nat_lit 1053184) (nat_lit 19) .leaf)) (nat_lit 1056768) (nat_lit 26) (.node (.node (.node .leaf
  (nat_lit 1057024) (nat_lit 27) .leaf) (nat_lit 1114112) (nat_lit 34) .leaf) (nat_lit 1114113)
  (nat_lit 3) (.node .leaf (nat_lit 1114114) (nat_lit 3) .leaf))) (nat_lit 1118208) (nat_lit 27)
  (.node (.node (.node (.node .leaf (nat_lit 1122304) (nat_lit 27) .leaf) (nat_lit 1179648)
  (nat_lit 34) .leaf) (nat_lit 1179649) (nat_lit 35) (.node .leaf (nat_lit 1183744) (nat_lit 35)
  .leaf)) (nat_lit 2097152) (nat_lit 41) (.node (.node .leaf (nat_lit 2097153) (nat_lit 42) .leaf)
  (nat_lit 2097408) (nat_lit 42) (.node .leaf (nat_lit 2097409) (nat_lit 43) .leaf)))) (nat_lit
  2097410) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 2097664) (nat_lit 18)
  .leaf) (nat_lit 2097665) (nat_lit 19) .leaf) (nat_lit 2097666) (nat_lit 3) (.node .leaf (nat_lit
  2097920) (nat_lit 18) .leaf)) (nat_lit 2097921) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  2101248) (nat_lit 42) .leaf) (nat_lit 2101504) (nat_lit 43) .leaf) (nat_lit 2101760) (nat_lit
  19) (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf))) (nat_lit 2162689) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 2162944) (nat_lit 42) .leaf) (nat_lit 2162945) (nat_lit 43)
  .leaf) (nat_lit 2162946) (nat_lit 3) (.node .leaf (nat_lit 2166784) (nat_lit 43) .leaf))
  (nat_lit 2167040) (nat_lit 43) (.node (.node .leaf (nat_lit 2228224) (nat_lit 34) .leaf)
  (nat_lit 2228225) (nat_lit 35) (.node .leaf (nat_lit 2232320) (nat_lit 35) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ33 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914323423489) (nat_lit 50)
  .leaf) (nat_lit 75557863725914323423745) (nat_lit 50) (.node .leaf (nat_lit
  75557863725914323427328) (nat_lit 49) .leaf)) (nat_lit 75557863725914323427584) (nat_lit 50)
  (.node (.node .leaf (nat_lit 75557863725914323427840) (nat_lit 50) .leaf) (nat_lit
  75557863725914323431424) (nat_lit 49) .leaf)) (nat_lit 75557863725914323431680) (nat_lit 50)
  (.node (.node (.node .leaf (nat_lit 75557863725914323492864) (nat_lit 50) .leaf) (nat_lit
  75557863725914323496960) (nat_lit 50) (.node .leaf (nat_lit 75557863725914324472064) (nat_lit
  50) .leaf)) (nat_lit 75557863725914324472065) (nat_lit 51) (.node (.node .leaf (nat_lit
  75557863725914324472320) (nat_lit 50) .leaf) (nat_lit 75557863725914324472321) (nat_lit 51)
  .leaf))) (nat_lit 75557863725914324472322) (nat_lit 51) (.node (.node (.node (.node .leaf
  (nat_lit 75557863725914324472576) (nat_lit 50) .leaf) (nat_lit 75557863725914324472577) (nat_lit
  51) (.node .leaf (nat_lit 75557863725914324476160) (nat_lit 51) .leaf)) (nat_lit
  75557863725914324476176) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914324476416)
  (nat_lit 51) .leaf) (nat_lit 75557863725914324480256) (nat_lit 51) .leaf)) (nat_lit
  75557863725914324537344) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  75557863725914324537345) (nat_lit 51) .leaf) (nat_lit 75557863725914324537600) (nat_lit 50)
  (.node .leaf (nat_lit 75557863725914324537601) (nat_lit 51) .leaf)) (nat_lit
  75557863725914324541440) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914324541696)
  (nat_lit 51) .leaf) (nat_lit 75557863725914324545536) (nat_lit 51) .leaf)))) (nat_lit
  75557863725914324545792) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  75557863725914324602880) (nat_lit 50) .leaf) (nat_lit 75557863725914324602881) (nat_lit 51)
  (.node .leaf (nat_lit 75557863725914324606976) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325516801) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914325517057)
  (nat_lit 51) .leaf) (nat_lit 75557863725914325520896) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325520897) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914325521152) (nat_lit 51) .leaf) (nat_lit 75557863725914325521153) (nat_lit 51)
  (.node .leaf (nat_lit 75557863725914325582081) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325582337) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914325586176)
  (nat_lit 50) .leaf) (nat_lit 75557863725914325586177) (nat_lit 51) .leaf))) (nat_lit
  75557863725914325586432) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  75557863725914325586433) (nat_lit 51) .leaf) (nat_lit 75557863725914325586434) (nat_lit 51)
  (.node .leaf (nat_lit 75557863725914325590272) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325590528) (nat_lit 51) (.node (.node .leaf (nat_lit 75557863725914325647617)
  (nat_lit 51) .leaf) (nat_lit 75557863725914325651712) (nat_lit 51) .leaf)) (nat_lit
  75557863725914325651713) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  75557863725914325655808) (nat_lit 51) .leaf) (nat_lit 151115727451828647965184) (nat_lit 51)
  .leaf) (nat_lit 151115727451828649009921) (nat_lit 51) (.node (.node .leaf (nat_lit
  151115727451828649075201) (nat_lit 51) .leaf) (nat_lit 151115727451828649079296) (nat_lit 51)
  .leaf)))))
theorem hP33 : tP33.all (stepPk (nat_lit 2401919801264264) (nat_lit 127) As33 tP33) = true :=
  by decide +kernel
theorem hQ33 : tQ33.all (stepQk (nat_lit 2401919801264264) (nat_lit 143165576) (nat_lit 52) Et33
  tP33 tQ33) = true :=
  by decide +kernel
theorem class33 : PoleClass 3 6 A33 E33 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V33 (nat_lit 52) tP33 tQ33 p l :=
  poleClass_of_checks F33 (As := As33) (nz := (nat_lit 127)) (Es := Es33)
    (Et := Et33) (C := C33) (mk := (nat_lit 1351815776311528754169261392573515162616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP33 hQ33 (by decide +kernel)
theorem codes33 : codesOk 3 6 (nat_lit 37) A33 E33 tE33 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 33. -/
def tL33 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit 1118482)
  (nat_lit 2) (.node .leaf (nat_lit 1118497) (nat_lit 2) .leaf)) (nat_lit 1118513) (nat_lit 2)
  (.node (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 2) (.node
  .leaf (nat_lit 1122577) (nat_lit 3) .leaf))) (nat_lit 1122578) (nat_lit 2) (.node (.node (.node
  .leaf (nat_lit 1122593) (nat_lit 2) .leaf) (nat_lit 2167057) (nat_lit 1) (.node .leaf (nat_lit
  2167073) (nat_lit 1) .leaf)) (nat_lit 2171153) (nat_lit 1) (.node (.node .leaf (nat_lit
  17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) (.node .leaf (nat_lit 17895713)
  (nat_lit 3) .leaf)))) (nat_lit 17895729) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit
  17895953) (nat_lit 3) .leaf) (nat_lit 17895954) (nat_lit 3) (.node .leaf (nat_lit 17899793)
  (nat_lit 3) .leaf)) (nat_lit 17899809) (nat_lit 3) (.node (.node .leaf (nat_lit 17899825)
  (nat_lit 2) .leaf) (nat_lit 17961233) (nat_lit 3) (.node .leaf (nat_lit 18944273) (nat_lit 3)
  .leaf))) (nat_lit 18944289) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 18948369) (nat_lit
  3) .leaf) (nat_lit 18948385) (nat_lit 2) (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf))
  (nat_lit 35721489) (nat_lit 3) (.node (.node .leaf (nat_lit 35721505) (nat_lit 3) .leaf)
  (nat_lit 35725585) (nat_lit 3) .leaf))))
theorem labs33 : tL33.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V33 (nat_lit 52) tP33 tQ33 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 33 with their checks. -/
noncomputable def cert33 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 37), A33, E33, tE33, tL33, _, class33, codes33, labs33⟩

/-- The orders for the states without numerators. -/
def tP34 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3) (nat_lit
  1) .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit
  32) (nat_lit 9) (.node .leaf (nat_lit 33) (nat_lit 10) .leaf))) (nat_lit 256) (nat_lit 17)
  (.node (.node (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) (.node
  .leaf (nat_lit 259) (nat_lit 2) .leaf)) (nat_lit 272) (nat_lit 10) (.node (.node .leaf (nat_lit
  273) (nat_lit 3) .leaf) (nat_lit 274) (nat_lit 3) (.node .leaf (nat_lit 289) (nat_lit 11)
  .leaf)))) (nat_lit 290) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 512) (nat_lit 17)
  .leaf) (nat_lit 513) (nat_lit 18) (.node .leaf (nat_lit 514) (nat_lit 2) .leaf)) (nat_lit 515)
  (nat_lit 2) (.node (.node .leaf (nat_lit 528) (nat_lit 18) .leaf) (nat_lit 529) (nat_lit 19)
  (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf))) (nat_lit 4097) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 4099) (nat_lit 2) (.node .leaf (nat_lit
  65536) (nat_lit 33) .leaf)) (nat_lit 65537) (nat_lit 2) (.node (.node .leaf (nat_lit 65538)
  (nat_lit 2) .leaf) (nat_lit 65539) (nat_lit 2) (.node .leaf (nat_lit 1048576) (nat_lit 41)
  .leaf))))) (nat_lit 1048577) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit
  1048578) (nat_lit 2) .leaf) (nat_lit 1048579) (nat_lit 2) (.node .leaf (nat_lit 1048580)
  (nat_lit 2) .leaf)) (nat_lit 1048832) (nat_lit 18) (.node (.node .leaf (nat_lit 1048833)
  (nat_lit 3) .leaf) (nat_lit 1048834) (nat_lit 3) (.node .leaf (nat_lit 1048835) (nat_lit 3)
  .leaf))) (nat_lit 1048836) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1049088) (nat_lit 18)
  .leaf) (nat_lit 1049089) (nat_lit 19) (.node .leaf (nat_lit 1049090) (nat_lit 3) .leaf))
  (nat_lit 1049091) (nat_lit 3) (.node (.node .leaf (nat_lit 1049092) (nat_lit 3) .leaf) (nat_lit
  1049104) (nat_lit 18) (.node .leaf (nat_lit 1049105) (nat_lit 19) .leaf)))) (nat_lit 1052672)
  (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 1052673) (nat_lit 3) .leaf) (nat_lit
  1052674) (nat_lit 3) (.node .leaf (nat_lit 1052675) (nat_lit 3) .leaf)) (nat_lit 1052676)
  (nat_lit 3) (.node (.node .leaf (nat_lit 1114112) (nat_lit 34) .leaf) (nat_lit 1114113) (nat_lit
  3) (.node .leaf (nat_lit 1114114) (nat_lit 3) .leaf))) (nat_lit 1114115) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 1114116) (nat_lit 3) .leaf) (nat_lit 1179648) (nat_lit 34) (.node
  .leaf (nat_lit 1179649) (nat_lit 35) .leaf)) (nat_lit 2097153) (nat_lit 42) (.node (.node .leaf
  (nat_lit 2097154) (nat_lit 2) .leaf) (nat_lit 2097408) (nat_lit 42) (.node .leaf (nat_lit
  2097409) (nat_lit 43) .leaf)))))) (nat_lit 2097410) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 2097411) (nat_lit 3) .leaf) (nat_lit 2097664) (nat_lit 18) (.node
  .leaf (nat_lit 2097665) (nat_lit 19) .leaf)) (nat_lit 2097666) (nat_lit 3) (.node (.node .leaf
  (nat_lit 2097667) (nat_lit 3) .leaf) (nat_lit 2097668) (nat_lit 3) (.node .leaf (nat_lit
  2097921) (nat_lit 19) .leaf))) (nat_lit 2097937) (nat_lit 19) (.node (.node (.node .leaf
  (nat_lit 2101248) (nat_lit 42) .leaf) (nat_lit 2101249) (nat_lit 43) (.node .leaf (nat_lit
  2101250) (nat_lit 3) .leaf)) (nat_lit 2101251) (nat_lit 3) (.node (.node .leaf (nat_lit 2101504)
  (nat_lit 42) .leaf) (nat_lit 2101505) (nat_lit 43) (.node .leaf (nat_lit 2101506) (nat_lit 3)
  .leaf)))) (nat_lit 2101507) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 2101508)
  (nat_lit 3) .leaf) (nat_lit 2162688) (nat_lit 42) (.node .leaf (nat_lit 2162689) (nat_lit 43)
  .leaf)) (nat_lit 2162690) (nat_lit 3) (.node (.node .leaf (nat_lit 2162691) (nat_lit 3) .leaf)
  (nat_lit 2162944) (nat_lit 42) (.node .leaf (nat_lit 2162945) (nat_lit 43) .leaf))) (nat_lit
  2162946) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 2162947) (nat_lit 3) .leaf) (nat_lit
  2162948) (nat_lit 3) (.node .leaf (nat_lit 2228224) (nat_lit 34) .leaf)) (nat_lit 2228225)
  (nat_lit 35) (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777232)
  (nat_lit 10) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf))))) (nat_lit 268435472)
  (nat_lit 10) (.node (.node (.node (.node (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf)
  (nat_lit 4294967312) (nat_lit 10) (.node .leaf (nat_lit 4294967328) (nat_lit 10) .leaf))
  (nat_lit 4294967552) (nat_lit 18) (.node (.node .leaf (nat_lit 4294967568) (nat_lit 11) .leaf)
  (nat_lit 4294967584) (nat_lit 11) (.node .leaf (nat_lit 4294967808) (nat_lit 18) .leaf)))
  (nat_lit 4294967809) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 4294967824) (nat_lit 19)
  .leaf) (nat_lit 4294967825) (nat_lit 19) (.node .leaf (nat_lit 4296016384) (nat_lit 18) .leaf))
  (nat_lit 4296016385) (nat_lit 19) (.node (.node .leaf (nat_lit 4296016386) (nat_lit 3) .leaf)
  (nat_lit 4296016400) (nat_lit 19) (.node .leaf (nat_lit 4296016401) (nat_lit 19) .leaf))))
  (nat_lit 4296016416) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 4296016640)
  (nat_lit 18) .leaf) (nat_lit 4296016641) (nat_lit 19) (.node .leaf (nat_lit 4296016656) (nat_lit
  19) .leaf)) (nat_lit 4296016657) (nat_lit 19) (.node (.node .leaf (nat_lit 4297065216) (nat_lit
  18) .leaf) (nat_lit 4297065217) (nat_lit 19) (.node .leaf (nat_lit 4297065232) (nat_lit 19)
  .leaf))) (nat_lit 4297065233) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 4311744512)
  (nat_lit 50) .leaf) (nat_lit 4311744528) (nat_lit 11) (.node .leaf (nat_lit 4311744544) (nat_lit
  11) .leaf)) (nat_lit 4563402752) (nat_lit 58) (.node (.node .leaf (nat_lit 4563402768) (nat_lit
  11) .leaf) (nat_lit 4563402784) (nat_lit 11) (.node .leaf (nat_lit 4831838208) (nat_lit 58)
  .leaf))))))) (nat_lit 4831838224) (nat_lit 59) (.node (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 8589934848) (nat_lit 66) .leaf) (nat_lit 8589934864) (nat_lit 67) .leaf)
  (nat_lit 8589935104) (nat_lit 18) (.node .leaf (nat_lit 8589935120) (nat_lit 19) .leaf))
  (nat_lit 8589935136) (nat_lit 11) (.node (.node .leaf (nat_lit 8589935376) (nat_lit 19) .leaf)
  (nat_lit 8589935377) (nat_lit 19) (.node .leaf (nat_lit 8590983936) (nat_lit 18) .leaf)))
  (nat_lit 8590983937) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 8590983952) (nat_lit 19)
  .leaf) (nat_lit 8590983953) (nat_lit 19) (.node .leaf (nat_lit 8606711808) (nat_lit 66) .leaf))
  (nat_lit 8606711824) (nat_lit 67) (.node (.node .leaf (nat_lit 8606712064) (nat_lit 66) .leaf)
  (nat_lit 8606712080) (nat_lit 67) (.node .leaf (nat_lit 8606712096) (nat_lit 11) .leaf))))
  (nat_lit 8858370048) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit 8858370064)
  (nat_lit 67) .leaf) (nat_lit 8858370304) (nat_lit 66) (.node .leaf (nat_lit 8858370320) (nat_lit
  67) .leaf)) (nat_lit 8858370336) (nat_lit 11) (.node (.node .leaf (nat_lit 9126805504) (nat_lit
  58) .leaf) (nat_lit 9126805520) (nat_lit 59) (.node .leaf (nat_lit 1099511627776) (nat_lit 81)
  .leaf))) (nat_lit 1099511631872) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 1099528404992)
  (nat_lit 50) .leaf) (nat_lit 1168231104512) (nat_lit 74) (.node .leaf (nat_lit 17592186044416)
  (nat_lit 89) .leaf)) (nat_lit 17592186109952) (nat_lit 34) (.node (.node .leaf (nat_lit
  17592186175488) (nat_lit 34) .leaf) (nat_lit 17592186175489) (nat_lit 34) (.node .leaf (nat_lit
  17592187224064) (nat_lit 34) .leaf))))) (nat_lit 17592187224065) (nat_lit 35) (.node (.node
  (.node (.node (.node .leaf (nat_lit 17592454479872) (nat_lit 58) .leaf) (nat_lit 17592722915328)
  (nat_lit 58) (.node .leaf (nat_lit 17592722915344) (nat_lit 58) .leaf)) (nat_lit 17597017882624)
  (nat_lit 58) (.node (.node .leaf (nat_lit 17597017882640) (nat_lit 59) .leaf) (nat_lit
  17660905521152) (nat_lit 74) (.node .leaf (nat_lit 35184372154368) (nat_lit 90) .leaf)))
  (nat_lit 35184372219904) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 35184640524288)
  (nat_lit 90) .leaf) (nat_lit 35184640589824) (nat_lit 90) (.node .leaf (nat_lit 35184908959744)
  (nat_lit 58) .leaf)) (nat_lit 35253091565568) (nat_lit 90) (.node (.node .leaf (nat_lit
  281474976710656) (nat_lit 97) .leaf) (nat_lit 281474977759232) (nat_lit 42) (.node .leaf
  (nat_lit 281474978808064) (nat_lit 42) .leaf)))) (nat_lit 281474978808065) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 281474978811904) (nat_lit 42) .leaf) (nat_lit
  281474978811905) (nat_lit 43) (.node .leaf (nat_lit 281474978812160) (nat_lit 42) .leaf))
  (nat_lit 281474978812161) (nat_lit 43) (.node (.node .leaf (nat_lit 281474978812162) (nat_lit 3)
  .leaf) (nat_lit 281474978873344) (nat_lit 42) (.node .leaf (nat_lit 281474978873345) (nat_lit
  43) .leaf))) (nat_lit 281474978873600) (nat_lit 42) (.node (.node (.node .leaf (nat_lit
  281474978873601) (nat_lit 43) .leaf) (nat_lit 281474978873602) (nat_lit 3) (.node .leaf (nat_lit
  281479271677952) (nat_lit 66) .leaf)) (nat_lit 281479272726784) (nat_lit 19) (.node (.node .leaf
  (nat_lit 281479273775616) (nat_lit 19) .leaf) (nat_lit 281479273775617) (nat_lit 19) (.node
  .leaf (nat_lit 281479273775618) (nat_lit 3) .leaf)))))) (nat_lit 281483566645504) (nat_lit 66)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 281483566645520) (nat_lit 67) .leaf)
  (nat_lit 281483567694336) (nat_lit 19) (.node .leaf (nat_lit 281483567694352) (nat_lit 19)
  .leaf)) (nat_lit 281483567694368) (nat_lit 11) (.node (.node .leaf (nat_lit 281483568743168)
  (nat_lit 19) .leaf) (nat_lit 281483568743169) (nat_lit 19) (.node .leaf (nat_lit
  281483568743184) (nat_lit 19) .leaf))) (nat_lit 281483568743185) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 281483583422464) (nat_lit 66) .leaf) (nat_lit 281483583422480) (nat_lit
  67) (.node .leaf (nat_lit 281483583422720) (nat_lit 66) .leaf)) (nat_lit 281483583422736)
  (nat_lit 67) (.node (.node .leaf (nat_lit 281483583422752) (nat_lit 11) .leaf) (nat_lit
  281483835080704) (nat_lit 66) (.node .leaf (nat_lit 281483835080720) (nat_lit 67) .leaf))))
  (nat_lit 281483835080960) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  281483835080976) (nat_lit 67) .leaf) (nat_lit 281483835080992) (nat_lit 11) (.node .leaf
  (nat_lit 282574488338432) (nat_lit 82) .leaf)) (nat_lit 282574489391104) (nat_lit 27) (.node
  (.node .leaf (nat_lit 282578800082944) (nat_lit 51) .leaf) (nat_lit 299067162755072) (nat_lit
  90) (.node .leaf (nat_lit 299067163869184) (nat_lit 35) .leaf))) (nat_lit 299067164983296)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 299067164983297) (nat_lit 35) .leaf) (nat_lit
  299071726157824) (nat_lit 59) (.node .leaf (nat_lit 299076289560576) (nat_lit 59) .leaf))
  (nat_lit 299076289560592) (nat_lit 59) (.node (.node .leaf (nat_lit 300235393859584) (nat_lit
  75) .leaf) (nat_lit 316659348865024) (nat_lit 90) (.node .leaf (nat_lit 316659349979136)
  (nat_lit 35) .leaf))))) (nat_lit 316659617234944) (nat_lit 90) (.node (.node (.node (.node
  (.node .leaf (nat_lit 316659617300480) (nat_lit 90) .leaf) (nat_lit 316664180637696) (nat_lit
  59) (.node .leaf (nat_lit 316728068276224) (nat_lit 90) .leaf)) (nat_lit 562954249437184)
  (nat_lit 98) (.node (.node .leaf (nat_lit 562954250486016) (nat_lit 43) .leaf) (nat_lit
  562958544404736) (nat_lit 67) (.node .leaf (nat_lit 562958545453568) (nat_lit 19) .leaf)))
  (nat_lit 564049466097664) (nat_lit 98) (.node (.node (.node .leaf (nat_lit 564049467150336)
  (nat_lit 43) .leaf) (nat_lit 564053760016384) (nat_lit 98) (.node .leaf (nat_lit
  564053761064960) (nat_lit 98) .leaf)) (nat_lit 564053762117888) (nat_lit 43) (.node (.node .leaf
  (nat_lit 564058071760896) (nat_lit 67) .leaf) (nat_lit 564058072809728) (nat_lit 67) (.node
  .leaf (nat_lit 580542140514304) (nat_lit 98) .leaf)))) (nat_lit 580542141628416) (nat_lit 43)
  (.node (.node (.node (.node .leaf (nat_lit 580546434433024) (nat_lit 98) .leaf) (nat_lit
  580546435481600) (nat_lit 98) (.node .leaf (nat_lit 580546436595968) (nat_lit 43) .leaf))
  (nat_lit 580550997835776) (nat_lit 67) (.node (.node .leaf (nat_lit 580550998884608) (nat_lit
  67) .leaf) (nat_lit 581641651093504) (nat_lit 98) (.node .leaf (nat_lit 581641652142080)
  (nat_lit 98) .leaf))) (nat_lit 581645946060800) (nat_lit 98) (.node (.node (.node .leaf (nat_lit
  581645947109376) (nat_lit 98) .leaf) (nat_lit 598134326624256) (nat_lit 91) (.node .leaf
  (nat_lit 598134327738368) (nat_lit 35) .leaf)) (nat_lit 598138888912896) (nat_lit 91) (.node
  (.node .leaf (nat_lit 598138890027008) (nat_lit 91) .leaf) (nat_lit 598143452315648) (nat_lit
  59) (.node .leaf (nat_lit 599302556614656) (nat_lit 91) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ34 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947251286016) (nat_lit 48) .leaf) (nat_lit 20282409603651670423947252334848)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423947252334849) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423947252338688) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423947252338689) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670423947252338944) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  20282409603651670423947252338945) (nat_lit 51) .leaf) (nat_lit 20282409603651670423947252400128)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423947252400129) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423947252400384) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423947252400385) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670423947253387777) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423947253449217) (nat_lit 51) .leaf) (nat_lit 20282409603651670423947253453057)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670423947253453316) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423947253514497) (nat_lit 51) .leaf) (nat_lit
  20282409603651670423951546253568) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670423951546253584) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670423951547302400) (nat_lit 50) .leaf) (nat_lit 20282409603651670423951547302401)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670423951547302416) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670423951547302417) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651670423951548351233) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423951548351249) (nat_lit 51) .leaf) (nat_lit 20282409603651670423951563030528)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423951563030544) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423951563030784) (nat_lit 50) .leaf) (nat_lit
  20282409603651670423951563030800) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670423951814688768) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  20282409603651670423951814688784) (nat_lit 51) .leaf) (nat_lit 20282409603651670423951814689024)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670423951814689040) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670423955842269968) (nat_lit 51) .leaf) (nat_lit
  20282409603651670423955842269969) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670423955857998352) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670423956109656592) (nat_lit 51) .leaf) (nat_lit 20282409603651670423956126433552)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670423956378091792) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670441539437395968) (nat_lit 50) .leaf) (nat_lit
  20282409603651670441539438510080) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670441539438510081) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670441539705765888) (nat_lit 50) .leaf) (nat_lit 20282409603651670441539705831424)
  (nat_lit 50) .leaf) (nat_lit 20282409603651670441544269168640) (nat_lit 50) (.node .leaf
  (nat_lit 20282409603651670441544269168656) (nat_lit 51) .leaf))))) (nat_lit
  20282409603651670705422230163712) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 20282409603651670705422230163713) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705426524012800) (nat_lit 51) .leaf) (nat_lit 20282409603651670705426525065728)
  (nat_lit 51) (.node (.node .leaf (nat_lit 20282409603651670705426525065729) (nat_lit 51) .leaf)
  (nat_lit 20282409603651670705426525127168) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670705426525127169) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705426525131265) (nat_lit 51) .leaf) (nat_lit 20282409603651670705426525131266)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705430820029184) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670705430820029185) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705430820029200) (nat_lit 51) .leaf))) (nat_lit
  20282409603651670705430820029201) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670705430835757568) (nat_lit 51) .leaf) (nat_lit 20282409603651670705430835757584)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670705431087415808) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670705431087415824) (nat_lit 51) .leaf) (nat_lit
  20282409603651670705431103144192) (nat_lit 50) .leaf)) (nat_lit
  20282409603651670705431103144208) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670705431104193040) (nat_lit 51) .leaf) (nat_lit 20282409603651670705431104193056)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670706521740677120) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670706526051368960) (nat_lit 51) .leaf)))) (nat_lit
  20282409603651670723014415155200) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  20282409603651670723014416269568) (nat_lit 51) .leaf) (nat_lit 20282409603651670723014416269569)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670723018977443840) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651670723018978558208) (nat_lit 51) .leaf) (nat_lit
  20282409603651670723023540846848) (nat_lit 51) .leaf)) (nat_lit
  20282409603651670723023540846864) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  20282409603651670724182645145600) (nat_lit 51) .leaf) (nat_lit 20282409603651670740606869700608)
  (nat_lit 51) .leaf) (nat_lit 20282409603651670740611431989248) (nat_lit 51) (.node .leaf
  (nat_lit 20282409603651670740675588063232) (nat_lit 50) .leaf))) (nat_lit
  20282409603651671004498251284992) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  20282409603651671005593199513856) (nat_lit 51) .leaf) (nat_lit 20282409603651671005597778575616)
  (nat_lit 51) .leaf) (nat_lit 20282409603651671005597779694080) (nat_lit 51) (.node (.node .leaf
  (nat_lit 20282409603651671022086142427392) (nat_lit 51) .leaf) (nat_lit
  20282409603651671022090704716032) (nat_lit 51) .leaf)) (nat_lit
  20282409603651671023254372417536) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  40564819207303341129378356597521) (nat_lit 51) .leaf) (nat_lit 40564819207303341146966230962689)
  (nat_lit 51) .leaf) (nat_lit 40564819207303341146970810024464) (nat_lit 51) (.node .leaf
  (nat_lit 40564819207303341447206205002240) (nat_lit 51) .leaf))))))
theorem hP34 : tP34.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 16383) As34 tP34) =
  true :=
  by decide +kernel
theorem hQ34 : tQ34.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 143165576) (nat_lit
  80) Et34 tP34 tQ34) = true :=
  by decide +kernel
theorem class34 : PoleClass 3 6 A34 E34 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V34 (nat_lit 80) tP34 tQ34 p l :=
  poleClass_of_checks F34 (As := As34) (nz := (nat_lit 16383)) (Es := Es34)
    (Et := Et34) (C := C34) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP34 hQ34 (by decide +kernel)
theorem codes34 : codesOk 3 6 (nat_lit 42) A34 E34 tE34 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 34. -/
def tL34 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 3) (.node .leaf (nat_lit 1118497)
  (nat_lit 3) .leaf)) (nat_lit 1118498) (nat_lit 3) (.node (.node .leaf (nat_lit 1118737) (nat_lit
  3) .leaf) (nat_lit 1118738) (nat_lit 3) (.node .leaf (nat_lit 1122577) (nat_lit 3) .leaf)))
  (nat_lit 1122578) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 1122833) (nat_lit 3) .leaf)
  (nat_lit 1184017) (nat_lit 0) (.node .leaf (nat_lit 1184018) (nat_lit 1) .leaf)) (nat_lit
  1188113) (nat_lit 1) (.node (.node .leaf (nat_lit 1249553) (nat_lit 0) .leaf) (nat_lit 2167057)
  (nat_lit 0) (.node .leaf (nat_lit 2167058) (nat_lit 1) .leaf)))) (nat_lit 2167313) (nat_lit 1)
  (.node (.node (.node (.node (.node .leaf (nat_lit 2171153) (nat_lit 1) .leaf) (nat_lit 2232593)
  (nat_lit 0) .leaf) (nat_lit 17895697) (nat_lit 3) (.node .leaf (nat_lit 17895698) (nat_lit 3)
  .leaf)) (nat_lit 17895699) (nat_lit 3) (.node (.node .leaf (nat_lit 17895713) (nat_lit 3) .leaf)
  (nat_lit 17895953) (nat_lit 3) (.node .leaf (nat_lit 17899793) (nat_lit 3) .leaf))) (nat_lit
  17900049) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 18944273) (nat_lit 3) .leaf) (nat_lit
  18944529) (nat_lit 3) (.node .leaf (nat_lit 18948369) (nat_lit 3) .leaf)) (nat_lit 34677265)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit 35721745)
  (nat_lit 3) (.node .leaf (nat_lit 35725585) (nat_lit 3) .leaf)))))
theorem labs34 : tL34.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V34 (nat_lit 80) tP34 tQ34 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 34 with their checks. -/
noncomputable def cert34 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 42), A34, E34, tE34, tL34, _, class34, codes34, labs34⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
