/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone15
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone16
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone17

/-!
# Classes of faces: tables of the pole orders

For the classes 41 to 44 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP41 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) (.node .leaf (nat_lit 256) (nat_lit 17)
  .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf)
  (nat_lit 8192) (nat_lit 25) (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf))) (nat_lit 12288)
  (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit
  1048576) (nat_lit 41) .leaf) (nat_lit 1052672) (nat_lit 26) (.node .leaf (nat_lit 1056768)
  (nat_lit 26) .leaf)) (nat_lit 1056784) (nat_lit 26) (.node (.node .leaf (nat_lit 1060864)
  (nat_lit 26) .leaf) (nat_lit 1114112) (nat_lit 34) (.node .leaf (nat_lit 1179648) (nat_lit 34)
  .leaf)))) (nat_lit 2097152) (nat_lit 41) (.node (.node (.node (.node (.node .leaf (nat_lit
  2101248) (nat_lit 42) .leaf) (nat_lit 2105344) (nat_lit 26) .leaf) (nat_lit 2109440) (nat_lit
  26) (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf)) (nat_lit 2166784) (nat_lit 42) (.node
  (.node .leaf (nat_lit 2228224) (nat_lit 34) .leaf) (nat_lit 16777216) (nat_lit 49) (.node .leaf
  (nat_lit 16777232) (nat_lit 10) .leaf))) (nat_lit 268435456) (nat_lit 57) (.node (.node (.node
  .leaf (nat_lit 4294967296) (nat_lit 65) .leaf) (nat_lit 4294971392) (nat_lit 26) (.node .leaf
  (nat_lit 4294975488) (nat_lit 26) .leaf)) (nat_lit 4294979584) (nat_lit 26) (.node (.node .leaf
  (nat_lit 4296028160) (nat_lit 26) .leaf) (nat_lit 4563402752) (nat_lit 58) (.node .leaf (nat_lit
  8589938688) (nat_lit 66) .leaf))))) (nat_lit 8589942784) (nat_lit 26) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 8589946880) (nat_lit 26) .leaf) (nat_lit 8858374144)
  (nat_lit 66) .leaf) (nat_lit 68719476736) (nat_lit 73) (.node .leaf (nat_lit 68719542272)
  (nat_lit 34) .leaf)) (nat_lit 68719607808) (nat_lit 34) (.node (.node .leaf (nat_lit
  68720656384) (nat_lit 34) .leaf) (nat_lit 68736253952) (nat_lit 50) (.node .leaf (nat_lit
  68987912192) (nat_lit 58) .leaf))) (nat_lit 137439019008) (nat_lit 74) (.node (.node (.node
  .leaf (nat_lit 137439084544) (nat_lit 34) .leaf) (nat_lit 137455730688) (nat_lit 74) (.node
  .leaf (nat_lit 137455796224) (nat_lit 74) .leaf)) (nat_lit 137472507904) (nat_lit 50) (.node
  (.node .leaf (nat_lit 137707388928) (nat_lit 74) .leaf) (nat_lit 1099511627776) (nat_lit 81)
  (.node .leaf (nat_lit 1099511631872) (nat_lit 26) .leaf)))) (nat_lit 1099511635968) (nat_lit 26)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1099511635984) (nat_lit 26) .leaf) (nat_lit
  1099512676352) (nat_lit 42) .leaf) (nat_lit 1099512680448) (nat_lit 27) (.node .leaf (nat_lit
  1099512684544) (nat_lit 27) .leaf)) (nat_lit 1099512684560) (nat_lit 27) (.node (.node .leaf
  (nat_lit 1099512688640) (nat_lit 27) .leaf) (nat_lit 1099513724928) (nat_lit 42) (.node .leaf
  (nat_lit 1099513729024) (nat_lit 43) .leaf))) (nat_lit 1099513733120) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 1099513737216) (nat_lit 27) .leaf) (nat_lit 1099513790464) (nat_lit 42)
  (.node .leaf (nat_lit 1099513794560) (nat_lit 43) .leaf)) (nat_lit 1099528404992) (nat_lit 50)
  (.node (.node .leaf (nat_lit 1099528409104) (nat_lit 11) .leaf) (nat_lit 1103806595072) (nat_lit
  66) (.node .leaf (nat_lit 1103806599168) (nat_lit 27) .leaf)))))) (nat_lit 1103806603264)
  (nat_lit 27) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1103806607360)
  (nat_lit 27) .leaf) (nat_lit 1103807651840) (nat_lit 27) .leaf) (nat_lit 1103807655936) (nat_lit
  27) (.node .leaf (nat_lit 1103808704512) (nat_lit 27) .leaf)) (nat_lit 1108101566464) (nat_lit
  67) (.node (.node .leaf (nat_lit 1108101570560) (nat_lit 27) .leaf) (nat_lit 1108101574656)
  (nat_lit 27) (.node .leaf (nat_lit 1108102623232) (nat_lit 27) .leaf))) (nat_lit 1108370001920)
  (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 1168231104512) (nat_lit 74) .leaf)
  (nat_lit 1168232218624) (nat_lit 35) .leaf) (nat_lit 1168233332736) (nat_lit 35) (.node .leaf
  (nat_lit 1168247881728) (nat_lit 51) .leaf)) (nat_lit 1168264658944) (nat_lit 51) (.node (.node
  .leaf (nat_lit 1172794507264) (nat_lit 59) .leaf) (nat_lit 1236950646784) (nat_lit 74) (.node
  .leaf (nat_lit 1236951760896) (nat_lit 35) .leaf)))) (nat_lit 1236967358464) (nat_lit 75) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1236967424000) (nat_lit 75) .leaf) (nat_lit
  1236984135680) (nat_lit 51) .leaf) (nat_lit 1237219016704) (nat_lit 74) (.node .leaf (nat_lit
  2199023259648) (nat_lit 82) .leaf)) (nat_lit 2199024304128) (nat_lit 82) (.node (.node .leaf
  (nat_lit 2199024308224) (nat_lit 83) .leaf) (nat_lit 2199024312320) (nat_lit 27) (.node .leaf
  (nat_lit 2199025352704) (nat_lit 42) .leaf))) (nat_lit 2199025356800) (nat_lit 43) (.node (.node
  (.node .leaf (nat_lit 2199025360896) (nat_lit 27) .leaf) (nat_lit 2199025364992) (nat_lit 27)
  (.node .leaf (nat_lit 2199040032768) (nat_lit 82) .leaf)) (nat_lit 2199040036864) (nat_lit 82)
  (.node (.node .leaf (nat_lit 2199041081344) (nat_lit 82) .leaf) (nat_lit 2199041085440) (nat_lit
  83) (.node .leaf (nat_lit 2199056809984) (nat_lit 50) .leaf))))) (nat_lit 2203318222848)
  (nat_lit 82) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 2203318226944) (nat_lit
  83) .leaf) (nat_lit 2203318231040) (nat_lit 27) .leaf) (nat_lit 2203319275520) (nat_lit 83)
  (.node .leaf (nat_lit 2203319279616) (nat_lit 27) .leaf)) (nat_lit 2203319283712) (nat_lit 27)
  (.node (.node .leaf (nat_lit 2203320328192) (nat_lit 27) .leaf) (nat_lit 2203320332288) (nat_lit
  27) (.node .leaf (nat_lit 2207613194240) (nat_lit 67) .leaf))) (nat_lit 2207613198336) (nat_lit
  27) (.node (.node (.node .leaf (nat_lit 2207613202432) (nat_lit 27) .leaf) (nat_lit
  2207614246912) (nat_lit 27) (.node .leaf (nat_lit 2207614251008) (nat_lit 27) .leaf)) (nat_lit
  2207615299584) (nat_lit 27) (.node (.node .leaf (nat_lit 2267742732288) (nat_lit 82) .leaf)
  (nat_lit 2267743780864) (nat_lit 82) (.node .leaf (nat_lit 2267743784960) (nat_lit 83) .leaf))))
  (nat_lit 2267744894976) (nat_lit 43) (.node (.node (.node (.node (.node .leaf (nat_lit
  2267744899072) (nat_lit 43) .leaf) (nat_lit 2267759509504) (nat_lit 83) .leaf) (nat_lit
  2267759513600) (nat_lit 83) (.node .leaf (nat_lit 2267760558080) (nat_lit 83) .leaf)) (nat_lit
  2267760562176) (nat_lit 83) (.node (.node .leaf (nat_lit 2267776286720) (nat_lit 51) .leaf)
  (nat_lit 2272037699584) (nat_lit 82) (.node .leaf (nat_lit 2272037703680) (nat_lit 83) .leaf)))
  (nat_lit 2272038752256) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 2276601106432) (nat_lit
  67) .leaf) (nat_lit 2336463323136) (nat_lit 75) (.node .leaf (nat_lit 2336464437248) (nat_lit
  35) .leaf)) (nat_lit 2336478986240) (nat_lit 75) (.node (.node .leaf (nat_lit 2336480100352)
  (nat_lit 75) .leaf) (nat_lit 2336495763456) (nat_lit 51) (.node .leaf (nat_lit 2341025611776)
  (nat_lit 75) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ41 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264337593543950336)
  (nat_lit 48) .leaf) (nat_lit 79228162514264337593543954432) (nat_lit 49) .leaf) (nat_lit
  79228162514264337593543958528) (nat_lit 49) (.node .leaf (nat_lit 79228162514264337593545003008)
  (nat_lit 50) .leaf)) (nat_lit 79228162514264337593545007104) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 79228162514264337593545011200) (nat_lit 50) .leaf) (nat_lit
  79228162514264337593545064448) (nat_lit 50) .leaf) (nat_lit 79228162514264337593545068544)
  (nat_lit 50) (.node .leaf (nat_lit 79228162514264337593546055680) (nat_lit 50) .leaf))) (nat_lit
  79228162514264337593546059776) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  79228162514264337593546117120) (nat_lit 50) .leaf) (nat_lit 79228162514264337593546121216)
  (nat_lit 50) .leaf) (nat_lit 79228162514264337593546182656) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264337597838921728) (nat_lit 50) .leaf)) (nat_lit 79228162514264337597838925824)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337597838929920) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337597839978496) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264337598107357184) (nat_lit 50) .leaf)))) (nat_lit 79228162514264337662263492608)
  (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit 79228162514264337662264606720)
  (nat_lit 50) .leaf) (nat_lit 79228162514264337662280204288) (nat_lit 50) .leaf) (nat_lit
  79228162514264337662280269824) (nat_lit 50) (.node .leaf (nat_lit 79228162514264337662531862528)
  (nat_lit 50) .leaf)) (nat_lit 79228162514264338693056630784) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338693056634880) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693057683456) (nat_lit 51) .leaf) (nat_lit 79228162514264338693057687552)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693057744896) (nat_lit 51) .leaf))) (nat_lit
  79228162514264338693057748992) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  79228162514264338693072359424) (nat_lit 50) .leaf) (nat_lit 79228162514264338693073408000)
  (nat_lit 51) .leaf) (nat_lit 79228162514264338693073412112) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264338697350549504) (nat_lit 51) .leaf)) (nat_lit 79228162514264338697350553600)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338697351602176) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338697351606272) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264338697352654848) (nat_lit 51) .leaf))))) (nat_lit 79228162514264338701645520896)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264338701645524992) (nat_lit 51) .leaf) (nat_lit 79228162514264338701646573568)
  (nat_lit 51) .leaf) (nat_lit 79228162514264338701913956352) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264338761776173056) (nat_lit 51) .leaf)) (nat_lit 79228162514264338761777287168)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264338761791832064) (nat_lit 51)
  .leaf) (nat_lit 79228162514264338761791836160) (nat_lit 51) .leaf) (nat_lit
  79228162514264338761792946176) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338761792950272)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264338766338461696) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264338830512488448) (nat_lit 51) .leaf) (nat_lit
  79228162514264338830528151552) (nat_lit 51) .leaf) (nat_lit 79228162514264338830779809792)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339796864278528) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339796864282624) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264339796880007168) (nat_lit 51) .leaf) (nat_lit 79228162514264339801158197248)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339801158201344) (nat_lit 51) .leaf))))
  (nat_lit 79228162514264339801159249920) (nat_lit 51) (.node (.node (.node (.node (.node .leaf
  (nat_lit 79228162514264339861305626624) (nat_lit 51) .leaf) (nat_lit
  79228162514264339861305630720) (nat_lit 51) .leaf) (nat_lit 79228162514264339861321289728)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339865583820800) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339865599479808) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264339865599483904) (nat_lit 51) .leaf) (nat_lit 79228162514264339865600598016)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339870146109440) (nat_lit 51) .leaf))) (nat_lit
  79228162514264339930025168896) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  79228162514264339930040827904) (nat_lit 51) .leaf) (nat_lit 79228162514264339930040832000)
  (nat_lit 51) .leaf) (nat_lit 79228162514264339934587457536) (nat_lit 51) (.node .leaf (nat_lit
  158456325028528676290896670720) (nat_lit 51) .leaf)) (nat_lit 158456325028528676355338018816)
  (nat_lit 51) (.node (.node .leaf (nat_lit 158456325028528676359900307456) (nat_lit 51) .leaf)
  (nat_lit 158456325028528677463707955200) (nat_lit 51) (.node .leaf (nat_lit
  158456325028528677528149303296) (nat_lit 51) .leaf))))))
theorem hP41 : tP41.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As41 tP41) = true
  :=
  by decide +kernel
theorem hQ41 : tQ41.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et41 tP41 tQ41) = true :=
  by decide +kernel
theorem class41 : PoleClass 3 6 A41 E41 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V41 (nat_lit 72) tP41 tQ41 p l :=
  poleClass_of_checks F41 (As := As41) (nz := (nat_lit 4095)) (Es := Es41)
    (Et := Et41) (C := C41) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP41 hQ41 (by decide +kernel)
theorem codes41 : codesOk 3 6 (nat_lit 49) A41 E41 tE41 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 41. -/
def tL41 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit 1118482)
  (nat_lit 2) (.node .leaf (nat_lit 1118483) (nat_lit 2) .leaf)) (nat_lit 1118497) (nat_lit 2)
  (.node (.node .leaf (nat_lit 1118737) (nat_lit 2) .leaf) (nat_lit 1118738) (nat_lit 2) (.node
  .leaf (nat_lit 1122577) (nat_lit 1) .leaf))) (nat_lit 1122578) (nat_lit 1) (.node (.node (.node
  .leaf (nat_lit 1122593) (nat_lit 1) .leaf) (nat_lit 1122833) (nat_lit 2) (.node .leaf (nat_lit
  1184017) (nat_lit 1) .leaf)) (nat_lit 1184018) (nat_lit 1) (.node (.node .leaf (nat_lit 2167057)
  (nat_lit 0) .leaf) (nat_lit 2167058) (nat_lit 0) (.node .leaf (nat_lit 2167073) (nat_lit 0)
  .leaf)))) (nat_lit 2167313) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 2171153)
  (nat_lit 0) .leaf) (nat_lit 17895697) (nat_lit 3) (.node .leaf (nat_lit 17895698) (nat_lit 3)
  .leaf)) (nat_lit 17895713) (nat_lit 3) (.node (.node .leaf (nat_lit 17895953) (nat_lit 3) .leaf)
  (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit 17899809) (nat_lit 2) .leaf))) (nat_lit
  18944273) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 18944289) (nat_lit 2) .leaf) (nat_lit
  18948369) (nat_lit 1) (.node .leaf (nat_lit 34677009) (nat_lit 3) .leaf)) (nat_lit 34677025)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit 35721505)
  (nat_lit 3) (.node .leaf (nat_lit 35725585) (nat_lit 3) .leaf)))))
theorem labs41 : tL41.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V41 (nat_lit 72) tP41 tQ41 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 41 with their checks. -/
noncomputable def cert41 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 49), A41, E41, tE41, tL41, _, class41, codes41, labs41⟩

/-- The orders for the states without numerators. -/
def tP42 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 256) (nat_lit 17)
  (.node (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 512) (nat_lit 17) .leaf)) (nat_lit
  513) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 768) (nat_lit 17) .leaf) (nat_lit 4096)
  (nat_lit 25) .leaf) (nat_lit 8192) (nat_lit 25) (.node (.node .leaf (nat_lit 65536) (nat_lit 33)
  .leaf) (nat_lit 65552) (nat_lit 10) .leaf))) (nat_lit 65792) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 66048) (nat_lit 18) .leaf) (nat_lit 66049) (nat_lit 18) .leaf) (nat_lit
  66304) (nat_lit 18) (.node (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 73728)
  (nat_lit 26) .leaf)) (nat_lit 131072) (nat_lit 33) (.node (.node (.node .leaf (nat_lit 131088)
  (nat_lit 34) .leaf) (nat_lit 131328) (nat_lit 34) .leaf) (nat_lit 131584) (nat_lit 18) (.node
  (.node .leaf (nat_lit 131840) (nat_lit 18) .leaf) (nat_lit 135168) (nat_lit 34) .leaf))))
  (nat_lit 135424) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit 139264) (nat_lit
  26) .leaf) (nat_lit 196864) (nat_lit 34) (.node .leaf (nat_lit 197120) (nat_lit 18) .leaf))
  (nat_lit 197376) (nat_lit 18) (.node (.node .leaf (nat_lit 200960) (nat_lit 34) .leaf) (nat_lit
  201216) (nat_lit 18) .leaf)) (nat_lit 205056) (nat_lit 26) (.node (.node (.node .leaf (nat_lit
  1048576) (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10) .leaf) (nat_lit 1048832) (nat_lit
  18) (.node (.node .leaf (nat_lit 1049088) (nat_lit 18) .leaf) (nat_lit 2097152) (nat_lit 41)
  .leaf))) (nat_lit 2097168) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit 2097408)
  (nat_lit 42) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16781312) (nat_lit 26)
  (.node (.node .leaf (nat_lit 16785408) (nat_lit 26) .leaf) (nat_lit 16850944) (nat_lit 26)
  .leaf)) (nat_lit 17825792) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 18874368) (nat_lit
  42) .leaf) (nat_lit 18874384) (nat_lit 42) .leaf) (nat_lit 33554432) (nat_lit 49) (.node (.node
  .leaf (nat_lit 33558528) (nat_lit 50) .leaf) (nat_lit 33562624) (nat_lit 26) .leaf))))) (nat_lit
  34603008) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 34607104)
  (nat_lit 50) .leaf) (nat_lit 35651584) (nat_lit 42) (.node .leaf (nat_lit 268435456) (nat_lit
  57) .leaf)) (nat_lit 268435472) (nat_lit 10) (.node (.node .leaf (nat_lit 268435712) (nat_lit
  18) .leaf) (nat_lit 268435713) (nat_lit 3) .leaf)) (nat_lit 268435968) (nat_lit 18) (.node
  (.node (.node .leaf (nat_lit 268435969) (nat_lit 19) .leaf) (nat_lit 268436224) (nat_lit 18)
  .leaf) (nat_lit 268500992) (nat_lit 34) (.node (.node .leaf (nat_lit 268501008) (nat_lit 11)
  .leaf) (nat_lit 268501248) (nat_lit 19) .leaf))) (nat_lit 268501504) (nat_lit 19) (.node (.node
  (.node (.node .leaf (nat_lit 268501505) (nat_lit 19) .leaf) (nat_lit 268501760) (nat_lit 19)
  .leaf) (nat_lit 268566528) (nat_lit 34) (.node (.node .leaf (nat_lit 268566544) (nat_lit 35)
  .leaf) (nat_lit 268566784) (nat_lit 35) .leaf)) (nat_lit 268567040) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 268567296) (nat_lit 19) .leaf) (nat_lit 268570624) (nat_lit 34) .leaf)
  (nat_lit 268570880) (nat_lit 35) (.node (.node .leaf (nat_lit 268632320) (nat_lit 35) .leaf)
  (nat_lit 268632576) (nat_lit 19) .leaf)))) (nat_lit 268632832) (nat_lit 19) (.node (.node (.node
  (.node (.node .leaf (nat_lit 268636416) (nat_lit 35) .leaf) (nat_lit 268636672) (nat_lit 19)
  (.node .leaf (nat_lit 268640512) (nat_lit 27) .leaf)) (nat_lit 269484032) (nat_lit 42) (.node
  (.node .leaf (nat_lit 269484048) (nat_lit 11) .leaf) (nat_lit 269484288) (nat_lit 19) .leaf))
  (nat_lit 269484544) (nat_lit 19) (.node (.node (.node .leaf (nat_lit 270532608) (nat_lit 42)
  .leaf) (nat_lit 270532624) (nat_lit 43) .leaf) (nat_lit 270532864) (nat_lit 43) (.node (.node
  .leaf (nat_lit 285212672) (nat_lit 50) .leaf) (nat_lit 285282304) (nat_lit 27) .leaf))) (nat_lit
  285351936) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 286261248) (nat_lit 43)
  .leaf) (nat_lit 287309824) (nat_lit 43) .leaf) (nat_lit 287309840) (nat_lit 43) (.node (.node
  .leaf (nat_lit 301989888) (nat_lit 50) .leaf) (nat_lit 301993984) (nat_lit 50) .leaf)) (nat_lit
  302063616) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 303038464) (nat_lit 51) .leaf)
  (nat_lit 303042560) (nat_lit 51) .leaf) (nat_lit 304087040) (nat_lit 43) (.node (.node .leaf
  (nat_lit 536870912) (nat_lit 57) .leaf) (nat_lit 536870928) (nat_lit 58) .leaf)))))) (nat_lit
  536871168) (nat_lit 58) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  536871424) (nat_lit 18) .leaf) (nat_lit 536871680) (nat_lit 18) (.node .leaf (nat_lit 536936448)
  (nat_lit 58) .leaf)) (nat_lit 536936464) (nat_lit 59) (.node (.node .leaf (nat_lit 536936704)
  (nat_lit 59) .leaf) (nat_lit 536936960) (nat_lit 19) .leaf)) (nat_lit 536937216) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 537001984) (nat_lit 34) .leaf) (nat_lit 537002000) (nat_lit
  35) .leaf) (nat_lit 537002240) (nat_lit 35) (.node (.node .leaf (nat_lit 537002496) (nat_lit 19)
  .leaf) (nat_lit 537002752) (nat_lit 19) .leaf))) (nat_lit 537067776) (nat_lit 35) (.node (.node
  (.node (.node .leaf (nat_lit 537068032) (nat_lit 19) .leaf) (nat_lit 537068288) (nat_lit 19)
  .leaf) (nat_lit 537071872) (nat_lit 35) (.node (.node .leaf (nat_lit 537072128) (nat_lit 19)
  .leaf) (nat_lit 537919488) (nat_lit 58) .leaf)) (nat_lit 537919504) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 537919744) (nat_lit 59) .leaf) (nat_lit 537920000) (nat_lit 19) .leaf)
  (nat_lit 537985024) (nat_lit 58) (.node (.node .leaf (nat_lit 537985040) (nat_lit 59) .leaf)
  (nat_lit 537985280) (nat_lit 59) .leaf)))) (nat_lit 537985536) (nat_lit 19) (.node (.node (.node
  (.node (.node .leaf (nat_lit 538968064) (nat_lit 42) .leaf) (nat_lit 538968080) (nat_lit 43)
  (.node .leaf (nat_lit 538968320) (nat_lit 43) .leaf)) (nat_lit 553648128) (nat_lit 58) (.node
  (.node .leaf (nat_lit 553648384) (nat_lit 58) .leaf) (nat_lit 553713664) (nat_lit 58) .leaf))
  (nat_lit 553713920) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 553783296) (nat_lit 35)
  .leaf) (nat_lit 553783552) (nat_lit 35) .leaf) (nat_lit 553853184) (nat_lit 27) (.node (.node
  .leaf (nat_lit 554696704) (nat_lit 59) .leaf) (nat_lit 554696960) (nat_lit 59) .leaf))) (nat_lit
  554762240) (nat_lit 59) (.node (.node (.node (.node .leaf (nat_lit 554762496) (nat_lit 59)
  .leaf) (nat_lit 555745280) (nat_lit 43) .leaf) (nat_lit 555745296) (nat_lit 43) (.node (.node
  .leaf (nat_lit 555745536) (nat_lit 43) .leaf) (nat_lit 570425344) (nat_lit 50) .leaf)) (nat_lit
  570494976) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 570564608) (nat_lit 27) .leaf)
  (nat_lit 571473920) (nat_lit 51) .leaf) (nat_lit 571543552) (nat_lit 51) (.node (.node .leaf
  (nat_lit 572522496) (nat_lit 43) .leaf) (nat_lit 805306624) (nat_lit 58) .leaf))))) (nat_lit
  805306880) (nat_lit 18) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 805371904)
  (nat_lit 58) .leaf) (nat_lit 805372160) (nat_lit 59) (.node .leaf (nat_lit 805372416) (nat_lit
  19) .leaf)) (nat_lit 805372672) (nat_lit 19) (.node (.node .leaf (nat_lit 805437440) (nat_lit
  34) .leaf) (nat_lit 805437696) (nat_lit 35) .leaf)) (nat_lit 805437952) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 805438208) (nat_lit 19) .leaf) (nat_lit 805503232) (nat_lit 35)
  .leaf) (nat_lit 805503488) (nat_lit 19) (.node (.node .leaf (nat_lit 805503744) (nat_lit 19)
  .leaf) (nat_lit 806355200) (nat_lit 59) .leaf))) (nat_lit 806420480) (nat_lit 58) (.node (.node
  (.node (.node .leaf (nat_lit 806420736) (nat_lit 59) .leaf) (nat_lit 806420992) (nat_lit 19)
  .leaf) (nat_lit 806486272) (nat_lit 35) (.node (.node .leaf (nat_lit 806486528) (nat_lit 19)
  .leaf) (nat_lit 807469312) (nat_lit 43) .leaf)) (nat_lit 822083584) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 822083840) (nat_lit 58) .leaf) (nat_lit 822149120) (nat_lit 58) .leaf)
  (nat_lit 822149376) (nat_lit 59) (.node (.node .leaf (nat_lit 822149632) (nat_lit 19) .leaf)
  (nat_lit 822214656) (nat_lit 34) .leaf)))) (nat_lit 822214912) (nat_lit 35) (.node (.node (.node
  (.node (.node .leaf (nat_lit 822215168) (nat_lit 19) .leaf) (nat_lit 822284544) (nat_lit 35)
  (.node .leaf (nat_lit 822284800) (nat_lit 19) .leaf)) (nat_lit 823132160) (nat_lit 59) (.node
  (.node .leaf (nat_lit 823132416) (nat_lit 59) .leaf) (nat_lit 823197696) (nat_lit 59) .leaf))
  (nat_lit 823197952) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 823198208) (nat_lit 19)
  .leaf) (nat_lit 823263232) (nat_lit 35) .leaf) (nat_lit 823263488) (nat_lit 35) (.node (.node
  .leaf (nat_lit 823263744) (nat_lit 19) .leaf) (nat_lit 824246272) (nat_lit 43) .leaf))) (nat_lit
  824246528) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 838926336) (nat_lit 50)
  .leaf) (nat_lit 838926592) (nat_lit 51) .leaf) (nat_lit 838995968) (nat_lit 35) (.node (.node
  .leaf (nat_lit 838996224) (nat_lit 35) .leaf) (nat_lit 839065856) (nat_lit 27) .leaf)) (nat_lit
  839974912) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 839975168) (nat_lit 51) .leaf)
  (nat_lit 840044544) (nat_lit 35) .leaf) (nat_lit 840044800) (nat_lit 35) (.node (.node .leaf
  (nat_lit 841023488) (nat_lit 43) .leaf) (nat_lit 841023744) (nat_lit 43) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ42 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  19342813113834066795298816) (nat_lit 48) .leaf) (nat_lit 19342813113834066795299072) (nat_lit
  49) .leaf) (nat_lit 19342813113834066795299328) (nat_lit 49) (.node .leaf (nat_lit
  19342813113834066795299584) (nat_lit 49) .leaf)) (nat_lit 19342813113834066795302912) (nat_lit
  49) (.node (.node (.node .leaf (nat_lit 19342813113834066795364352) (nat_lit 49) .leaf) (nat_lit
  19342813113834066795364368) (nat_lit 50) .leaf) (nat_lit 19342813113834066795364608) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066795364624) (nat_lit 50) .leaf))) (nat_lit
  19342813113834066795364864) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066795365120) (nat_lit 50) .leaf) (nat_lit 19342813113834066795368448) (nat_lit
  50) .leaf) (nat_lit 19342813113834066795368704) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066795372544) (nat_lit 50) .leaf)) (nat_lit 19342813113834066795430144) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 19342813113834066795430160) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795430400) (nat_lit 50) .leaf) (nat_lit 19342813113834066795430656) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066795434240) (nat_lit 50) .leaf)))) (nat_lit
  19342813113834066795434496) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066795438336) (nat_lit 50) .leaf) (nat_lit 19342813113834066795500032) (nat_lit
  50) .leaf) (nat_lit 19342813113834066795500288) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066795504128) (nat_lit 50) .leaf)) (nat_lit 19342813113834066796347392) (nat_lit
  49) (.node (.node (.node .leaf (nat_lit 19342813113834066796347408) (nat_lit 50) .leaf) (nat_lit
  19342813113834066796347648) (nat_lit 49) .leaf) (nat_lit 19342813113834066796347664) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066796347904) (nat_lit 50) .leaf))) (nat_lit
  19342813113834066796348160) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066797395968) (nat_lit 49) .leaf) (nat_lit 19342813113834066797396224) (nat_lit
  50) .leaf) (nat_lit 19342813113834066797396480) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066812076032) (nat_lit 49) .leaf)) (nat_lit 19342813113834066812080128) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 19342813113834066812084224) (nat_lit 50) .leaf) (nat_lit
  19342813113834066812149760) (nat_lit 50) .leaf) (nat_lit 19342813113834066813124608) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066813128704) (nat_lit 50) .leaf))))) (nat_lit
  19342813113834066814173184) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 19342813113834067063734528) (nat_lit 50) .leaf) (nat_lit 19342813113834067063734784)
  (nat_lit 50) .leaf) (nat_lit 19342813113834067063735040) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834067063800064) (nat_lit 51) .leaf)) (nat_lit 19342813113834067063800080) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067063800320) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063800321) (nat_lit 51) .leaf) (nat_lit 19342813113834067063800576) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067063865600) (nat_lit 51) .leaf))) (nat_lit
  19342813113834067063865616) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067063865856) (nat_lit 51) .leaf) (nat_lit 19342813113834067063866112) (nat_lit
  51) .leaf) (nat_lit 19342813113834067063869696) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067063869952) (nat_lit 51) .leaf)) (nat_lit 19342813113834067063935488) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067063935744) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063939584) (nat_lit 51) .leaf) (nat_lit 19342813113834067064782848) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834067064783104) (nat_lit 50) .leaf)))) (nat_lit
  19342813113834067064783360) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067064783616) (nat_lit 51) .leaf) (nat_lit 19342813113834067064848384) (nat_lit
  50) .leaf) (nat_lit 19342813113834067064848400) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067064848640) (nat_lit 51) .leaf)) (nat_lit 19342813113834067064848656) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067064848896) (nat_lit 51) .leaf) (nat_lit
  19342813113834067064849152) (nat_lit 51) .leaf) (nat_lit 19342813113834067065831424) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834067065831440) (nat_lit 51) .leaf))) (nat_lit
  19342813113834067065831680) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067065831696) (nat_lit 51) .leaf) (nat_lit 19342813113834067065831936) (nat_lit
  51) .leaf) (nat_lit 19342813113834067080511744) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834067080581376) (nat_lit 51) .leaf)) (nat_lit 19342813113834067080651008) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067081560064) (nat_lit 51) .leaf) (nat_lit
  19342813113834067081560320) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067081629696)
  (nat_lit 51) .leaf)))))) (nat_lit 19342813113834067081629952) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 19342813113834067082608640) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067082608656) (nat_lit 51) .leaf) (nat_lit 19342813113834067082608896)
  (nat_lit 51) (.node .leaf (nat_lit 19342813113834067098341376) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067098411008) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  19342813113834067099389952) (nat_lit 51) .leaf) (nat_lit 19342813113834067332301312) (nat_lit
  51) .leaf) (nat_lit 19342813113834067332301568) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067332370944) (nat_lit 51) .leaf))) (nat_lit 19342813113834067332371200) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 19342813113834067333284112) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067333284352) (nat_lit 51) .leaf) (nat_lit 19342813113834067333284608)
  (nat_lit 51) (.node .leaf (nat_lit 19342813113834067333349648) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067333349888) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  19342813113834067333350144) (nat_lit 51) .leaf) (nat_lit 19342813113834067334332688) (nat_lit
  51) .leaf) (nat_lit 19342813113834067334332928) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067349082624) (nat_lit 51) .leaf)))) (nat_lit 19342813113834067349152256) (nat_lit
  51) (.node (.node (.node (.node (.node .leaf (nat_lit 19342813113834067350061312) (nat_lit 51)
  .leaf) (nat_lit 19342813113834067350061568) (nat_lit 51) .leaf) (nat_lit
  19342813113834067350130944) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067350131200)
  (nat_lit 51) .leaf)) (nat_lit 19342813113834067351109648) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 19342813113834067351109888) (nat_lit 51) .leaf) (nat_lit
  19342813113834067351110144) (nat_lit 51) .leaf) (nat_lit 19342813113834067366842624) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067366912256) (nat_lit 51) .leaf))) (nat_lit
  19342813113834067367890944) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067367891200) (nat_lit 51) .leaf) (nat_lit 19342813113834067617583872) (nat_lit
  51) .leaf) (nat_lit 19342813113834067618562560) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067618562816) (nat_lit 51) .leaf)) (nat_lit 19342813113834067618632192) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067618632448) (nat_lit 51) .leaf) (nat_lit
  19342813113834067619611136) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067635343872)
  (nat_lit 51) .leaf))))) (nat_lit 19342813113834067635413504) (nat_lit 51) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 19342813113834067636392192) (nat_lit 51) .leaf) (nat_lit
  19342813113834067636392448) (nat_lit 51) .leaf) (nat_lit 38685626227668133590663680) (nat_lit
  50) (.node .leaf (nat_lit 38685626227668133590663936) (nat_lit 50) .leaf)) (nat_lit
  38685626227668133590667776) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  38685626227668133590733312) (nat_lit 50) .leaf) (nat_lit 38685626227668133590733568) (nat_lit
  50) .leaf) (nat_lit 38685626227668133590737408) (nat_lit 50) (.node .leaf (nat_lit
  38685626227668133591646720) (nat_lit 49) .leaf))) (nat_lit 38685626227668133591646976) (nat_lit
  50) (.node (.node (.node (.node .leaf (nat_lit 38685626227668133591712256) (nat_lit 50) .leaf)
  (nat_lit 38685626227668133591712512) (nat_lit 50) .leaf) (nat_lit 38685626227668133591716096)
  (nat_lit 50) (.node .leaf (nat_lit 38685626227668133591716352) (nat_lit 50) .leaf)) (nat_lit
  38685626227668133592695040) (nat_lit 49) (.node (.node (.node .leaf (nat_lit
  38685626227668133592695296) (nat_lit 50) .leaf) (nat_lit 38685626227668133608427776) (nat_lit
  50) .leaf) (nat_lit 38685626227668133608497408) (nat_lit 50) (.node .leaf (nat_lit
  38685626227668133609476096) (nat_lit 50) .leaf)))) (nat_lit 38685626227668133609476352) (nat_lit
  50) (.node (.node (.node (.node (.node .leaf (nat_lit 38685626227668133859169024) (nat_lit 51)
  .leaf) (nat_lit 38685626227668133859238656) (nat_lit 51) .leaf) (nat_lit
  38685626227668133860147712) (nat_lit 51) (.node .leaf (nat_lit 38685626227668133860147968)
  (nat_lit 51) .leaf)) (nat_lit 38685626227668133860217344) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 38685626227668133860217360) (nat_lit 51) .leaf) (nat_lit
  38685626227668133860217600) (nat_lit 51) .leaf) (nat_lit 38685626227668133861196288) (nat_lit
  51) (.node .leaf (nat_lit 38685626227668133861196544) (nat_lit 51) .leaf))) (nat_lit
  38685626227668133876929024) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  38685626227668133876998656) (nat_lit 51) .leaf) (nat_lit 38685626227668133877977344) (nat_lit
  51) .leaf) (nat_lit 38685626227668133877977600) (nat_lit 51) (.node .leaf (nat_lit
  38685626227668134146478608) (nat_lit 51) .leaf)) (nat_lit 38685626227668134146478848) (nat_lit
  51) (.node (.node .leaf (nat_lit 38685626227668134163259904) (nat_lit 51) .leaf) (nat_lit
  38685626227668134431761152) (nat_lit 51) (.node .leaf (nat_lit 58028439341502200673346304)
  (nat_lit 51) .leaf)))))))
theorem hP42 : tP42.all (stepPk (nat_lit 614891469123651720) (nat_lit 511) As42 tP42) = true :=
  by decide +kernel
theorem hQ42 : tQ42.all (stepQk (nat_lit 614891469123651720) (nat_lit 143165576) (nat_lit 60) Et42
  tP42 tQ42) = true :=
  by decide +kernel
theorem class42 : PoleClass 3 6 A42 E42 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V42 (nat_lit 60) tP42 tQ42 p l :=
  poleClass_of_checks F42 (As := As42) (nz := (nat_lit 511)) (Es := Es42)
    (Et := Et42) (C := C42) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP42 hQ42 (by decide +kernel)
theorem codes42 : codesOk 3 6 (nat_lit 51) A42 E42 tE42 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 42. -/
def tL42 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) (.node .leaf (nat_lit 1118483) (nat_lit 2) .leaf)) (nat_lit 1118497)
  (nat_lit 2) (.node (.node .leaf (nat_lit 1118498) (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit
  2) .leaf)) (nat_lit 1118737) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 1118753) (nat_lit
  1) .leaf) (nat_lit 1118769) (nat_lit 1) .leaf) (nat_lit 1118993) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1119009) (nat_lit 1) .leaf) (nat_lit 1122577) (nat_lit 2) .leaf))) (nat_lit 1122578)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 1184017) (nat_lit 1) .leaf) (nat_lit
  1184033) (nat_lit 1) (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf)) (nat_lit 2167073)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2167313) (nat_lit 0) .leaf) (nat_lit 2167329) (nat_lit
  0) .leaf)) (nat_lit 17895697) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 17895698) (nat_lit
  3) .leaf) (nat_lit 17895699) (nat_lit 2) .leaf) (nat_lit 17895713) (nat_lit 3) (.node (.node
  .leaf (nat_lit 17895714) (nat_lit 2) .leaf) (nat_lit 17895729) (nat_lit 2) .leaf)))) (nat_lit
  17895953) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 17895969) (nat_lit 2)
  .leaf) (nat_lit 17896209) (nat_lit 2) (.node .leaf (nat_lit 17896225) (nat_lit 1) .leaf))
  (nat_lit 17899793) (nat_lit 3) (.node (.node .leaf (nat_lit 17961233) (nat_lit 3) .leaf)
  (nat_lit 17961249) (nat_lit 2) .leaf)) (nat_lit 18944273) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 18944289) (nat_lit 2) .leaf) (nat_lit 18944529) (nat_lit 1) .leaf) (nat_lit 18944545)
  (nat_lit 1) (.node (.node .leaf (nat_lit 34672913) (nat_lit 3) .leaf) (nat_lit 34672915)
  (nat_lit 3) .leaf))) (nat_lit 34672930) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit
  34673169) (nat_lit 3) .leaf) (nat_lit 34673185) (nat_lit 3) .leaf) (nat_lit 34673425) (nat_lit
  3) (.node (.node .leaf (nat_lit 34673441) (nat_lit 2) .leaf) (nat_lit 34738449) (nat_lit 3)
  .leaf)) (nat_lit 34738465) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 35721489) (nat_lit 3)
  .leaf) (nat_lit 35721505) (nat_lit 3) .leaf) (nat_lit 35721745) (nat_lit 3) (.node (.node .leaf
  (nat_lit 35721761) (nat_lit 2) .leaf) (nat_lit 52498977) (nat_lit 3) .leaf)))))
theorem labs42 : tL42.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V42 (nat_lit 60) tP42 tQ42 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 42 with their checks. -/
noncomputable def cert42 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 51), A42, E42, tE42, tL42, _, class42, codes42, labs42⟩

/-- The orders for the states without numerators. -/
def tP43 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2)
  (.node (.node .leaf (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit
  33) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 48)
  (nat_lit 9) .leaf) (nat_lit 49) (nat_lit 10) (.node (.node .leaf (nat_lit 256) (nat_lit 17)
  .leaf) (nat_lit 257) (nat_lit 2) .leaf))) (nat_lit 272) (nat_lit 10) (.node (.node (.node (.node
  .leaf (nat_lit 273) (nat_lit 3) .leaf) (nat_lit 274) (nat_lit 3) .leaf) (nat_lit 288) (nat_lit
  10) (.node (.node .leaf (nat_lit 289) (nat_lit 11) .leaf) (nat_lit 290) (nat_lit 3) .leaf))
  (nat_lit 512) (nat_lit 17) (.node (.node (.node .leaf (nat_lit 513) (nat_lit 18) .leaf) (nat_lit
  514) (nat_lit 2) .leaf) (nat_lit 528) (nat_lit 18) (.node (.node .leaf (nat_lit 529) (nat_lit
  19) .leaf) (nat_lit 530) (nat_lit 3) .leaf)))) (nat_lit 768) (nat_lit 17) (.node (.node (.node
  (.node (.node .leaf (nat_lit 769) (nat_lit 18) .leaf) (nat_lit 1048576) (nat_lit 41) .leaf)
  (nat_lit 1048592) (nat_lit 10) (.node (.node .leaf (nat_lit 1048608) (nat_lit 10) .leaf)
  (nat_lit 1048624) (nat_lit 10) .leaf)) (nat_lit 1052672) (nat_lit 26) (.node (.node (.node .leaf
  (nat_lit 1114112) (nat_lit 34) .leaf) (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 268435456)
  (nat_lit 57) (.node (.node .leaf (nat_lit 268435712) (nat_lit 18) .leaf) (nat_lit 268435968)
  (nat_lit 18) .leaf))) (nat_lit 268436224) (nat_lit 18) (.node (.node (.node (.node .leaf
  (nat_lit 268436225) (nat_lit 18) .leaf) (nat_lit 268439552) (nat_lit 26) .leaf) (nat_lit
  285212672) (nat_lit 50) (.node (.node .leaf (nat_lit 536871168) (nat_lit 58) .leaf) (nat_lit
  536871424) (nat_lit 18) .leaf)) (nat_lit 536871680) (nat_lit 18) (.node (.node (.node .leaf
  (nat_lit 536875264) (nat_lit 58) .leaf) (nat_lit 553648384) (nat_lit 58) .leaf) (nat_lit
  4294967296) (nat_lit 65) (.node (.node .leaf (nat_lit 68719476736) (nat_lit 73) .leaf) (nat_lit
  68719476992) (nat_lit 18) .leaf))))) (nat_lit 68719477248) (nat_lit 18) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 68719477504) (nat_lit 18) .leaf) (nat_lit 68719477505)
  (nat_lit 18) (.node .leaf (nat_lit 68719542272) (nat_lit 34) .leaf)) (nat_lit 73014444032)
  (nat_lit 66) (.node (.node .leaf (nat_lit 137438953728) (nat_lit 74) .leaf) (nat_lit
  137438953984) (nat_lit 18) .leaf)) (nat_lit 137438954240) (nat_lit 18) (.node (.node (.node
  .leaf (nat_lit 137439019264) (nat_lit 74) .leaf) (nat_lit 141733921024) (nat_lit 74) .leaf)
  (nat_lit 1099511627776) (nat_lit 81) (.node (.node .leaf (nat_lit 1099511627792) (nat_lit 10)
  .leaf) (nat_lit 1099511627808) (nat_lit 10) .leaf))) (nat_lit 1099511627824) (nat_lit 10) (.node
  (.node (.node (.node .leaf (nat_lit 1099511627825) (nat_lit 10) .leaf) (nat_lit 1099528404992)
  (nat_lit 50) .leaf) (nat_lit 1103806595072) (nat_lit 66) (.node (.node .leaf (nat_lit
  2199023255568) (nat_lit 82) .leaf) (nat_lit 2199023255584) (nat_lit 10) .leaf)) (nat_lit
  2199023255600) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 2199040032784) (nat_lit 82)
  .leaf) (nat_lit 2203318222864) (nat_lit 82) .leaf) (nat_lit 17592186044416) (nat_lit 89) (.node
  (.node .leaf (nat_lit 17592186044432) (nat_lit 10) .leaf) (nat_lit 17592186044448) (nat_lit 10)
  .leaf)))) (nat_lit 17592186044464) (nat_lit 10) (.node (.node (.node (.node (.node .leaf
  (nat_lit 17592186044465) (nat_lit 10) .leaf) (nat_lit 17592186044672) (nat_lit 18) .leaf)
  (nat_lit 17592186044688) (nat_lit 11) (.node (.node .leaf (nat_lit 17592186044704) (nat_lit 11)
  .leaf) (nat_lit 17592186044705) (nat_lit 11) .leaf)) (nat_lit 17592186044706) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 17592186044928) (nat_lit 18) .leaf) (nat_lit 17592186044944)
  (nat_lit 19) .leaf) (nat_lit 17592186044945) (nat_lit 19) (.node (.node .leaf (nat_lit
  17592186044946) (nat_lit 3) .leaf) (nat_lit 17592186045184) (nat_lit 18) .leaf))) (nat_lit
  17592186045185) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 17592187092992) (nat_lit
  42) .leaf) (nat_lit 17592187093008) (nat_lit 11) .leaf) (nat_lit 17592187093024) (nat_lit 11)
  (.node (.node .leaf (nat_lit 17592187093040) (nat_lit 11) .leaf) (nat_lit 17592454479872)
  (nat_lit 58) .leaf)) (nat_lit 17592454480128) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  17592454480384) (nat_lit 19) .leaf) (nat_lit 17592454480640) (nat_lit 19) .leaf) (nat_lit
  17592454480641) (nat_lit 19) (.node (.node .leaf (nat_lit 17592455532544) (nat_lit 27) .leaf)
  (nat_lit 17592722915584) (nat_lit 59) .leaf)))))) (nat_lit 17592722915840) (nat_lit 19) (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17592722916096) (nat_lit 19) .leaf)
  (nat_lit 17592722919680) (nat_lit 59) (.node .leaf (nat_lit 17592739692800) (nat_lit 59) .leaf))
  (nat_lit 17660905521152) (nat_lit 74) (.node (.node .leaf (nat_lit 17660905521408) (nat_lit 19)
  .leaf) (nat_lit 17660905521664) (nat_lit 19) .leaf)) (nat_lit 17660905521920) (nat_lit 19)
  (.node (.node (.node .leaf (nat_lit 17660905521921) (nat_lit 19) .leaf) (nat_lit 17660906635264)
  (nat_lit 35) .leaf) (nat_lit 17661173957376) (nat_lit 19) (.node (.node .leaf (nat_lit
  17729624998144) (nat_lit 75) .leaf) (nat_lit 17729624998400) (nat_lit 19) .leaf))) (nat_lit
  17729624998656) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 17729625063680) (nat_lit
  75) .leaf) (nat_lit 17733919965440) (nat_lit 75) .leaf) (nat_lit 18691697672192) (nat_lit 82)
  (.node (.node .leaf (nat_lit 18691697672208) (nat_lit 11) .leaf) (nat_lit 18691697672224)
  (nat_lit 11) .leaf)) (nat_lit 18691697672240) (nat_lit 11) (.node (.node (.node .leaf (nat_lit
  18691697672241) (nat_lit 11) .leaf) (nat_lit 18691698720816) (nat_lit 11) .leaf) (nat_lit
  18691982884864) (nat_lit 51) (.node (.node .leaf (nat_lit 18764712116224) (nat_lit 67) .leaf)
  (nat_lit 19791209299984) (nat_lit 83) .leaf)))) (nat_lit 19791209300000) (nat_lit 11) (.node
  (.node (.node (.node (.node .leaf (nat_lit 19791209300016) (nat_lit 11) .leaf) (nat_lit
  19791226077200) (nat_lit 83) .leaf) (nat_lit 19795504267280) (nat_lit 83) (.node (.node .leaf
  (nat_lit 35184372088848) (nat_lit 90) .leaf) (nat_lit 35184372088864) (nat_lit 10) .leaf))
  (nat_lit 35184372089088) (nat_lit 90) (.node (.node (.node .leaf (nat_lit 35184372089104)
  (nat_lit 91) .leaf) (nat_lit 35184372089120) (nat_lit 11) .leaf) (nat_lit 35184372089344)
  (nat_lit 18) (.node (.node .leaf (nat_lit 35184372089360) (nat_lit 19) .leaf) (nat_lit
  35184373137424) (nat_lit 91) .leaf))) (nat_lit 35184373137440) (nat_lit 11) (.node (.node (.node
  (.node .leaf (nat_lit 35184373137456) (nat_lit 11) .leaf) (nat_lit 35184373137680) (nat_lit 91)
  .leaf) (nat_lit 35184373137696) (nat_lit 11) (.node (.node .leaf (nat_lit 35184640524288)
  (nat_lit 90) .leaf) (nat_lit 35184640524544) (nat_lit 91) .leaf)) (nat_lit 35184640524560)
  (nat_lit 91) (.node (.node (.node .leaf (nat_lit 35184640524800) (nat_lit 19) .leaf) (nat_lit
  35184640524816) (nat_lit 19) .leaf) (nat_lit 35184640525056) (nat_lit 19) (.node (.node .leaf
  (nat_lit 35184641572864) (nat_lit 90) .leaf) (nat_lit 35184641572880) (nat_lit 91) .leaf)))))
  (nat_lit 35184641573120) (nat_lit 91) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  35184641573136) (nat_lit 91) .leaf) (nat_lit 35184908960000) (nat_lit 59) .leaf) (nat_lit
  35184908960256) (nat_lit 19) (.node (.node .leaf (nat_lit 35184908960512) (nat_lit 19) .leaf)
  (nat_lit 35184910012672) (nat_lit 59) .leaf)) (nat_lit 35253091565568) (nat_lit 90) (.node
  (.node (.node .leaf (nat_lit 35253091565824) (nat_lit 91) .leaf) (nat_lit 35253091565840)
  (nat_lit 91) .leaf) (nat_lit 35253091566080) (nat_lit 19) (.node (.node .leaf (nat_lit
  35253091566096) (nat_lit 19) .leaf) (nat_lit 35253091566336) (nat_lit 19) .leaf))) (nat_lit
  35253092614144) (nat_lit 90) (.node (.node (.node (.node .leaf (nat_lit 35253092614160) (nat_lit
  91) .leaf) (nat_lit 35253092614400) (nat_lit 91) .leaf) (nat_lit 35253092614416) (nat_lit 91)
  (.node (.node .leaf (nat_lit 35253360001536) (nat_lit 19) .leaf) (nat_lit 35253360001792)
  (nat_lit 19) .leaf)) (nat_lit 35253628437248) (nat_lit 19) (.node (.node (.node .leaf (nat_lit
  35321811042560) (nat_lit 75) .leaf) (nat_lit 35321811042816) (nat_lit 19) .leaf) (nat_lit
  35321811043072) (nat_lit 19) (.node (.node .leaf (nat_lit 35321812156672) (nat_lit 75) .leaf)
  (nat_lit 35322079478528) (nat_lit 19) .leaf)))) (nat_lit 36283883716608) (nat_lit 90) (.node
  (.node (.node (.node (.node .leaf (nat_lit 36283883716624) (nat_lit 91) .leaf) (nat_lit
  36283883716640) (nat_lit 11) .leaf) (nat_lit 36283883716656) (nat_lit 11) (.node (.node .leaf
  (nat_lit 36283883716880) (nat_lit 91) .leaf) (nat_lit 36283883716896) (nat_lit 11) .leaf))
  (nat_lit 36283884765216) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 36283884765232)
  (nat_lit 11) .leaf) (nat_lit 36284152152064) (nat_lit 90) .leaf) (nat_lit 36284152152080)
  (nat_lit 91) (.node (.node .leaf (nat_lit 36284152152320) (nat_lit 91) .leaf) (nat_lit
  36284152152336) (nat_lit 91) .leaf))) (nat_lit 36284437364992) (nat_lit 59) (.node (.node (.node
  (.node .leaf (nat_lit 36352603193344) (nat_lit 90) .leaf) (nat_lit 36352603193360) (nat_lit 91)
  .leaf) (nat_lit 36352603193600) (nat_lit 91) (.node (.node .leaf (nat_lit 36352603193616)
  (nat_lit 91) .leaf) (nat_lit 36425617637632) (nat_lit 75) .leaf)) (nat_lit 37383395344400)
  (nat_lit 83) (.node (.node (.node .leaf (nat_lit 37383395344416) (nat_lit 11) .leaf) (nat_lit
  37383395344432) (nat_lit 11) .leaf) (nat_lit 37383396393008) (nat_lit 11) (.node (.node .leaf
  (nat_lit 37383680557072) (nat_lit 83) .leaf) (nat_lit 37456409788432) (nat_lit 83) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ43 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703205392)
  (nat_lit 49) .leaf) (nat_lit 1267650600228229401496703205408) (nat_lit 49) (.node .leaf (nat_lit
  1267650600228229401496703205409) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496703205424)
  (nat_lit 49) (.node (.node .leaf (nat_lit 1267650600228229401496703205425) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401496703205632) (nat_lit 49) (.node .leaf (nat_lit
  1267650600228229401496703205648) (nat_lit 49) .leaf))) (nat_lit 1267650600228229401496703205649)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 1267650600228229401496703205664) (nat_lit 50)
  .leaf) (nat_lit 1267650600228229401496703205665) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229401496703205681) (nat_lit 51) .leaf)) (nat_lit 1267650600228229401496703205888)
  (nat_lit 49) (.node (.node .leaf (nat_lit 1267650600228229401496703205889) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401496703205904) (nat_lit 50) .leaf))) (nat_lit
  1267650600228229401496703205905) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229401496703205921) (nat_lit 51) .leaf) (nat_lit 1267650600228229401496703206144)
  (nat_lit 49) (.node .leaf (nat_lit 1267650600228229401496703206145) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229401496703206161) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229401496971641088) (nat_lit 50) .leaf) (nat_lit 1267650600228229401496971641344)
  (nat_lit 50) .leaf)) (nat_lit 1267650600228229401496971641600) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 1267650600228229401496971641601) (nat_lit 50) .leaf) (nat_lit
  1267650600228229401496988418304) (nat_lit 50) (.node .leaf (nat_lit
  1267650600228229401565422682368) (nat_lit 50) .leaf)) (nat_lit 1267650600228229401565422682624)
  (nat_lit 50) (.node (.node .leaf (nat_lit 1267650600228229401565422682880) (nat_lit 50) .leaf)
  (nat_lit 1267650600228229401565422682881) (nat_lit 50) .leaf)))) (nat_lit
  1267650600228229401569717649664) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229402596214833168) (nat_lit 50) .leaf) (nat_lit 1267650600228229402596214833184)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229402596214833200) (nat_lit 50) .leaf))
  (nat_lit 1267650600228229402596214833201) (nat_lit 50) (.node (.node .leaf (nat_lit
  1267650600228229402596231610384) (nat_lit 50) .leaf) (nat_lit 1267650600228229402600509800464)
  (nat_lit 50) (.node .leaf (nat_lit 1267650600228229419088889250064) (nat_lit 50) .leaf)))
  (nat_lit 1267650600228229419088889250080) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229419088889250096) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889250097)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229419088889250320) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229419088889250336) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419088889250337) (nat_lit 51) .leaf) (nat_lit 1267650600228229419088889250338)
  (nat_lit 51) .leaf))) (nat_lit 1267650600228229419088889250576) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 1267650600228229419088889250577) (nat_lit 51) .leaf) (nat_lit
  1267650600228229419088890298400) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419088890298416) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419088890298640)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419088890298656) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419089157685520) (nat_lit 51) .leaf)) (nat_lit
  1267650600228229419089157685760) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229419089157685776) (nat_lit 51) .leaf) (nat_lit 1267650600228229419089157686016)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229419089157686032) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229419089157686033) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229419089158738192) (nat_lit 51) .leaf) (nat_lit 1267650600228229419089426121472)
  (nat_lit 51) .leaf))))) (nat_lit 1267650600228229419089426125312) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 1267650600228229419089442898432) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419157608726800) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419157608727040) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419157608727056)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229419157608727296) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229419157608727312) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419157608727313) (nat_lit 51) .leaf))) (nat_lit 1267650600228229419157609840912)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 1267650600228229419157877162752) (nat_lit 51)
  .leaf) (nat_lit 1267650600228229419226328204032) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229419226328269312) (nat_lit 51) .leaf)) (nat_lit 1267650600228229419230623171072)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229420188400877600) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229420188400877616) (nat_lit 51) .leaf))) (nat_lit
  1267650600228229420188400877840) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229420188400877856) (nat_lit 51) .leaf) (nat_lit 1267650600228229420188400877872)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229420188400877873) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229420188401926192) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229420188686090512) (nat_lit 51) .leaf) (nat_lit 1267650600228229420261415321872)
  (nat_lit 51) .leaf)) (nat_lit 1267650600228229421287912505392) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 1267650600228229421287929282592) (nat_lit 51) .leaf) (nat_lit
  1267650600228229421292207472672) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229436681344778784) (nat_lit 51) .leaf)) (nat_lit 1267650600228229436681612165904)
  (nat_lit 51) (.node (.node .leaf (nat_lit 1267650600228229436681613218320) (nat_lit 51) .leaf)
  (nat_lit 1267650600228229436749795820064) (nat_lit 51) .leaf)))) (nat_lit
  1267650600228229436750063207184) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  1267650600228229436750064255504) (nat_lit 51) .leaf) (nat_lit 1267650600228229436750331642624)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229436818514248464) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229436818515362320) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229436818782683904) (nat_lit 51) .leaf) (nat_lit 1267650600228229437780587970864)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229437780855357984) (nat_lit 51) .leaf)))
  (nat_lit 1267650600228229437780856406304) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  1267650600228229437781140570640) (nat_lit 51) .leaf) (nat_lit 1267650600228229437849306399264)
  (nat_lit 51) (.node .leaf (nat_lit 1267650600228229437849307447584) (nat_lit 51) .leaf))
  (nat_lit 1267650600228229437849574834704) (nat_lit 51) (.node (.node .leaf (nat_lit
  1267650600228229437849575883296) (nat_lit 51) .leaf) (nat_lit 1267650600228229437922320843280)
  (nat_lit 51) .leaf))) (nat_lit 1267650600228229438880098550064) (nat_lit 51) (.node (.node
  (.node (.node .leaf (nat_lit 1267650600228229438880099598384) (nat_lit 51) .leaf) (nat_lit
  1267650600228229438880383762720) (nat_lit 51) (.node .leaf (nat_lit
  1267650600228229438953112994080) (nat_lit 51) .leaf)) (nat_lit 2535301200456458802993406411297)
  (nat_lit 51) (.node (.node .leaf (nat_lit 2535301200456458820585860891425) (nat_lit 51) .leaf)
  (nat_lit 2535301200456458820654311932705) (nat_lit 51) .leaf)) (nat_lit
  2535301200456458820654580368144) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  2535301200456458821685104083505) (nat_lit 51) .leaf) (nat_lit 2535301200456458821685389296160)
  (nat_lit 51) (.node .leaf (nat_lit 2535301200456458821758118527520) (nat_lit 51) .leaf))
  (nat_lit 2535301200456458839346564305696) (nat_lit 51) (.node (.node .leaf (nat_lit
  2535301200456458839419293598496) (nat_lit 51) .leaf) (nat_lit 2535301200456458840450102460976)
  (nat_lit 51) .leaf))))))
theorem hP43 : tP43.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 8191) As43 tP43) = true
  :=
  by decide +kernel
theorem hQ43 : tQ43.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 143165576) (nat_lit 76)
  Et43 tP43 tQ43) = true :=
  by decide +kernel
theorem class43 : PoleClass 3 6 A43 E43 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V43 (nat_lit 76) tP43 tQ43 p l :=
  poleClass_of_checks F43 (As := As43) (nz := (nat_lit 8191)) (Es := Es43)
    (Et := Et43) (C := C43) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP43 hQ43 (by decide +kernel)
theorem codes43 : codesOk 3 6 (nat_lit 53) A43 E43 tE43 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 43. -/
def tL43 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node (.node .leaf (nat_lit 1118737)
  (nat_lit 1) .leaf) (nat_lit 1118738) (nat_lit 2) .leaf)) (nat_lit 1122577) (nat_lit 1) (.node
  (.node (.node .leaf (nat_lit 1122593) (nat_lit 2) .leaf) (nat_lit 1184017) (nat_lit 1) .leaf)
  (nat_lit 1184033) (nat_lit 2) (.node .leaf (nat_lit 1188113) (nat_lit 1) .leaf))) (nat_lit
  2167057) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 2167058) (nat_lit 2) .leaf)
  (nat_lit 2167073) (nat_lit 2) .leaf) (nat_lit 2171153) (nat_lit 0) (.node (.node .leaf (nat_lit
  2171169) (nat_lit 1) .leaf) (nat_lit 2232593) (nat_lit 0) .leaf)) (nat_lit 2232609) (nat_lit 1)
  (.node (.node (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3)
  .leaf) (nat_lit 17895713) (nat_lit 3) (.node .leaf (nat_lit 17895953) (nat_lit 3) .leaf))))
  (nat_lit 17899793) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 17899809)
  (nat_lit 3) .leaf) (nat_lit 17961233) (nat_lit 3) .leaf) (nat_lit 17961249) (nat_lit 3) (.node
  (.node .leaf (nat_lit 17965329) (nat_lit 1) .leaf) (nat_lit 18944273) (nat_lit 3) .leaf))
  (nat_lit 18944289) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 18948369) (nat_lit 1) .leaf)
  (nat_lit 18948385) (nat_lit 2) .leaf) (nat_lit 19009809) (nat_lit 1) (.node .leaf (nat_lit
  19009825) (nat_lit 2) .leaf))) (nat_lit 34677009) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 34677025) (nat_lit 3) .leaf) (nat_lit 34738449) (nat_lit 3) .leaf) (nat_lit 34738465)
  (nat_lit 3) (.node (.node .leaf (nat_lit 34742545) (nat_lit 3) .leaf) (nat_lit 35721489)
  (nat_lit 3) .leaf)) (nat_lit 35721505) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 35725585)
  (nat_lit 3) .leaf) (nat_lit 35725601) (nat_lit 3) .leaf) (nat_lit 35787025) (nat_lit 3) (.node
  .leaf (nat_lit 35787041) (nat_lit 3) .leaf)))))
theorem labs43 : tL43.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V43 (nat_lit 76) tP43 tQ43 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 43 with their checks. -/
noncomputable def cert43 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 53), A43, E43, tE43, tL43, _, class43, codes43, labs43⟩

/-- The orders for the states without numerators. -/
def tP44 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit
  48) (nat_lit 9) (.node .leaf (nat_lit 256) (nat_lit 17) .leaf))) (nat_lit 272) (nat_lit 10)
  (.node (.node (.node (.node .leaf (nat_lit 288) (nat_lit 10) .leaf) (nat_lit 512) (nat_lit 17)
  .leaf) (nat_lit 528) (nat_lit 18) (.node .leaf (nat_lit 768) (nat_lit 17) .leaf)) (nat_lit 4096)
  (nat_lit 25) (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65792) (nat_lit
  18) (.node .leaf (nat_lit 66048) (nat_lit 18) .leaf)))) (nat_lit 66304) (nat_lit 18) (.node
  (.node (.node (.node (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 131328) (nat_lit
  34) .leaf) (nat_lit 131584) (nat_lit 18) (.node .leaf (nat_lit 131840) (nat_lit 18) .leaf))
  (nat_lit 135424) (nat_lit 34) (.node (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit
  16777216) (nat_lit 49) (.node .leaf (nat_lit 16777472) (nat_lit 18) .leaf))) (nat_lit 16777728)
  (nat_lit 18) (.node (.node (.node .leaf (nat_lit 16777984) (nat_lit 18) .leaf) (nat_lit
  17825792) (nat_lit 42) (.node .leaf (nat_lit 33554688) (nat_lit 50) .leaf)) (nat_lit 33554944)
  (nat_lit 18) (.node (.node .leaf (nat_lit 33555200) (nat_lit 18) .leaf) (nat_lit 34603264)
  (nat_lit 50) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf))))) (nat_lit 268435472)
  (nat_lit 10) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 268435488) (nat_lit 10)
  .leaf) (nat_lit 268435504) (nat_lit 10) .leaf) (nat_lit 268439552) (nat_lit 26) (.node .leaf
  (nat_lit 269484032) (nat_lit 42) .leaf)) (nat_lit 536870928) (nat_lit 58) (.node (.node .leaf
  (nat_lit 536870944) (nat_lit 10) .leaf) (nat_lit 536870960) (nat_lit 10) (.node .leaf (nat_lit
  536875024) (nat_lit 58) .leaf))) (nat_lit 537919504) (nat_lit 58) (.node (.node (.node .leaf
  (nat_lit 4294967296) (nat_lit 65) .leaf) (nat_lit 4294967312) (nat_lit 10) (.node .leaf (nat_lit
  4294967313) (nat_lit 3) .leaf)) (nat_lit 4294967328) (nat_lit 10) (.node (.node .leaf (nat_lit
  4294967329) (nat_lit 11) .leaf) (nat_lit 4294967344) (nat_lit 10) (.node .leaf (nat_lit
  4294967552) (nat_lit 18) .leaf)))) (nat_lit 4294967568) (nat_lit 11) (.node (.node (.node (.node
  (.node .leaf (nat_lit 4294967584) (nat_lit 11) .leaf) (nat_lit 4294967808) (nat_lit 18) .leaf)
  (nat_lit 4294967824) (nat_lit 19) (.node .leaf (nat_lit 4294968064) (nat_lit 18) .leaf))
  (nat_lit 4295032832) (nat_lit 34) (.node (.node .leaf (nat_lit 4295033088) (nat_lit 19) .leaf)
  (nat_lit 4295033344) (nat_lit 19) (.node .leaf (nat_lit 4295033600) (nat_lit 19) .leaf)))
  (nat_lit 4295098624) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 4295098880) (nat_lit 19)
  .leaf) (nat_lit 4295099136) (nat_lit 19) (.node .leaf (nat_lit 4295102720) (nat_lit 35) .leaf))
  (nat_lit 4311744512) (nat_lit 50) (.node (.node .leaf (nat_lit 4311744768) (nat_lit 19) .leaf)
  (nat_lit 4311745024) (nat_lit 19) (.node .leaf (nat_lit 4311745280) (nat_lit 19) .leaf))))))
  (nat_lit 4311810816) (nat_lit 19) (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4328521984) (nat_lit 51) .leaf) (nat_lit 4328522240) (nat_lit 19) .leaf) (nat_lit
  4328522496) (nat_lit 19) (.node .leaf (nat_lit 4329570560) (nat_lit 51) .leaf)) (nat_lit
  4563402752) (nat_lit 58) (.node (.node .leaf (nat_lit 4563402768) (nat_lit 11) .leaf) (nat_lit
  4563402784) (nat_lit 11) (.node .leaf (nat_lit 4563402800) (nat_lit 11) .leaf))) (nat_lit
  4563472384) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 4581228544) (nat_lit 43)
  .leaf) (nat_lit 4831838224) (nat_lit 59) .leaf) (nat_lit 4831838240) (nat_lit 11) (.node .leaf
  (nat_lit 4831838256) (nat_lit 11) .leaf)) (nat_lit 4831842320) (nat_lit 59) (.node (.node .leaf
  (nat_lit 4832886800) (nat_lit 59) .leaf) (nat_lit 8589934608) (nat_lit 66) (.node .leaf (nat_lit
  8589934624) (nat_lit 10) .leaf)))) (nat_lit 8589934640) (nat_lit 10) (.node (.node (.node (.node
  (.node .leaf (nat_lit 8589934848) (nat_lit 66) .leaf) (nat_lit 8589934864) (nat_lit 67) .leaf)
  (nat_lit 8589934880) (nat_lit 11) (.node .leaf (nat_lit 8589935104) (nat_lit 18) .leaf))
  (nat_lit 8589935120) (nat_lit 19) (.node (.node .leaf (nat_lit 8590000128) (nat_lit 66) .leaf)
  (nat_lit 8590000144) (nat_lit 66) (.node .leaf (nat_lit 8590000384) (nat_lit 67) .leaf)))
  (nat_lit 8590000400) (nat_lit 67) (.node (.node (.node .leaf (nat_lit 8590000640) (nat_lit 19)
  .leaf) (nat_lit 8590000656) (nat_lit 19) (.node .leaf (nat_lit 8590000896) (nat_lit 19) .leaf))
  (nat_lit 8590065920) (nat_lit 35) (.node (.node .leaf (nat_lit 8590066176) (nat_lit 19) .leaf)
  (nat_lit 8590066432) (nat_lit 19) (.node .leaf (nat_lit 8606711808) (nat_lit 66) .leaf)))))
  (nat_lit 8606711824) (nat_lit 66) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  8606712064) (nat_lit 67) .leaf) (nat_lit 8606712080) (nat_lit 67) .leaf) (nat_lit 8606712320)
  (nat_lit 19) (.node .leaf (nat_lit 8606712336) (nat_lit 19) .leaf)) (nat_lit 8606712576)
  (nat_lit 19) (.node (.node .leaf (nat_lit 8606777856) (nat_lit 19) .leaf) (nat_lit 8606778112)
  (nat_lit 19) (.node .leaf (nat_lit 8606843648) (nat_lit 19) .leaf))) (nat_lit 8623489280)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 8623489536) (nat_lit 19) .leaf) (nat_lit
  8623489792) (nat_lit 19) (.node .leaf (nat_lit 8623555328) (nat_lit 19) .leaf)) (nat_lit
  8858370048) (nat_lit 66) (.node (.node .leaf (nat_lit 8858370064) (nat_lit 67) .leaf) (nat_lit
  8858370080) (nat_lit 11) (.node .leaf (nat_lit 8858370096) (nat_lit 11) .leaf)))) (nat_lit
  8858370320) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit 8858370336) (nat_lit
  11) .leaf) (nat_lit 8858435584) (nat_lit 66) .leaf) (nat_lit 8858435600) (nat_lit 67) (.node
  .leaf (nat_lit 8858435840) (nat_lit 67) .leaf)) (nat_lit 8858435856) (nat_lit 67) (.node (.node
  .leaf (nat_lit 8858505472) (nat_lit 35) .leaf) (nat_lit 8875147264) (nat_lit 66) (.node .leaf
  (nat_lit 8875147280) (nat_lit 67) .leaf))) (nat_lit 8875147520) (nat_lit 67) (.node (.node
  (.node .leaf (nat_lit 8875147536) (nat_lit 67) .leaf) (nat_lit 8892973312) (nat_lit 51) (.node
  .leaf (nat_lit 9126805520) (nat_lit 59) .leaf)) (nat_lit 9126805536) (nat_lit 11) (.node (.node
  .leaf (nat_lit 9126805552) (nat_lit 11) .leaf) (nat_lit 9126875152) (nat_lit 59) (.node .leaf
  (nat_lit 9144631312) (nat_lit 59) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ44 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724781072)
  (nat_lit 49) .leaf) (nat_lit 309485009821345068724781088) (nat_lit 49) .leaf) (nat_lit
  309485009821345068724781104) (nat_lit 49) (.node (.node .leaf (nat_lit
  309485009821345068724781312) (nat_lit 49) .leaf) (nat_lit 309485009821345068724781328) (nat_lit
  49) .leaf)) (nat_lit 309485009821345068724781344) (nat_lit 50) (.node (.node (.node .leaf
  (nat_lit 309485009821345068724781345) (nat_lit 50) .leaf) (nat_lit 309485009821345068724781360)
  (nat_lit 50) .leaf) (nat_lit 309485009821345068724781568) (nat_lit 49) (.node (.node .leaf
  (nat_lit 309485009821345068724781584) (nat_lit 50) .leaf) (nat_lit 309485009821345068724781600)
  (nat_lit 50) .leaf))) (nat_lit 309485009821345068724781824) (nat_lit 49) (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345068724781840) (nat_lit 50) .leaf) (nat_lit
  309485009821345068724846848) (nat_lit 50) .leaf) (nat_lit 309485009821345068724847104) (nat_lit
  50) (.node (.node .leaf (nat_lit 309485009821345068724847360) (nat_lit 50) .leaf) (nat_lit
  309485009821345068724850944) (nat_lit 50) .leaf)) (nat_lit 309485009821345068741558528) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 309485009821345068741558784) (nat_lit 50) .leaf)
  (nat_lit 309485009821345068741559040) (nat_lit 50) .leaf) (nat_lit 309485009821345068742607104)
  (nat_lit 50) (.node (.node .leaf (nat_lit 309485009821345068993216528) (nat_lit 50) .leaf)
  (nat_lit 309485009821345068993216544) (nat_lit 50) .leaf)))) (nat_lit
  309485009821345068993216560) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068993220624) (nat_lit 50) .leaf) (nat_lit 309485009821345068994265104) (nat_lit
  50) .leaf) (nat_lit 309485009821345073019748624) (nat_lit 50) (.node (.node .leaf (nat_lit
  309485009821345073019748640) (nat_lit 51) .leaf) (nat_lit 309485009821345073019748641) (nat_lit
  51) .leaf)) (nat_lit 309485009821345073019748656) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 309485009821345073019748880) (nat_lit 51) .leaf) (nat_lit 309485009821345073019748896)
  (nat_lit 51) .leaf) (nat_lit 309485009821345073019749136) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073019814160) (nat_lit 51) .leaf) (nat_lit 309485009821345073019814400)
  (nat_lit 51) .leaf))) (nat_lit 309485009821345073019814416) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345073019814656) (nat_lit 51) .leaf) (nat_lit
  309485009821345073019814672) (nat_lit 51) .leaf) (nat_lit 309485009821345073019879936) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345073019880192) (nat_lit 51) .leaf) (nat_lit
  309485009821345073019884032) (nat_lit 51) .leaf)) (nat_lit 309485009821345073036525840) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 309485009821345073036526080) (nat_lit 51) .leaf)
  (nat_lit 309485009821345073036526096) (nat_lit 51) .leaf) (nat_lit 309485009821345073036526336)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073036526352) (nat_lit 51) .leaf))))) (nat_lit
  309485009821345073036591872) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 309485009821345073053303296) (nat_lit 51) .leaf) (nat_lit 309485009821345073053303552)
  (nat_lit 51) .leaf) (nat_lit 309485009821345073054351872) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073288183840) (nat_lit 51) .leaf) (nat_lit 309485009821345073288183856)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073288184080) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 309485009821345073288184096) (nat_lit 51) .leaf) (nat_lit
  309485009821345073288184112) (nat_lit 51) .leaf) (nat_lit 309485009821345073288253712) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345073306009872) (nat_lit 51) .leaf) (nat_lit
  309485009821345073556619312) (nat_lit 51) .leaf))) (nat_lit 309485009821345073556623392)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 309485009821345073557667872) (nat_lit
  51) .leaf) (nat_lit 309485009821345077314781728) (nat_lit 51) .leaf) (nat_lit
  309485009821345077314847248) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345077314847504) (nat_lit 51) .leaf) (nat_lit 309485009821345077331493408) (nat_lit
  51) .leaf)) (nat_lit 309485009821345077331558928) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 309485009821345077331559184) (nat_lit 51) .leaf) (nat_lit 309485009821345077331624704)
  (nat_lit 51) .leaf) (nat_lit 309485009821345077348270608) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345077348270864) (nat_lit 51) .leaf) (nat_lit 309485009821345077348336384)
  (nat_lit 51) .leaf)))) (nat_lit 309485009821345077583151408) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 309485009821345077583216928) (nat_lit 51) .leaf) (nat_lit
  309485009821345077583217184) (nat_lit 51) .leaf) (nat_lit 309485009821345077583286800) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345077599928608) (nat_lit 51) .leaf) (nat_lit
  309485009821345077599928864) (nat_lit 51) .leaf)) (nat_lit 309485009821345077599994384) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 309485009821345077599994400) (nat_lit 51) .leaf)
  (nat_lit 309485009821345077617754640) (nat_lit 51) .leaf) (nat_lit 309485009821345077851586608)
  (nat_lit 51) (.node (.node .leaf (nat_lit 309485009821345077851586864) (nat_lit 51) .leaf)
  (nat_lit 309485009821345077851656480) (nat_lit 51) .leaf))) (nat_lit
  309485009821345077869412640) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  618970019642690137449562656) (nat_lit 50) .leaf) (nat_lit 618970019642690141744595744) (nat_lit
  51) .leaf) (nat_lit 618970019642690141761307424) (nat_lit 51) (.node (.node .leaf (nat_lit
  618970019642690141761372944) (nat_lit 51) .leaf) (nat_lit 618970019642690142012965424) (nat_lit
  51) .leaf)) (nat_lit 618970019642690142013035040) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 618970019642690142030791200) (nat_lit 51) .leaf) (nat_lit 618970019642690146324845344)
  (nat_lit 51) .leaf) (nat_lit 618970019642690146342601504) (nat_lit 51) (.node .leaf (nat_lit
  618970019642690146594263600) (nat_lit 51) .leaf))))))
theorem hP44 : tP44.all (stepPk (nat_lit 9838263505978427528) (nat_lit 1023) As44 tP44) = true :=
  by decide +kernel
theorem hQ44 : tQ44.all (stepQk (nat_lit 9838263505978427528) (nat_lit 143165576) (nat_lit 64)
  Et44 tP44 tQ44) = true :=
  by decide +kernel
theorem class44 : PoleClass 3 6 A44 E44 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V44 (nat_lit 64) tP44 tQ44 p l :=
  poleClass_of_checks F44 (As := As44) (nz := (nat_lit 1023)) (Es := Es44)
    (Et := Et44) (C := C44) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP44 hQ44 (by decide +kernel)
theorem codes44 : codesOk 3 6 (nat_lit 54) A44 E44 tE44 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 44. -/
def tL44 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) (.node .leaf (nat_lit 1118483) (nat_lit 2) .leaf)) (nat_lit 1118497)
  (nat_lit 2) (.node (.node .leaf (nat_lit 1118498) (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit
  2) (.node .leaf (nat_lit 1118737) (nat_lit 2) .leaf))) (nat_lit 1118738) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 1122577) (nat_lit 1) .leaf) (nat_lit 1122578) (nat_lit 1) (.node
  .leaf (nat_lit 1122593) (nat_lit 1) .leaf)) (nat_lit 1122609) (nat_lit 1) (.node (.node .leaf
  (nat_lit 1184017) (nat_lit 1) .leaf) (nat_lit 1184018) (nat_lit 1) (.node .leaf (nat_lit
  1184033) (nat_lit 1) .leaf)))) (nat_lit 1184049) (nat_lit 1) (.node (.node (.node (.node .leaf
  (nat_lit 1188113) (nat_lit 1) .leaf) (nat_lit 1188129) (nat_lit 1) (.node .leaf (nat_lit
  1249553) (nat_lit 1) .leaf)) (nat_lit 2167057) (nat_lit 1) (.node (.node .leaf (nat_lit 2167058)
  (nat_lit 1) .leaf) (nat_lit 2167073) (nat_lit 1) (.node .leaf (nat_lit 2171153) (nat_lit 0)
  .leaf))) (nat_lit 2171169) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2232593) (nat_lit 0)
  .leaf) (nat_lit 2232609) (nat_lit 0) (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf))
  (nat_lit 17895698) (nat_lit 3) (.node (.node .leaf (nat_lit 17895699) (nat_lit 2) .leaf)
  (nat_lit 17895713) (nat_lit 3) .leaf)))) (nat_lit 17895714) (nat_lit 2) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17895729) (nat_lit 2) .leaf) (nat_lit 17895953) (nat_lit 3) (.node
  .leaf (nat_lit 17895954) (nat_lit 2) .leaf)) (nat_lit 17899793) (nat_lit 3) (.node (.node .leaf
  (nat_lit 17899794) (nat_lit 2) .leaf) (nat_lit 17899809) (nat_lit 2) (.node .leaf (nat_lit
  17899825) (nat_lit 2) .leaf))) (nat_lit 17961233) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 17961234) (nat_lit 2) .leaf) (nat_lit 17961249) (nat_lit 2) (.node .leaf (nat_lit
  17961265) (nat_lit 2) .leaf)) (nat_lit 17965329) (nat_lit 1) (.node (.node .leaf (nat_lit
  17965345) (nat_lit 1) .leaf) (nat_lit 18944273) (nat_lit 3) (.node .leaf (nat_lit 18944289)
  (nat_lit 2) .leaf)))) (nat_lit 18948369) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit
  18948385) (nat_lit 1) .leaf) (nat_lit 19009809) (nat_lit 1) (.node .leaf (nat_lit 19009825)
  (nat_lit 1) .leaf)) (nat_lit 34677009) (nat_lit 3) (.node (.node .leaf (nat_lit 34677025)
  (nat_lit 3) .leaf) (nat_lit 34738449) (nat_lit 3) (.node .leaf (nat_lit 34738465) (nat_lit 3)
  .leaf))) (nat_lit 34742545) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 35721489) (nat_lit
  3) .leaf) (nat_lit 35721505) (nat_lit 3) (.node .leaf (nat_lit 35725585) (nat_lit 3) .leaf))
  (nat_lit 35725601) (nat_lit 2) (.node (.node .leaf (nat_lit 35787025) (nat_lit 3) .leaf)
  (nat_lit 35787041) (nat_lit 2) .leaf)))))
theorem labs44 : tL44.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V44 (nat_lit 64) tP44 tQ44 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 44 with their checks. -/
noncomputable def cert44 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 54), A44, E44, tE44, tL44, _, class44, codes44, labs44⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
