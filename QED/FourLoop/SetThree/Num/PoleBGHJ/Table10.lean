/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone12
public import QED.FourLoop.SetThree.Num.PoleBGHJ.Cone13

/-!
# Classes of faces: tables of the pole orders

For the classes 35 to 37 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-- The orders for the states without numerators. -/
def tP35 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17)
  (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit 33) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 257)
  (nat_lit 2) (.node (.node .leaf (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 274) (nat_lit 2)
  .leaf))) (nat_lit 4096) (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 4097) (nat_lit
  2) .leaf) (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4113) (nat_lit 3) (.node (.node .leaf
  (nat_lit 4114) (nat_lit 3) .leaf) (nat_lit 4128) (nat_lit 10) .leaf)) (nat_lit 4129) (nat_lit
  11) (.node (.node (.node .leaf (nat_lit 4130) (nat_lit 3) .leaf) (nat_lit 4145) (nat_lit 11)
  .leaf) (nat_lit 4352) (nat_lit 18) (.node .leaf (nat_lit 4353) (nat_lit 3) .leaf)))) (nat_lit
  4354) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 4370) (nat_lit 3) .leaf)
  (nat_lit 4387) (nat_lit 3) .leaf) (nat_lit 8192) (nat_lit 25) (.node (.node .leaf (nat_lit 8193)
  (nat_lit 26) .leaf) (nat_lit 8194) (nat_lit 2) .leaf)) (nat_lit 8208) (nat_lit 26) (.node (.node
  (.node .leaf (nat_lit 8209) (nat_lit 27) .leaf) (nat_lit 8210) (nat_lit 3) .leaf) (nat_lit 8224)
  (nat_lit 10) (.node .leaf (nat_lit 8225) (nat_lit 11) .leaf))) (nat_lit 8226) (nat_lit 3) (.node
  (.node (.node (.node .leaf (nat_lit 8241) (nat_lit 11) .leaf) (nat_lit 8242) (nat_lit 3) .leaf)
  (nat_lit 8448) (nat_lit 26) (.node (.node .leaf (nat_lit 8449) (nat_lit 27) .leaf) (nat_lit
  8450) (nat_lit 3) .leaf)) (nat_lit 8466) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 12288)
  (nat_lit 25) .leaf) (nat_lit 12289) (nat_lit 26) .leaf) (nat_lit 12290) (nat_lit 2) (.node .leaf
  (nat_lit 12304) (nat_lit 26) .leaf))))) (nat_lit 12305) (nat_lit 27) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 12306) (nat_lit 3) .leaf) (nat_lit 12320) (nat_lit 10) .leaf)
  (nat_lit 12321) (nat_lit 11) (.node (.node .leaf (nat_lit 12322) (nat_lit 3) .leaf) (nat_lit
  12545) (nat_lit 27) .leaf)) (nat_lit 65536) (nat_lit 33) (.node (.node (.node .leaf (nat_lit
  65552) (nat_lit 10) .leaf) (nat_lit 65568) (nat_lit 10) .leaf) (nat_lit 65569) (nat_lit 10)
  (.node (.node .leaf (nat_lit 65585) (nat_lit 10) .leaf) (nat_lit 69632) (nat_lit 26) .leaf)))
  (nat_lit 69648) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 69664) (nat_lit 11)
  .leaf) (nat_lit 69665) (nat_lit 11) .leaf) (nat_lit 69681) (nat_lit 11) (.node (.node .leaf
  (nat_lit 69682) (nat_lit 3) .leaf) (nat_lit 73728) (nat_lit 26) .leaf)) (nat_lit 73744) (nat_lit
  27) (.node (.node (.node .leaf (nat_lit 73760) (nat_lit 11) .leaf) (nat_lit 73761) (nat_lit 11)
  .leaf) (nat_lit 73777) (nat_lit 11) (.node .leaf (nat_lit 73778) (nat_lit 3) .leaf)))) (nat_lit
  77840) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit 131072) (nat_lit 33)
  .leaf) (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit 131104) (nat_lit 10) (.node (.node .leaf
  (nat_lit 131120) (nat_lit 10) .leaf) (nat_lit 135168) (nat_lit 34) .leaf)) (nat_lit 135184)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 135200) (nat_lit 11) .leaf) (nat_lit 135216)
  (nat_lit 11) .leaf) (nat_lit 139280) (nat_lit 27) (.node .leaf (nat_lit 196608) (nat_lit 33)
  .leaf))) (nat_lit 196624) (nat_lit 34) (.node (.node (.node (.node .leaf (nat_lit 196640)
  (nat_lit 10) .leaf) (nat_lit 200720) (nat_lit 35) .leaf) (nat_lit 1048576) (nat_lit 41) (.node
  (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16777472) (nat_lit 18) .leaf))
  (nat_lit 16842752) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 16908288) (nat_lit 34)
  .leaf) (nat_lit 16973824) (nat_lit 34) .leaf) (nat_lit 16973840) (nat_lit 34) (.node .leaf
  (nat_lit 17825792) (nat_lit 42) .leaf)))))) (nat_lit 33619968) (nat_lit 50) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 33685504) (nat_lit 34) .leaf) (nat_lit 33751040)
  (nat_lit 34) .leaf) (nat_lit 34668544) (nat_lit 50) (.node (.node .leaf (nat_lit 268435456)
  (nat_lit 57) .leaf) (nat_lit 4294967296) (nat_lit 65) .leaf)) (nat_lit 4294967552) (nat_lit 18)
  (.node (.node (.node .leaf (nat_lit 4295032832) (nat_lit 34) .leaf) (nat_lit 4295098368)
  (nat_lit 34) .leaf) (nat_lit 4295163904) (nat_lit 34) (.node (.node .leaf (nat_lit 4295163920)
  (nat_lit 34) .leaf) (nat_lit 4563402752) (nat_lit 58) .leaf))) (nat_lit 8590000128) (nat_lit 66)
  (.node (.node (.node (.node .leaf (nat_lit 8590065664) (nat_lit 34) .leaf) (nat_lit 8590131200)
  (nat_lit 34) .leaf) (nat_lit 8858435584) (nat_lit 66) (.node (.node .leaf (nat_lit 68719476736)
  (nat_lit 73) .leaf) (nat_lit 68719480832) (nat_lit 26) .leaf)) (nat_lit 68719484928) (nat_lit
  26) (.node (.node (.node .leaf (nat_lit 68719489024) (nat_lit 26) .leaf) (nat_lit 68719489025)
  (nat_lit 26) .leaf) (nat_lit 68719489040) (nat_lit 26) (.node .leaf (nat_lit 68719489041)
  (nat_lit 27) .leaf)))) (nat_lit 68719489281) (nat_lit 27) (.node (.node (.node (.node (.node
  .leaf (nat_lit 68720525312) (nat_lit 42) .leaf) (nat_lit 68987912192) (nat_lit 58) .leaf)
  (nat_lit 137438957568) (nat_lit 74) (.node (.node .leaf (nat_lit 137438961664) (nat_lit 26)
  .leaf) (nat_lit 137438965760) (nat_lit 26) .leaf)) (nat_lit 137440006144) (nat_lit 74) (.node
  (.node (.node .leaf (nat_lit 137707393024) (nat_lit 74) .leaf) (nat_lit 1099511627776) (nat_lit
  81) .leaf) (nat_lit 1099511628032) (nat_lit 18) (.node .leaf (nat_lit 1099511631872) (nat_lit
  26) .leaf))) (nat_lit 1099511632128) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit
  1099511635968) (nat_lit 26) .leaf) (nat_lit 1099511636224) (nat_lit 27) .leaf) (nat_lit
  1099511636225) (nat_lit 27) (.node (.node .leaf (nat_lit 1099511640064) (nat_lit 26) .leaf)
  (nat_lit 1099511640065) (nat_lit 26) .leaf)) (nat_lit 1099511640080) (nat_lit 26) (.node (.node
  (.node .leaf (nat_lit 1099511640081) (nat_lit 27) .leaf) (nat_lit 1099511640320) (nat_lit 27)
  .leaf) (nat_lit 1099511640321) (nat_lit 27) (.node .leaf (nat_lit 1099511693312) (nat_lit 34)
  .leaf))))) (nat_lit 1099511697408) (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1099511701504) (nat_lit 27) .leaf) (nat_lit 1099511701520) (nat_lit 27) .leaf) (nat_lit
  1099511701536) (nat_lit 11) (.node (.node .leaf (nat_lit 1099511701537) (nat_lit 11) .leaf)
  (nat_lit 1099511705600) (nat_lit 27) .leaf)) (nat_lit 1099511705616) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 1099511758848) (nat_lit 34) .leaf) (nat_lit 1099511762944) (nat_lit 35)
  .leaf) (nat_lit 1099511762960) (nat_lit 35) (.node .leaf (nat_lit 1099511762976) (nat_lit 11)
  .leaf))) (nat_lit 1099511767040) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  1099511767056) (nat_lit 27) .leaf) (nat_lit 1099511824384) (nat_lit 34) .leaf) (nat_lit
  1099511824400) (nat_lit 34) (.node (.node .leaf (nat_lit 1099511828480) (nat_lit 35) .leaf)
  (nat_lit 1099511828496) (nat_lit 35) .leaf)) (nat_lit 1099528404992) (nat_lit 50) (.node (.node
  (.node .leaf (nat_lit 1099528405248) (nat_lit 19) .leaf) (nat_lit 1099528470528) (nat_lit 35)
  .leaf) (nat_lit 1099528536064) (nat_lit 35) (.node .leaf (nat_lit 1099528601600) (nat_lit 35)
  .leaf)))) (nat_lit 1099528601616) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  1099545247744) (nat_lit 51) .leaf) (nat_lit 1099545313280) (nat_lit 35) .leaf) (nat_lit
  1099545378816) (nat_lit 35) (.node (.node .leaf (nat_lit 1099546296320) (nat_lit 51) .leaf)
  (nat_lit 1103806595072) (nat_lit 66) .leaf)) (nat_lit 1103806595328) (nat_lit 19) (.node (.node
  (.node .leaf (nat_lit 1103806660608) (nat_lit 35) .leaf) (nat_lit 1103806726144) (nat_lit 35)
  .leaf) (nat_lit 1103806791680) (nat_lit 35) (.node .leaf (nat_lit 1103806791696) (nat_lit 35)
  .leaf))) (nat_lit 1103823568896) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  1108101627904) (nat_lit 67) .leaf) (nat_lit 1108101693440) (nat_lit 35) .leaf) (nat_lit
  1108101758976) (nat_lit 35) (.node (.node .leaf (nat_lit 1108370063360) (nat_lit 67) .leaf)
  (nat_lit 1168231104512) (nat_lit 74) .leaf)) (nat_lit 1168231108608) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 1168231112704) (nat_lit 27) .leaf) (nat_lit 1168231116800) (nat_lit 27)
  .leaf) (nat_lit 1168231116816) (nat_lit 27) (.node .leaf (nat_lit 1168231117056) (nat_lit 27)
  .leaf))))))) (nat_lit 1168248930304) (nat_lit 43) (.node (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 1172794507264) (nat_lit 59) .leaf) (nat_lit 1236950585344) (nat_lit
  75) .leaf) (nat_lit 1236950589440) (nat_lit 27) (.node (.node .leaf (nat_lit 1236950593536)
  (nat_lit 27) .leaf) (nat_lit 1236951633920) (nat_lit 75) .leaf)) (nat_lit 1237219020800)
  (nat_lit 75) (.node (.node (.node .leaf (nat_lit 2199023255552) (nat_lit 81) .leaf) (nat_lit
  2199023259648) (nat_lit 82) .leaf) (nat_lit 2199023259904) (nat_lit 83) (.node (.node .leaf
  (nat_lit 2199023263744) (nat_lit 26) .leaf) (nat_lit 2199023264000) (nat_lit 27) .leaf)))
  (nat_lit 2199023267840) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 2199023268096)
  (nat_lit 27) .leaf) (nat_lit 2199023268097) (nat_lit 27) .leaf) (nat_lit 2199023321088) (nat_lit
  82) (.node (.node .leaf (nat_lit 2199023325184) (nat_lit 83) .leaf) (nat_lit 2199023329280)
  (nat_lit 27) .leaf)) (nat_lit 2199023333376) (nat_lit 27) (.node (.node (.node .leaf (nat_lit
  2199023333392) (nat_lit 27) .leaf) (nat_lit 2199023386624) (nat_lit 34) .leaf) (nat_lit
  2199023390720) (nat_lit 35) (.node .leaf (nat_lit 2199023394816) (nat_lit 27) .leaf)))) (nat_lit
  2199023394832) (nat_lit 27) (.node (.node (.node (.node (.node .leaf (nat_lit 2199023456256)
  (nat_lit 35) .leaf) (nat_lit 2199023456272) (nat_lit 35) .leaf) (nat_lit 2199040032768) (nat_lit
  82) (.node (.node .leaf (nat_lit 2199040036864) (nat_lit 82) .leaf) (nat_lit 2199040037120)
  (nat_lit 83) .leaf)) (nat_lit 2199040098304) (nat_lit 83) (.node (.node (.node .leaf (nat_lit
  2199040102400) (nat_lit 83) .leaf) (nat_lit 2199040163840) (nat_lit 35) .leaf) (nat_lit
  2199040167936) (nat_lit 35) (.node .leaf (nat_lit 2199040229376) (nat_lit 35) .leaf))) (nat_lit
  2199040233472) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 2199040233488) (nat_lit
  35) .leaf) (nat_lit 2199056875520) (nat_lit 51) .leaf) (nat_lit 2199056941056) (nat_lit 35)
  (.node (.node .leaf (nat_lit 2199057006592) (nat_lit 35) .leaf) (nat_lit 2203318222848) (nat_lit
  82) .leaf)) (nat_lit 2203318226944) (nat_lit 82) (.node (.node (.node .leaf (nat_lit
  2203318227200) (nat_lit 83) .leaf) (nat_lit 2203318288384) (nat_lit 83) .leaf) (nat_lit
  2203318292480) (nat_lit 83) (.node .leaf (nat_lit 2203318353920) (nat_lit 35) .leaf)))))
  (nat_lit 2203318358016) (nat_lit 35) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  2203318419456) (nat_lit 35) .leaf) (nat_lit 2203318423552) (nat_lit 35) .leaf) (nat_lit
  2203318423568) (nat_lit 35) (.node (.node .leaf (nat_lit 2203335131136) (nat_lit 35) .leaf)
  (nat_lit 2203335196672) (nat_lit 35) .leaf)) (nat_lit 2203351973888) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 2207613255680) (nat_lit 67) .leaf) (nat_lit 2207613321216) (nat_lit 35)
  .leaf) (nat_lit 2207613386752) (nat_lit 35) (.node (.node .leaf (nat_lit 2207630163968) (nat_lit
  35) .leaf) (nat_lit 2267742732288) (nat_lit 82) .leaf))) (nat_lit 2267742736384) (nat_lit 83)
  (.node (.node (.node (.node .leaf (nat_lit 2267742740480) (nat_lit 27) .leaf) (nat_lit
  2267742744576) (nat_lit 27) .leaf) (nat_lit 2267742744832) (nat_lit 27) (.node (.node .leaf
  (nat_lit 2267742797824) (nat_lit 82) .leaf) (nat_lit 2267742801920) (nat_lit 83) .leaf))
  (nat_lit 2267742806016) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 2267742810112) (nat_lit
  27) .leaf) (nat_lit 2267742810128) (nat_lit 27) .leaf) (nat_lit 2267759509504) (nat_lit 82)
  (.node .leaf (nat_lit 2267759513600) (nat_lit 83) .leaf)))) (nat_lit 2267759575040) (nat_lit 83)
  (.node (.node (.node (.node (.node .leaf (nat_lit 2267759579136) (nat_lit 83) .leaf) (nat_lit
  2267777400832) (nat_lit 51) .leaf) (nat_lit 2272037699584) (nat_lit 82) (.node (.node .leaf
  (nat_lit 2272037703680) (nat_lit 83) .leaf) (nat_lit 2272037765120) (nat_lit 83) .leaf))
  (nat_lit 2272037769216) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 2276601167872) (nat_lit
  67) .leaf) (nat_lit 2336462213120) (nat_lit 75) .leaf) (nat_lit 2336462217216) (nat_lit 27)
  (.node .leaf (nat_lit 2336462221312) (nat_lit 27) .leaf))) (nat_lit 2336480034816) (nat_lit 75)
  (.node (.node (.node (.node .leaf (nat_lit 2336480038912) (nat_lit 75) .leaf) (nat_lit
  2341025611776) (nat_lit 75) .leaf) (nat_lit 2341025615872) (nat_lit 75) (.node (.node .leaf
  (nat_lit 3298534887424) (nat_lit 82) .leaf) (nat_lit 3298534891520) (nat_lit 26) .leaf))
  (nat_lit 3298534952960) (nat_lit 83) (.node (.node (.node .leaf (nat_lit 3298534957056) (nat_lit
  27) .leaf) (nat_lit 3298534961152) (nat_lit 27) .leaf) (nat_lit 3298551660544) (nat_lit 82)
  (.node .leaf (nat_lit 3298551664640) (nat_lit 82) .leaf)))))) (nat_lit 3298551726080) (nat_lit
  83) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 3298551730176) (nat_lit 83)
  .leaf) (nat_lit 3298551734272) (nat_lit 27) .leaf) (nat_lit 3298551795712) (nat_lit 35) (.node
  (.node .leaf (nat_lit 3298551799808) (nat_lit 27) .leaf) (nat_lit 3298568503296) (nat_lit 51)
  .leaf)) (nat_lit 3298568507392) (nat_lit 51) (.node (.node (.node .leaf (nat_lit 3298568568832)
  (nat_lit 35) .leaf) (nat_lit 3298568572928) (nat_lit 35) .leaf) (nat_lit 3298568638464) (nat_lit
  35) (.node (.node .leaf (nat_lit 3302829850624) (nat_lit 82) .leaf) (nat_lit 3302829854720)
  (nat_lit 82) .leaf))) (nat_lit 3302829916160) (nat_lit 83) (.node (.node (.node (.node .leaf
  (nat_lit 3302829920256) (nat_lit 83) .leaf) (nat_lit 3302829924352) (nat_lit 27) .leaf) (nat_lit
  3302829985792) (nat_lit 35) (.node (.node .leaf (nat_lit 3302829989888) (nat_lit 27) .leaf)
  (nat_lit 3302846693376) (nat_lit 83) .leaf)) (nat_lit 3302846697472) (nat_lit 83) (.node (.node
  (.node .leaf (nat_lit 3302846758912) (nat_lit 35) .leaf) (nat_lit 3302846763008) (nat_lit 35)
  .leaf) (nat_lit 3302846828544) (nat_lit 35) (.node .leaf (nat_lit 3302863536128) (nat_lit 35)
  .leaf)))) (nat_lit 3302863601664) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit
  3307124883456) (nat_lit 67) .leaf) (nat_lit 3307124887552) (nat_lit 67) .leaf) (nat_lit
  3307124948992) (nat_lit 35) (.node (.node .leaf (nat_lit 3307124953088) (nat_lit 35) .leaf)
  (nat_lit 3307125018624) (nat_lit 35) .leaf)) (nat_lit 3307141726208) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 3307141791744) (nat_lit 35) .leaf) (nat_lit 3307158568960) (nat_lit 35)
  .leaf) (nat_lit 3367254360064) (nat_lit 82) (.node .leaf (nat_lit 3367254364160) (nat_lit 83)
  .leaf))) (nat_lit 3367254368256) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  3367254372352) (nat_lit 27) .leaf) (nat_lit 3367254425600) (nat_lit 82) .leaf) (nat_lit
  3367254429696) (nat_lit 83) (.node (.node .leaf (nat_lit 3367254433792) (nat_lit 27) .leaf)
  (nat_lit 3367254437888) (nat_lit 27) .leaf)) (nat_lit 3367271137280) (nat_lit 82) (.node (.node
  (.node .leaf (nat_lit 3367271141376) (nat_lit 83) .leaf) (nat_lit 3367271145472) (nat_lit 27)
  .leaf) (nat_lit 3367271202816) (nat_lit 83) (.node .leaf (nat_lit 3367271206912) (nat_lit 83)
  .leaf))))) (nat_lit 3367271211008) (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 3367271272448) (nat_lit 35) .leaf) (nat_lit 3367271276544) (nat_lit 27) .leaf) (nat_lit
  3367287980032) (nat_lit 51) (.node (.node .leaf (nat_lit 3367287984128) (nat_lit 51) .leaf)
  (nat_lit 3367288049664) (nat_lit 35) .leaf)) (nat_lit 3371549327360) (nat_lit 82) (.node (.node
  (.node .leaf (nat_lit 3371549331456) (nat_lit 83) .leaf) (nat_lit 3371549335552) (nat_lit 27)
  .leaf) (nat_lit 3371549392896) (nat_lit 83) (.node .leaf (nat_lit 3371549396992) (nat_lit 83)
  .leaf))) (nat_lit 3371549401088) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  3371549462528) (nat_lit 35) .leaf) (nat_lit 3371549466624) (nat_lit 27) .leaf) (nat_lit
  3371566170112) (nat_lit 83) (.node (.node .leaf (nat_lit 3371566174208) (nat_lit 83) .leaf)
  (nat_lit 3371566178304) (nat_lit 27) .leaf)) (nat_lit 3371566239744) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 3371566243840) (nat_lit 27) .leaf) (nat_lit 3371583012864) (nat_lit 35)
  .leaf) (nat_lit 3371583016960) (nat_lit 35) (.node .leaf (nat_lit 3375844360192) (nat_lit 67)
  .leaf)))) (nat_lit 3375844364288) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit
  3375844429824) (nat_lit 35) .leaf) (nat_lit 3375861202944) (nat_lit 35) .leaf) (nat_lit
  3375861207040) (nat_lit 35) (.node (.node .leaf (nat_lit 3435973840896) (nat_lit 75) .leaf)
  (nat_lit 3435973844992) (nat_lit 27) .leaf)) (nat_lit 3435973849088) (nat_lit 27) (.node (.node
  (.node .leaf (nat_lit 3435973906432) (nat_lit 75) .leaf) (nat_lit 3435973910528) (nat_lit 27)
  .leaf) (nat_lit 3435973914624) (nat_lit 27) (.node .leaf (nat_lit 3435990618112) (nat_lit 75)
  .leaf))) (nat_lit 3435990622208) (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit
  3435990683648) (nat_lit 75) .leaf) (nat_lit 3435990687744) (nat_lit 27) .leaf) (nat_lit
  3436008509440) (nat_lit 51) (.node (.node .leaf (nat_lit 3440268808192) (nat_lit 75) .leaf)
  (nat_lit 3440268812288) (nat_lit 27) .leaf)) (nat_lit 3440268873728) (nat_lit 75) (.node (.node
  (.node .leaf (nat_lit 3440268877824) (nat_lit 27) .leaf) (nat_lit 3440285650944) (nat_lit 75)
  .leaf) (nat_lit 3440285655040) (nat_lit 27) (.node .leaf (nat_lit 3444832276480) (nat_lit 67)
  .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ35 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  79228162514264337593543950336) (nat_lit 48) .leaf) (nat_lit 79228162514264337593543954432)
  (nat_lit 49) (.node .leaf (nat_lit 79228162514264337593543954688) (nat_lit 50) .leaf)) (nat_lit
  79228162514264337593543958528) (nat_lit 49) (.node (.node .leaf (nat_lit
  79228162514264337593543958529) (nat_lit 50) .leaf) (nat_lit 79228162514264337593543958544)
  (nat_lit 50) (.node .leaf (nat_lit 79228162514264337593543958545) (nat_lit 51) .leaf))) (nat_lit
  79228162514264337593543958785) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264337593543962624) (nat_lit 49) .leaf) (nat_lit 79228162514264337593543962625)
  (nat_lit 50) (.node .leaf (nat_lit 79228162514264337593543962626) (nat_lit 50) .leaf)) (nat_lit
  79228162514264337593543962640) (nat_lit 50) (.node (.node .leaf (nat_lit
  79228162514264337593543962641) (nat_lit 51) .leaf) (nat_lit 79228162514264337593543962642)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264337593543962658) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264337593544015872) (nat_lit 49) .leaf) (nat_lit
  79228162514264337593544016128) (nat_lit 49) (.node .leaf (nat_lit 79228162514264337593544019968)
  (nat_lit 49) .leaf)) (nat_lit 79228162514264337593544019984) (nat_lit 50) (.node (.node .leaf
  (nat_lit 79228162514264337593544019985) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593544020224) (nat_lit 50) .leaf)) (nat_lit 79228162514264337593544020225)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264337593544024064) (nat_lit 50)
  .leaf) (nat_lit 79228162514264337593544024080) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264337593544024081) (nat_lit 51) .leaf)) (nat_lit 79228162514264337593544024097)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264337593544024098) (nat_lit 51) .leaf)
  (nat_lit 79228162514264337593544024321) (nat_lit 51) .leaf)))) (nat_lit
  79228162514264337593544024338) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264337593544028160) (nat_lit 50) .leaf) (nat_lit 79228162514264337593544028176)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264337593544028177) (nat_lit 51) .leaf)) (nat_lit
  79228162514264337593544028193) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264337593544028194) (nat_lit 51) .leaf) (nat_lit 79228162514264337593544081408)
  (nat_lit 49) (.node .leaf (nat_lit 79228162514264337593544081424) (nat_lit 50) .leaf))) (nat_lit
  79228162514264337593544085504) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  79228162514264337593544085520) (nat_lit 51) .leaf) (nat_lit 79228162514264337593544085536)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264337593544085537) (nat_lit 51) .leaf)) (nat_lit
  79228162514264337593544089600) (nat_lit 50) (.node (.node .leaf (nat_lit
  79228162514264337593544089616) (nat_lit 51) .leaf) (nat_lit 79228162514264337593544089632)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264337593544089633) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264337593544089650) (nat_lit 51) .leaf) (nat_lit
  79228162514264337593544146944) (nat_lit 49) (.node .leaf (nat_lit 79228162514264337593544146960)
  (nat_lit 50) .leaf)) (nat_lit 79228162514264337593544146976) (nat_lit 50) (.node (.node .leaf
  (nat_lit 79228162514264337593544151040) (nat_lit 50) .leaf) (nat_lit
  79228162514264337593544151056) (nat_lit 51) .leaf)) (nat_lit 79228162514264337593544151072)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264337593560793088) (nat_lit 50)
  .leaf) (nat_lit 79228162514264337593560793344) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264337593560858624) (nat_lit 50) .leaf)) (nat_lit 79228162514264337593560924160)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264337593560924176) (nat_lit 50) .leaf)
  (nat_lit 79228162514264337593561841664) (nat_lit 50) .leaf))))) (nat_lit
  79228162514264337593577635840) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 79228162514264337593577701376) (nat_lit 50) .leaf) (nat_lit
  79228162514264337593578684416) (nat_lit 50) (.node .leaf (nat_lit 79228162514264337593812385792)
  (nat_lit 49) .leaf)) (nat_lit 79228162514264337597838983168) (nat_lit 50) (.node (.node .leaf
  (nat_lit 79228162514264337597839048704) (nat_lit 50) .leaf) (nat_lit
  79228162514264337597839114240) (nat_lit 50) (.node .leaf (nat_lit 79228162514264337597839114256)
  (nat_lit 50) .leaf))) (nat_lit 79228162514264337598107418624) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 79228162514264337662263431168) (nat_lit 50) .leaf) (nat_lit
  79228162514264337662263435264) (nat_lit 50) (.node .leaf (nat_lit 79228162514264337662263439360)
  (nat_lit 50) .leaf)) (nat_lit 79228162514264337662263439361) (nat_lit 50) (.node (.node .leaf
  (nat_lit 79228162514264337662263439376) (nat_lit 50) .leaf) (nat_lit
  79228162514264337662263439377) (nat_lit 51) .leaf))) (nat_lit 79228162514264337662264479744)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 79228162514264337662531866624) (nat_lit
  50) .leaf) (nat_lit 79228162514264338693055586304) (nat_lit 50) (.node .leaf (nat_lit
  79228162514264338693055586560) (nat_lit 51) .leaf)) (nat_lit 79228162514264338693055590400)
  (nat_lit 50) (.node (.node .leaf (nat_lit 79228162514264338693055590657) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338693055647744) (nat_lit 50) .leaf)) (nat_lit
  79228162514264338693055648000) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264338693055651840) (nat_lit 51) .leaf) (nat_lit 79228162514264338693055652096)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693055652097) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338693055655936) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338693055655952) (nat_lit 51) .leaf) (nat_lit 79228162514264338693055655953)
  (nat_lit 51) .leaf)))) (nat_lit 79228162514264338693055656193) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 79228162514264338693055709184) (nat_lit 50) .leaf) (nat_lit
  79228162514264338693055713280) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693055717376)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338693055717392) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338693055717409) (nat_lit 51) .leaf) (nat_lit
  79228162514264338693055721488) (nat_lit 51) .leaf)) (nat_lit 79228162514264338693055774720)
  (nat_lit 50) (.node (.node (.node .leaf (nat_lit 79228162514264338693055778816) (nat_lit 51)
  .leaf) (nat_lit 79228162514264338693055778832) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264338693055782928) (nat_lit 51) .leaf)) (nat_lit 79228162514264338693072424960)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264338693072425216) (nat_lit 51) .leaf)
  (nat_lit 79228162514264338693072486400) (nat_lit 51) .leaf))) (nat_lit
  79228162514264338693072490496) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  79228162514264338693072551936) (nat_lit 51) .leaf) (nat_lit 79228162514264338693072556032)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338693072556048) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338693089263616) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338693089329152) (nat_lit 51) .leaf) (nat_lit 79228162514264338693090312192)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338697350615040) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264338697350615296) (nat_lit 51) .leaf) (nat_lit
  79228162514264338697350676480) (nat_lit 51) (.node .leaf (nat_lit 79228162514264338697350680576)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264338697350742016) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264338697350746112) (nat_lit 51) .leaf) (nat_lit
  79228162514264338697350746128) (nat_lit 51) .leaf)))))) (nat_lit 79228162514264338697367519232)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264338701645643776) (nat_lit 51) .leaf) (nat_lit 79228162514264338701645709312)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338701914079232) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338761775063040) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338761775067136) (nat_lit 51) .leaf) (nat_lit 79228162514264338761775067137)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338761775067393) (nat_lit 51) .leaf))) (nat_lit
  79228162514264338761775124480) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264338761775128576) (nat_lit 51) .leaf) (nat_lit 79228162514264338761775132672)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264338761775132688) (nat_lit 51) .leaf)) (nat_lit
  79228162514264338761792950272) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264338766338527232) (nat_lit 51) .leaf) (nat_lit 79228162514264338830494543872)
  (nat_lit 51) .leaf))) (nat_lit 79228162514264338830495588352) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 79228162514264338830762975232) (nat_lit 51) .leaf) (nat_lit
  79228162514264339792567283968) (nat_lit 51) (.node .leaf (nat_lit 79228162514264339792567283969)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264339792567349248) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264339792567349264) (nat_lit 51) .leaf) (nat_lit
  79228162514264339792584057088) (nat_lit 51) .leaf)) (nat_lit 79228162514264339792584122368)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 79228162514264339792584187904) (nat_lit 51)
  .leaf) (nat_lit 79228162514264339792584187920) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264339792600895488) (nat_lit 51) .leaf)) (nat_lit 79228162514264339792600961024)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264339796862247168) (nat_lit 51) .leaf)
  (nat_lit 79228162514264339796862312448) (nat_lit 51) .leaf)))) (nat_lit
  79228162514264339796862377984) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  79228162514264339796862378000) (nat_lit 51) .leaf) (nat_lit 79228162514264339796879085568)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264339796879151104) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339796895924224) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264339801157275648) (nat_lit 51) .leaf) (nat_lit 79228162514264339801157341184)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264339801174114304) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 79228162514264339861286695168) (nat_lit 51) .leaf) (nat_lit
  79228162514264339861286760448) (nat_lit 51) (.node .leaf (nat_lit 79228162514264339861286825984)
  (nat_lit 51) .leaf)) (nat_lit 79228162514264339861286826000) (nat_lit 51) (.node (.node .leaf
  (nat_lit 79228162514264339861303533568) (nat_lit 51) .leaf) (nat_lit
  79228162514264339861303599104) (nat_lit 51) .leaf))) (nat_lit 79228162514264339861321420800)
  (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 79228162514264339865581723648) (nat_lit
  51) .leaf) (nat_lit 79228162514264339865581789184) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264339865598562304) (nat_lit 51) .leaf)) (nat_lit 79228162514264339865598566400)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264339870145187840) (nat_lit 51) .leaf)
  (nat_lit 79228162514264339930006171648) (nat_lit 51) .leaf)) (nat_lit
  79228162514264339930006237184) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  79228162514264339930024058880) (nat_lit 51) .leaf) (nat_lit 79228162514264339934569635840)
  (nat_lit 51) (.node .leaf (nat_lit 79228162514264340965110198272) (nat_lit 51) .leaf)) (nat_lit
  79228162514264340965126971392) (nat_lit 51) (.node (.node .leaf (nat_lit
  79228162514264340965127036928) (nat_lit 51) .leaf) (nat_lit 79228162514264340969405161472)
  (nat_lit 51) .leaf))))) (nat_lit 79228162514264340969405227008) (nat_lit 51) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 79228162514264340969422000128) (nat_lit 51) .leaf)
  (nat_lit 79228162514264341033829609472) (nat_lit 51) (.node .leaf (nat_lit
  79228162514264341033829675008) (nat_lit 51) .leaf)) (nat_lit 79228162514264341033847496704)
  (nat_lit 51) (.node (.node .leaf (nat_lit 79228162514264341038393073664) (nat_lit 51) .leaf)
  (nat_lit 158456325028528675187087974400) (nat_lit 49) (.node .leaf (nat_lit
  158456325028528675187087978497) (nat_lit 50) .leaf))) (nat_lit 158456325028528675187088035840)
  (nat_lit 49) (.node (.node (.node .leaf (nat_lit 158456325028528675187088039936) (nat_lit 50)
  .leaf) (nat_lit 158456325028528675187088039952) (nat_lit 51) (.node .leaf (nat_lit
  158456325028528675187088039953) (nat_lit 51) .leaf)) (nat_lit 158456325028528675187088044048)
  (nat_lit 51) (.node (.node .leaf (nat_lit 158456325028528675187088044049) (nat_lit 51) .leaf)
  (nat_lit 158456325028528675187088044066) (nat_lit 51) .leaf))) (nat_lit
  158456325028528675187088097280) (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit
  158456325028528675187088101376) (nat_lit 50) .leaf) (nat_lit 158456325028528675187088101392)
  (nat_lit 51) (.node .leaf (nat_lit 158456325028528675187088105488) (nat_lit 51) .leaf)) (nat_lit
  158456325028528675187088105505) (nat_lit 51) (.node (.node .leaf (nat_lit
  158456325028528675191383003136) (nat_lit 50) .leaf) (nat_lit 158456325028528675191383064576)
  (nat_lit 50) .leaf)) (nat_lit 158456325028528675191383068672) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 158456325028528675191383068688) (nat_lit 51) .leaf) (nat_lit
  158456325028528675191651438592) (nat_lit 50) (.node .leaf (nat_lit
  158456325028528675255807389697) (nat_lit 50) .leaf)) (nat_lit 158456325028528675255807451136)
  (nat_lit 50) (.node (.node .leaf (nat_lit 158456325028528675255807455232) (nat_lit 50) .leaf)
  (nat_lit 158456325028528675255807455249) (nat_lit 51) .leaf)))) (nat_lit
  158456325028528675256075886592) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  158456325028528676286599667712) (nat_lit 51) .leaf) (nat_lit 158456325028528676286599671808)
  (nat_lit 51) (.node .leaf (nat_lit 158456325028528676286599671825) (nat_lit 51) .leaf)) (nat_lit
  158456325028528676286599733248) (nat_lit 51) (.node (.node .leaf (nat_lit
  158456325028528676286599733264) (nat_lit 51) .leaf) (nat_lit 158456325028528676286616445185)
  (nat_lit 51) .leaf)) (nat_lit 158456325028528676286616510480) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 158456325028528676286634332160) (nat_lit 51) .leaf) (nat_lit
  158456325028528676290894635008) (nat_lit 51) (.node .leaf (nat_lit
  158456325028528676290894696448) (nat_lit 51) .leaf)) (nat_lit 158456325028528676290894700544)
  (nat_lit 51) (.node (.node .leaf (nat_lit 158456325028528676290894700560) (nat_lit 51) .leaf)
  (nat_lit 158456325028528676290911473664) (nat_lit 51) .leaf))) (nat_lit
  158456325028528676355319083008) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  158456325028528676355319144448) (nat_lit 51) .leaf) (nat_lit 158456325028528676355319148544)
  (nat_lit 51) (.node .leaf (nat_lit 158456325028528676355319148560) (nat_lit 51) .leaf)) (nat_lit
  158456325028528676355319148561) (nat_lit 51) (.node (.node .leaf (nat_lit
  158456325028528676355336970240) (nat_lit 51) .leaf) (nat_lit 158456325028528676359882547200)
  (nat_lit 51) .leaf)) (nat_lit 158456325028528677459142521089) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 158456325028528677459142586384) (nat_lit 51) .leaf) (nat_lit
  158456325028528677459160408064) (nat_lit 51) (.node .leaf (nat_lit
  158456325028528677463705985024) (nat_lit 51) .leaf)) (nat_lit 158456325028528677528131481600)
  (nat_lit 51) (.node (.node .leaf (nat_lit 158456325028528678631954919424) (nat_lit 51) .leaf)
  (nat_lit 237684487542793013953426567185) (nat_lit 51) .leaf)))))))
theorem hP35 : tP35.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As35 tP35) = true
  :=
  by decide +kernel
theorem hQ35 : tQ35.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et35 tP35 tQ35) = true :=
  by decide +kernel
theorem class35 : PoleClass 3 6 A35 E35 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V35 (nat_lit 72) tP35 tQ35 p l :=
  poleClass_of_checks F35 (As := As35) (nz := (nat_lit 4095)) (Es := Es35)
    (Et := Et35) (C := C35) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP35 hQ35 (by decide +kernel)
theorem codes35 : codesOk 3 6 (nat_lit 44) A35 E35 tE35 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 35. -/
def tL35 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118497) (nat_lit 3) (.node .leaf (nat_lit
  1118498) (nat_lit 3) .leaf)) (nat_lit 1118513) (nat_lit 3) (.node (.node .leaf (nat_lit 1118737)
  (nat_lit 3) .leaf) (nat_lit 1118738) (nat_lit 3) (.node .leaf (nat_lit 1118753) (nat_lit 3)
  .leaf))) (nat_lit 1122577) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 1122578) (nat_lit 2)
  .leaf) (nat_lit 1122593) (nat_lit 2) (.node .leaf (nat_lit 1122833) (nat_lit 2) .leaf)) (nat_lit
  1126673) (nat_lit 1) (.node (.node .leaf (nat_lit 1184017) (nat_lit 1) .leaf) (nat_lit 1184033)
  (nat_lit 2) (.node .leaf (nat_lit 1184049) (nat_lit 2) .leaf)))) (nat_lit 1188113) (nat_lit 1)
  (.node (.node (.node (.node .leaf (nat_lit 2167057) (nat_lit 1) .leaf) (nat_lit 2167058)
  (nat_lit 3) (.node .leaf (nat_lit 2167073) (nat_lit 3) .leaf)) (nat_lit 2171153) (nat_lit 0)
  (.node (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf) (nat_lit 2232609) (nat_lit 2) (.node
  .leaf (nat_lit 17895697) (nat_lit 3) .leaf))) (nat_lit 17895698) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 17895713) (nat_lit 3) .leaf) (nat_lit 17895714) (nat_lit 3) (.node .leaf
  (nat_lit 17895729) (nat_lit 3) .leaf)) (nat_lit 17895953) (nat_lit 3) (.node (.node .leaf
  (nat_lit 17895969) (nat_lit 3) .leaf) (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit
  17899794) (nat_lit 3) .leaf))))) (nat_lit 17899809) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 17900049) (nat_lit 3) .leaf) (nat_lit 17903889) (nat_lit 2) .leaf)
  (nat_lit 17961233) (nat_lit 3) (.node .leaf (nat_lit 17961249) (nat_lit 3) .leaf)) (nat_lit
  17961265) (nat_lit 3) (.node (.node .leaf (nat_lit 17965329) (nat_lit 1) .leaf) (nat_lit
  18944273) (nat_lit 3) (.node .leaf (nat_lit 18944289) (nat_lit 3) .leaf))) (nat_lit 18944305)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 18948369) (nat_lit 1) .leaf) (nat_lit 18948385)
  (nat_lit 3) (.node .leaf (nat_lit 19009809) (nat_lit 1) .leaf)) (nat_lit 19009825) (nat_lit 3)
  (.node (.node .leaf (nat_lit 34672913) (nat_lit 3) .leaf) (nat_lit 34672929) (nat_lit 3) (.node
  .leaf (nat_lit 34673169) (nat_lit 3) .leaf)))) (nat_lit 34677009) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 34677025) (nat_lit 3) .leaf) (nat_lit 34677265) (nat_lit 3) (.node
  .leaf (nat_lit 34681105) (nat_lit 3) .leaf)) (nat_lit 34738449) (nat_lit 3) (.node (.node .leaf
  (nat_lit 34738465) (nat_lit 3) .leaf) (nat_lit 34738481) (nat_lit 3) (.node .leaf (nat_lit
  34742545) (nat_lit 3) .leaf))) (nat_lit 35721489) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 35721505) (nat_lit 3) .leaf) (nat_lit 35721521) (nat_lit 3) (.node .leaf (nat_lit
  35725585) (nat_lit 3) .leaf)) (nat_lit 35725601) (nat_lit 3) (.node (.node .leaf (nat_lit
  35787025) (nat_lit 3) .leaf) (nat_lit 35787041) (nat_lit 3) (.node .leaf (nat_lit 52564257)
  (nat_lit 3) .leaf))))))
theorem labs35 : tL35.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V35 (nat_lit 72) tP35 tQ35 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 35 with their checks. -/
noncomputable def cert35 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 44), A35, E35, tE35, tL35, _, class35, codes35, labs35⟩

/-- The orders for the states without numerators. -/
def tP36 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 256) (nat_lit 17)
  .leaf)) (nat_lit 257) (nat_lit 2) (.node (.node .leaf (nat_lit 258) (nat_lit 2) .leaf) (nat_lit
  512) (nat_lit 17) (.node .leaf (nat_lit 513) (nat_lit 18) .leaf))) (nat_lit 4096) (nat_lit 25)
  (.node (.node (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 65536) (nat_lit 33)
  .leaf) (nat_lit 65537) (nat_lit 2) (.node .leaf (nat_lit 65538) (nat_lit 2) .leaf)) (nat_lit
  65792) (nat_lit 18) (.node (.node .leaf (nat_lit 65793) (nat_lit 3) .leaf) (nat_lit 65794)
  (nat_lit 3) (.node .leaf (nat_lit 66048) (nat_lit 18) .leaf)))) (nat_lit 66049) (nat_lit 19)
  (.node (.node (.node (.node (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 69633)
  (nat_lit 3) .leaf) (nat_lit 69634) (nat_lit 3) (.node .leaf (nat_lit 73728) (nat_lit 26) .leaf))
  (nat_lit 73729) (nat_lit 27) (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit
  131073) (nat_lit 34) (.node .leaf (nat_lit 131328) (nat_lit 34) .leaf))) (nat_lit 131329)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 131330) (nat_lit 3) .leaf) (nat_lit 131584)
  (nat_lit 18) (.node .leaf (nat_lit 131585) (nat_lit 19) .leaf)) (nat_lit 131586) (nat_lit 3)
  (.node (.node .leaf (nat_lit 131841) (nat_lit 19) .leaf) (nat_lit 135168) (nat_lit 34) (.node
  .leaf (nat_lit 135169) (nat_lit 35) .leaf))))) (nat_lit 135424) (nat_lit 34) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 135425) (nat_lit 35) .leaf) (nat_lit 135426) (nat_lit
  3) .leaf) (nat_lit 139264) (nat_lit 26) (.node .leaf (nat_lit 139265) (nat_lit 27) .leaf))
  (nat_lit 1048576) (nat_lit 41) (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf)
  (nat_lit 16777472) (nat_lit 18) (.node .leaf (nat_lit 16777728) (nat_lit 18) .leaf))) (nat_lit
  16777729) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 16843264) (nat_lit 18) .leaf)
  (nat_lit 16843265) (nat_lit 19) (.node .leaf (nat_lit 16843266) (nat_lit 3) .leaf)) (nat_lit
  16843520) (nat_lit 18) (.node (.node .leaf (nat_lit 16843521) (nat_lit 19) .leaf) (nat_lit
  16909056) (nat_lit 18) (.node .leaf (nat_lit 16909057) (nat_lit 19) .leaf)))) (nat_lit 17825792)
  (nat_lit 42) (.node (.node (.node (.node (.node .leaf (nat_lit 18874368) (nat_lit 42) .leaf)
  (nat_lit 33554432) (nat_lit 49) .leaf) (nat_lit 33554688) (nat_lit 50) (.node .leaf (nat_lit
  33554944) (nat_lit 18) .leaf)) (nat_lit 33555200) (nat_lit 18) (.node (.node .leaf (nat_lit
  33555201) (nat_lit 18) .leaf) (nat_lit 33620736) (nat_lit 18) (.node .leaf (nat_lit 33620737)
  (nat_lit 19) .leaf))) (nat_lit 34603008) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  34603264) (nat_lit 50) .leaf) (nat_lit 35651584) (nat_lit 42) (.node .leaf (nat_lit 268435456)
  (nat_lit 57) .leaf)) (nat_lit 268439552) (nat_lit 26) (.node (.node .leaf (nat_lit 268443648)
  (nat_lit 26) .leaf) (nat_lit 268443649) (nat_lit 26) (.node .leaf (nat_lit 268509184) (nat_lit
  26) .leaf)))))) (nat_lit 268509185) (nat_lit 27) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 269484032) (nat_lit 42) .leaf) (nat_lit 270532608) (nat_lit 42) .leaf)
  (nat_lit 287309824) (nat_lit 42) (.node .leaf (nat_lit 536870912) (nat_lit 57) .leaf)) (nat_lit
  536875008) (nat_lit 58) (.node (.node .leaf (nat_lit 536879104) (nat_lit 26) .leaf) (nat_lit
  537919488) (nat_lit 58) (.node .leaf (nat_lit 537923584) (nat_lit 58) .leaf))) (nat_lit
  538968064) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf)
  (nat_lit 4295032832) (nat_lit 34) (.node .leaf (nat_lit 4295098368) (nat_lit 34) .leaf))
  (nat_lit 4295098369) (nat_lit 34) (.node (.node .leaf (nat_lit 4295098624) (nat_lit 34) .leaf)
  (nat_lit 4295098625) (nat_lit 35) (.node .leaf (nat_lit 4295098626) (nat_lit 3) .leaf))))
  (nat_lit 4295102464) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit 4295102465)
  (nat_lit 35) .leaf) (nat_lit 4295102720) (nat_lit 34) .leaf) (nat_lit 4295102721) (nat_lit 35)
  (.node .leaf (nat_lit 4295102722) (nat_lit 3) .leaf)) (nat_lit 4311744512) (nat_lit 50) (.node
  (.node .leaf (nat_lit 4311810304) (nat_lit 19) .leaf) (nat_lit 4311876096) (nat_lit 19) (.node
  .leaf (nat_lit 4311876097) (nat_lit 19) .leaf))) (nat_lit 4311876098) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 4328521728) (nat_lit 50) .leaf) (nat_lit 4328521984) (nat_lit 50) (.node
  .leaf (nat_lit 4328587776) (nat_lit 19) .leaf)) (nat_lit 4328653568) (nat_lit 19) (.node (.node
  .leaf (nat_lit 4328653569) (nat_lit 19) .leaf) (nat_lit 4329570304) (nat_lit 50) (.node .leaf
  (nat_lit 4329570560) (nat_lit 50) .leaf))))) (nat_lit 4563402752) (nat_lit 58) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 4563472384) (nat_lit 27) .leaf) (nat_lit 4563542016)
  (nat_lit 27) .leaf) (nat_lit 4563542017) (nat_lit 27) (.node .leaf (nat_lit 4581228544) (nat_lit
  43) .leaf)) (nat_lit 4599054336) (nat_lit 43) (.node (.node .leaf (nat_lit 4831838208) (nat_lit
  58) .leaf) (nat_lit 4831842304) (nat_lit 58) (.node .leaf (nat_lit 4831911936) (nat_lit 27)
  .leaf))) (nat_lit 4832886784) (nat_lit 58) (.node (.node (.node .leaf (nat_lit 4832890880)
  (nat_lit 58) .leaf) (nat_lit 4850712576) (nat_lit 43) (.node .leaf (nat_lit 8590000128) (nat_lit
  66) .leaf)) (nat_lit 8590065664) (nat_lit 34) (.node (.node .leaf (nat_lit 8606711808) (nat_lit
  66) .leaf) (nat_lit 8606777344) (nat_lit 66) (.node .leaf (nat_lit 8606843136) (nat_lit 35)
  .leaf)))) (nat_lit 8623489024) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  8623554816) (nat_lit 51) .leaf) (nat_lit 8623620608) (nat_lit 19) .leaf) (nat_lit 8858370048)
  (nat_lit 66) (.node .leaf (nat_lit 8858435584) (nat_lit 66) .leaf)) (nat_lit 8858505216)
  (nat_lit 35) (.node (.node .leaf (nat_lit 8875147264) (nat_lit 66) .leaf) (nat_lit 8875212800)
  (nat_lit 66) (.node .leaf (nat_lit 8875282688) (nat_lit 35) .leaf))) (nat_lit 8892973056)
  (nat_lit 51) (.node (.node (.node .leaf (nat_lit 8893038848) (nat_lit 51) .leaf) (nat_lit
  9126805504) (nat_lit 58) (.node .leaf (nat_lit 9126875136) (nat_lit 59) .leaf)) (nat_lit
  9126944768) (nat_lit 27) (.node (.node .leaf (nat_lit 9144631296) (nat_lit 59) .leaf) (nat_lit
  9144700928) (nat_lit 59) (.node .leaf (nat_lit 9162457088) (nat_lit 43) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ36 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724781056) (nat_lit
  48) .leaf) (nat_lit 309485009821345068724846848) (nat_lit 50) (.node .leaf (nat_lit
  309485009821345068724846849) (nat_lit 51) .leaf)) (nat_lit 309485009821345068724850688) (nat_lit
  50) (.node (.node .leaf (nat_lit 309485009821345068724850689) (nat_lit 51) .leaf) (nat_lit
  309485009821345068724850944) (nat_lit 50) (.node .leaf (nat_lit 309485009821345068724850945)
  (nat_lit 51) .leaf))) (nat_lit 309485009821345068724912641) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 309485009821345068724916481) (nat_lit 51) .leaf) (nat_lit
  309485009821345068724916737) (nat_lit 51) (.node .leaf (nat_lit 309485009821345068724920577)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345068741558528) (nat_lit 50) (.node (.node .leaf
  (nat_lit 309485009821345068741624320) (nat_lit 50) .leaf) (nat_lit 309485009821345068741624321)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345068741690113) (nat_lit 51) .leaf)))) (nat_lit
  309485009821345068742606848) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068742607104) (nat_lit 50) .leaf) (nat_lit 309485009821345068758336000) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345068758401792) (nat_lit 50) .leaf)) (nat_lit
  309485009821345068758401793) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345068759384320) (nat_lit 50) .leaf) (nat_lit 309485009821345068759384576) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345068760432896) (nat_lit 50) .leaf))) (nat_lit
  309485009821345068993220608) (nat_lit 50) (.node (.node (.node .leaf (nat_lit
  309485009821345068993290240) (nat_lit 50) .leaf) (nat_lit 309485009821345068993290241) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345068994265088) (nat_lit 50) .leaf)) (nat_lit
  309485009821345068994269184) (nat_lit 50) (.node (.node .leaf (nat_lit
  309485009821345069012090880) (nat_lit 50) .leaf) (nat_lit 309485009821345073019883776) (nat_lit
  50) .leaf)))) (nat_lit 309485009821345073019883777) (nat_lit 51) (.node (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345073036591360) (nat_lit 51) .leaf) (nat_lit
  309485009821345073036657152) (nat_lit 51) (.node .leaf (nat_lit 309485009821345073036657153)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073036661248) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073036661249) (nat_lit 51) .leaf) (nat_lit 309485009821345073036661250)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073053368832) (nat_lit 51) .leaf))) (nat_lit
  309485009821345073053434624) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345073053434625) (nat_lit 51) .leaf) (nat_lit 309485009821345073054351616) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345073054417408) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073288253440) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345073288323328) (nat_lit 51) .leaf) (nat_lit 309485009821345073288323329) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073306009600) (nat_lit 51) .leaf)))) (nat_lit
  309485009821345073306079488) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345073323835648) (nat_lit 51) .leaf) (nat_lit 309485009821345073557671936) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345073557741568) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073575497728) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345077600063744) (nat_lit 51) .leaf) (nat_lit 309485009821345077617819904) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077617889792) (nat_lit 51) .leaf))) (nat_lit
  309485009821345077869481984) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345077869551872) (nat_lit 51) .leaf) (nat_lit 309485009821345077887308032) (nat_lit
  51) (.node .leaf (nat_lit 618970019642690141779268353) (nat_lit 51) .leaf)) (nat_lit
  618970019642690142030930433) (nat_lit 51) (.node (.node .leaf (nat_lit
  618970019642690142048686592) (nat_lit 51) .leaf) (nat_lit 618970019642690146612158976) (nat_lit
  51) .leaf)))))
theorem hP36 : tP36.all (stepPk (nat_lit 9838263505978427528) (nat_lit 1023) As36 tP36) = true :=
  by decide +kernel
theorem hQ36 : tQ36.all (stepQk (nat_lit 9838263505978427528) (nat_lit 143165576) (nat_lit 64)
  Et36 tP36 tQ36) = true :=
  by decide +kernel
theorem class36 : PoleClass 3 6 A36 E36 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V36 (nat_lit 64) tP36 tQ36 p l :=
  poleClass_of_checks F36 (As := As36) (nz := (nat_lit 1023)) (Es := Es36)
    (Et := Et36) (C := C36) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP36 hQ36 (by decide +kernel)
theorem codes36 : codesOk 3 6 (nat_lit 44) A36 E36 tE36 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 36. -/
def tL36 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit 1118482)
  (nat_lit 3) (.node .leaf (nat_lit 1118497) (nat_lit 2) .leaf)) (nat_lit 1118498) (nat_lit 2)
  (.node (.node .leaf (nat_lit 1118513) (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 2) (.node
  .leaf (nat_lit 1118753) (nat_lit 2) .leaf))) (nat_lit 1122577) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 1122593) (nat_lit 2) .leaf) (nat_lit 1122833) (nat_lit 2) (.node .leaf (nat_lit
  1184017) (nat_lit 1) .leaf)) (nat_lit 1184033) (nat_lit 1) (.node (.node .leaf (nat_lit 2167057)
  (nat_lit 0) .leaf) (nat_lit 2167073) (nat_lit 0) .leaf))) (nat_lit 2167313) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 2171153) (nat_lit 1) .leaf) (nat_lit 17895697) (nat_lit 3)
  (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf)) (nat_lit 17895713) (nat_lit 3) (.node (.node
  .leaf (nat_lit 17895953) (nat_lit 3) .leaf) (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit
  17900049) (nat_lit 3) .leaf))) (nat_lit 18944273) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 18944529) (nat_lit 2) .leaf) (nat_lit 18948369) (nat_lit 3) (.node .leaf (nat_lit
  34677265) (nat_lit 3) .leaf)) (nat_lit 35721489) (nat_lit 3) (.node (.node .leaf (nat_lit
  35721745) (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) .leaf))))
theorem labs36 : tL36.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V36 (nat_lit 64) tP36 tQ36 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 36 with their checks. -/
noncomputable def cert36 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 44), A36, E36, tE36, tL36, _, class36, codes36, labs36⟩

/-- The orders for the states without numerators. -/
def tP37 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) (.node .leaf (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit 257) (nat_lit 2) (.node
  (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) .leaf)) (nat_lit 768)
  (nat_lit 17) (.node (.node (.node .leaf (nat_lit 769) (nat_lit 18) .leaf) (nat_lit 4096)
  (nat_lit 25) (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf)) (nat_lit 4352) (nat_lit 18) (.node
  (.node .leaf (nat_lit 4608) (nat_lit 18) .leaf) (nat_lit 8192) (nat_lit 25) .leaf))) (nat_lit
  8448) (nat_lit 26) (.node (.node (.node (.node .leaf (nat_lit 12288) (nat_lit 25) .leaf)
  (nat_lit 65536) (nat_lit 33) (.node .leaf (nat_lit 1048576) (nat_lit 41) .leaf)) (nat_lit
  1048577) (nat_lit 2) (.node (.node .leaf (nat_lit 1052672) (nat_lit 26) .leaf) (nat_lit 1056768)
  (nat_lit 26) .leaf)) (nat_lit 1060864) (nat_lit 26) (.node (.node (.node .leaf (nat_lit 1114112)
  (nat_lit 34) .leaf) (nat_lit 2101248) (nat_lit 42) (.node .leaf (nat_lit 2105344) (nat_lit 26)
  .leaf)) (nat_lit 2109440) (nat_lit 26) (.node (.node .leaf (nat_lit 2166784) (nat_lit 42) .leaf)
  (nat_lit 16777216) (nat_lit 49) .leaf)))) (nat_lit 16777472) (nat_lit 18) (.node (.node (.node
  (.node (.node .leaf (nat_lit 16777728) (nat_lit 18) .leaf) (nat_lit 16777984) (nat_lit 18)
  (.node .leaf (nat_lit 16777985) (nat_lit 18) .leaf)) (nat_lit 16842752) (nat_lit 34) (.node
  (.node .leaf (nat_lit 33554688) (nat_lit 50) .leaf) (nat_lit 33554944) (nat_lit 18) .leaf))
  (nat_lit 33555200) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 33620224) (nat_lit 50)
  .leaf) (nat_lit 268435456) (nat_lit 57) (.node .leaf (nat_lit 268435457) (nat_lit 2) .leaf))
  (nat_lit 268435712) (nat_lit 18) (.node (.node .leaf (nat_lit 268435713) (nat_lit 3) .leaf)
  (nat_lit 268435968) (nat_lit 18) .leaf))) (nat_lit 268435969) (nat_lit 19) (.node (.node (.node
  (.node .leaf (nat_lit 268436224) (nat_lit 18) .leaf) (nat_lit 268436225) (nat_lit 19) (.node
  .leaf (nat_lit 268439552) (nat_lit 26) .leaf)) (nat_lit 268439808) (nat_lit 19) (.node (.node
  .leaf (nat_lit 268440064) (nat_lit 19) .leaf) (nat_lit 268443648) (nat_lit 26) .leaf)) (nat_lit
  268443904) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 268447744) (nat_lit 26) .leaf)
  (nat_lit 269484032) (nat_lit 42) .leaf) (nat_lit 269484033) (nat_lit 3) (.node (.node .leaf
  (nat_lit 269488128) (nat_lit 27) .leaf) (nat_lit 269492224) (nat_lit 27) .leaf))))) (nat_lit
  269496320) (nat_lit 27) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 270536704)
  (nat_lit 43) .leaf) (nat_lit 270540800) (nat_lit 27) (.node .leaf (nat_lit 270544896) (nat_lit
  27) .leaf)) (nat_lit 270602240) (nat_lit 43) (.node (.node .leaf (nat_lit 285212672) (nat_lit
  50) .leaf) (nat_lit 285212928) (nat_lit 19) .leaf)) (nat_lit 285213184) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 285213440) (nat_lit 19) .leaf) (nat_lit 285213441) (nat_lit 19)
  (.node .leaf (nat_lit 286326784) (nat_lit 35) .leaf)) (nat_lit 301990144) (nat_lit 51) (.node
  (.node .leaf (nat_lit 301990400) (nat_lit 19) .leaf) (nat_lit 301990656) (nat_lit 19) .leaf)))
  (nat_lit 302055680) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit 536871168) (nat_lit
  58) .leaf) (nat_lit 536871169) (nat_lit 59) (.node .leaf (nat_lit 536871424) (nat_lit 18)
  .leaf)) (nat_lit 536871425) (nat_lit 19) (.node (.node .leaf (nat_lit 536871680) (nat_lit 18)
  .leaf) (nat_lit 536871681) (nat_lit 19) .leaf)) (nat_lit 536875008) (nat_lit 58) (.node (.node
  (.node .leaf (nat_lit 536875264) (nat_lit 59) .leaf) (nat_lit 536875520) (nat_lit 19) (.node
  .leaf (nat_lit 536879104) (nat_lit 26) .leaf)) (nat_lit 536879360) (nat_lit 27) (.node (.node
  .leaf (nat_lit 536883200) (nat_lit 26) .leaf) (nat_lit 537919488) (nat_lit 58) .leaf))))
  (nat_lit 537919744) (nat_lit 58) (.node (.node (.node (.node (.node .leaf (nat_lit 537919745)
  (nat_lit 59) .leaf) (nat_lit 537923584) (nat_lit 59) (.node .leaf (nat_lit 537923840) (nat_lit
  59) .leaf)) (nat_lit 537927680) (nat_lit 27) (.node (.node .leaf (nat_lit 537927936) (nat_lit
  27) .leaf) (nat_lit 537931776) (nat_lit 27) .leaf)) (nat_lit 538972160) (nat_lit 43) (.node
  (.node (.node .leaf (nat_lit 538976256) (nat_lit 27) .leaf) (nat_lit 538980352) (nat_lit 27)
  (.node .leaf (nat_lit 553648128) (nat_lit 58) .leaf)) (nat_lit 553648384) (nat_lit 59) (.node
  (.node .leaf (nat_lit 553648640) (nat_lit 19) .leaf) (nat_lit 553648896) (nat_lit 19) .leaf)))
  (nat_lit 553648897) (nat_lit 19) (.node (.node (.node (.node .leaf (nat_lit 553652224) (nat_lit
  58) .leaf) (nat_lit 553652480) (nat_lit 59) (.node .leaf (nat_lit 553652736) (nat_lit 19)
  .leaf)) (nat_lit 554696704) (nat_lit 58) (.node (.node .leaf (nat_lit 554696960) (nat_lit 59)
  .leaf) (nat_lit 554700800) (nat_lit 59) .leaf)) (nat_lit 554701056) (nat_lit 59) (.node (.node
  (.node .leaf (nat_lit 555814912) (nat_lit 43) .leaf) (nat_lit 570425600) (nat_lit 51) .leaf)
  (nat_lit 570425856) (nat_lit 19) (.node (.node .leaf (nat_lit 570426112) (nat_lit 19) .leaf)
  (nat_lit 571539712) (nat_lit 51) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ37 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066795299072)
  (nat_lit 49) .leaf) (nat_lit 19342813113834066795299328) (nat_lit 49) .leaf) (nat_lit
  19342813113834066795302912) (nat_lit 49) (.node .leaf (nat_lit 19342813113834066795303168)
  (nat_lit 49) .leaf)) (nat_lit 19342813113834066795303424) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 19342813113834066795303425) (nat_lit 50) .leaf) (nat_lit
  19342813113834066795307008) (nat_lit 49) .leaf) (nat_lit 19342813113834066795307264) (nat_lit
  50) (.node .leaf (nat_lit 19342813113834066795307520) (nat_lit 50) .leaf))) (nat_lit
  19342813113834066795311104) (nat_lit 49) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834066795311360) (nat_lit 50) .leaf) (nat_lit 19342813113834066796351488) (nat_lit
  50) .leaf) (nat_lit 19342813113834066796355584) (nat_lit 50) (.node .leaf (nat_lit
  19342813113834066796359680) (nat_lit 50) .leaf)) (nat_lit 19342813113834066796417024) (nat_lit
  50) (.node (.node .leaf (nat_lit 19342813113834066812076288) (nat_lit 50) .leaf) (nat_lit
  19342813113834066812076544) (nat_lit 50) (.node .leaf (nat_lit 19342813113834066812141824)
  (nat_lit 50) .leaf)))) (nat_lit 19342813113834067063734785) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 19342813113834067063735041) (nat_lit 51) .leaf) (nat_lit
  19342813113834067063738624) (nat_lit 50) .leaf) (nat_lit 19342813113834067063738880) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067063738881) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067063739136) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  19342813113834067063739137) (nat_lit 51) .leaf) (nat_lit 19342813113834067063742720) (nat_lit
  51) .leaf) (nat_lit 19342813113834067063742976) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067063746816) (nat_lit 51) .leaf))) (nat_lit 19342813113834067064787200) (nat_lit
  51) (.node (.node (.node (.node .leaf (nat_lit 19342813113834067064787201) (nat_lit 51) .leaf)
  (nat_lit 19342813113834067064791040) (nat_lit 51) .leaf) (nat_lit 19342813113834067064791296)
  (nat_lit 51) (.node .leaf (nat_lit 19342813113834067064795136) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067064795392) (nat_lit 51) (.node (.node .leaf (nat_lit
  19342813113834067065839616) (nat_lit 51) .leaf) (nat_lit 19342813113834067065843712) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067065905152) (nat_lit 51) .leaf))))) (nat_lit
  19342813113834067080512000) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 19342813113834067080512256) (nat_lit 51) .leaf) (nat_lit 19342813113834067080512257)
  (nat_lit 51) .leaf) (nat_lit 19342813113834067080515840) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067080516096) (nat_lit 51) .leaf)) (nat_lit 19342813113834067080516352) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 19342813113834067081629952) (nat_lit 51) .leaf) (nat_lit
  19342813113834067097289216) (nat_lit 51) .leaf) (nat_lit 19342813113834067097289472) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067097354752) (nat_lit 51) .leaf))) (nat_lit
  19342813113834067332174337) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067332174593) (nat_lit 51) .leaf) (nat_lit 19342813113834067332178432) (nat_lit
  51) .leaf) (nat_lit 19342813113834067333222913) (nat_lit 51) (.node .leaf (nat_lit
  19342813113834067333226752) (nat_lit 51) .leaf)) (nat_lit 19342813113834067333227008) (nat_lit
  51) (.node (.node .leaf (nat_lit 19342813113834067333230848) (nat_lit 51) .leaf) (nat_lit
  19342813113834067334275328) (nat_lit 51) (.node .leaf (nat_lit 19342813113834067334279168)
  (nat_lit 51) .leaf)))) (nat_lit 19342813113834067334279424) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 19342813113834067348947713) (nat_lit 51) .leaf) (nat_lit
  19342813113834067348951552) (nat_lit 51) .leaf) (nat_lit 19342813113834067348951808) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067348955648) (nat_lit 51) .leaf)) (nat_lit
  19342813113834067350000128) (nat_lit 51) (.node (.node .leaf (nat_lit
  19342813113834067350003968) (nat_lit 51) .leaf) (nat_lit 19342813113834067350004224) (nat_lit
  51) (.node .leaf (nat_lit 19342813113834067351118080) (nat_lit 51) .leaf))) (nat_lit
  19342813113834067365724928) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  19342813113834067365728768) (nat_lit 51) .leaf) (nat_lit 19342813113834067365729024) (nat_lit
  51) .leaf) (nat_lit 19342813113834067366842880) (nat_lit 51) (.node .leaf (nat_lit
  38685626227668133860094464) (nat_lit 51) .leaf)) (nat_lit 38685626227668133876933120) (nat_lit
  51) (.node (.node .leaf (nat_lit 38685626227668134145303297) (nat_lit 51) .leaf) (nat_lit
  38685626227668134146421248) (nat_lit 51) (.node .leaf (nat_lit 38685626227668134162146048)
  (nat_lit 51) .leaf))))))
theorem hP37 : tP37.all (stepPk (nat_lit 614891469123651720) (nat_lit 511) As37 tP37) = true :=
  by decide +kernel
theorem hQ37 : tQ37.all (stepQk (nat_lit 614891469123651720) (nat_lit 143165576) (nat_lit 60) Et37
  tP37 tQ37) = true :=
  by decide +kernel
theorem class37 : PoleClass 3 6 A37 E37 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V37 (nat_lit 60) tP37 tQ37 p l :=
  poleClass_of_checks F37 (As := As37) (nz := (nat_lit 511)) (Es := Es37)
    (Et := Et37) (C := C37) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP37 hQ37 (by decide +kernel)
theorem codes37 : codesOk 3 6 (nat_lit 47) A37 E37 tE37 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 37. -/
def tL37 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit 1118484)
  (nat_lit 2) .leaf)) (nat_lit 1118497) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1118498)
  (nat_lit 2) .leaf) (nat_lit 1118513) (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 2) (.node
  .leaf (nat_lit 1118738) (nat_lit 2) .leaf))) (nat_lit 1122577) (nat_lit 2) (.node (.node (.node
  (.node .leaf (nat_lit 1184017) (nat_lit 1) .leaf) (nat_lit 1184033) (nat_lit 1) .leaf) (nat_lit
  2167057) (nat_lit 1) (.node .leaf (nat_lit 2167058) (nat_lit 1) .leaf)) (nat_lit 2167073)
  (nat_lit 1) (.node (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf) (nat_lit 2232609) (nat_lit
  0) (.node .leaf (nat_lit 17895697) (nat_lit 3) .leaf)))) (nat_lit 17895698) (nat_lit 3) (.node
  (.node (.node (.node (.node .leaf (nat_lit 17895699) (nat_lit 2) .leaf) (nat_lit 17895713)
  (nat_lit 3) .leaf) (nat_lit 17895729) (nat_lit 2) (.node .leaf (nat_lit 17895953) (nat_lit 3)
  .leaf)) (nat_lit 17895969) (nat_lit 2) (.node (.node .leaf (nat_lit 17961233) (nat_lit 3) .leaf)
  (nat_lit 17961249) (nat_lit 2) (.node .leaf (nat_lit 18944273) (nat_lit 3) .leaf))) (nat_lit
  18944289) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 18944305) (nat_lit 2) .leaf)
  (nat_lit 19009809) (nat_lit 1) .leaf) (nat_lit 19009825) (nat_lit 1) (.node .leaf (nat_lit
  34673169) (nat_lit 3) .leaf)) (nat_lit 34738449) (nat_lit 3) (.node (.node .leaf (nat_lit
  34738465) (nat_lit 3) .leaf) (nat_lit 35721489) (nat_lit 3) (.node .leaf (nat_lit 35787025)
  (nat_lit 3) .leaf)))))
theorem labs37 : tL37.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V37 (nat_lit 60) tP37 tQ37 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 37 with their checks. -/
noncomputable def cert37 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 47), A37, E37, tE37, tL37, _, class37, codes37, labs37⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
