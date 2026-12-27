/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone21

/-!
# Classes of faces: tables of the pole orders

For the classes 53 to 54 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP53 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 32)
  (nat_lit 9) .leaf)) (nat_lit 48) (nat_lit 9) (.node (.node .leaf (nat_lit 256) (nat_lit 17)
  .leaf) (nat_lit 4096) (nat_lit 25) (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf))) (nat_lit
  4112) (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 4128) (nat_lit 10) .leaf) (nat_lit
  4144) (nat_lit 10) .leaf) (nat_lit 4352) (nat_lit 18) (.node .leaf (nat_lit 4608) (nat_lit 18)
  .leaf)) (nat_lit 8192) (nat_lit 25) (.node (.node .leaf (nat_lit 8193) (nat_lit 26) .leaf)
  (nat_lit 8208) (nat_lit 26) (.node .leaf (nat_lit 8224) (nat_lit 10) .leaf)))) (nat_lit 8240)
  (nat_lit 10) (.node (.node (.node (.node (.node .leaf (nat_lit 8448) (nat_lit 26) .leaf)
  (nat_lit 8464) (nat_lit 26) .leaf) (nat_lit 8704) (nat_lit 18) (.node .leaf (nat_lit 12304)
  (nat_lit 26) .leaf)) (nat_lit 12320) (nat_lit 10) (.node (.node .leaf (nat_lit 12336) (nat_lit
  10) .leaf) (nat_lit 12560) (nat_lit 26) (.node .leaf (nat_lit 12576) (nat_lit 10) .leaf)))
  (nat_lit 12816) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf)
  (nat_lit 65537) (nat_lit 2) (.node .leaf (nat_lit 65552) (nat_lit 10) .leaf)) (nat_lit 65568)
  (nat_lit 10) (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131073) (nat_lit
  34) (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf))))) (nat_lit 1048576) (nat_lit 41) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit
  16777217) (nat_lit 2) .leaf) (nat_lit 16777232) (nat_lit 10) (.node .leaf (nat_lit 16777248)
  (nat_lit 10) .leaf)) (nat_lit 16777264) (nat_lit 10) (.node (.node .leaf (nat_lit 16781360)
  (nat_lit 10) .leaf) (nat_lit 17825792) (nat_lit 42) (.node .leaf (nat_lit 33554448) (nat_lit 50)
  .leaf))) (nat_lit 33554464) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 33554480) (nat_lit
  10) .leaf) (nat_lit 34603024) (nat_lit 50) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf))
  (nat_lit 268435712) (nat_lit 18) (.node (.node .leaf (nat_lit 268435968) (nat_lit 18) .leaf)
  (nat_lit 268440064) (nat_lit 18) (.node .leaf (nat_lit 268500992) (nat_lit 34) .leaf))))
  (nat_lit 268566528) (nat_lit 34) (.node (.node (.node (.node (.node .leaf (nat_lit 268566529)
  (nat_lit 34) .leaf) (nat_lit 269484032) (nat_lit 42) .leaf) (nat_lit 536871168) (nat_lit 58)
  (.node .leaf (nat_lit 536871424) (nat_lit 18) .leaf)) (nat_lit 536936448) (nat_lit 58) (.node
  (.node .leaf (nat_lit 536936704) (nat_lit 58) .leaf) (nat_lit 537001984) (nat_lit 34) (.node
  .leaf (nat_lit 537919488) (nat_lit 58) .leaf))) (nat_lit 4294967296) (nat_lit 65) (.node (.node
  (.node .leaf (nat_lit 4294967297) (nat_lit 2) .leaf) (nat_lit 4294967312) (nat_lit 10) (.node
  .leaf (nat_lit 4294967328) (nat_lit 10) .leaf)) (nat_lit 4294967344) (nat_lit 10) (.node (.node
  .leaf (nat_lit 4294971392) (nat_lit 26) .leaf) (nat_lit 4294971393) (nat_lit 3) (.node .leaf
  (nat_lit 4294971408) (nat_lit 11) .leaf)))))) (nat_lit 4294971424) (nat_lit 11) (.node (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 4294971440) (nat_lit 11) .leaf) (nat_lit
  4294975488) (nat_lit 26) .leaf) (nat_lit 4294975489) (nat_lit 27) (.node .leaf (nat_lit
  4294975504) (nat_lit 27) .leaf)) (nat_lit 4294975520) (nat_lit 11) (.node (.node .leaf (nat_lit
  4294975536) (nat_lit 11) .leaf) (nat_lit 4294975744) (nat_lit 26) (.node .leaf (nat_lit
  4294975760) (nat_lit 27) .leaf))) (nat_lit 4294979600) (nat_lit 27) (.node (.node (.node (.node
  .leaf (nat_lit 4294979616) (nat_lit 11) .leaf) (nat_lit 4294979632) (nat_lit 11) .leaf) (nat_lit
  4294979856) (nat_lit 27) (.node .leaf (nat_lit 4294979872) (nat_lit 11) .leaf)) (nat_lit
  4294980112) (nat_lit 19) (.node (.node .leaf (nat_lit 4295032832) (nat_lit 34) .leaf) (nat_lit
  4295032833) (nat_lit 3) (.node .leaf (nat_lit 4295032848) (nat_lit 11) .leaf)))) (nat_lit
  4295032864) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 4295098368) (nat_lit
  34) .leaf) (nat_lit 4295098369) (nat_lit 35) .leaf) (nat_lit 4295098384) (nat_lit 35) (.node
  .leaf (nat_lit 4311744512) (nat_lit 50) .leaf)) (nat_lit 4311744513) (nat_lit 3) (.node (.node
  .leaf (nat_lit 4311744528) (nat_lit 11) .leaf) (nat_lit 4311744544) (nat_lit 11) (.node .leaf
  (nat_lit 4311744560) (nat_lit 11) .leaf))) (nat_lit 4311748640) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 4311748656) (nat_lit 11) .leaf) (nat_lit 4311752752) (nat_lit 11) (.node
  .leaf (nat_lit 4328521744) (nat_lit 51) .leaf)) (nat_lit 4328521760) (nat_lit 11) (.node (.node
  .leaf (nat_lit 4328521776) (nat_lit 11) .leaf) (nat_lit 4328525872) (nat_lit 11) (.node .leaf
  (nat_lit 4329570320) (nat_lit 51) .leaf))))) (nat_lit 4563402752) (nat_lit 58) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 4563407104) (nat_lit 19) .leaf) (nat_lit 4563411456)
  (nat_lit 19) .leaf) (nat_lit 4563468288) (nat_lit 35) (.node .leaf (nat_lit 4563533824) (nat_lit
  35) .leaf)) (nat_lit 4563533825) (nat_lit 35) (.node (.node .leaf (nat_lit 4581228544) (nat_lit
  43) .leaf) (nat_lit 4831838464) (nat_lit 58) (.node .leaf (nat_lit 4831842816) (nat_lit 19)
  .leaf))) (nat_lit 4831903744) (nat_lit 59) (.node (.node (.node .leaf (nat_lit 4831904000)
  (nat_lit 59) .leaf) (nat_lit 4831969280) (nat_lit 35) (.node .leaf (nat_lit 4832886784) (nat_lit
  58) .leaf)) (nat_lit 8589934592) (nat_lit 65) (.node (.node .leaf (nat_lit 8589934608) (nat_lit
  66) .leaf) (nat_lit 8589934624) (nat_lit 10) (.node .leaf (nat_lit 8589938688) (nat_lit 66)
  .leaf)))) (nat_lit 8589938689) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit
  8589938704) (nat_lit 67) .leaf) (nat_lit 8589938720) (nat_lit 11) .leaf) (nat_lit 8589938736)
  (nat_lit 11) (.node .leaf (nat_lit 8589942784) (nat_lit 26) .leaf)) (nat_lit 8589942785)
  (nat_lit 27) (.node (.node .leaf (nat_lit 8589942800) (nat_lit 27) .leaf) (nat_lit 8589942816)
  (nat_lit 11) (.node .leaf (nat_lit 8589942832) (nat_lit 11) .leaf))) (nat_lit 8589946896)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 8589946912) (nat_lit 11) .leaf) (nat_lit
  8589946928) (nat_lit 11) (.node .leaf (nat_lit 8589947152) (nat_lit 27) .leaf)) (nat_lit
  8589947168) (nat_lit 11) (.node (.node .leaf (nat_lit 8590000128) (nat_lit 66) .leaf) (nat_lit
  8590000129) (nat_lit 67) (.node .leaf (nat_lit 8590000144) (nat_lit 67) .leaf))))))) (nat_lit
  8590000160) (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  8590004224) (nat_lit 66) .leaf) (nat_lit 8590004225) (nat_lit 67) .leaf) (nat_lit 8590004240)
  (nat_lit 67) (.node .leaf (nat_lit 8590004256) (nat_lit 11) .leaf)) (nat_lit 8590065664)
  (nat_lit 34) (.node (.node .leaf (nat_lit 8590065665) (nat_lit 35) .leaf) (nat_lit 8590065680)
  (nat_lit 35) (.node .leaf (nat_lit 8606711808) (nat_lit 66) .leaf))) (nat_lit 8606711809)
  (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit 8606711824) (nat_lit 67) .leaf) (nat_lit
  8606711840) (nat_lit 11) .leaf) (nat_lit 8606711856) (nat_lit 11) (.node .leaf (nat_lit
  8606715920) (nat_lit 67) .leaf)) (nat_lit 8606715936) (nat_lit 11) (.node (.node .leaf (nat_lit
  8606715952) (nat_lit 11) .leaf) (nat_lit 8606720032) (nat_lit 11) (.node .leaf (nat_lit
  8606720048) (nat_lit 11) .leaf)))) (nat_lit 8606724144) (nat_lit 11) (.node (.node (.node (.node
  (.node .leaf (nat_lit 8623489040) (nat_lit 51) .leaf) (nat_lit 8623489056) (nat_lit 11) .leaf)
  (nat_lit 8623489072) (nat_lit 11) (.node .leaf (nat_lit 8623493152) (nat_lit 11) .leaf))
  (nat_lit 8623493168) (nat_lit 11) (.node (.node .leaf (nat_lit 8623497264) (nat_lit 11) .leaf)
  (nat_lit 8858370048) (nat_lit 66) (.node .leaf (nat_lit 8858370064) (nat_lit 66) .leaf)))
  (nat_lit 8858374144) (nat_lit 66) (.node (.node (.node .leaf (nat_lit 8858374160) (nat_lit 67)
  .leaf) (nat_lit 8858378496) (nat_lit 27) (.node .leaf (nat_lit 8858378512) (nat_lit 27) .leaf))
  (nat_lit 8858382864) (nat_lit 19) (.node (.node .leaf (nat_lit 8858435584) (nat_lit 67) .leaf)
  (nat_lit 8858435600) (nat_lit 67) (.node .leaf (nat_lit 8858439680) (nat_lit 67) .leaf)))))
  (nat_lit 8858439696) (nat_lit 67) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  8858501120) (nat_lit 35) .leaf) (nat_lit 8858501121) (nat_lit 35) .leaf) (nat_lit 8858501136)
  (nat_lit 35) (.node .leaf (nat_lit 8875147264) (nat_lit 66) .leaf)) (nat_lit 8875147280)
  (nat_lit 67) (.node (.node .leaf (nat_lit 8875151376) (nat_lit 67) .leaf) (nat_lit 8892973072)
  (nat_lit 51) (.node .leaf (nat_lit 9126805504) (nat_lit 58) .leaf))) (nat_lit 9126809856)
  (nat_lit 59) (.node (.node (.node .leaf (nat_lit 9126814208) (nat_lit 19) .leaf) (nat_lit
  9126871040) (nat_lit 59) (.node .leaf (nat_lit 9126875392) (nat_lit 59) .leaf)) (nat_lit
  9126936576) (nat_lit 35) (.node (.node .leaf (nat_lit 9144631296) (nat_lit 59) .leaf) (nat_lit
  12884905984) (nat_lit 66) (.node .leaf (nat_lit 12884906000) (nat_lit 67) .leaf)))) (nat_lit
  12884910080) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 12884910096)
  (nat_lit 27) .leaf) (nat_lit 12884910112) (nat_lit 11) .leaf) (nat_lit 12884914192) (nat_lit 27)
  (.node .leaf (nat_lit 12884914208) (nat_lit 11) .leaf)) (nat_lit 12884914224) (nat_lit 11)
  (.node (.node .leaf (nat_lit 12884971520) (nat_lit 66) .leaf) (nat_lit 12884971536) (nat_lit 67)
  (.node .leaf (nat_lit 12884975632) (nat_lit 27) .leaf))) (nat_lit 12884975648) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 12885037072) (nat_lit 35) .leaf) (nat_lit 12901679104)
  (nat_lit 66) (.node .leaf (nat_lit 12901679120) (nat_lit 67) .leaf)) (nat_lit 12901683200)
  (nat_lit 66) (.node (.node .leaf (nat_lit 12901683216) (nat_lit 67) .leaf) (nat_lit 12901683232)
  (nat_lit 11) (.node .leaf (nat_lit 12901687312) (nat_lit 27) .leaf)))))) (nat_lit 12901687328)
  (nat_lit 11) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 12901687344)
  (nat_lit 11) .leaf) (nat_lit 12901691424) (nat_lit 11) .leaf) (nat_lit 12901691440) (nat_lit 11)
  (.node .leaf (nat_lit 12901744656) (nat_lit 67) .leaf)) (nat_lit 12901748752) (nat_lit 67)
  (.node (.node .leaf (nat_lit 12901748768) (nat_lit 11) .leaf) (nat_lit 12918456336) (nat_lit 51)
  (.node .leaf (nat_lit 12918456352) (nat_lit 11) .leaf))) (nat_lit 12918460432) (nat_lit 51)
  (.node (.node (.node .leaf (nat_lit 12918460448) (nat_lit 11) .leaf) (nat_lit 12918460464)
  (nat_lit 11) (.node .leaf (nat_lit 12918464544) (nat_lit 11) .leaf)) (nat_lit 12918464560)
  (nat_lit 11) (.node (.node .leaf (nat_lit 12918468656) (nat_lit 11) .leaf) (nat_lit 13153337344)
  (nat_lit 66) (.node .leaf (nat_lit 13153337360) (nat_lit 66) .leaf)))) (nat_lit 13153341440)
  (nat_lit 66) (.node (.node (.node (.node (.node .leaf (nat_lit 13153341456) (nat_lit 67) .leaf)
  (nat_lit 13153345536) (nat_lit 26) .leaf) (nat_lit 13153345552) (nat_lit 27) (.node .leaf
  (nat_lit 13153349904) (nat_lit 27) .leaf)) (nat_lit 13153349920) (nat_lit 11) (.node (.node
  .leaf (nat_lit 13153402880) (nat_lit 67) .leaf) (nat_lit 13153402896) (nat_lit 67) (.node .leaf
  (nat_lit 13153406976) (nat_lit 67) .leaf))) (nat_lit 13153406992) (nat_lit 67) (.node (.node
  (.node .leaf (nat_lit 13153411072) (nat_lit 27) .leaf) (nat_lit 13153411088) (nat_lit 27) (.node
  .leaf (nat_lit 13153411104) (nat_lit 11) .leaf)) (nat_lit 13153472512) (nat_lit 35) (.node
  (.node .leaf (nat_lit 13153472528) (nat_lit 35) .leaf) (nat_lit 13170114560) (nat_lit 66) (.node
  .leaf (nat_lit 13170114576) (nat_lit 67) .leaf))))) (nat_lit 13170118656) (nat_lit 66) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 13170118672) (nat_lit 67) .leaf) (nat_lit
  13170122768) (nat_lit 27) .leaf) (nat_lit 13170122784) (nat_lit 11) (.node .leaf (nat_lit
  13170127136) (nat_lit 11) .leaf)) (nat_lit 13170180096) (nat_lit 67) (.node (.node .leaf
  (nat_lit 13170180112) (nat_lit 67) .leaf) (nat_lit 13170184192) (nat_lit 67) (.node .leaf
  (nat_lit 13170184208) (nat_lit 67) .leaf))) (nat_lit 13170184224) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 13170188304) (nat_lit 27) .leaf) (nat_lit 13170188320) (nat_lit 11) (.node
  .leaf (nat_lit 13186891792) (nat_lit 51) .leaf)) (nat_lit 13186895888) (nat_lit 51) (.node
  (.node .leaf (nat_lit 13186895904) (nat_lit 11) .leaf) (nat_lit 13186900000) (nat_lit 11) (.node
  .leaf (nat_lit 13421776896) (nat_lit 58) .leaf)))) (nat_lit 13421776912) (nat_lit 59) (.node
  (.node (.node (.node (.node .leaf (nat_lit 13421781248) (nat_lit 27) .leaf) (nat_lit
  13421781264) (nat_lit 27) .leaf) (nat_lit 13421785616) (nat_lit 19) (.node .leaf (nat_lit
  13421842432) (nat_lit 59) .leaf)) (nat_lit 13421842448) (nat_lit 59) (.node (.node .leaf
  (nat_lit 13421846784) (nat_lit 27) .leaf) (nat_lit 13421846800) (nat_lit 27) (.node .leaf
  (nat_lit 13421907968) (nat_lit 35) .leaf))) (nat_lit 13421907984) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 13438554112) (nat_lit 58) .leaf) (nat_lit 13438554128) (nat_lit 59) (.node
  .leaf (nat_lit 13438558480) (nat_lit 27) .leaf)) (nat_lit 13438619648) (nat_lit 59) (.node
  (.node .leaf (nat_lit 13438619664) (nat_lit 59) .leaf) (nat_lit 13438624016) (nat_lit 27) (.node
  .leaf (nat_lit 13456379920) (nat_lit 51) .leaf))))))))
/-- The orders for the states with numerators. -/
def tQ53 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit
  309485009821345068724781056) (nat_lit 48) .leaf) (nat_lit 309485009821345068724781072) (nat_lit
  49) .leaf) (nat_lit 309485009821345068724781088) (nat_lit 49) (.node .leaf (nat_lit
  309485009821345068724781104) (nat_lit 49) .leaf)) (nat_lit 309485009821345068724785168) (nat_lit
  50) (.node (.node .leaf (nat_lit 309485009821345068724785184) (nat_lit 50) .leaf) (nat_lit
  309485009821345068724785200) (nat_lit 50) (.node .leaf (nat_lit 309485009821345068724785408)
  (nat_lit 50) .leaf))) (nat_lit 309485009821345068724785424) (nat_lit 50) (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345068724789280) (nat_lit 50) .leaf) (nat_lit
  309485009821345068724789296) (nat_lit 50) .leaf) (nat_lit 309485009821345068724789520) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345068724789536) (nat_lit 50) .leaf)) (nat_lit
  309485009821345068724789776) (nat_lit 50) (.node (.node .leaf (nat_lit
  309485009821345068724846592) (nat_lit 49) .leaf) (nat_lit 309485009821345068724846608) (nat_lit
  49) (.node .leaf (nat_lit 309485009821345068724846624) (nat_lit 50) .leaf)))) (nat_lit
  309485009821345068724846640) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724912128) (nat_lit 49) .leaf) (nat_lit 309485009821345068724912144) (nat_lit
  50) .leaf) (nat_lit 309485009821345068724912160) (nat_lit 50) (.node .leaf (nat_lit
  309485009821345068741558288) (nat_lit 50) .leaf)) (nat_lit 309485009821345068741558304) (nat_lit
  50) (.node (.node .leaf (nat_lit 309485009821345068741558320) (nat_lit 50) .leaf) (nat_lit
  309485009821345068741562416) (nat_lit 50) (.node .leaf (nat_lit 309485009821345068742606864)
  (nat_lit 50) .leaf))) (nat_lit 309485009821345068993216768) (nat_lit 50) (.node (.node (.node
  .leaf (nat_lit 309485009821345068993221120) (nat_lit 50) .leaf) (nat_lit
  309485009821345068993282048) (nat_lit 50) (.node .leaf (nat_lit 309485009821345068993282304)
  (nat_lit 50) .leaf)) (nat_lit 309485009821345068993347584) (nat_lit 50) (.node (.node .leaf
  (nat_lit 309485009821345068994265088) (nat_lit 50) .leaf) (nat_lit 309485009821345073019752464)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073019752465) (nat_lit 51) .leaf))))) (nat_lit
  309485009821345073019752480) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 309485009821345073019752496) (nat_lit 51) .leaf) (nat_lit 309485009821345073019756561)
  (nat_lit 51) .leaf) (nat_lit 309485009821345073019756576) (nat_lit 51) (.node .leaf (nat_lit
  309485009821345073019756592) (nat_lit 51) .leaf)) (nat_lit 309485009821345073019756816) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345073019756832) (nat_lit 51) .leaf) (nat_lit
  309485009821345073019760928) (nat_lit 51) (.node .leaf (nat_lit 309485009821345073019760944)
  (nat_lit 51) .leaf))) (nat_lit 309485009821345073019761184) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 309485009821345073019813889) (nat_lit 51) .leaf) (nat_lit
  309485009821345073019813904) (nat_lit 50) (.node .leaf (nat_lit 309485009821345073019813905)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073019813920) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073019813936) (nat_lit 51) .leaf) (nat_lit 309485009821345073019817985)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073019818000) (nat_lit 51) .leaf)))) (nat_lit
  309485009821345073019818001) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345073019818016) (nat_lit 51) .leaf) (nat_lit 309485009821345073019818032) (nat_lit
  51) .leaf) (nat_lit 309485009821345073019879425) (nat_lit 51) (.node .leaf (nat_lit
  309485009821345073019879440) (nat_lit 51) .leaf)) (nat_lit 309485009821345073019879441) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345073019879456) (nat_lit 51) .leaf) (nat_lit
  309485009821345073036525584) (nat_lit 51) (.node .leaf (nat_lit 309485009821345073036525585)
  (nat_lit 51) .leaf))) (nat_lit 309485009821345073036525600) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 309485009821345073036525616) (nat_lit 51) .leaf) (nat_lit
  309485009821345073036529696) (nat_lit 51) (.node .leaf (nat_lit 309485009821345073036529712)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073036533808) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073053302816) (nat_lit 51) .leaf) (nat_lit 309485009821345073053302832)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345073053306928) (nat_lit 51) .leaf))))))
  (nat_lit 309485009821345073054351392) (nat_lit 51) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345073288188176) (nat_lit 51) .leaf) (nat_lit
  309485009821345073288192528) (nat_lit 51) .leaf) (nat_lit 309485009821345073288249344) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073288249360) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073288253696) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345073288253712) (nat_lit 51) .leaf) (nat_lit 309485009821345073288314880) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073288314881) (nat_lit 51) .leaf))) (nat_lit
  309485009821345073288314896) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345073306009616) (nat_lit 51) .leaf) (nat_lit 309485009821345073556689408) (nat_lit
  51) .leaf) (nat_lit 309485009821345073556750592) (nat_lit 51) (.node .leaf (nat_lit
  309485009821345073557733632) (nat_lit 51) .leaf)) (nat_lit 309485009821345077314728224) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345077314728240) (nat_lit 51) .leaf) (nat_lit
  309485009821345077314789393) (nat_lit 51) (.node .leaf (nat_lit 309485009821345077314789408)
  (nat_lit 51) .leaf)))) (nat_lit 309485009821345077314789424) (nat_lit 51) (.node (.node (.node
  (.node (.node .leaf (nat_lit 309485009821345077314850833) (nat_lit 51) .leaf) (nat_lit
  309485009821345077314850848) (nat_lit 51) .leaf) (nat_lit 309485009821345077331501088) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077331501104) (nat_lit 51) .leaf)) (nat_lit
  309485009821345077331505456) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345077331562513) (nat_lit 51) .leaf) (nat_lit 309485009821345077331562528) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077331562544) (nat_lit 51) .leaf))) (nat_lit
  309485009821345077348274208) (nat_lit 51) (.node (.node (.node .leaf (nat_lit
  309485009821345077348274224) (nat_lit 51) .leaf) (nat_lit 309485009821345077348278320) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077583163936) (nat_lit 51) .leaf)) (nat_lit
  309485009821345077583225104) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345077583225120) (nat_lit 51) .leaf) (nat_lit 309485009821345077583286273) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077583286288) (nat_lit 51) .leaf))))) (nat_lit
  309485009821345077583286304) (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 309485009821345077599936800) (nat_lit 51) .leaf) (nat_lit 309485009821345077599997968)
  (nat_lit 51) .leaf) (nat_lit 309485009821345077599997984) (nat_lit 51) (.node .leaf (nat_lit
  309485009821345077600002336) (nat_lit 51) .leaf)) (nat_lit 309485009821345077617758240) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345077851660816) (nat_lit 51) .leaf) (nat_lit
  309485009821345077851721984) (nat_lit 51) (.node .leaf (nat_lit 309485009821345077851722000)
  (nat_lit 51) .leaf))) (nat_lit 309485009821345077869482256) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 309485009821345081894973728) (nat_lit 51) .leaf) (nat_lit
  309485009821345081894973744) (nat_lit 51) (.node .leaf (nat_lit 309485009821345081895034912)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345081911685424) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345081911746592) (nat_lit 51) .leaf) (nat_lit 309485009821345081911746608)
  (nat_lit 51) (.node .leaf (nat_lit 309485009821345082163409440) (nat_lit 51) .leaf)))) (nat_lit
  309485009821345082163470608) (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345082163470624) (nat_lit 51) .leaf) (nat_lit 309485009821345082181230880) (nat_lit
  51) .leaf) (nat_lit 618970019642690137449627680) (nat_lit 49) (.node .leaf (nat_lit
  618970019642690141744603440) (nat_lit 51) .leaf)) (nat_lit 618970019642690141744664624) (nat_lit
  51) (.node (.node .leaf (nat_lit 618970019642690141761315120) (nat_lit 51) .leaf) (nat_lit
  618970019642690141761376304) (nat_lit 51) (.node .leaf (nat_lit 618970019642690142013039136)
  (nat_lit 51) .leaf))) (nat_lit 618970019642690142013100320) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 618970019642690142030860576) (nat_lit 51) .leaf) (nat_lit
  618970019642690146324787760) (nat_lit 51) (.node .leaf (nat_lit 618970019642690146324848929)
  (nat_lit 51) .leaf)) (nat_lit 618970019642690146324848944) (nat_lit 51) (.node (.node .leaf
  (nat_lit 618970019642690146342609200) (nat_lit 51) .leaf) (nat_lit 618970019642690146594333216)
  (nat_lit 51) (.node .leaf (nat_lit 618970019642690150906081840) (nat_lit 51) .leaf)))))))
theorem hP53 : tP53.all (stepPk (nat_lit 9838263505978427528) (nat_lit 1023) As53 tP53) = true :=
  by decide +kernel
theorem hQ53 : tQ53.all (stepQk (nat_lit 9838263505978427528) (nat_lit 143165576) (nat_lit 64)
  Et53 tP53 tQ53) = true :=
  by decide +kernel
theorem class53 : PoleClass 3 6 A53 E53 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V53 (nat_lit 64) tP53 tQ53 p l :=
  poleClass_of_checks F53 (As := As53) (nz := (nat_lit 1023)) (Es := Es53)
    (Et := Et53) (C := C53) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP53 hQ53 (by decide +kernel)
theorem codes53 : codesOk 3 6 (nat_lit 58) A53 E53 tE53 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 53. -/
def tL53 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf)
  (nat_lit 1118482) (nat_lit 2) .leaf) (nat_lit 1118483) (nat_lit 2) (.node .leaf (nat_lit
  1118497) (nat_lit 2) .leaf)) (nat_lit 1118498) (nat_lit 2) (.node (.node .leaf (nat_lit 1118513)
  (nat_lit 2) .leaf) (nat_lit 1118737) (nat_lit 1) (.node .leaf (nat_lit 1118738) (nat_lit 1)
  .leaf))) (nat_lit 1118753) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 1118993) (nat_lit 1)
  .leaf) (nat_lit 1119009) (nat_lit 1) (.node .leaf (nat_lit 1122577) (nat_lit 1) .leaf)) (nat_lit
  1122578) (nat_lit 1) (.node (.node .leaf (nat_lit 1122593) (nat_lit 1) .leaf) (nat_lit 1122833)
  (nat_lit 1) (.node .leaf (nat_lit 1122849) (nat_lit 1) .leaf)))) (nat_lit 1123089) (nat_lit 1)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1126673) (nat_lit 1) .leaf) (nat_lit 1184017)
  (nat_lit 1) .leaf) (nat_lit 1184018) (nat_lit 1) (.node .leaf (nat_lit 1184033) (nat_lit 1)
  .leaf)) (nat_lit 1184273) (nat_lit 1) (.node (.node .leaf (nat_lit 1188113) (nat_lit 1) .leaf)
  (nat_lit 2167057) (nat_lit 0) (.node .leaf (nat_lit 2167058) (nat_lit 0) .leaf))) (nat_lit
  2167073) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2167313) (nat_lit 0) .leaf) (nat_lit
  2167329) (nat_lit 0) (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf)) (nat_lit 2171409)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2232593) (nat_lit 1) .leaf) (nat_lit 17895697) (nat_lit
  3) (.node .leaf (nat_lit 17895698) (nat_lit 3) .leaf))))) (nat_lit 17895713) (nat_lit 3) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 17895714) (nat_lit 2) .leaf) (nat_lit
  17895729) (nat_lit 2) .leaf) (nat_lit 17895953) (nat_lit 3) (.node .leaf (nat_lit 17895969)
  (nat_lit 2) .leaf)) (nat_lit 17896209) (nat_lit 2) (.node (.node .leaf (nat_lit 17896225)
  (nat_lit 1) .leaf) (nat_lit 17899793) (nat_lit 3) (.node .leaf (nat_lit 17899809) (nat_lit 2)
  .leaf))) (nat_lit 17900049) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 17900065) (nat_lit
  1) .leaf) (nat_lit 17900305) (nat_lit 1) (.node .leaf (nat_lit 17961233) (nat_lit 3) .leaf))
  (nat_lit 18944273) (nat_lit 3) (.node (.node .leaf (nat_lit 18944289) (nat_lit 2) .leaf)
  (nat_lit 18944529) (nat_lit 1) (.node .leaf (nat_lit 18944545) (nat_lit 1) .leaf)))) (nat_lit
  18948369) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit 18948625) (nat_lit 1)
  .leaf) (nat_lit 34672913) (nat_lit 3) .leaf) (nat_lit 34672914) (nat_lit 3) (.node .leaf
  (nat_lit 34672929) (nat_lit 3) .leaf)) (nat_lit 34673169) (nat_lit 3) (.node (.node .leaf
  (nat_lit 34673185) (nat_lit 3) .leaf) (nat_lit 34673425) (nat_lit 3) (.node .leaf (nat_lit
  34677009) (nat_lit 3) .leaf))) (nat_lit 34677025) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 34677265) (nat_lit 3) .leaf) (nat_lit 34738449) (nat_lit 3) (.node .leaf (nat_lit
  35721489) (nat_lit 3) .leaf)) (nat_lit 35721505) (nat_lit 3) (.node (.node .leaf (nat_lit
  35721745) (nat_lit 3) .leaf) (nat_lit 35725585) (nat_lit 3) (.node .leaf (nat_lit 35725841)
  (nat_lit 1) .leaf))))))
theorem labs53 : tL53.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V53 (nat_lit 64) tP53 tQ53 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 53 with their checks. -/
noncomputable def cert53 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 58), A53, E53, tE53, tL53, _, class53, codes53, labs53⟩

/-- The orders for the states without numerators. -/
def tP54 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 33) (nat_lit 10) .leaf)
  (nat_lit 48) (nat_lit 9) .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf (nat_lit 4096) (nat_lit
  25) .leaf))) (nat_lit 65536) (nat_lit 33) (.node (.node (.node (.node .leaf (nat_lit 65552)
  (nat_lit 10) .leaf) (nat_lit 65568) (nat_lit 10) .leaf) (nat_lit 65569) (nat_lit 10) (.node
  .leaf (nat_lit 65584) (nat_lit 10) .leaf)) (nat_lit 65792) (nat_lit 18) (.node (.node (.node
  .leaf (nat_lit 66048) (nat_lit 18) .leaf) (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 73728)
  (nat_lit 26) (.node .leaf (nat_lit 131088) (nat_lit 34) .leaf)))) (nat_lit 131104) (nat_lit 10)
  (.node (.node (.node (.node (.node .leaf (nat_lit 131120) (nat_lit 10) .leaf) (nat_lit 131328)
  (nat_lit 34) .leaf) (nat_lit 131344) (nat_lit 34) (.node .leaf (nat_lit 131584) (nat_lit 18)
  .leaf)) (nat_lit 135168) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 34)
  .leaf) (nat_lit 139264) (nat_lit 26) .leaf) (nat_lit 1048576) (nat_lit 41) (.node .leaf (nat_lit
  1048592) (nat_lit 10) .leaf))) (nat_lit 1048608) (nat_lit 10) (.node (.node (.node (.node .leaf
  (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit 2097168) (nat_lit 42) .leaf) (nat_lit 16777216)
  (nat_lit 49) (.node .leaf (nat_lit 16777472) (nat_lit 18) .leaf)) (nat_lit 16777728) (nat_lit
  18) (.node (.node (.node .leaf (nat_lit 16843264) (nat_lit 18) .leaf) (nat_lit 17825792)
  (nat_lit 42) .leaf) (nat_lit 18874368) (nat_lit 42) (.node .leaf (nat_lit 33554432) (nat_lit 49)
  .leaf))))) (nat_lit 33554688) (nat_lit 50) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 33554944) (nat_lit 18) .leaf) (nat_lit 34603008) (nat_lit 50) .leaf) (nat_lit 34603264)
  (nat_lit 50) (.node .leaf (nat_lit 35651584) (nat_lit 42) .leaf)) (nat_lit 268435456) (nat_lit
  57) (.node (.node (.node .leaf (nat_lit 268439552) (nat_lit 26) .leaf) (nat_lit 268443648)
  (nat_lit 26) .leaf) (nat_lit 268509184) (nat_lit 26) (.node .leaf (nat_lit 269484032) (nat_lit
  42) .leaf))) (nat_lit 270532608) (nat_lit 42) (.node (.node (.node (.node .leaf (nat_lit
  536870912) (nat_lit 57) .leaf) (nat_lit 536875008) (nat_lit 58) .leaf) (nat_lit 536879104)
  (nat_lit 26) (.node .leaf (nat_lit 537919488) (nat_lit 58) .leaf)) (nat_lit 537923584) (nat_lit
  58) (.node (.node (.node .leaf (nat_lit 538968064) (nat_lit 42) .leaf) (nat_lit 4294967296)
  (nat_lit 65) .leaf) (nat_lit 4294967312) (nat_lit 10) (.node .leaf (nat_lit 4294967313) (nat_lit
  3) .leaf)))) (nat_lit 4294967328) (nat_lit 10) (.node (.node (.node (.node (.node .leaf (nat_lit
  4294967329) (nat_lit 11) .leaf) (nat_lit 4294967344) (nat_lit 10) .leaf) (nat_lit 4295032832)
  (nat_lit 34) (.node .leaf (nat_lit 4295032848) (nat_lit 11) .leaf)) (nat_lit 4295032864)
  (nat_lit 11) (.node (.node (.node .leaf (nat_lit 4295032865) (nat_lit 11) .leaf) (nat_lit
  4295032880) (nat_lit 11) .leaf) (nat_lit 4295098384) (nat_lit 35) (.node .leaf (nat_lit
  4295098400) (nat_lit 11) .leaf))) (nat_lit 4295098416) (nat_lit 11) (.node (.node (.node (.node
  .leaf (nat_lit 4295098624) (nat_lit 34) .leaf) (nat_lit 4295098640) (nat_lit 35) .leaf) (nat_lit
  4295102464) (nat_lit 34) (.node .leaf (nat_lit 4295102480) (nat_lit 35) .leaf)) (nat_lit
  4296015872) (nat_lit 42) (.node (.node (.node .leaf (nat_lit 4296015888) (nat_lit 11) .leaf)
  (nat_lit 4296015904) (nat_lit 11) .leaf) (nat_lit 4297064448) (nat_lit 42) (.node .leaf (nat_lit
  4297064464) (nat_lit 43) .leaf)))))) (nat_lit 4311744512) (nat_lit 50) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 4311810304) (nat_lit 19) .leaf) (nat_lit 4311876096)
  (nat_lit 19) .leaf) (nat_lit 4312793088) (nat_lit 43) (.node .leaf (nat_lit 4313841664) (nat_lit
  43) .leaf)) (nat_lit 4328521728) (nat_lit 50) (.node (.node (.node .leaf (nat_lit 4328521984)
  (nat_lit 50) .leaf) (nat_lit 4328587776) (nat_lit 19) .leaf) (nat_lit 4329570304) (nat_lit 51)
  (.node .leaf (nat_lit 4329570560) (nat_lit 51) .leaf))) (nat_lit 4330618880) (nat_lit 43) (.node
  (.node (.node (.node .leaf (nat_lit 4563402752) (nat_lit 58) .leaf) (nat_lit 4563472384)
  (nat_lit 27) .leaf) (nat_lit 4563542016) (nat_lit 27) (.node .leaf (nat_lit 4564451328) (nat_lit
  43) .leaf)) (nat_lit 4565499904) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 4582277120)
  (nat_lit 43) .leaf) (nat_lit 4831838208) (nat_lit 58) .leaf) (nat_lit 4831842304) (nat_lit 58)
  (.node .leaf (nat_lit 4831911936) (nat_lit 27) .leaf)))) (nat_lit 4832886784) (nat_lit 59)
  (.node (.node (.node (.node (.node .leaf (nat_lit 4832890880) (nat_lit 59) .leaf) (nat_lit
  4833935360) (nat_lit 43) .leaf) (nat_lit 8589934608) (nat_lit 66) (.node .leaf (nat_lit
  8589934624) (nat_lit 10) .leaf)) (nat_lit 8589934640) (nat_lit 10) (.node (.node (.node .leaf
  (nat_lit 8590000128) (nat_lit 66) .leaf) (nat_lit 8590000144) (nat_lit 67) .leaf) (nat_lit
  8590000160) (nat_lit 11) (.node .leaf (nat_lit 8590000176) (nat_lit 11) .leaf))) (nat_lit
  8590065680) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 8590065696) (nat_lit 11)
  .leaf) (nat_lit 8590065712) (nat_lit 11) .leaf) (nat_lit 8590983168) (nat_lit 66) (.node .leaf
  (nat_lit 8590983184) (nat_lit 67) .leaf)) (nat_lit 8590983200) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 8591048720) (nat_lit 67) .leaf) (nat_lit 8591048736) (nat_lit 11) .leaf) (nat_lit
  8592031760) (nat_lit 43) (.node .leaf (nat_lit 8606711808) (nat_lit 66) .leaf))))) (nat_lit
  8606711824) (nat_lit 66) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 8606777344)
  (nat_lit 66) .leaf) (nat_lit 8606777360) (nat_lit 67) .leaf) (nat_lit 8606843136) (nat_lit 35)
  (.node .leaf (nat_lit 8606843152) (nat_lit 35) .leaf)) (nat_lit 8607760384) (nat_lit 67) (.node
  (.node (.node .leaf (nat_lit 8607760400) (nat_lit 67) .leaf) (nat_lit 8607825920) (nat_lit 67)
  .leaf) (nat_lit 8607825936) (nat_lit 67) (.node .leaf (nat_lit 8608808960) (nat_lit 43) .leaf)))
  (nat_lit 8608808976) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 8623489024)
  (nat_lit 50) .leaf) (nat_lit 8623554816) (nat_lit 51) .leaf) (nat_lit 8623620608) (nat_lit 19)
  (.node .leaf (nat_lit 8624537600) (nat_lit 51) .leaf)) (nat_lit 8624603392) (nat_lit 51) (.node
  (.node (.node .leaf (nat_lit 8625586176) (nat_lit 43) .leaf) (nat_lit 8858370048) (nat_lit 66)
  .leaf) (nat_lit 8858370064) (nat_lit 66) (.node .leaf (nat_lit 8858435584) (nat_lit 66)
  .leaf)))) (nat_lit 8858435600) (nat_lit 67) (.node (.node (.node (.node (.node .leaf (nat_lit
  8858505216) (nat_lit 35) .leaf) (nat_lit 8858505232) (nat_lit 35) .leaf) (nat_lit 8859418624)
  (nat_lit 67) (.node .leaf (nat_lit 8859418640) (nat_lit 67) .leaf)) (nat_lit 8859484160)
  (nat_lit 67) (.node (.node (.node .leaf (nat_lit 8859484176) (nat_lit 67) .leaf) (nat_lit
  8860467200) (nat_lit 43) .leaf) (nat_lit 8860467216) (nat_lit 43) (.node .leaf (nat_lit
  8876195840) (nat_lit 67) .leaf))) (nat_lit 8876261376) (nat_lit 67) (.node (.node (.node (.node
  .leaf (nat_lit 8877244416) (nat_lit 43) .leaf) (nat_lit 8894021632) (nat_lit 43) .leaf) (nat_lit
  9126805504) (nat_lit 58) (.node .leaf (nat_lit 9126875136) (nat_lit 59) .leaf)) (nat_lit
  9126944768) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 9127854080) (nat_lit 59) .leaf)
  (nat_lit 9127923712) (nat_lit 59) .leaf) (nat_lit 9128902656) (nat_lit 43) (.node .leaf (nat_lit
  9145679872) (nat_lit 43) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ54 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068724781056)
  (nat_lit 48) .leaf) (nat_lit 309485009821345068724781072) (nat_lit 49) (.node .leaf (nat_lit
  309485009821345068724781088) (nat_lit 49) .leaf)) (nat_lit 309485009821345068724781104) (nat_lit
  49) (.node (.node .leaf (nat_lit 309485009821345068724846608) (nat_lit 50) .leaf) (nat_lit
  309485009821345068724846624) (nat_lit 50) .leaf)) (nat_lit 309485009821345068724846640) (nat_lit
  50) (.node (.node (.node .leaf (nat_lit 309485009821345068724846848) (nat_lit 50) .leaf)
  (nat_lit 309485009821345068724846864) (nat_lit 50) (.node .leaf (nat_lit
  309485009821345068724850688) (nat_lit 50) .leaf)) (nat_lit 309485009821345068724850704) (nat_lit
  50) (.node (.node .leaf (nat_lit 309485009821345068724912176) (nat_lit 50) .leaf) (nat_lit
  309485009821345068724912416) (nat_lit 50) .leaf))) (nat_lit 309485009821345068724912656)
  (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit 309485009821345068724916256) (nat_lit
  50) .leaf) (nat_lit 309485009821345068724916496) (nat_lit 50) (.node .leaf (nat_lit
  309485009821345068724920336) (nat_lit 50) .leaf)) (nat_lit 309485009821345068725829632) (nat_lit
  49) (.node (.node .leaf (nat_lit 309485009821345068725829648) (nat_lit 49) .leaf) (nat_lit
  309485009821345068725829664) (nat_lit 50) .leaf)) (nat_lit 309485009821345068726878208) (nat_lit
  49) (.node (.node (.node .leaf (nat_lit 309485009821345068726878224) (nat_lit 50) .leaf)
  (nat_lit 309485009821345068741558528) (nat_lit 50) .leaf) (nat_lit 309485009821345068741624320)
  (nat_lit 50) (.node (.node .leaf (nat_lit 309485009821345068742606848) (nat_lit 50) .leaf)
  (nat_lit 309485009821345068742607104) (nat_lit 50) .leaf)))) (nat_lit
  309485009821345068743655424) (nat_lit 50) (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345068993220608) (nat_lit 50) .leaf) (nat_lit 309485009821345068993290240) (nat_lit
  50) (.node .leaf (nat_lit 309485009821345068994265088) (nat_lit 50) .leaf)) (nat_lit
  309485009821345068994269184) (nat_lit 50) (.node (.node .leaf (nat_lit
  309485009821345068995313664) (nat_lit 50) .leaf) (nat_lit 309485009821345073019813904) (nat_lit
  51) .leaf)) (nat_lit 309485009821345073019813920) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 309485009821345073019813921) (nat_lit 51) .leaf) (nat_lit 309485009821345073019813936)
  (nat_lit 51) .leaf) (nat_lit 309485009821345073019879472) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073019879712) (nat_lit 51) .leaf) (nat_lit 309485009821345073019883552)
  (nat_lit 51) .leaf))) (nat_lit 309485009821345073019883792) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345073019883808) (nat_lit 51) .leaf) (nat_lit
  309485009821345073020796944) (nat_lit 50) (.node .leaf (nat_lit 309485009821345073020796960)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073020796976) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073020862480) (nat_lit 51) .leaf) (nat_lit 309485009821345073020862496)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073020862512) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 309485009821345073021845520) (nat_lit 51) .leaf) (nat_lit
  309485009821345073021845536) (nat_lit 51) .leaf) (nat_lit 309485009821345073036591376) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345073036657168) (nat_lit 51) .leaf) (nat_lit
  309485009821345073037574144) (nat_lit 51) .leaf))))) (nat_lit 309485009821345073037574160)
  (nat_lit 51) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  309485009821345073037639936) (nat_lit 51) .leaf) (nat_lit 309485009821345073037639952) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345073038622720) (nat_lit 51) .leaf)) (nat_lit
  309485009821345073038622736) (nat_lit 51) (.node (.node .leaf (nat_lit
  309485009821345073054351616) (nat_lit 51) .leaf) (nat_lit 309485009821345073054417408) (nat_lit
  51) .leaf)) (nat_lit 309485009821345073055400192) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 309485009821345073288253456) (nat_lit 51) .leaf) (nat_lit 309485009821345073288323088)
  (nat_lit 51) .leaf) (nat_lit 309485009821345073289232384) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073289232400) (nat_lit 51) .leaf) (nat_lit 309485009821345073289302016)
  (nat_lit 51) .leaf))) (nat_lit 309485009821345073289302032) (nat_lit 51) (.node (.node (.node
  (.node .leaf (nat_lit 309485009821345073290280960) (nat_lit 51) .leaf) (nat_lit
  309485009821345073290280976) (nat_lit 51) (.node .leaf (nat_lit 309485009821345073307058176)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345073557671936) (nat_lit 51) (.node (.node .leaf
  (nat_lit 309485009821345073557741568) (nat_lit 51) .leaf) (nat_lit 309485009821345073558720512)
  (nat_lit 51) .leaf)) (nat_lit 309485009821345077314846768) (nat_lit 51) (.node (.node (.node
  .leaf (nat_lit 309485009821345077315829808) (nat_lit 51) .leaf) (nat_lit
  309485009821345077315895344) (nat_lit 51) .leaf) (nat_lit 309485009821345077331624224) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345077332607008) (nat_lit 51) .leaf) (nat_lit
  309485009821345077332672800) (nat_lit 51) .leaf)))) (nat_lit 309485009821345077333655584)
  (nat_lit 51) (.node (.node (.node (.node (.node .leaf (nat_lit 309485009821345077349384464)
  (nat_lit 51) .leaf) (nat_lit 309485009821345077349450256) (nat_lit 51) (.node .leaf (nat_lit
  309485009821345077350433040) (nat_lit 51) .leaf)) (nat_lit 309485009821345077583286304) (nat_lit
  51) (.node (.node .leaf (nat_lit 309485009821345077584265248) (nat_lit 51) .leaf) (nat_lit
  309485009821345077584334880) (nat_lit 51) .leaf)) (nat_lit 309485009821345077585313824) (nat_lit
  51) (.node (.node (.node .leaf (nat_lit 309485009821345077601042448) (nat_lit 51) .leaf)
  (nat_lit 309485009821345077601112336) (nat_lit 51) .leaf) (nat_lit 309485009821345077601112352)
  (nat_lit 51) (.node (.node .leaf (nat_lit 309485009821345077602091024) (nat_lit 51) .leaf)
  (nat_lit 309485009821345077618868480) (nat_lit 51) .leaf))) (nat_lit
  309485009821345077852704784) (nat_lit 51) (.node (.node (.node (.node .leaf (nat_lit
  309485009821345077852774416) (nat_lit 51) .leaf) (nat_lit 309485009821345077853753360) (nat_lit
  51) (.node .leaf (nat_lit 309485009821345077870530560) (nat_lit 51) .leaf)) (nat_lit
  618970019642690141745713456) (nat_lit 51) (.node (.node .leaf (nat_lit
  618970019642690141762490912) (nat_lit 51) .leaf) (nat_lit 618970019642690141763469600) (nat_lit
  51) .leaf)) (nat_lit 618970019642690142014152992) (nat_lit 51) (.node (.node (.node .leaf
  (nat_lit 618970019642690142015131680) (nat_lit 51) .leaf) (nat_lit 618970019642690142031909136)
  (nat_lit 51) .leaf) (nat_lit 618970019642690146326942000) (nat_lit 51) (.node (.node .leaf
  (nat_lit 618970019642690146343719456) (nat_lit 51) .leaf) (nat_lit 618970019642690146595381536)
  (nat_lit 51) .leaf))))))
theorem hP54 : tP54.all (stepPk (nat_lit 9838263505978427528) (nat_lit 1023) As54 tP54) = true :=
  by decide +kernel
theorem hQ54 : tQ54.all (stepQk (nat_lit 9838263505978427528) (nat_lit 143165576) (nat_lit 64)
  Et54 tP54 tQ54) = true :=
  by decide +kernel
theorem class54 : PoleClass 3 6 A54 E54 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V54 (nat_lit 64) tP54 tQ54 p l :=
  poleClass_of_checks F54 (As := As54) (nz := (nat_lit 1023)) (Es := Es54)
    (Et := Et54) (C := C54) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP54 hQ54 (by decide +kernel)
theorem codes54 : codesOk 3 6 (nat_lit 59) A54 E54 tE54 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 54. -/
def tL54 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1118481)
  (nat_lit 3) .leaf) (nat_lit
  1118482) (nat_lit 2) .leaf) (nat_lit 1118483) (nat_lit 2) (.node (.node .leaf (nat_lit 1118497)
  (nat_lit 2) .leaf) (nat_lit 1118498) (nat_lit 2) .leaf)) (nat_lit 1118737) (nat_lit 1) (.node
  (.node (.node .leaf (nat_lit 1118738) (nat_lit 1) .leaf) (nat_lit 1118753) (nat_lit 1) .leaf)
  (nat_lit 1118993) (nat_lit 1) (.node (.node .leaf (nat_lit 1122577) (nat_lit 2) .leaf) (nat_lit
  1122578) (nat_lit 2) .leaf))) (nat_lit 1122593) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 1122833) (nat_lit 2) .leaf) (nat_lit 1184017) (nat_lit 0) .leaf) (nat_lit 1184018)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1184033) (nat_lit 0) .leaf) (nat_lit 1184273) (nat_lit
  0) .leaf)) (nat_lit 1188113) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 1249553) (nat_lit
  0) .leaf) (nat_lit 2167057) (nat_lit 0) .leaf) (nat_lit 2167058) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2167073) (nat_lit 0) .leaf) (nat_lit 2167313) (nat_lit 0) .leaf)))) (nat_lit 2171153)
  (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf)
  (nat_lit 17895697) (nat_lit 3) .leaf) (nat_lit 17895698) (nat_lit 3) (.node (.node .leaf
  (nat_lit 17895713) (nat_lit 3) .leaf) (nat_lit 17895953) (nat_lit 3) .leaf)) (nat_lit 17895969)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 17899793) (nat_lit 3) .leaf) (nat_lit 17961233)
  (nat_lit 3) .leaf) (nat_lit 17961249) (nat_lit 2) (.node (.node .leaf (nat_lit 17961489)
  (nat_lit 1) .leaf) (nat_lit 18944273) (nat_lit 3) .leaf))) (nat_lit 18944289) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 18944529) (nat_lit 1) .leaf) (nat_lit 19009809) (nat_lit 1)
  .leaf) (nat_lit 34673169) (nat_lit 3) (.node (.node .leaf (nat_lit 34673185) (nat_lit 3) .leaf)
  (nat_lit 34738449) (nat_lit 3) .leaf)) (nat_lit 34738465) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 34738705) (nat_lit 3) .leaf) (nat_lit 35721489) (nat_lit 3) .leaf) (nat_lit 35721505)
  (nat_lit 3) (.node (.node .leaf (nat_lit 35721745) (nat_lit 3) .leaf) (nat_lit 35787025)
  (nat_lit 3) .leaf)))))
theorem labs54 : tL54.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V54 (nat_lit 64) tP54 tQ54 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 54 with their checks. -/
noncomputable def cert54 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 59), A54, E54, tE54, tL54, _, class54, codes54, labs54⟩

end QED.FourLoop.SetThree.Num.PoleAll
