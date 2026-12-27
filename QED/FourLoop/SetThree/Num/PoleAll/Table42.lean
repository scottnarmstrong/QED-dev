/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone54
public import QED.FourLoop.SetThree.Num.PoleAll.Cone55

/-!
# Classes of faces: tables of the pole orders

For the classes 87 to 88 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP87 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 16)
  (nat_lit 9) .leaf) (nat_lit 4096) (nat_lit 25) (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf))
  (nat_lit 8192) (nat_lit 25) (.node (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf)
  (nat_lit 1048576) (nat_lit 41) .leaf) (nat_lit 1048592) (nat_lit 10) (.node .leaf (nat_lit
  16777216) (nat_lit 49) .leaf))) (nat_lit 16777232) (nat_lit 10) (.node (.node (.node (.node
  .leaf (nat_lit 16781312) (nat_lit 26) .leaf) (nat_lit 16781328) (nat_lit 11) .leaf) (nat_lit
  16785408) (nat_lit 26) (.node .leaf (nat_lit 16785424) (nat_lit 27) .leaf)) (nat_lit 17825792)
  (nat_lit 42) (.node (.node .leaf (nat_lit 17825808) (nat_lit 11) .leaf) (nat_lit 4294967296)
  (nat_lit 65) (.node .leaf (nat_lit 4294971392) (nat_lit 26) .leaf)))) (nat_lit 4294975488)
  (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 1099511627776) (nat_lit 81)
  .leaf) (nat_lit 4503599627370496) (nat_lit 105) .leaf) (nat_lit 4503599628419072) (nat_lit 42)
  (.node .leaf (nat_lit 4504699138998272) (nat_lit 82) .leaf)) (nat_lit 72057594037927936)
  (nat_lit 113) (.node (.node (.node .leaf (nat_lit 72057594037932032) (nat_lit 26) .leaf)
  (nat_lit 72057594037936128) (nat_lit 26) .leaf) (nat_lit 72057594054705152) (nat_lit 50) (.node
  .leaf (nat_lit 72057594054709248) (nat_lit 27) .leaf))) (nat_lit 72057594054713344) (nat_lit 27)
  (.node (.node (.node (.node .leaf (nat_lit 72057598332895232) (nat_lit 66) .leaf) (nat_lit
  72057598332899328) (nat_lit 27) .leaf) (nat_lit 72057598332903424) (nat_lit 27) (.node .leaf
  (nat_lit 72057598349680640) (nat_lit 27) .leaf)) (nat_lit 72058693549555712) (nat_lit 82) (.node
  (.node .leaf (nat_lit 76561193665298432) (nat_lit 106) .leaf) (nat_lit 76561193683124224)
  (nat_lit 43) (.node .leaf (nat_lit 76562293176926208) (nat_lit 83) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ87 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431768211456) (nat_lit 64) .leaf) (nat_lit
  340282366920938463463374607431768211472) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463374607431768215552) (nat_lit 65) (.node .leaf (nat_lit
  340282366920938463463374607431768215568) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463374607431768219648) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431768219664) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431769260032) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463374607431769260048) (nat_lit 66) (.node .leaf (nat_lit
  340282366920938463463374607431784988672) (nat_lit 65) .leaf))) (nat_lit
  340282366920938463463374607431784988688) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431784992768) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463374607431784992784) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607431784996864) (nat_lit 66) (.node .leaf (nat_lit
  340282366920938463463374607431784996880) (nat_lit 67) .leaf)) (nat_lit
  340282366920938463463374607431786037248) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463374607431786037264) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463374607436063178752) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463374607436063182848) (nat_lit 66) (.node .leaf (nat_lit
  340282366920938463463374607436063186944) (nat_lit 66) .leaf)))) (nat_lit
  340282366920938463463374608531279839232) (nat_lit 65) (.node (.node (.node (.node (.node .leaf
  (nat_lit 340282366920938463463379111031395581952) (nat_lit 65) .leaf) (nat_lit
  340282366920938463463379111031396630528) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463379112130907209728) (nat_lit 66) (.node .leaf (nat_lit
  340282366920938463463446665025806139392) (nat_lit 65) .leaf)) (nat_lit
  340282366920938463463446665025806143488) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  340282366920938463463446665025806147584) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665025822916608) (nat_lit 66) .leaf) (nat_lit
  340282366920938463463446665025822920704) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463446665025822924800) (nat_lit 67) .leaf))) (nat_lit
  340282366920938463463446665030101106688) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  340282366920938463463446665030101110784) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665030101114880) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463446665030117892096) (nat_lit 67) (.node .leaf (nat_lit
  340282366920938463463446666125317767168) (nat_lit 66) .leaf)) (nat_lit
  340282366920938463463451168625433509888) (nat_lit 66) (.node (.node .leaf (nat_lit
  340282366920938463463451168625451335680) (nat_lit 67) .leaf) (nat_lit
  340282366920938463463451169724945137664) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926749214863536422912) (nat_lit 64) .leaf))))) (nat_lit
  680564733841876926926749214863536422928) (nat_lit 65) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 680564733841876926926749214863536427008) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926749214863536427024) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863536427025) (nat_lit 66) (.node .leaf (nat_lit
  680564733841876926926749214863536431104) (nat_lit 65) .leaf)) (nat_lit
  680564733841876926926749214863536431120) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214863537471488) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926749214863537471504) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863553204224) (nat_lit 66) (.node .leaf (nat_lit
  680564733841876926926749214863553204240) (nat_lit 67) .leaf))) (nat_lit
  680564733841876926926749214863553208320) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  680564733841876926926749214863553208336) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926749214863554252800) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926749214863554252816) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926749214867831394304) (nat_lit 66) .leaf)) (nat_lit
  680564733841876926926749214867831398400) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  680564733841876926926749215963048050688) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926749215963048054784) (nat_lit 65) .leaf) (nat_lit
  680564733841876926926753718463164841984) (nat_lit 66) (.node .leaf (nat_lit
  680564733841876926926753719562675421184) (nat_lit 66) .leaf)))) (nat_lit
  680564733841876926926821272457574350848) (nat_lit 65) (.node (.node (.node (.node (.node .leaf
  (nat_lit 680564733841876926926821272457574354944) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926821272457591132160) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821272457591136256) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926821272461869322240) (nat_lit 67) .leaf)) (nat_lit
  680564733841876926926821272461869326336) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  680564733841876926926821272461886103552) (nat_lit 67) .leaf) (nat_lit
  680564733841876926926821273557085982720) (nat_lit 66) .leaf) (nat_lit
  680564733841876926926825776057219551232) (nat_lit 67) (.node .leaf (nat_lit
  680564733841876926926825777156713349120) (nat_lit 67) .leaf))) (nat_lit
  680564733841876926926825777156713353216) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  1020847100762815390390123822295304638464) (nat_lit 65) .leaf) (nat_lit
  1020847100762815390390123822295304642560) (nat_lit 65) .leaf) (nat_lit
  1020847100762815390390123822295321419793) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390123822295322468368) (nat_lit 67) .leaf)) (nat_lit
  1020847100762815390390123822299599609856) (nat_lit 66) (.node (.node .leaf (nat_lit
  1020847100762815390390123823394816270336) (nat_lit 65) .leaf) (nat_lit
  1020847100762815390390195879893654315008) (nat_lit 67) (.node .leaf (nat_lit
  1020847100762815390390200384592794361856) (nat_lit 67) .leaf))))))
theorem hP87 : tP87.all (stepPk (nat_lit 42255020007607646716556773512) (nat_lit 65535) As87 tP87)
  = true :=
  by decide +kernel
theorem hQ87 : tQ87.all (stepQk (nat_lit 42255020007607646716556773512) (nat_lit 36650387592)
  (nat_lit 96) Et87 tP87 tQ87) = true :=
  by decide +kernel
theorem class87 : PoleClass 3 8 A87 E87 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V87
  (nat_lit 96) tP87 tQ87 p l :=
  poleClass_of_checks F87 (As := As87) (nz := (nat_lit 65535)) (Es := Es87)
    (Et := Et87) (C := C87) (mk := (nat_lit
      1754757202165042501326129287150347225885360351149197323022044868536951800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP87 hQ87 (by decide +kernel)
theorem codes87 : codesOk 3 8 (nat_lit 161) A87 E87 tE87 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 87. -/
def tL87 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  286331153) (nat_lit 0) .leaf) (nat_lit
  286331409) (nat_lit 0) .leaf) (nat_lit 286396689) (nat_lit 0) (.node (.node .leaf (nat_lit
  554766609) (nat_lit 0) .leaf) (nat_lit 4581298449) (nat_lit 1) .leaf)) (nat_lit 4581298465)
  (nat_lit 1) (.node (.node (.node .leaf (nat_lit 4581298705) (nat_lit 1) .leaf) (nat_lit
  4581302545) (nat_lit 2) .leaf) (nat_lit 4581302801) (nat_lit 2) (.node (.node .leaf (nat_lit
  4581363985) (nat_lit 1) .leaf) (nat_lit 4581364241) (nat_lit 1) .leaf))) (nat_lit 4581368081)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 4582347025) (nat_lit 0) .leaf) (nat_lit
  4582347281) (nat_lit 0) .leaf) (nat_lit 4582412561) (nat_lit 0) (.node (.node .leaf (nat_lit
  4849733905) (nat_lit 0) .leaf) (nat_lit 4849734161) (nat_lit 0) .leaf)) (nat_lit 4849738001)
  (nat_lit 1) (.node (.node (.node .leaf (nat_lit 4849799441) (nat_lit 0) .leaf) (nat_lit
  4850782481) (nat_lit 0) .leaf) (nat_lit 8876265745) (nat_lit 3) (.node (.node .leaf (nat_lit
  8876265761) (nat_lit 2) .leaf) (nat_lit 8876266001) (nat_lit 2) .leaf)))) (nat_lit 8876269841)
  (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 8876270097) (nat_lit 2) .leaf)
  (nat_lit 8876331281) (nat_lit 1) .leaf) (nat_lit 8876331537) (nat_lit 1) (.node (.node .leaf
  (nat_lit 8876335377) (nat_lit 2) .leaf) (nat_lit 8877314321) (nat_lit 1) .leaf)) (nat_lit
  8877314577) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 8877318417) (nat_lit 2) .leaf)
  (nat_lit 8877379857) (nat_lit 1) .leaf) (nat_lit 9144701201) (nat_lit 1) (.node (.node .leaf
  (nat_lit 9144701457) (nat_lit 1) .leaf) (nat_lit 9144705297) (nat_lit 2) .leaf))) (nat_lit
  9144766737) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 9145749777) (nat_lit 0)
  .leaf) (nat_lit 13172281617) (nat_lit 3) .leaf) (nat_lit 13172281873) (nat_lit 2) (.node (.node
  .leaf (nat_lit 13172285713) (nat_lit 3) .leaf) (nat_lit 13172347153) (nat_lit 1) .leaf))
  (nat_lit 13439668497) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 13439668753) (nat_lit 2)
  .leaf) (nat_lit 13439672593) (nat_lit 3) .leaf) (nat_lit 13439734033) (nat_lit 1) (.node .leaf
  (nat_lit 13440717073) (nat_lit 1) .leaf)))))
theorem labs87 : tL87.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V87 (nat_lit 96)
  tP87 tQ87 (v % 8) (decL 8 y)) = true :=
  by decide +kernel
/-- The tables of the class 87 with their checks. -/
noncomputable def cert87 : ClassCert 3 :=
  ⟨(nat_lit 8), (nat_lit 161), A87, E87, tE87, tL87, _, class87, codes87, labs87⟩

/-- The orders for the states without numerators. -/
def tP88 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1)
  (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 256) (nat_lit 17) (.node (.node .leaf
  (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 65536) (nat_lit 33) (.node .leaf (nat_lit 65792)
  (nat_lit 18) .leaf))) (nat_lit 66048) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 16777216)
  (nat_lit 49) .leaf) (nat_lit 268435456) (nat_lit 57) (.node .leaf (nat_lit 268435712) (nat_lit
  18) .leaf)) (nat_lit 268435968) (nat_lit 18) (.node (.node .leaf (nat_lit 285212672) (nat_lit
  50) .leaf) (nat_lit 68719476736) (nat_lit 73) (.node .leaf (nat_lit 281474976710656) (nat_lit
  97) .leaf)))) (nat_lit 281474993487872) (nat_lit 50) (.node (.node (.node (.node .leaf (nat_lit
  281543696187392) (nat_lit 74) .leaf) (nat_lit 4503599627370496) (nat_lit 105) (.node .leaf
  (nat_lit 4503599627370752) (nat_lit 18) .leaf)) (nat_lit 4503599627371008) (nat_lit 18) (.node
  (.node .leaf (nat_lit 4503599627436032) (nat_lit 34) .leaf) (nat_lit 4503599627436288) (nat_lit
  19) (.node .leaf (nat_lit 4503599627436544) (nat_lit 19) .leaf))) (nat_lit 4503599895805952)
  (nat_lit 58) (.node (.node (.node .leaf (nat_lit 4503599895806208) (nat_lit 19) .leaf) (nat_lit
  4503599895806464) (nat_lit 19) (.node .leaf (nat_lit 4503599895872000) (nat_lit 19) .leaf))
  (nat_lit 4503668346847232) (nat_lit 74) (.node (.node .leaf (nat_lit 4785074604081152) (nat_lit
  98) .leaf) (nat_lit 4785074889293824) (nat_lit 51) (.node .leaf (nat_lit 4785143323557888)
  (nat_lit 75) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ88 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  21267647932558653966460912964485513216)
  (nat_lit 64) .leaf) (nat_lit 21267647932558653966460912964485513472) (nat_lit 65) (.node .leaf
  (nat_lit 21267647932558653966460912964485513728) (nat_lit 65) .leaf)) (nat_lit
  21267647932558653966460912964485578752) (nat_lit 65) (.node (.node .leaf (nat_lit
  21267647932558653966460912964485579008) (nat_lit 66) .leaf) (nat_lit
  21267647932558653966460912964485579264) (nat_lit 66) .leaf)) (nat_lit
  21267647932558653966460912964502290432) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  21267647932558653966460912964753948672) (nat_lit 65) .leaf) (nat_lit
  21267647932558653966460912964753948928) (nat_lit 66) (.node .leaf (nat_lit
  21267647932558653966460912964753949184) (nat_lit 66) .leaf)) (nat_lit
  21267647932558653966460912964770725888) (nat_lit 66) (.node (.node .leaf (nat_lit
  21267647932558653966460913033204989952) (nat_lit 65) .leaf) (nat_lit
  21267647932558653966461194439462223872) (nat_lit 65) .leaf))) (nat_lit
  21267647932558653966461194439479001088) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  21267647932558653966461194508181700608) (nat_lit 66) .leaf) (nat_lit
  21267647932558653966465416564112883712) (nat_lit 65) (.node .leaf (nat_lit
  21267647932558653966465416564112883968) (nat_lit 66) .leaf)) (nat_lit
  21267647932558653966465416564112884224) (nat_lit 66) (.node (.node .leaf (nat_lit
  21267647932558653966465416564112949248) (nat_lit 66) .leaf) (nat_lit
  21267647932558653966465416564112949504) (nat_lit 67) .leaf)) (nat_lit
  21267647932558653966465416564112949760) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  21267647932558653966465416564381319168) (nat_lit 66) .leaf) (nat_lit
  21267647932558653966465416564381319424) (nat_lit 67) (.node .leaf (nat_lit
  21267647932558653966465416564381319680) (nat_lit 67) .leaf)) (nat_lit
  21267647932558653966465416564381385216) (nat_lit 67) (.node (.node .leaf (nat_lit
  21267647932558653966465416632832360448) (nat_lit 66) .leaf) (nat_lit
  21267647932558653966465698039089594368) (nat_lit 66) .leaf)))) (nat_lit
  21267647932558653966465698039374807040) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 21267647932558653966465698107809071104) (nat_lit 67) .leaf) (nat_lit
  42535295865117307932921825928971026432) (nat_lit 64) (.node .leaf (nat_lit
  42535295865117307932921825928971026688) (nat_lit 65) .leaf)) (nat_lit
  42535295865117307932921825928971026944) (nat_lit 65) (.node (.node .leaf (nat_lit
  42535295865117307932921825928971092224) (nat_lit 66) .leaf) (nat_lit
  42535295865117307932921825928971092480) (nat_lit 66) .leaf)) (nat_lit
  42535295865117307932921825929239462144) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  42535295865117307932921825929239462400) (nat_lit 66) .leaf) (nat_lit
  42535295865117307932921825929256239360) (nat_lit 66) (.node .leaf (nat_lit
  42535295865117307932921825997690503168) (nat_lit 65) .leaf)) (nat_lit
  42535295865117307932921825997690503424) (nat_lit 65) (.node (.node .leaf (nat_lit
  42535295865117307932922107403964514304) (nat_lit 66) .leaf) (nat_lit
  42535295865117307932922107472667213824) (nat_lit 66) .leaf))) (nat_lit
  42535295865117307932926329528598396928) (nat_lit 65) (.node (.node (.node (.node .leaf (nat_lit
  42535295865117307932926329528598397184) (nat_lit 66) .leaf) (nat_lit
  42535295865117307932926329528598462720) (nat_lit 67) (.node .leaf (nat_lit
  42535295865117307932926329528598462976) (nat_lit 67) .leaf)) (nat_lit
  42535295865117307932926329528866832640) (nat_lit 67) (.node (.node .leaf (nat_lit
  42535295865117307932926329528866832896) (nat_lit 67) .leaf) (nat_lit
  42535295865117307932926329528866898432) (nat_lit 67) .leaf)) (nat_lit
  42535295865117307932926329597317873920) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  42535295865117307932926611003860320512) (nat_lit 67) .leaf) (nat_lit
  42535295865117307932926611072294584320) (nat_lit 67) .leaf) (nat_lit
  42535295865117307932926611072294584576) (nat_lit 67) (.node (.node .leaf (nat_lit
  63802943797675961899387242493352411648) (nat_lit 67) .leaf) (nat_lit
  63802943797675961899387524037065376256) (nat_lit 67) .leaf)))))
theorem hP88 : tP88.all (stepPk (nat_lit 2640938750475477919784798344) (nat_lit 32767) As88 tP88)
  = true :=
  by decide +kernel
theorem hQ88 : tQ88.all (stepQk (nat_lit 2640938750475477919784798344) (nat_lit 36650387592)
  (nat_lit 92) Et88 tP88 tQ88) = true :=
  by decide +kernel
theorem class88 : PoleClass 3 8 A88 E88 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V88
  (nat_lit 92) tP88 tQ88 p l :=
  poleClass_of_checks F88 (As := As88) (nz := (nat_lit 32767)) (Es := Es88)
    (Et := Et88) (C := C88) (mk := (nat_lit
      1713630080239299317701298131982760962778672217919138010763715691930616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP88 hQ88 (by decide +kernel)
theorem codes88 : codesOk 3 8 (nat_lit 165) A88 E88 tE88 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 88. -/
def tL88 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 286331153)
  (nat_lit 0) .leaf) (nat_lit
  286331154) (nat_lit 1) .leaf) (nat_lit 286331409) (nat_lit 0) (.node .leaf (nat_lit 286396689)
  (nat_lit 0) .leaf)) (nat_lit 287379729) (nat_lit 0) (.node (.node .leaf (nat_lit 554766609)
  (nat_lit 0) .leaf) (nat_lit 4581298449) (nat_lit 1) (.node .leaf (nat_lit 4581298705) (nat_lit
  1) .leaf))) (nat_lit 4581363985) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 4582347025)
  (nat_lit 0) .leaf) (nat_lit 4849733905) (nat_lit 0) (.node .leaf (nat_lit 8876265745) (nat_lit
  3) .leaf)) (nat_lit 8877314321) (nat_lit 1) (.node (.node .leaf (nat_lit 9144701201) (nat_lit 1)
  .leaf) (nat_lit 13172281617) (nat_lit 3) (.node .leaf (nat_lit 13439668497) (nat_lit 3)
  .leaf))))
theorem labs88 : tL88.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V88 (nat_lit 92)
  tP88 tQ88 (v % 8) (decL 8 y)) = true :=
  by decide +kernel
/-- The tables of the class 88 with their checks. -/
noncomputable def cert88 : ClassCert 3 :=
  ⟨(nat_lit 8), (nat_lit 165), A88, E88, tE88, tL88, _, class88, codes88, labs88⟩

end QED.FourLoop.SetThree.Num.PoleAll
