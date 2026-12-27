/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone50
public import QED.FourLoop.SetThree.Num.PoleAll.Cone51
public import QED.FourLoop.SetThree.Num.PoleAll.Cone52

/-!
# Classes of faces: tables of the pole orders

For the classes 83 to 85 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP83 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 16) (nat_lit 9) (.node (.node
  .leaf (nat_lit 32) (nat_lit 9) .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf (nat_lit 257)
  (nat_lit 2) .leaf))) (nat_lit 258) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 512) (nat_lit
  17) .leaf) (nat_lit 513) (nat_lit 18) (.node .leaf (nat_lit 514) (nat_lit 2) .leaf)) (nat_lit
  4096) (nat_lit 25) (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128)
  (nat_lit 10) .leaf))) (nat_lit 4352) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit
  8192) (nat_lit 25) .leaf) (nat_lit 8208) (nat_lit 26) (.node .leaf (nat_lit 8224) (nat_lit 10)
  .leaf)) (nat_lit 1048576) (nat_lit 41) (.node (.node .leaf (nat_lit 1048577) (nat_lit 2) .leaf)
  (nat_lit 16777216) (nat_lit 49) .leaf)) (nat_lit 16777217) (nat_lit 2) (.node (.node (.node
  .leaf (nat_lit 16777218) (nat_lit 2) .leaf) (nat_lit 16777472) (nat_lit 18) (.node .leaf
  (nat_lit 16777473) (nat_lit 3) .leaf)) (nat_lit 16777474) (nat_lit 3) (.node (.node .leaf
  (nat_lit 16777728) (nat_lit 18) .leaf) (nat_lit 16777729) (nat_lit 19) .leaf)))) (nat_lit
  16777730) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 17825792) (nat_lit 42)
  .leaf) (nat_lit 17825793) (nat_lit 3) (.node .leaf (nat_lit 268435456) (nat_lit 57) .leaf))
  (nat_lit 268435472) (nat_lit 10) (.node (.node .leaf (nat_lit 4294967296) (nat_lit 65) .leaf)
  (nat_lit 4294967312) (nat_lit 10) .leaf)) (nat_lit 4294967328) (nat_lit 10) (.node (.node (.node
  .leaf (nat_lit 4294971392) (nat_lit 26) .leaf) (nat_lit 4294971408) (nat_lit 11) (.node .leaf
  (nat_lit 4294971424) (nat_lit 11) .leaf)) (nat_lit 4294975488) (nat_lit 26) (.node (.node .leaf
  (nat_lit 4294975504) (nat_lit 27) .leaf) (nat_lit 4294975520) (nat_lit 11) .leaf))) (nat_lit
  4563402752) (nat_lit 58) (.node (.node (.node (.node .leaf (nat_lit 4563402768) (nat_lit 11)
  .leaf) (nat_lit 281474976710656) (nat_lit 97) (.node .leaf (nat_lit 281474976710912) (nat_lit
  18) .leaf)) (nat_lit 281474976711168) (nat_lit 18) (.node (.node .leaf (nat_lit 281474976714752)
  (nat_lit 26) .leaf) (nat_lit 281474976715008) (nat_lit 19) .leaf)) (nat_lit 281474976718848)
  (nat_lit 26) (.node (.node (.node .leaf (nat_lit 281474993487872) (nat_lit 50) .leaf) (nat_lit
  281474993488128) (nat_lit 19) (.node .leaf (nat_lit 281474993488384) (nat_lit 19) .leaf))
  (nat_lit 281479271677952) (nat_lit 66) (.node (.node .leaf (nat_lit 281479271682048) (nat_lit
  27) .leaf) (nat_lit 281479271686144) (nat_lit 27) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ83 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280344576) (nat_lit 64) .leaf) (nat_lit
  1329227995784915872903807060280344577) (nat_lit 65) (.node .leaf (nat_lit
  1329227995784915872903807060280344578) (nat_lit 65) .leaf)) (nat_lit
  1329227995784915872903807060280344592) (nat_lit 65) (.node (.node .leaf (nat_lit
  1329227995784915872903807060280344608) (nat_lit 65) .leaf) (nat_lit
  1329227995784915872903807060280344832) (nat_lit 65) .leaf)) (nat_lit
  1329227995784915872903807060280344833) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280344834) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807060280345088) (nat_lit 65) .leaf) (nat_lit
  1329227995784915872903807060280345089) (nat_lit 66) (.node (.node .leaf (nat_lit
  1329227995784915872903807060280345090) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807060280348672) (nat_lit 65) .leaf))) (nat_lit
  1329227995784915872903807060280348688) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060280348704) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807060280348928) (nat_lit 65) (.node .leaf (nat_lit
  1329227995784915872903807060280349184) (nat_lit 66) .leaf)) (nat_lit
  1329227995784915872903807060280352768) (nat_lit 65) (.node (.node .leaf (nat_lit
  1329227995784915872903807060280352784) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807060280352800) (nat_lit 66) .leaf)) (nat_lit
  1329227995784915872903807060280353024) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060281393152) (nat_lit 65) .leaf) (nat_lit
  1329227995784915872903807060281393153) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807060297121792) (nat_lit 65) (.node (.node .leaf (nat_lit
  1329227995784915872903807060297121793) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807060297122048) (nat_lit 66) .leaf)))) (nat_lit
  1329227995784915872903807060297122049) (nat_lit 67) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1329227995784915872903807060297122050) (nat_lit 67) .leaf) (nat_lit
  1329227995784915872903807060297122304) (nat_lit 66) (.node .leaf (nat_lit
  1329227995784915872903807060297122305) (nat_lit 67) .leaf)) (nat_lit
  1329227995784915872903807060297122306) (nat_lit 67) (.node (.node .leaf (nat_lit
  1329227995784915872903807060298170368) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807060298170369) (nat_lit 67) .leaf)) (nat_lit
  1329227995784915872903807060548780032) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807060548780048) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807064575311872) (nat_lit 65) .leaf) (nat_lit
  1329227995784915872903807064575311888) (nat_lit 66) (.node (.node .leaf (nat_lit
  1329227995784915872903807064575315968) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807064575315984) (nat_lit 67) .leaf))) (nat_lit
  1329227995784915872903807064575316000) (nat_lit 67) (.node (.node (.node (.node .leaf (nat_lit
  1329227995784915872903807064575320064) (nat_lit 66) .leaf) (nat_lit
  1329227995784915872903807064575320080) (nat_lit 67) (.node .leaf (nat_lit
  1329227995784915872903807064575320096) (nat_lit 67) .leaf)) (nat_lit
  1329227995784915872903807064843747328) (nat_lit 66) (.node (.node .leaf (nat_lit
  1329227995784915872903807064843747344) (nat_lit 67) .leaf) (nat_lit
  1329227995784915872904088535257059584) (nat_lit 66) .leaf)) (nat_lit
  1329227995784915872904088535257059840) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  1329227995784915872904088535257063680) (nat_lit 67) .leaf) (nat_lit
  1329227995784915872904088535273832960) (nat_lit 67) .leaf) (nat_lit
  1329227995784915872904088535273836800) (nat_lit 67) (.node (.node .leaf (nat_lit
  1329227995784915872904088535273837056) (nat_lit 67) .leaf) (nat_lit
  1329227995784915872904088539552026880) (nat_lit 67) .leaf))))) (nat_lit
  1329227995784915872904088539552030720) (nat_lit 67) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1329227995784915872904088539552030976) (nat_lit 67) .leaf) (nat_lit
  2658455991569831745807614120560689408) (nat_lit 65) (.node .leaf (nat_lit
  2658455991569831745807614120560689409) (nat_lit 66) .leaf)) (nat_lit
  2658455991569831745807614120560689424) (nat_lit 65) (.node (.node .leaf (nat_lit
  2658455991569831745807614120560689664) (nat_lit 65) .leaf) (nat_lit
  2658455991569831745807614120560689665) (nat_lit 66) .leaf)) (nat_lit
  2658455991569831745807614120560693248) (nat_lit 65) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120560693249) (nat_lit 65) .leaf) (nat_lit
  2658455991569831745807614120560693264) (nat_lit 66) .leaf) (nat_lit
  2658455991569831745807614120560693504) (nat_lit 65) (.node (.node .leaf (nat_lit
  2658455991569831745807614120560693505) (nat_lit 66) .leaf) (nat_lit
  2658455991569831745807614120560693520) (nat_lit 66) .leaf))) (nat_lit
  2658455991569831745807614120560693521) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120560693760) (nat_lit 65) .leaf) (nat_lit
  2658455991569831745807614120560693761) (nat_lit 66) (.node .leaf (nat_lit
  2658455991569831745807614120560697344) (nat_lit 65) .leaf)) (nat_lit
  2658455991569831745807614120560697360) (nat_lit 66) (.node (.node .leaf (nat_lit
  2658455991569831745807614120560697600) (nat_lit 65) .leaf) (nat_lit
  2658455991569831745807614120560697616) (nat_lit 66) .leaf)) (nat_lit
  2658455991569831745807614120560697856) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120561741824) (nat_lit 65) .leaf) (nat_lit
  2658455991569831745807614120561741825) (nat_lit 66) .leaf) (nat_lit
  2658455991569831745807614120577466625) (nat_lit 67) (.node (.node .leaf (nat_lit
  2658455991569831745807614120577466880) (nat_lit 66) .leaf) (nat_lit
  2658455991569831745807614120577466881) (nat_lit 67) .leaf)))) (nat_lit
  2658455991569831745807614120577470720) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2658455991569831745807614120577470721) (nat_lit 67) .leaf) (nat_lit
  2658455991569831745807614120577470976) (nat_lit 66) (.node .leaf (nat_lit
  2658455991569831745807614120577470977) (nat_lit 67) .leaf)) (nat_lit
  2658455991569831745807614120577470978) (nat_lit 67) (.node (.node .leaf (nat_lit
  2658455991569831745807614120578515201) (nat_lit 67) .leaf) (nat_lit
  2658455991569831745807614120578519296) (nat_lit 66) .leaf)) (nat_lit
  2658455991569831745807614120578519297) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614120829124864) (nat_lit 65) .leaf) (nat_lit
  2658455991569831745807614120829124880) (nat_lit 66) .leaf) (nat_lit
  2658455991569831745807614124855660560) (nat_lit 67) (.node (.node .leaf (nat_lit
  2658455991569831745807614124855660800) (nat_lit 66) .leaf) (nat_lit
  2658455991569831745807614124855660816) (nat_lit 67) .leaf))) (nat_lit
  2658455991569831745807614124855664640) (nat_lit 66) (.node (.node (.node (.node .leaf (nat_lit
  2658455991569831745807614124855664656) (nat_lit 67) .leaf) (nat_lit
  2658455991569831745807614124855664896) (nat_lit 66) (.node .leaf (nat_lit
  2658455991569831745807614124855664912) (nat_lit 67) .leaf)) (nat_lit
  2658455991569831745807614124855664928) (nat_lit 67) (.node (.node .leaf (nat_lit
  2658455991569831745807614125124096016) (nat_lit 67) .leaf) (nat_lit
  2658455991569831745807614125124096256) (nat_lit 66) .leaf)) (nat_lit
  2658455991569831745807614125124096272) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  2658455991569831745807895599849153024) (nat_lit 67) .leaf) (nat_lit
  3987683987354747618711421180841042432) (nat_lit 65) .leaf) (nat_lit
  3987683987354747618711421180858868225) (nat_lit 67) (.node (.node .leaf (nat_lit
  3987683987354747618711421185152786961) (nat_lit 67) .leaf) (nat_lit
  3987683987354747618711421185404445200) (nat_lit 67) .leaf))))))
theorem hP83 : tP83.all (stepPk (nat_lit 165058671904717369986549896) (nat_lit 16383) As83 tP83) =
  true :=
  by decide +kernel
theorem hQ83 : tQ83.all (stepQk (nat_lit 165058671904717369986549896) (nat_lit 36650387592)
  (nat_lit 88) Et83 tP83 tQ83) = true :=
  by decide +kernel
theorem class83 : PoleClass 3 8 A83 E83 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V83
  (nat_lit 88) tP83 tQ83 p l :=
  poleClass_of_checks F83 (As := As83) (nz := (nat_lit 16383)) (Es := Es83)
    (Et := Et83) (C := C83) (mk := (nat_lit
      1673466875233690739942673957014415002713547087811658213636441105400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP83 hQ83 (by decide +kernel)
theorem codes83 : codesOk 3 8 (nat_lit 135) A83 E83 tE83 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 83. -/
def tL83 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  286331153) (nat_lit 0) .leaf) (nat_lit
  286331169) (nat_lit 0) .leaf) (nat_lit 303108369) (nat_lit 0) (.node (.node .leaf (nat_lit
  554766609) (nat_lit 0) .leaf) (nat_lit 4581298449) (nat_lit 1) .leaf)) (nat_lit 4581298465)
  (nat_lit 1) (.node (.node (.node .leaf (nat_lit 4581298705) (nat_lit 2) .leaf) (nat_lit
  4581302545) (nat_lit 2) .leaf) (nat_lit 4581363985) (nat_lit 2) (.node .leaf (nat_lit
  4581364001) (nat_lit 2) .leaf))) (nat_lit 4582347025) (nat_lit 2) (.node (.node (.node (.node
  .leaf (nat_lit 4582347041) (nat_lit 2) .leaf) (nat_lit 4598075665) (nat_lit 1) .leaf) (nat_lit
  4598075681) (nat_lit 1) (.node (.node .leaf (nat_lit 4598141201) (nat_lit 1) .leaf) (nat_lit
  4599124241) (nat_lit 2) .leaf)) (nat_lit 4849733905) (nat_lit 1) (.node (.node (.node .leaf
  (nat_lit 4849733921) (nat_lit 1) .leaf) (nat_lit 4849799441) (nat_lit 2) .leaf) (nat_lit
  4850782481) (nat_lit 1) (.node .leaf (nat_lit 4866511121) (nat_lit 0) .leaf)))) (nat_lit
  8876265745) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 8876265761) (nat_lit
  2) .leaf) (nat_lit 8876266001) (nat_lit 3) .leaf) (nat_lit 8876269841) (nat_lit 3) (.node (.node
  .leaf (nat_lit 8876331281) (nat_lit 3) .leaf) (nat_lit 8876331297) (nat_lit 2) .leaf)) (nat_lit
  8877314321) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 8877314337) (nat_lit 2) .leaf)
  (nat_lit 8877379857) (nat_lit 2) .leaf) (nat_lit 8893042961) (nat_lit 1) (.node .leaf (nat_lit
  8893042977) (nat_lit 1) .leaf))) (nat_lit 8893108497) (nat_lit 2) (.node (.node (.node (.node
  .leaf (nat_lit 8894091537) (nat_lit 2) .leaf) (nat_lit 9144701201) (nat_lit 1) .leaf) (nat_lit
  9144701217) (nat_lit 1) (.node (.node .leaf (nat_lit 9144766737) (nat_lit 2) .leaf) (nat_lit
  9145749777) (nat_lit 2) .leaf)) (nat_lit 9161478417) (nat_lit 1) (.node (.node (.node .leaf
  (nat_lit 13172347153) (nat_lit 3) .leaf) (nat_lit 13188075793) (nat_lit 3) .leaf) (nat_lit
  13440717073) (nat_lit 3) (.node .leaf (nat_lit 13456445713) (nat_lit 1) .leaf)))))
theorem labs83 : tL83.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V83 (nat_lit 88)
  tP83 tQ83 (v % 8) (decL 8 y)) = true :=
  by decide +kernel
/-- The tables of the class 83 with their checks. -/
noncomputable def cert83 : ClassCert 3 :=
  ⟨(nat_lit 8), (nat_lit 135), A83, E83, tE83, tL83, _, class83, codes83, labs83⟩

/-- The orders for the states without numerators. -/
def tP84 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 0) (nat_lit 0)
  .leaf) (nat_lit 1) (nat_lit 1)
  (.node .leaf (nat_lit 256) (nat_lit 17) .leaf)) (nat_lit 257) (nat_lit 2) (.node (.node .leaf
  (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097) (nat_lit 2) .leaf)) (nat_lit 4352) (nat_lit
  18) (.node (.node (.node .leaf (nat_lit 4353) (nat_lit 3) .leaf) (nat_lit 8192) (nat_lit 25)
  .leaf) (nat_lit 8193) (nat_lit 26) (.node (.node .leaf (nat_lit 8448) (nat_lit 26) .leaf)
  (nat_lit 8449) (nat_lit 27) .leaf))) (nat_lit 65536) (nat_lit 33) (.node (.node (.node (.node
  .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 268435456) (nat_lit 57) .leaf) (nat_lit
  268435712) (nat_lit 18) (.node (.node .leaf (nat_lit 268439552) (nat_lit 26) .leaf) (nat_lit
  268439808) (nat_lit 19) .leaf)) (nat_lit 268443648) (nat_lit 26) (.node (.node (.node .leaf
  (nat_lit 268443904) (nat_lit 27) .leaf) (nat_lit 268443905) (nat_lit 27) .leaf) (nat_lit
  68719476736) (nat_lit 73) (.node (.node .leaf (nat_lit 68719542272) (nat_lit 34) .leaf) (nat_lit
  68719607808) (nat_lit 34) .leaf))))
/-- The orders for the states with numerators. -/
def tQ84 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit
  21267647932558653966460912964485513216)
  (nat_lit 64) .leaf) (nat_lit 21267647932558653966460912964485513472) (nat_lit 65) .leaf)
  (nat_lit 21267647932558653966460912964485517312) (nat_lit 65) (.node (.node .leaf (nat_lit
  21267647932558653966460912964485517313) (nat_lit 66) .leaf) (nat_lit
  21267647932558653966460912964485517568) (nat_lit 66) .leaf)) (nat_lit
  21267647932558653966460912964485517569) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  21267647932558653966460912964485521408) (nat_lit 65) .leaf) (nat_lit
  21267647932558653966460912964485521409) (nat_lit 66) .leaf) (nat_lit
  21267647932558653966460912964485521665) (nat_lit 67) (.node (.node .leaf (nat_lit
  21267647932558653966460912964485578752) (nat_lit 65) .leaf) (nat_lit
  21267647932558653966460912964485582848) (nat_lit 65) .leaf))) (nat_lit
  21267647932558653966460912964485644288) (nat_lit 65) (.node (.node (.node (.node .leaf (nat_lit
  21267647932558653966460912964753952768) (nat_lit 66) .leaf) (nat_lit
  21267647932558653966460912964753953024) (nat_lit 67) .leaf) (nat_lit
  21267647932558653966460912964753956864) (nat_lit 66) (.node (.node .leaf (nat_lit
  21267647932558653966460912964753957120) (nat_lit 67) .leaf) (nat_lit
  21267647932558653966460912964753957121) (nat_lit 67) .leaf)) (nat_lit
  21267647932558653966460913033205055488) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  21267647932558653966460913033205121024) (nat_lit 66) .leaf) (nat_lit
  42535295865117307932921825928971100161) (nat_lit 66) .leaf) (nat_lit
  42535295865117307932921825928971161600) (nat_lit 65) (.node (.node .leaf (nat_lit
  42535295865117307932921825929239535873) (nat_lit 67) .leaf) (nat_lit
  42535295865117307932921825997690638336) (nat_lit 66) .leaf))))
theorem hP84 : tP84.all (stepPk (nat_lit 2640938750475477919784798344) (nat_lit 32767) As84 tP84)
  = true :=
  by decide +kernel
theorem hQ84 : tQ84.all (stepQk (nat_lit 2640938750475477919784798344) (nat_lit 36650387592)
  (nat_lit 92) Et84 tP84 tQ84) = true :=
  by decide +kernel
theorem class84 : PoleClass 3 8 A84 E84 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V84
  (nat_lit 92) tP84 tQ84 p l :=
  poleClass_of_checks F84 (As := As84) (nz := (nat_lit 32767)) (Es := Es84)
    (Et := Et84) (C := C84) (mk := (nat_lit
      1713630080239299317701298131982760962778672217919138010763715691930616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP84 hQ84 (by decide +kernel)
theorem codes84 : codesOk 3 8 (nat_lit 136) A84 E84 tE84 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 84. -/
def tL84 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 286331153) (nat_lit 0)
  .leaf) (nat_lit 286396689)
  (nat_lit 0) (.node .leaf (nat_lit 287379729) (nat_lit 2) .leaf)) (nat_lit 303108369) (nat_lit 0)
  (.node (.node .leaf (nat_lit 554766609) (nat_lit 1) .leaf) (nat_lit 4581298449) (nat_lit 1)
  (.node .leaf (nat_lit 4581363985) (nat_lit 1) .leaf))) (nat_lit 4582347025) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 4598075665) (nat_lit 1) .leaf) (nat_lit 4849733905) (nat_lit 2)
  (.node .leaf (nat_lit 8876331281) (nat_lit 2) .leaf)) (nat_lit 8877314321) (nat_lit 3) (.node
  (.node .leaf (nat_lit 8893042961) (nat_lit 1) .leaf) (nat_lit 9144701201) (nat_lit 2) .leaf)))
theorem labs84 : tL84.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V84 (nat_lit 92)
  tP84 tQ84 (v % 8) (decL 8 y)) = true :=
  by decide +kernel
/-- The tables of the class 84 with their checks. -/
noncomputable def cert84 : ClassCert 3 :=
  ⟨(nat_lit 8), (nat_lit 136), A84, E84, tE84, tL84, _, class84, codes84, labs84⟩

/-- The orders for the states without numerators. -/
def tP85 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf (nat_lit 257) (nat_lit 2) .leaf))
  (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf) (nat_lit 4352)
  (nat_lit 18) (.node .leaf (nat_lit 4353) (nat_lit 3) .leaf))) (nat_lit 8192) (nat_lit 25) (.node
  (.node (.node (.node .leaf (nat_lit 16777216) (nat_lit 49) .leaf) (nat_lit 16781312) (nat_lit
  26) .leaf) (nat_lit 16785408) (nat_lit 26) (.node .leaf (nat_lit 4294967296) (nat_lit 65)
  .leaf)) (nat_lit 68719476736) (nat_lit 73) (.node (.node .leaf (nat_lit 68719480832) (nat_lit
  26) .leaf) (nat_lit 68719484928) (nat_lit 26) (.node .leaf (nat_lit 73014444032) (nat_lit 66)
  .leaf)))) (nat_lit 17592186044416) (nat_lit 89) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1152921504606846976) (nat_lit 121) .leaf) (nat_lit 1152921508901814272) (nat_lit 66)
  .leaf) (nat_lit 1152939096792891392) (nat_lit 90) (.node .leaf (nat_lit 18446744073709551616)
  (nat_lit 129) .leaf)) (nat_lit 18446744073709555712) (nat_lit 26) (.node (.node .leaf (nat_lit
  18446744073709559808) (nat_lit 26) .leaf) (nat_lit 18446744073726328832) (nat_lit 50) (.node
  .leaf (nat_lit 18446744073726332928) (nat_lit 27) .leaf))) (nat_lit 18446744073726337024)
  (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 18446744142429028352) (nat_lit 74)
  .leaf) (nat_lit 18446744142429032448) (nat_lit 27) .leaf) (nat_lit 18446744142429036544)
  (nat_lit 27) (.node .leaf (nat_lit 18446744142445813760) (nat_lit 27) .leaf)) (nat_lit
  18446761665895596032) (nat_lit 90) (.node (.node .leaf (nat_lit 19599665578316398592) (nat_lit
  122) .leaf) (nat_lit 19599665651330842624) (nat_lit 67) (.node .leaf (nat_lit
  19599683170502443008) (nat_lit 91) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ85 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  87112285931760246646623899502532662132736) (nat_lit 64) .leaf) (nat_lit
  87112285931760246646623899502532662136832) (nat_lit 65) (.node .leaf (nat_lit
  87112285931760246646623899502532662136833) (nat_lit 66) .leaf)) (nat_lit
  87112285931760246646623899502532662137089) (nat_lit 67) (.node (.node .leaf (nat_lit
  87112285931760246646623899502532662140928) (nat_lit 65) .leaf) (nat_lit
  87112285931760246646623899502532678909952) (nat_lit 65) (.node .leaf (nat_lit
  87112285931760246646623899502532678914048) (nat_lit 66) .leaf))) (nat_lit
  87112285931760246646623899502532678918144) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  87112285931760246646623899502536957100032) (nat_lit 65) .leaf) (nat_lit
  87112285931760246646623899502601381609472) (nat_lit 65) (.node .leaf (nat_lit
  87112285931760246646623899502601381613568) (nat_lit 66) .leaf)) (nat_lit
  87112285931760246646623899502601381617664) (nat_lit 66) (.node (.node .leaf (nat_lit
  87112285931760246646623899502605676576768) (nat_lit 66) .leaf) (nat_lit
  87112285931760246646623899520124848177152) (nat_lit 65) .leaf))) (nat_lit
  87112285931760246646625052424037268979712) (nat_lit 65) (.node (.node (.node (.node .leaf
  (nat_lit 87112285931760246646625052424041563947008) (nat_lit 66) .leaf) (nat_lit
  87112285931760246646625052441629455024128) (nat_lit 66) (.node .leaf (nat_lit
  87112285931760246646642346246606371684352) (nat_lit 65) .leaf)) (nat_lit
  87112285931760246646642346246606371688448) (nat_lit 66) (.node (.node .leaf (nat_lit
  87112285931760246646642346246606371692544) (nat_lit 66) .leaf) (nat_lit
  87112285931760246646642346246606388461568) (nat_lit 66) .leaf)) (nat_lit
  87112285931760246646642346246606388465664) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  87112285931760246646642346246606388469760) (nat_lit 67) .leaf) (nat_lit
  87112285931760246646642346246675091161088) (nat_lit 66) (.node .leaf (nat_lit
  87112285931760246646642346246675091165184) (nat_lit 67) .leaf)) (nat_lit
  87112285931760246646642346246675091169280) (nat_lit 67) (.node (.node .leaf (nat_lit
  87112285931760246646642346246675107946496) (nat_lit 67) .leaf) (nat_lit
  87112285931760246646642346264198557728768) (nat_lit 66) .leaf)))) (nat_lit
  87112285931760246646643499168110978531328) (nat_lit 66) (.node (.node (.node (.node (.node .leaf
  (nat_lit 87112285931760246646643499168183992975360) (nat_lit 67) .leaf) (nat_lit
  87112285931760246646643499185703164575744) (nat_lit 67) (.node .leaf (nat_lit
  174224571863520493293247799005065324265472) (nat_lit 64) .leaf)) (nat_lit
  174224571863520493293247799005065324269568) (nat_lit 65) (.node (.node .leaf (nat_lit
  174224571863520493293247799005065324273664) (nat_lit 65) .leaf) (nat_lit
  174224571863520493293247799005065341046784) (nat_lit 66) .leaf)) (nat_lit
  174224571863520493293247799005065341050880) (nat_lit 66) (.node (.node (.node .leaf (nat_lit
  174224571863520493293247799005134043746304) (nat_lit 66) .leaf) (nat_lit
  174224571863520493293247799005134043750400) (nat_lit 66) (.node .leaf (nat_lit
  174224571863520493293247799005138338713600) (nat_lit 66) .leaf)) (nat_lit
  174224571863520493293247799022657510309888) (nat_lit 65) (.node (.node .leaf (nat_lit
  174224571863520493293247799022657510313984) (nat_lit 65) .leaf) (nat_lit
  174224571863520493293248951926574226079744) (nat_lit 66) .leaf))) (nat_lit
  174224571863520493293248951944162117156864) (nat_lit 66) (.node (.node (.node (.node .leaf
  (nat_lit 174224571863520493293266245749139033817088) (nat_lit 65) .leaf) (nat_lit
  174224571863520493293266245749139033821184) (nat_lit 66) (.node .leaf (nat_lit
  174224571863520493293266245749139050598400) (nat_lit 67) .leaf)) (nat_lit
  174224571863520493293266245749139050602496) (nat_lit 67) (.node (.node .leaf (nat_lit
  174224571863520493293266245749207753297920) (nat_lit 67) .leaf) (nat_lit
  174224571863520493293266245749207753302016) (nat_lit 67) .leaf)) (nat_lit
  174224571863520493293266245749207770079232) (nat_lit 67) (.node (.node (.node .leaf (nat_lit
  174224571863520493293266245766731219865600) (nat_lit 66) .leaf) (nat_lit
  174224571863520493293267398670716655112192) (nat_lit 67) (.node .leaf (nat_lit
  174224571863520493293267398688235826708480) (nat_lit 67) .leaf)) (nat_lit
  174224571863520493293267398688235826712576) (nat_lit 67) (.node (.node .leaf (nat_lit
  261336857795280739939890145251740432211968) (nat_lit 67) .leaf) (nat_lit
  261336857795280739939891298190841520070656) (nat_lit 67) .leaf)))))
theorem hP85 : tP85.all (stepPk (nat_lit 10817285121947557559438534019208) (nat_lit 262143) As85
  tP85) = true :=
  by decide +kernel
theorem hQ85 : tQ85.all (stepQk (nat_lit 10817285121947557559438534019208) (nat_lit 36650387592)
  (nat_lit 104) Et85 tP85 tQ85) = true :=
  by decide +kernel
theorem class85 : PoleClass 3 8 A85 E85 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V85
  (nat_lit 104) tP85 tQ85 p l :=
  poleClass_of_checks F85 (As := As85) (nz := (nat_lit 262143)) (Es := Es85)
    (Et := Et85) (C := C85) (mk := (nat_lit
      1839996288017411605870547343402962492729967615566620732185163720071002771678200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP85 hQ85 (by decide +kernel)
theorem codes85 : codesOk 3 8 (nat_lit 156) A85 E85 tE85 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 85. -/
def tL85 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 286331153) (nat_lit 0)
  .leaf) (nat_lit 286335249)
  (nat_lit 2) (.node .leaf (nat_lit 286396689) (nat_lit 1) .leaf)) (nat_lit 287379729) (nat_lit 0)
  (.node (.node .leaf (nat_lit 554766609) (nat_lit 0) .leaf) (nat_lit 4581298449) (nat_lit 1)
  (.node .leaf (nat_lit 4581302545) (nat_lit 3) .leaf))) (nat_lit 4581363985) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 4582347025) (nat_lit 0) .leaf) (nat_lit 4849733905) (nat_lit 0)
  (.node .leaf (nat_lit 8876265745) (nat_lit 3) .leaf)) (nat_lit 8877314321) (nat_lit 1) (.node
  (.node .leaf (nat_lit 9144701201) (nat_lit 1) .leaf) (nat_lit 13172281617) (nat_lit 3) (.node
  .leaf (nat_lit 13439668497) (nat_lit 3) .leaf))))
theorem labs85 : tL85.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V85 (nat_lit 104)
  tP85 tQ85 (v % 8) (decL 8 y)) = true :=
  by decide +kernel
/-- The tables of the class 85 with their checks. -/
noncomputable def cert85 : ClassCert 3 :=
  ⟨(nat_lit 8), (nat_lit 156), A85, E85, tE85, tL85, _, class85, codes85, labs85⟩

end QED.FourLoop.SetThree.Num.PoleAll
