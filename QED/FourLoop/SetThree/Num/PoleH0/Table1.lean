/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleH0.Cone1

/-!
# Classes of faces: tables of the pole orders

For the classes 0 to 4 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleH0

/-- The packed raises of the exponents. -/
def As0 : List ℕ := [(nat_lit 17891328), (nat_lit 17957120), (nat_lit 18939920), (nat_lit
  34668545)]
/-- The packed raises of all exponents. -/
def Es0 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 17891328)), ((nat_lit 0), (nat_lit 17957120)),
  ((nat_lit 0), (nat_lit
  18939920)), ((nat_lit 0), (nat_lit 34668545)), ((nat_lit 4096), (nat_lit 1114384)), ((nat_lit
  4096), (nat_lit 1180176)), ((nat_lit 4096), (nat_lit 2162976)), ((nat_lit 4096), (nat_lit
  16843009)), ((nat_lit 4096), (nat_lit 16908801)), ((nat_lit 4096), (nat_lit 17825809)),
  ((nat_lit 4096), (nat_lit 17891601)), ((nat_lit 4096), (nat_lit 18874401)), ((nat_lit 4096),
  (nat_lit 33620226)), ((nat_lit 4096), (nat_lit 34603026)), ((nat_lit 8192), (nat_lit 66065)),
  ((nat_lit 8192), (nat_lit 131857)), ((nat_lit 8192), (nat_lit 1048865)), ((nat_lit 8192),
  (nat_lit 1114657)), ((nat_lit 8192), (nat_lit 2097457)), ((nat_lit 8192), (nat_lit 16777490)),
  ((nat_lit 8192), (nat_lit 16843282)), ((nat_lit 8192), (nat_lit 17826082)), ((nat_lit 8192),
  (nat_lit 33554707)), ((nat_lit 12288), (nat_lit 546)), ((nat_lit 12288), (nat_lit 66338)),
  ((nat_lit 12288), (nat_lit 1049138)), ((nat_lit 12288), (nat_lit 16777763)), ((nat_lit 16384),
  (nat_lit 819))]
/-- The packed raises of the exponents of numerators. -/
def Et0 : List (ℕ × ℕ) := [((nat_lit 4096), (nat_lit 1114384)), ((nat_lit 4096), (nat_lit
  1180176)), ((nat_lit 4096),
  (nat_lit 2162976)), ((nat_lit 4096), (nat_lit 16843009)), ((nat_lit 4096), (nat_lit 16908801)),
  ((nat_lit 4096), (nat_lit 17825809)), ((nat_lit 4096), (nat_lit 17891601)), ((nat_lit 4096),
  (nat_lit 18874401)), ((nat_lit 4096), (nat_lit 33620226)), ((nat_lit 4096), (nat_lit 34603026)),
  ((nat_lit 8192), (nat_lit 66065)), ((nat_lit 8192), (nat_lit 131857)), ((nat_lit 8192), (nat_lit
  1048865)), ((nat_lit 8192), (nat_lit 1114657)), ((nat_lit 8192), (nat_lit 2097457)), ((nat_lit
  8192), (nat_lit 16777490)), ((nat_lit 8192), (nat_lit 16843282)), ((nat_lit 8192), (nat_lit
  17826082)), ((nat_lit 8192), (nat_lit 33554707)), ((nat_lit 12288), (nat_lit 546)), ((nat_lit
  12288), (nat_lit 66338)), ((nat_lit 12288), (nat_lit 1049138)), ((nat_lit 12288), (nat_lit
  16777763)), ((nat_lit 16384), (nat_lit 819))]
/-- The rows as pairs of natural numbers. -/
def V0 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C0 : Cols := ⟨[(nat_lit 1098438934528), (nat_lit 1125898833101824), (nat_lit
  1152921503533105153), (nat_lit
  4293917695), (nat_lit 1049601)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 65792), (nat_lit 1048592), (nat_lit 16777217), (nat_lit 0), (nat_lit 273)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 273), (nat_lit 0)]⟩
/-- The orders for the states without numerators. -/
def tP0 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3) (nat_lit 1) .leaf)) (nat_lit
  16) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit
  2) .leaf) (nat_lit 19) (nat_lit 2) (.node .leaf (nat_lit 32) (nat_lit 9) .leaf))) (nat_lit 33)
  (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 35)
  (nat_lit 2) .leaf) (nat_lit 48) (nat_lit 9) (.node .leaf (nat_lit 49) (nat_lit 10) .leaf))
  (nat_lit 50) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit
  257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) (.node .leaf (nat_lit 272) (nat_lit 10)
  .leaf)))) (nat_lit 273) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 274)
  (nat_lit 3) .leaf) (nat_lit 288) (nat_lit 10) .leaf) (nat_lit 289) (nat_lit 11) (.node .leaf
  (nat_lit 290) (nat_lit 3) .leaf)) (nat_lit 291) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  305) (nat_lit 11) .leaf) (nat_lit 306) (nat_lit 3) .leaf) (nat_lit 529) (nat_lit 19) (.node
  .leaf (nat_lit 530) (nat_lit 3) .leaf))) (nat_lit 531) (nat_lit 3) (.node (.node (.node (.node
  .leaf (nat_lit 545) (nat_lit 11) .leaf) (nat_lit 546) (nat_lit 3) .leaf) (nat_lit 547) (nat_lit
  3) (.node .leaf (nat_lit 561) (nat_lit 11) .leaf)) (nat_lit 562) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 785) (nat_lit 19) .leaf) (nat_lit 786) (nat_lit 3) .leaf) (nat_lit 801)
  (nat_lit 11) (.node .leaf (nat_lit 802) (nat_lit 3) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ0 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 1099511627827) (nat_lit 26)
  .leaf) (nat_lit 1099511628067)
  (nat_lit 27) .leaf) (nat_lit 1099511628082) (nat_lit 27) (.node .leaf (nat_lit 1099511628595)
  (nat_lit 27) .leaf))
theorem hP0 : tP0.all (stepPk (nat_lit 143165576) (nat_lit 15) As0 tP0) = true := by decide +kernel
theorem hQ0 : tQ0.all (stepQk (nat_lit 143165576) (nat_lit 34952) (nat_lit 28) Et0 tP0 tQ0) = true
  :=
  by decide +kernel
theorem class0 : PoleClass 3 3 A0 E0 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V0 (nat_lit 28) tP0 tQ0 p l :=
  poleClass_of_checks F0 (As := As0) (nz := (nat_lit 15)) (Es := Es0)
    (Et := Et0) (C := C0) (mk := (nat_lit 1172513281181710541816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP0 hQ0 (by decide +kernel)
theorem codes0 : codesOk 3 3 (nat_lit 4) A0 E0 tE0 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 0. -/
def tL0 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 273) (nat_lit 3) .leaf)
  (nat_lit 274) (nat_lit 3)
  (.node .leaf (nat_lit 275) (nat_lit 2) .leaf)) (nat_lit 276) (nat_lit 2) (.node (.node .leaf
  (nat_lit 289) (nat_lit 3) .leaf) (nat_lit 290) (nat_lit 3) .leaf)) (nat_lit 291) (nat_lit 2)
  (.node (.node (.node .leaf (nat_lit 531) (nat_lit 2) .leaf) (nat_lit 546) (nat_lit 3) (.node
  .leaf (nat_lit 4369) (nat_lit 3) .leaf)) (nat_lit 4372) (nat_lit 2) (.node (.node .leaf (nat_lit
  4387) (nat_lit 3) .leaf) (nat_lit 4627) (nat_lit 3) .leaf)))
theorem labs0 : tL0.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2)] [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V0 (nat_lit 28) tP0 tQ0 (v % 8) (decL 3 y)) = true :=
  by decide +kernel

/-- The packed raises of the exponents. -/
def As1 : List ℕ := [(nat_lit 286261248), (nat_lit 287310080), (nat_lit 285278208), (nat_lit
  286327040), (nat_lit
  285344000), (nat_lit 303038480), (nat_lit 302055440), (nat_lit 554696705), (nat_lit 553713665)]
/-- The packed raises of all exponents. -/
def Es1 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 286261248)), ((nat_lit 0), (nat_lit 287310080)),
  ((nat_lit 0), (nat_lit
  285278208)), ((nat_lit 0), (nat_lit 286327040)), ((nat_lit 0), (nat_lit 285344000)), ((nat_lit
  0), (nat_lit 303038480)), ((nat_lit 0), (nat_lit 302055440)), ((nat_lit 0), (nat_lit
  554696705)), ((nat_lit 0), (nat_lit 553713665)), ((nat_lit 65536), (nat_lit 17826064)),
  ((nat_lit 65536), (nat_lit 18874896)), ((nat_lit 65536), (nat_lit 16843024)), ((nat_lit 65536),
  (nat_lit 17891856)), ((nat_lit 65536), (nat_lit 16908816)), ((nat_lit 65536), (nat_lit
  34603296)), ((nat_lit 65536), (nat_lit 33620256)), ((nat_lit 65536), (nat_lit 269484289)),
  ((nat_lit 65536), (nat_lit 270533121)), ((nat_lit 65536), (nat_lit 268501249)), ((nat_lit
  65536), (nat_lit 269550081)), ((nat_lit 65536), (nat_lit 268567041)), ((nat_lit 65536), (nat_lit
  285212689)), ((nat_lit 65536), (nat_lit 286261521)), ((nat_lit 65536), (nat_lit 285278481)),
  ((nat_lit 65536), (nat_lit 301989921)), ((nat_lit 65536), (nat_lit 537919746)), ((nat_lit
  65536), (nat_lit 536936706)), ((nat_lit 65536), (nat_lit 553648146)), ((nat_lit 131072),
  (nat_lit 1049105)), ((nat_lit 131072), (nat_lit 2097937)), ((nat_lit 131072), (nat_lit 66065)),
  ((nat_lit 131072), (nat_lit 1114897)), ((nat_lit 131072), (nat_lit 131857)), ((nat_lit 131072),
  (nat_lit 16777505)), ((nat_lit 131072), (nat_lit 17826337)), ((nat_lit 131072), (nat_lit
  16843297)), ((nat_lit 131072), (nat_lit 33554737)), ((nat_lit 131072), (nat_lit 268435730)),
  ((nat_lit 131072), (nat_lit 269484562)), ((nat_lit 131072), (nat_lit 268501522)), ((nat_lit
  131072), (nat_lit 285212962)), ((nat_lit 131072), (nat_lit 536871187)), ((nat_lit 196608),
  (nat_lit 546)), ((nat_lit 196608), (nat_lit 1049378))]
/-- The packed raises of the exponents of numerators. -/
def Et1 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 17826064)), ((nat_lit 65536), (nat_lit
  18874896)), ((nat_lit 65536),
  (nat_lit 16843024)), ((nat_lit 65536), (nat_lit 17891856)), ((nat_lit 65536), (nat_lit
  16908816)), ((nat_lit 65536), (nat_lit 34603296)), ((nat_lit 65536), (nat_lit 33620256)),
  ((nat_lit 65536), (nat_lit 269484289)), ((nat_lit 65536), (nat_lit 270533121)), ((nat_lit
  65536), (nat_lit 268501249)), ((nat_lit 65536), (nat_lit 269550081)), ((nat_lit 65536), (nat_lit
  268567041)), ((nat_lit 65536), (nat_lit 285212689)), ((nat_lit 65536), (nat_lit 286261521)),
  ((nat_lit 65536), (nat_lit 285278481)), ((nat_lit 65536), (nat_lit 301989921)), ((nat_lit
  65536), (nat_lit 537919746)), ((nat_lit 65536), (nat_lit 536936706)), ((nat_lit 65536), (nat_lit
  553648146)), ((nat_lit 131072), (nat_lit 1049105)), ((nat_lit 131072), (nat_lit 2097937)),
  ((nat_lit 131072), (nat_lit 66065)), ((nat_lit 131072), (nat_lit 1114897)), ((nat_lit 131072),
  (nat_lit 131857)), ((nat_lit 131072), (nat_lit 16777505)), ((nat_lit 131072), (nat_lit
  17826337)), ((nat_lit 131072), (nat_lit 16843297)), ((nat_lit 131072), (nat_lit 33554737)),
  ((nat_lit 131072), (nat_lit 268435730)), ((nat_lit 131072), (nat_lit 269484562)), ((nat_lit
  131072), (nat_lit 268501522)), ((nat_lit 131072), (nat_lit 285212962)), ((nat_lit 131072),
  (nat_lit 536871187)), ((nat_lit 196608), (nat_lit 546)), ((nat_lit 196608), (nat_lit 1049378))]
/-- The rows as pairs of natural numbers. -/
def V1 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C1 : Cols := ⟨[(nat_lit 1125898834149376), (nat_lit 1098438934528), (nat_lit
  1152921503533106176), (nat_lit
  1180591620716337561601), (nat_lit 4293917695), (nat_lit 1049601)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1048832), (nat_lit 65792),
  (nat_lit 16777232), (nat_lit 268435457), (nat_lit 0), (nat_lit 273)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 273), (nat_lit 0)]⟩
/-- The orders for the states without numerators. -/
def tP1 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3) (nat_lit 1) .leaf)) (nat_lit
  16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit 2)
  (.node .leaf (nat_lit 19) (nat_lit 2) .leaf))) (nat_lit 32) (nat_lit 9) (.node (.node (.node
  .leaf (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 34) (nat_lit 2) (.node .leaf (nat_lit 35)
  (nat_lit 2) .leaf)) (nat_lit 48) (nat_lit 9) (.node (.node .leaf (nat_lit 49) (nat_lit 10)
  .leaf) (nat_lit 50) (nat_lit 2) (.node .leaf (nat_lit 256) (nat_lit 17) .leaf)))) (nat_lit 257)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 258) (nat_lit 2) .leaf) (nat_lit 272)
  (nat_lit 10) (.node .leaf (nat_lit 273) (nat_lit 3) .leaf)) (nat_lit 274) (nat_lit 3) (.node
  (.node .leaf (nat_lit 275) (nat_lit 3) .leaf) (nat_lit 288) (nat_lit 10) (.node .leaf (nat_lit
  289) (nat_lit 11) .leaf))) (nat_lit 290) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 291)
  (nat_lit 3) .leaf) (nat_lit 305) (nat_lit 11) (.node .leaf (nat_lit 306) (nat_lit 3) .leaf))
  (nat_lit 529) (nat_lit 19) (.node (.node .leaf (nat_lit 530) (nat_lit 3) .leaf) (nat_lit 545)
  (nat_lit 11) (.node .leaf (nat_lit 546) (nat_lit 3) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ1 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 281474976710691) (nat_lit 34)
  .leaf) (nat_lit
  281474976710706) (nat_lit 34) (.node .leaf (nat_lit 281474976710946) (nat_lit 35) .leaf))
  (nat_lit 281474976710947) (nat_lit 35) (.node (.node .leaf (nat_lit 281474976710962) (nat_lit
  35) .leaf) (nat_lit 281474976710963) (nat_lit 35) (.node .leaf (nat_lit 281474976711219)
  (nat_lit 35) .leaf)))
theorem hP1 : tP1.all (stepPk (nat_lit 2290649224) (nat_lit 15) As1 tP1) = true :=
  by decide +kernel
theorem hQ1 : tQ1.all (stepQk (nat_lit 2290649224) (nat_lit 559240) (nat_lit 32) Et1 tP1 tQ1) =
  true :=
  by decide +kernel
theorem class1 : PoleClass 3 4 A1 E1 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V1 (nat_lit 32)
  tP1 tQ1 p l :=
  poleClass_of_checks F1 (As := As1) (nz := (nat_lit 15)) (Es := Es1)
    (Et := Et1) (C := C1) (mk := (nat_lit 1200653599930071594820600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP1 hQ1 (by decide +kernel)
theorem codes1 : codesOk 3 4 (nat_lit 9) A1 E1 tE1 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 1. -/
def tL1 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 4369) (nat_lit 3)
  .leaf) (nat_lit 4370)
  (nat_lit 2) .leaf) (nat_lit 4371) (nat_lit 2) (.node (.node .leaf (nat_lit 4372) (nat_lit 2)
  .leaf) (nat_lit 4385) (nat_lit 2) .leaf)) (nat_lit 4386) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 4401) (nat_lit 2) .leaf) (nat_lit 4417) (nat_lit 2) .leaf) (nat_lit 4625) (nat_lit 3)
  (.node (.node .leaf (nat_lit 4626) (nat_lit 2) .leaf) (nat_lit 4641) (nat_lit 2) .leaf)))
  (nat_lit 4657) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 8481) (nat_lit 2) .leaf)
  (nat_lit 8497) (nat_lit 2) .leaf) (nat_lit 8721) (nat_lit 3) (.node (.node .leaf (nat_lit 8737)
  (nat_lit 2) .leaf) (nat_lit 69905) (nat_lit 3) .leaf)) (nat_lit 69906) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 70177) (nat_lit 3) .leaf) (nat_lit 70193) (nat_lit 2) .leaf) (nat_lit
  74017) (nat_lit 3) (.node (.node .leaf (nat_lit 74033) (nat_lit 2) .leaf) (nat_lit 74273)
  (nat_lit 3) .leaf))))
theorem labs1 : tL1.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V1 (nat_lit 32) tP1 tQ1 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel

/-- The packed raises of the exponents. -/
def As2 : List ℕ := [(nat_lit 69004693504), (nat_lit 69273198592), (nat_lit 73031221504), (nat_lit
  73282879489),
  (nat_lit 73299726592), (nat_lit 73551384577), (nat_lit 77326254592), (nat_lit 77577912577),
  (nat_lit 137724170256), (nat_lit 141750698256), (nat_lit 142002356241)]
/-- The packed raises of all exponents. -/
def Es2 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 69004693504)), ((nat_lit 0), (nat_lit
  69273198592)), ((nat_lit 0),
  (nat_lit 73031221504)), ((nat_lit 0), (nat_lit 73282879489)), ((nat_lit 0), (nat_lit
  73299726592)), ((nat_lit 0), (nat_lit 73551384577)), ((nat_lit 0), (nat_lit 77326254592)),
  ((nat_lit 0), (nat_lit 77577912577)), ((nat_lit 0), (nat_lit 137724170256)), ((nat_lit 0),
  (nat_lit 141750698256)), ((nat_lit 0), (nat_lit 142002356241)), ((nat_lit 65536), (nat_lit
  285286656)), ((nat_lit 65536), (nat_lit 553791744)), ((nat_lit 65536), (nat_lit 4311814656)),
  ((nat_lit 65536), (nat_lit 4563472641)), ((nat_lit 65536), (nat_lit 4580319744)), ((nat_lit
  65536), (nat_lit 4831977729)), ((nat_lit 65536), (nat_lit 8606847744)), ((nat_lit 65536),
  (nat_lit 8858505729)), ((nat_lit 65536), (nat_lit 68736258320)), ((nat_lit 65536), (nat_lit
  68987916305)), ((nat_lit 65536), (nat_lit 69004763408)), ((nat_lit 65536), (nat_lit
  69256421393)), ((nat_lit 65536), (nat_lit 73014444305)), ((nat_lit 65536), (nat_lit
  73031291408)), ((nat_lit 65536), (nat_lit 73282949393)), ((nat_lit 65536), (nat_lit
  77309477393)), ((nat_lit 65536), (nat_lit 137455735072)), ((nat_lit 65536), (nat_lit
  137707393057)), ((nat_lit 65536), (nat_lit 141733921057)), ((nat_lit 131072), (nat_lit
  16851472)), ((nat_lit 131072), (nat_lit 268509457)), ((nat_lit 131072), (nat_lit 285356560)),
  ((nat_lit 131072), (nat_lit 537014545)), ((nat_lit 131072), (nat_lit 4295037457)), ((nat_lit
  131072), (nat_lit 4311884560)), ((nat_lit 131072), (nat_lit 4563542545)), ((nat_lit 131072),
  (nat_lit 8590070545)), ((nat_lit 131072), (nat_lit 68719481121)), ((nat_lit 131072), (nat_lit
  68736328224)), ((nat_lit 131072), (nat_lit 68987986209)), ((nat_lit 131072), (nat_lit
  73014514209)), ((nat_lit 131072), (nat_lit 137438957873)), ((nat_lit 196608), (nat_lit 74273)),
  ((nat_lit 196608), (nat_lit 16921376)), ((nat_lit 196608), (nat_lit 268579361)), ((nat_lit
  196608), (nat_lit 4295107361)), ((nat_lit 196608), (nat_lit 68719551025)), ((nat_lit 262144),
  (nat_lit 144177))]
/-- The packed raises of the exponents of numerators. -/
def Et2 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 285286656)), ((nat_lit 65536), (nat_lit
  553791744)), ((nat_lit
  65536), (nat_lit 4311814656)), ((nat_lit 65536), (nat_lit 4563472641)), ((nat_lit 65536),
  (nat_lit 4580319744)), ((nat_lit 65536), (nat_lit 4831977729)), ((nat_lit 65536), (nat_lit
  8606847744)), ((nat_lit 65536), (nat_lit 8858505729)), ((nat_lit 65536), (nat_lit 68736258320)),
  ((nat_lit 65536), (nat_lit 68987916305)), ((nat_lit 65536), (nat_lit 69004763408)), ((nat_lit
  65536), (nat_lit 69256421393)), ((nat_lit 65536), (nat_lit 73014444305)), ((nat_lit 65536),
  (nat_lit 73031291408)), ((nat_lit 65536), (nat_lit 73282949393)), ((nat_lit 65536), (nat_lit
  77309477393)), ((nat_lit 65536), (nat_lit 137455735072)), ((nat_lit 65536), (nat_lit
  137707393057)), ((nat_lit 65536), (nat_lit 141733921057)), ((nat_lit 131072), (nat_lit
  16851472)), ((nat_lit 131072), (nat_lit 268509457)), ((nat_lit 131072), (nat_lit 285356560)),
  ((nat_lit 131072), (nat_lit 537014545)), ((nat_lit 131072), (nat_lit 4295037457)), ((nat_lit
  131072), (nat_lit 4311884560)), ((nat_lit 131072), (nat_lit 4563542545)), ((nat_lit 131072),
  (nat_lit 8590070545)), ((nat_lit 131072), (nat_lit 68719481121)), ((nat_lit 131072), (nat_lit
  68736328224)), ((nat_lit 131072), (nat_lit 68987986209)), ((nat_lit 131072), (nat_lit
  73014514209)), ((nat_lit 131072), (nat_lit 137438957873)), ((nat_lit 196608), (nat_lit 74273)),
  ((nat_lit 196608), (nat_lit 16921376)), ((nat_lit 196608), (nat_lit 268579361)), ((nat_lit
  196608), (nat_lit 4295107361)), ((nat_lit 196608), (nat_lit 68719551025)), ((nat_lit 262144),
  (nat_lit 144177))]
/-- The rows as pairs of natural numbers. -/
def V2 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C2 : Cols := ⟨[(nat_lit 1151796705286422527), (nat_lit 1180590495918089830400), (nat_lit
  1208925818489828780539904), (nat_lit 1237940039284254374992282624), (nat_lit 4501399529323521),
  (nat_lit 1100586419200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 16847103), (nat_lit 268505088), (nat_lit 4295033088), (nat_lit
  68719476752), (nat_lit 0), (nat_lit 69904)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 135439), (nat_lit 0)]⟩
/-- The orders for the states without numerators. -/
def tP2 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf
  (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 35) (nat_lit 2) (.node
  .leaf (nat_lit 48) (nat_lit 9) .leaf))) (nat_lit 49) (nat_lit 10) (.node (.node (.node (.node
  .leaf (nat_lit 50) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 272) (nat_lit
  10) (.node .leaf (nat_lit 288) (nat_lit 10) .leaf)) (nat_lit 304) (nat_lit 10) (.node (.node
  (.node .leaf (nat_lit 528) (nat_lit 18) .leaf) (nat_lit 544) (nat_lit 10) .leaf) (nat_lit 4096)
  (nat_lit 25) (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf)))) (nat_lit 4128) (nat_lit 10)
  (.node (.node (.node (.node (.node .leaf (nat_lit 4144) (nat_lit 10) .leaf) (nat_lit 65536)
  (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) (.node (.node .leaf (nat_lit 65552) (nat_lit 10)
  .leaf) (nat_lit 65553) (nat_lit 3) .leaf)) (nat_lit 65554) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 65568) (nat_lit 10) .leaf) (nat_lit 65569) (nat_lit 11) .leaf) (nat_lit 65570)
  (nat_lit 3) (.node .leaf (nat_lit 65584) (nat_lit 10) .leaf))) (nat_lit 65585) (nat_lit 11)
  (.node (.node (.node (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf) (nat_lit 65808) (nat_lit
  11) .leaf) (nat_lit 65824) (nat_lit 11) (.node .leaf (nat_lit 65840) (nat_lit 11) .leaf))
  (nat_lit 66048) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 66064) (nat_lit 19) .leaf)
  (nat_lit 66080) (nat_lit 11) .leaf) (nat_lit 69632) (nat_lit 26) (.node .leaf (nat_lit 69648)
  (nat_lit 11) .leaf))))) (nat_lit 69664) (nat_lit 11) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 69680) (nat_lit 11) .leaf) (nat_lit 73744) (nat_lit 27) .leaf) (nat_lit 73760)
  (nat_lit 11) (.node (.node .leaf (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131073) (nat_lit
  34) .leaf)) (nat_lit 131088) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 131089) (nat_lit
  35) .leaf) (nat_lit 131104) (nat_lit 10) .leaf) (nat_lit 131105) (nat_lit 11) (.node .leaf
  (nat_lit 131328) (nat_lit 34) .leaf))) (nat_lit 131344) (nat_lit 35) (.node (.node (.node (.node
  .leaf (nat_lit 131360) (nat_lit 11) .leaf) (nat_lit 131376) (nat_lit 11) .leaf) (nat_lit 131600)
  (nat_lit 19) (.node .leaf (nat_lit 131616) (nat_lit 11) .leaf)) (nat_lit 135168) (nat_lit 34)
  (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 35) .leaf) (nat_lit 135200) (nat_lit 11)
  .leaf) (nat_lit 135216) (nat_lit 11) (.node .leaf (nat_lit 135424) (nat_lit 34) .leaf))))
  (nat_lit 135440) (nat_lit 35) (.node (.node (.node (.node (.node .leaf (nat_lit 135456) (nat_lit
  11) .leaf) (nat_lit 135472) (nat_lit 11) .leaf) (nat_lit 139280) (nat_lit 27) (.node .leaf
  (nat_lit 139296) (nat_lit 11) .leaf)) (nat_lit 196864) (nat_lit 34) (.node (.node (.node .leaf
  (nat_lit 196880) (nat_lit 35) .leaf) (nat_lit 197136) (nat_lit 19) .leaf) (nat_lit 200704)
  (nat_lit 34) (.node .leaf (nat_lit 200720) (nat_lit 35) .leaf))) (nat_lit 200960) (nat_lit 34)
  (.node (.node (.node (.node .leaf (nat_lit 200976) (nat_lit 35) .leaf) (nat_lit 200992) (nat_lit
  11) .leaf) (nat_lit 201216) (nat_lit 18) (.node .leaf (nat_lit 201232) (nat_lit 19) .leaf))
  (nat_lit 201248) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 204816) (nat_lit 27) .leaf)
  (nat_lit 205056) (nat_lit 26) .leaf) (nat_lit 205072) (nat_lit 27) (.node .leaf (nat_lit 205088)
  (nat_lit 11) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ2 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 72057594037928240)
  (nat_lit 34) .leaf) (nat_lit
  72057594037928496) (nat_lit 34) (.node .leaf (nat_lit 72057594037993522) (nat_lit 35) .leaf))
  (nat_lit 72057594037993777) (nat_lit 35) (.node (.node .leaf (nat_lit 72057594037994016)
  (nat_lit 35) .leaf) (nat_lit 72057594037994032) (nat_lit 35) (.node .leaf (nat_lit
  72057594037997617) (nat_lit 35) .leaf))) (nat_lit 72057594037997856) (nat_lit 35) (.node (.node
  (.node .leaf (nat_lit 72057594038063393) (nat_lit 35) .leaf) (nat_lit 72057594038063409)
  (nat_lit 35) (.node .leaf (nat_lit 72057594038063664) (nat_lit 35) .leaf)) (nat_lit
  72057594038067504) (nat_lit 35) (.node (.node .leaf (nat_lit 72057594038133280) (nat_lit 35)
  .leaf) (nat_lit 72057594038133296) (nat_lit 35) .leaf)))
theorem hP2 : tP2.all (stepPk (nat_lit 586406201480) (nat_lit 63) As2 tP2) = true :=
  by decide +kernel
theorem hQ2 : tQ2.all (stepQk (nat_lit 586406201480) (nat_lit 559240) (nat_lit 40) Et2 tP2 tQ2) =
  true :=
  by decide +kernel
theorem class2 : PoleClass 3 4 A2 E2 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V2 (nat_lit 40)
  tP2 tQ2 p l :=
  poleClass_of_checks F2 (As := As2) (nz := (nat_lit 63)) (Es := Es2)
    (Et := Et2) (C := C2) (mk := (nat_lit 1258976549200274752610606507000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP2 hQ2 (by decide +kernel)
theorem codes2 : codesOk 3 4 (nat_lit 11) A2 E2 tE2 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 2. -/
def tL2 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4369)
  (nat_lit 3) .leaf) (nat_lit 4370)
  (nat_lit 3) .leaf) (nat_lit 4371) (nat_lit 2) (.node .leaf (nat_lit 4372) (nat_lit 2) .leaf))
  (nat_lit 4385) (nat_lit 3) (.node (.node .leaf (nat_lit 4386) (nat_lit 2) .leaf) (nat_lit 4387)
  (nat_lit 2) (.node .leaf (nat_lit 4401) (nat_lit 2) .leaf))) (nat_lit 4402) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 4417) (nat_lit 2) .leaf) (nat_lit 4625) (nat_lit 3) .leaf)
  (nat_lit 4626) (nat_lit 2) (.node .leaf (nat_lit 4627) (nat_lit 2) .leaf)) (nat_lit 4641)
  (nat_lit 1) (.node (.node .leaf (nat_lit 4642) (nat_lit 2) .leaf) (nat_lit 4657) (nat_lit 1)
  (.node .leaf (nat_lit 8465) (nat_lit 3) .leaf)))) (nat_lit 8466) (nat_lit 3) (.node (.node
  (.node (.node (.node .leaf (nat_lit 8481) (nat_lit 3) .leaf) (nat_lit 8497) (nat_lit 2) .leaf)
  (nat_lit 8737) (nat_lit 1) (.node .leaf (nat_lit 69905) (nat_lit 3) .leaf)) (nat_lit 69906)
  (nat_lit 3) (.node (.node .leaf (nat_lit 69907) (nat_lit 3) .leaf) (nat_lit 69921) (nat_lit 3)
  (.node .leaf (nat_lit 69922) (nat_lit 3) .leaf))) (nat_lit 69937) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 69953) (nat_lit 2) .leaf) (nat_lit 70161) (nat_lit 3) .leaf)
  (nat_lit 70162) (nat_lit 3) (.node .leaf (nat_lit 70193) (nat_lit 2) .leaf)) (nat_lit 74001)
  (nat_lit 3) (.node (.node .leaf (nat_lit 74002) (nat_lit 3) .leaf) (nat_lit 74033) (nat_lit 3)
  (.node .leaf (nat_lit 74273) (nat_lit 3) .leaf)))))
theorem labs2 : tL2.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V2 (nat_lit 40) tP2 tQ2 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel

/-- The packed raises of the exponents. -/
def As3 : List ℕ := [(nat_lit 73282945280), (nat_lit 142003536128), (nat_lit 1104075034880),
  (nat_lit
  1168499539984), (nat_lit 1172526071809), (nat_lit 1172795625728), (nat_lit 1237220130832),
  (nat_lit 1241246662657), (nat_lit 2203587715328), (nat_lit 2268012220432), (nat_lit
  2272038752257)]
/-- The packed raises of all exponents. -/
def Es3 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 73282945280)), ((nat_lit 0), (nat_lit
  142003536128)), ((nat_lit 0),
  (nat_lit 1104075034880)), ((nat_lit 0), (nat_lit 1168499539984)), ((nat_lit 0), (nat_lit
  1172526071809)), ((nat_lit 0), (nat_lit 1172795625728)), ((nat_lit 0), (nat_lit 1237220130832)),
  ((nat_lit 0), (nat_lit 1241246662657)), ((nat_lit 0), (nat_lit 2203587715328)), ((nat_lit 0),
  (nat_lit 2268012220432)), ((nat_lit 0), (nat_lit 2272038752257)), ((nat_lit 65536), (nat_lit
  4563472896)), ((nat_lit 65536), (nat_lit 68987978000)), ((nat_lit 65536), (nat_lit
  73014509825)), ((nat_lit 65536), (nat_lit 73284063744)), ((nat_lit 65536), (nat_lit
  137708568848)), ((nat_lit 65536), (nat_lit 141735100673)), ((nat_lit 65536), (nat_lit
  1099780067600)), ((nat_lit 65536), (nat_lit 1103806599425)), ((nat_lit 65536), (nat_lit
  1104076153344)), ((nat_lit 65536), (nat_lit 1168231104529)), ((nat_lit 65536), (nat_lit
  1168500658448)), ((nat_lit 65536), (nat_lit 1172527190273)), ((nat_lit 65536), (nat_lit
  1236951695377)), ((nat_lit 65536), (nat_lit 2199292748048)), ((nat_lit 65536), (nat_lit
  2203319279873)), ((nat_lit 65536), (nat_lit 2267743784977)), ((nat_lit 131072), (nat_lit
  268505616)), ((nat_lit 131072), (nat_lit 4295037441)), ((nat_lit 131072), (nat_lit 4564591360)),
  ((nat_lit 131072), (nat_lit 68719542545)), ((nat_lit 131072), (nat_lit 68989096464)), ((nat_lit
  131072), (nat_lit 73015628289)), ((nat_lit 131072), (nat_lit 137440133393)), ((nat_lit 131072),
  (nat_lit 1099511632145)), ((nat_lit 131072), (nat_lit 1099781186064)), ((nat_lit 131072),
  (nat_lit 1103807717889)), ((nat_lit 131072), (nat_lit 1168232222993)), ((nat_lit 131072),
  (nat_lit 2199024312593)), ((nat_lit 196608), (nat_lit 70161)), ((nat_lit 196608), (nat_lit
  269624080)), ((nat_lit 196608), (nat_lit 4296155905)), ((nat_lit 196608), (nat_lit
  68720661009)), ((nat_lit 196608), (nat_lit 1099512750609)), ((nat_lit 262144), (nat_lit
  1188625))]
/-- The packed raises of the exponents of numerators. -/
def Et3 : List (ℕ × ℕ) := [((nat_lit 65536), (nat_lit 4563472896)), ((nat_lit 65536), (nat_lit
  68987978000)), ((nat_lit
  65536), (nat_lit 73014509825)), ((nat_lit 65536), (nat_lit 73284063744)), ((nat_lit 65536),
  (nat_lit 137708568848)), ((nat_lit 65536), (nat_lit 141735100673)), ((nat_lit 65536), (nat_lit
  1099780067600)), ((nat_lit 65536), (nat_lit 1103806599425)), ((nat_lit 65536), (nat_lit
  1104076153344)), ((nat_lit 65536), (nat_lit 1168231104529)), ((nat_lit 65536), (nat_lit
  1168500658448)), ((nat_lit 65536), (nat_lit 1172527190273)), ((nat_lit 65536), (nat_lit
  1236951695377)), ((nat_lit 65536), (nat_lit 2199292748048)), ((nat_lit 65536), (nat_lit
  2203319279873)), ((nat_lit 65536), (nat_lit 2267743784977)), ((nat_lit 131072), (nat_lit
  268505616)), ((nat_lit 131072), (nat_lit 4295037441)), ((nat_lit 131072), (nat_lit 4564591360)),
  ((nat_lit 131072), (nat_lit 68719542545)), ((nat_lit 131072), (nat_lit 68989096464)), ((nat_lit
  131072), (nat_lit 73015628289)), ((nat_lit 131072), (nat_lit 137440133393)), ((nat_lit 131072),
  (nat_lit 1099511632145)), ((nat_lit 131072), (nat_lit 1099781186064)), ((nat_lit 131072),
  (nat_lit 1103807717889)), ((nat_lit 131072), (nat_lit 1168232222993)), ((nat_lit 131072),
  (nat_lit 2199024312593)), ((nat_lit 196608), (nat_lit 70161)), ((nat_lit 196608), (nat_lit
  269624080)), ((nat_lit 196608), (nat_lit 4296155905)), ((nat_lit 196608), (nat_lit
  68720661009)), ((nat_lit 196608), (nat_lit 1099512750609)), ((nat_lit 262144), (nat_lit
  1188625))]
/-- The rows as pairs of natural numbers. -/
def V3 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C3 : Cols := ⟨[(nat_lit 1179439826213297717247), (nat_lit 1208924667820125061118976), (nat_lit
  1237940038133585769710747648), (nat_lit 1267650600227077605893076942848), (nat_lit
  4608306117535073281), (nat_lit 1127000493260800)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 269553919), (nat_lit 4296085744), (nat_lit
  68720590848), (nat_lit 1099512680448), (nat_lit 0), (nat_lit 1118464)], [(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 3285231), (nat_lit 0)]⟩
/-- The orders for the states without numerators. -/
def tP3 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 3) (nat_lit 1) (.node
  (.node .leaf (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 18)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4097)
  (nat_lit 2) .leaf) (nat_lit 4112) (nat_lit 10) (.node (.node .leaf (nat_lit 4352) (nat_lit 18)
  .leaf) (nat_lit 8192) (nat_lit 25) .leaf))) (nat_lit 8448) (nat_lit 26) (.node (.node (.node
  (.node .leaf (nat_lit 65536) (nat_lit 33) .leaf) (nat_lit 65537) (nat_lit 2) (.node .leaf
  (nat_lit 65552) (nat_lit 10) .leaf)) (nat_lit 65792) (nat_lit 18) (.node (.node .leaf (nat_lit
  1048576) (nat_lit 41) .leaf) (nat_lit 1048577) (nat_lit 2) .leaf)) (nat_lit 1048578) (nat_lit 2)
  (.node (.node (.node .leaf (nat_lit 1048579) (nat_lit 2) .leaf) (nat_lit 1048592) (nat_lit 10)
  .leaf) (nat_lit 1048593) (nat_lit 3) (.node (.node .leaf (nat_lit 1048594) (nat_lit 3) .leaf)
  (nat_lit 1048608) (nat_lit 10) .leaf)))) (nat_lit 1052672) (nat_lit 26) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1052673) (nat_lit 3) .leaf) (nat_lit 1052674) (nat_lit 3) (.node
  .leaf (nat_lit 1052688) (nat_lit 11) .leaf)) (nat_lit 1052704) (nat_lit 11) (.node (.node .leaf
  (nat_lit 1056768) (nat_lit 26) .leaf) (nat_lit 1056769) (nat_lit 27) .leaf)) (nat_lit 1056784)
  (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1057024) (nat_lit 26) .leaf) (nat_lit 1061120)
  (nat_lit 26) .leaf) (nat_lit 1114112) (nat_lit 34) (.node (.node .leaf (nat_lit 1114113)
  (nat_lit 3) .leaf) (nat_lit 1114114) (nat_lit 3) .leaf))) (nat_lit 1114128) (nat_lit 11) (.node
  (.node (.node (.node .leaf (nat_lit 1114144) (nat_lit 11) .leaf) (nat_lit 1118464) (nat_lit 19)
  .leaf) (nat_lit 1179648) (nat_lit 34) (.node (.node .leaf (nat_lit 1179904) (nat_lit 34) .leaf)
  (nat_lit 2097152) (nat_lit 41) .leaf)) (nat_lit 2097153) (nat_lit 42) (.node (.node (.node .leaf
  (nat_lit 2097154) (nat_lit 2) .leaf) (nat_lit 2097168) (nat_lit 42) .leaf) (nat_lit 2097169)
  (nat_lit 43) (.node (.node .leaf (nat_lit 2097184) (nat_lit 10) .leaf) (nat_lit 2101248)
  (nat_lit 42) .leaf))))) (nat_lit 2101249) (nat_lit 43) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 2101250) (nat_lit 3) .leaf) (nat_lit 2101264) (nat_lit 43) (.node .leaf (nat_lit
  2101280) (nat_lit 11) .leaf)) (nat_lit 2105344) (nat_lit 26) (.node (.node .leaf (nat_lit
  2105345) (nat_lit 27) .leaf) (nat_lit 2105360) (nat_lit 27) .leaf)) (nat_lit 2109696) (nat_lit
  26) (.node (.node (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf) (nat_lit 2162689) (nat_lit
  43) .leaf) (nat_lit 2162690) (nat_lit 3) (.node (.node .leaf (nat_lit 2162704) (nat_lit 43)
  .leaf) (nat_lit 2162720) (nat_lit 11) .leaf))) (nat_lit 2166784) (nat_lit 42) (.node (.node
  (.node (.node .leaf (nat_lit 2166785) (nat_lit 43) .leaf) (nat_lit 2166800) (nat_lit 43) .leaf)
  (nat_lit 2171136) (nat_lit 27) (.node (.node .leaf (nat_lit 2175488) (nat_lit 19) .leaf)
  (nat_lit 2228224) (nat_lit 34) .leaf)) (nat_lit 2228225) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 2228240) (nat_lit 35) .leaf) (nat_lit 2232576) (nat_lit 35) .leaf) (nat_lit 2236928)
  (nat_lit 19) (.node (.node .leaf (nat_lit 2294016) (nat_lit 34) .leaf) (nat_lit 3145728)
  (nat_lit 41) .leaf)))) (nat_lit 3149824) (nat_lit 42) (.node (.node (.node (.node (.node .leaf
  (nat_lit 3211264) (nat_lit 42) .leaf) (nat_lit 3215360) (nat_lit 42) (.node .leaf (nat_lit
  3215361) (nat_lit 43) .leaf)) (nat_lit 3215376) (nat_lit 43) (.node (.node .leaf (nat_lit
  3219456) (nat_lit 26) .leaf) (nat_lit 3219457) (nat_lit 27) .leaf)) (nat_lit 3219472) (nat_lit
  27) (.node (.node (.node .leaf (nat_lit 3223808) (nat_lit 27) .leaf) (nat_lit 3276800) (nat_lit
  34) .leaf) (nat_lit 3280896) (nat_lit 34) (.node (.node .leaf (nat_lit 3280897) (nat_lit 35)
  .leaf) (nat_lit 3280912) (nat_lit 35) .leaf))) (nat_lit 3285248) (nat_lit 27) (.node (.node
  (.node (.node .leaf (nat_lit 3289600) (nat_lit 19) .leaf) (nat_lit 3342336) (nat_lit 34) .leaf)
  (nat_lit 3346688) (nat_lit 35) (.node (.node .leaf (nat_lit 3351040) (nat_lit 19) .leaf)
  (nat_lit 4263936) (nat_lit 42) .leaf)) (nat_lit 4329472) (nat_lit 34) (.node (.node (.node .leaf
  (nat_lit 4333568) (nat_lit 26) .leaf) (nat_lit 4337920) (nat_lit 27) .leaf) (nat_lit 4395008)
  (nat_lit 34) (.node (.node .leaf (nat_lit 4399360) (nat_lit 27) .leaf) (nat_lit 4403712)
  (nat_lit 19) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ3 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 1152921504607895555)
  (nat_lit 34) .leaf) (nat_lit
  1152921504607895570) (nat_lit 35) .leaf) (nat_lit 1152921504609013762) (nat_lit 35) (.node
  (.node .leaf (nat_lit 1152921504609013777) (nat_lit 35) .leaf) (nat_lit 1152921504609013792)
  (nat_lit 35) .leaf)) (nat_lit 1152921504609018113) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 1152921504609018128) (nat_lit 35) .leaf) (nat_lit 1152921504610132225) (nat_lit 35)
  .leaf) (nat_lit 1152921504610132240) (nat_lit 35) (.node (.node .leaf (nat_lit
  1152921504610136576) (nat_lit 35) .leaf) (nat_lit 1152921504611250688) (nat_lit 35) .leaf)))
theorem hP3 : tP3.all (stepPk (nat_lit 9382499223688) (nat_lit 127) As3 tP3) = true :=
  by decide +kernel
theorem hQ3 : tQ3.all (stepQk (nat_lit 9382499223688) (nat_lit 559240) (nat_lit 44) Et3 tP3 tQ3) =
  true :=
  by decide +kernel
theorem class3 : PoleClass 3 4 A3 E3 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V3 (nat_lit 44)
  tP3 tQ3 p l :=
  poleClass_of_checks F3 (As := As3) (nz := (nat_lit 127)) (Es := Es3)
    (Et := Et3) (C := C3) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP3 hQ3 (by decide +kernel)
theorem codes3 : codesOk 3 4 (nat_lit 11) A3 E3 tE3 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 3. -/
def tL3 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 4369) (nat_lit 3)
  .leaf) (nat_lit 4370)
  (nat_lit 3) (.node .leaf (nat_lit 4371) (nat_lit 2) .leaf)) (nat_lit 4372) (nat_lit 1) (.node
  (.node .leaf (nat_lit 4385) (nat_lit 3) .leaf) (nat_lit 4386) (nat_lit 3) .leaf)) (nat_lit 4387)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4401) (nat_lit 2) .leaf) (nat_lit 4625) (nat_lit
  3) .leaf) (nat_lit 4626) (nat_lit 3) (.node (.node .leaf (nat_lit 4627) (nat_lit 1) .leaf)
  (nat_lit 4641) (nat_lit 3) .leaf))) (nat_lit 8465) (nat_lit 3) (.node (.node (.node (.node .leaf
  (nat_lit 8466) (nat_lit 3) .leaf) (nat_lit 69905) (nat_lit 3) (.node .leaf (nat_lit 69906)
  (nat_lit 3) .leaf)) (nat_lit 69907) (nat_lit 3) (.node (.node .leaf (nat_lit 69908) (nat_lit 2)
  .leaf) (nat_lit 69921) (nat_lit 3) .leaf)) (nat_lit 69922) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 69923) (nat_lit 3) .leaf) (nat_lit 69937) (nat_lit 3) .leaf) (nat_lit 70161)
  (nat_lit 3) (.node (.node .leaf (nat_lit 70162) (nat_lit 3) .leaf) (nat_lit 70177) (nat_lit 3)
  .leaf))))
theorem labs3 : tL3.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V3 (nat_lit 44) tP3 tQ3 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel

/-- The packed raises of the exponents. -/
def As4 : List ℕ := [(nat_lit 1103823376384), (nat_lit 1108118413312), (nat_lit 1099796844544),
  (nat_lit
  1104091881472), (nat_lit 1100065349632), (nat_lit 1172526071809), (nat_lit 1176821108737),
  (nat_lit 1168499539969), (nat_lit 1172794576897), (nat_lit 1168768045057), (nat_lit
  1168247881984), (nat_lit 1172542918912), (nat_lit 1168516387072), (nat_lit 1241245614337),
  (nat_lit 1237219082497), (nat_lit 1236967424512), (nat_lit 2203335004176), (nat_lit
  2199308472336), (nat_lit 2272037699601), (nat_lit 2268011167761), (nat_lit 2267759509776)]
/-- The packed raises of all exponents. -/
def Es4 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1103823376384)), ((nat_lit 0), (nat_lit
  1108118413312)), ((nat_lit 0),
  (nat_lit 1099796844544)), ((nat_lit 0), (nat_lit 1104091881472)), ((nat_lit 0), (nat_lit
  1100065349632)), ((nat_lit 0), (nat_lit 1172526071809)), ((nat_lit 0), (nat_lit 1176821108737)),
  ((nat_lit 0), (nat_lit 1168499539969)), ((nat_lit 0), (nat_lit 1172794576897)), ((nat_lit 0),
  (nat_lit 1168768045057)), ((nat_lit 0), (nat_lit 1168247881984)), ((nat_lit 0), (nat_lit
  1172542918912)), ((nat_lit 0), (nat_lit 1168516387072)), ((nat_lit 0), (nat_lit 1241245614337)),
  ((nat_lit 0), (nat_lit 1237219082497)), ((nat_lit 0), (nat_lit 1236967424512)), ((nat_lit 0),
  (nat_lit 2203335004176)), ((nat_lit 0), (nat_lit 2199308472336)), ((nat_lit 0), (nat_lit
  2272037699601)), ((nat_lit 0), (nat_lit 2268011167761)), ((nat_lit 0), (nat_lit 2267759509776)),
  ((nat_lit 1048576), (nat_lit 4311818496)), ((nat_lit 1048576), (nat_lit 8606855424)), ((nat_lit
  1048576), (nat_lit 285286656)), ((nat_lit 1048576), (nat_lit 4580323584)), ((nat_lit 1048576),
  (nat_lit 553791744)), ((nat_lit 1048576), (nat_lit 73014513921)), ((nat_lit 1048576), (nat_lit
  77309550849)), ((nat_lit 1048576), (nat_lit 68987982081)), ((nat_lit 1048576), (nat_lit
  73283019009)), ((nat_lit 1048576), (nat_lit 69256487169)), ((nat_lit 1048576), (nat_lit
  68736324096)), ((nat_lit 1048576), (nat_lit 73031361024)), ((nat_lit 1048576), (nat_lit
  69004829184)), ((nat_lit 1048576), (nat_lit 141734056449)), ((nat_lit 1048576), (nat_lit
  137707524609)), ((nat_lit 1048576), (nat_lit 137455866624)), ((nat_lit 1048576), (nat_lit
  1103806599185)), ((nat_lit 1048576), (nat_lit 1108101636113)), ((nat_lit 1048576), (nat_lit
  1099780067345)), ((nat_lit 1048576), (nat_lit 1104075104273)), ((nat_lit 1048576), (nat_lit
  1100048572433)), ((nat_lit 1048576), (nat_lit 1099528409360)), ((nat_lit 1048576), (nat_lit
  1103823446288)), ((nat_lit 1048576), (nat_lit 1099796914448)), ((nat_lit 1048576), (nat_lit
  1168231104785)), ((nat_lit 1048576), (nat_lit 1172526141713)), ((nat_lit 1048576), (nat_lit
  1168499609873)), ((nat_lit 1048576), (nat_lit 1168247951888)), ((nat_lit 1048576), (nat_lit
  1236950647313)), ((nat_lit 1048576), (nat_lit 2203318226977)), ((nat_lit 1048576), (nat_lit
  2199291695137)), ((nat_lit 1048576), (nat_lit 2199040037152)), ((nat_lit 1048576), (nat_lit
  2267742732577)), ((nat_lit 2097152), (nat_lit 4295041297)), ((nat_lit 2097152), (nat_lit
  8590078225)), ((nat_lit 2097152), (nat_lit 268509457)), ((nat_lit 2097152), (nat_lit
  4563546385)), ((nat_lit 2097152), (nat_lit 537014545)), ((nat_lit 2097152), (nat_lit 16851472)),
  ((nat_lit 2097152), (nat_lit 4311888400)), ((nat_lit 2097152), (nat_lit 68719546897)), ((nat_lit
  2097152), (nat_lit 73014583825)), ((nat_lit 2097152), (nat_lit 68988051985)), ((nat_lit
  2097152), (nat_lit 137439089425)), ((nat_lit 2097152), (nat_lit 1099511632161)), ((nat_lit
  2097152), (nat_lit 1103806669089)), ((nat_lit 2097152), (nat_lit 1099780137249)), ((nat_lit
  2097152), (nat_lit 1168231174689)), ((nat_lit 2097152), (nat_lit 2199023259953)), ((nat_lit
  3145728), (nat_lit 74273)), ((nat_lit 3145728), (nat_lit 4295111201))]
/-- The packed raises of the exponents of numerators. -/
def Et4 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 4311818496)), ((nat_lit 1048576), (nat_lit
  8606855424)), ((nat_lit
  1048576), (nat_lit 285286656)), ((nat_lit 1048576), (nat_lit 4580323584)), ((nat_lit 1048576),
  (nat_lit 553791744)), ((nat_lit 1048576), (nat_lit 73014513921)), ((nat_lit 1048576), (nat_lit
  77309550849)), ((nat_lit 1048576), (nat_lit 68987982081)), ((nat_lit 1048576), (nat_lit
  73283019009)), ((nat_lit 1048576), (nat_lit 69256487169)), ((nat_lit 1048576), (nat_lit
  68736324096)), ((nat_lit 1048576), (nat_lit 73031361024)), ((nat_lit 1048576), (nat_lit
  69004829184)), ((nat_lit 1048576), (nat_lit 141734056449)), ((nat_lit 1048576), (nat_lit
  137707524609)), ((nat_lit 1048576), (nat_lit 137455866624)), ((nat_lit 1048576), (nat_lit
  1103806599185)), ((nat_lit 1048576), (nat_lit 1108101636113)), ((nat_lit 1048576), (nat_lit
  1099780067345)), ((nat_lit 1048576), (nat_lit 1104075104273)), ((nat_lit 1048576), (nat_lit
  1100048572433)), ((nat_lit 1048576), (nat_lit 1099528409360)), ((nat_lit 1048576), (nat_lit
  1103823446288)), ((nat_lit 1048576), (nat_lit 1099796914448)), ((nat_lit 1048576), (nat_lit
  1168231104785)), ((nat_lit 1048576), (nat_lit 1172526141713)), ((nat_lit 1048576), (nat_lit
  1168499609873)), ((nat_lit 1048576), (nat_lit 1168247951888)), ((nat_lit 1048576), (nat_lit
  1236950647313)), ((nat_lit 1048576), (nat_lit 2203318226977)), ((nat_lit 1048576), (nat_lit
  2199291695137)), ((nat_lit 1048576), (nat_lit 2199040037152)), ((nat_lit 1048576), (nat_lit
  2267742732577)), ((nat_lit 2097152), (nat_lit 4295041297)), ((nat_lit 2097152), (nat_lit
  8590078225)), ((nat_lit 2097152), (nat_lit 268509457)), ((nat_lit 2097152), (nat_lit
  4563546385)), ((nat_lit 2097152), (nat_lit 537014545)), ((nat_lit 2097152), (nat_lit 16851472)),
  ((nat_lit 2097152), (nat_lit 4311888400)), ((nat_lit 2097152), (nat_lit 68719546897)), ((nat_lit
  2097152), (nat_lit 73014583825)), ((nat_lit 2097152), (nat_lit 68988051985)), ((nat_lit
  2097152), (nat_lit 137439089425)), ((nat_lit 2097152), (nat_lit 1099511632161)), ((nat_lit
  2097152), (nat_lit 1103806669089)), ((nat_lit 2097152), (nat_lit 1099780137249)), ((nat_lit
  2097152), (nat_lit 1168231174689)), ((nat_lit 2097152), (nat_lit 2199023259953)), ((nat_lit
  3145728), (nat_lit 74273)), ((nat_lit 3145728), (nat_lit 4295111201))]
/-- The rows as pairs of natural numbers. -/
def V4 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C4 : Cols := ⟨[(nat_lit 1208925818489829853233152), (nat_lit 1180590495918089830400), (nat_lit
  1151796705286422527), (nat_lit 1237940039284255474504957952), (nat_lit
  1267650600228228275596796363776), (nat_lit 4501399529323521), (nat_lit 1100586419200)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 4295036928), (nat_lit 268505088), (nat_lit 16847103), (nat_lit 68719542528), (nat_lit
  1099511627792), (nat_lit 0), (nat_lit 69904)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 135439), (nat_lit 0)]⟩
/-- The orders for the states without numerators. -/
def tP4 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) (.node .leaf (nat_lit 16) (nat_lit 9) .leaf)) (nat_lit 17) (nat_lit 2) (.node (.node
  .leaf (nat_lit 18) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) .leaf)) (nat_lit 33) (nat_lit 10)
  (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 48) (nat_lit 9) (.node .leaf
  (nat_lit 49) (nat_lit 10) .leaf)) (nat_lit 50) (nat_lit 2) (.node (.node .leaf (nat_lit 64)
  (nat_lit 9) .leaf) (nat_lit 256) (nat_lit 17) .leaf))) (nat_lit 272) (nat_lit 10) (.node (.node
  (.node (.node .leaf (nat_lit 288) (nat_lit 10) .leaf) (nat_lit 304) (nat_lit 10) (.node .leaf
  (nat_lit 512) (nat_lit 17) .leaf)) (nat_lit 528) (nat_lit 18) (.node (.node .leaf (nat_lit 544)
  (nat_lit 10) .leaf) (nat_lit 784) (nat_lit 18) .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node
  (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4128) (nat_lit 10) (.node .leaf
  (nat_lit 65536) (nat_lit 33) .leaf)) (nat_lit 65537) (nat_lit 2) (.node (.node .leaf (nat_lit
  65552) (nat_lit 10) .leaf) (nat_lit 65553) (nat_lit 3) .leaf)))) (nat_lit 65568) (nat_lit 10)
  (.node (.node (.node (.node (.node .leaf (nat_lit 65569) (nat_lit 11) .leaf) (nat_lit 65584)
  (nat_lit 10) (.node .leaf (nat_lit 65792) (nat_lit 18) .leaf)) (nat_lit 65808) (nat_lit 11)
  (.node (.node .leaf (nat_lit 65824) (nat_lit 11) .leaf) (nat_lit 65840) (nat_lit 11) .leaf))
  (nat_lit 66048) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 66064) (nat_lit 19) .leaf)
  (nat_lit 66080) (nat_lit 11) (.node .leaf (nat_lit 66304) (nat_lit 18) .leaf)) (nat_lit 66320)
  (nat_lit 19) (.node (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit 69648) (nat_lit
  11) .leaf))) (nat_lit 69664) (nat_lit 11) (.node (.node (.node (.node .leaf (nat_lit 131088)
  (nat_lit 34) .leaf) (nat_lit 131328) (nat_lit 34) (.node .leaf (nat_lit 131344) (nat_lit 35)
  .leaf)) (nat_lit 131360) (nat_lit 11) (.node (.node .leaf (nat_lit 131584) (nat_lit 18) .leaf)
  (nat_lit 131600) (nat_lit 19) .leaf)) (nat_lit 131616) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 131840) (nat_lit 18) .leaf) (nat_lit 131856) (nat_lit 19) (.node .leaf (nat_lit 135184)
  (nat_lit 35) .leaf)) (nat_lit 135424) (nat_lit 34) (.node (.node .leaf (nat_lit 135440) (nat_lit
  35) .leaf) (nat_lit 135456) (nat_lit 11) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ4 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  18446744073709551648) (nat_lit 41)
  .leaf) (nat_lit 18446744073709551664) (nat_lit 41) .leaf) (nat_lit 18446744073709551666)
  (nat_lit 42) (.node .leaf (nat_lit 18446744073709551680) (nat_lit 41) .leaf)) (nat_lit
  18446744073709551904) (nat_lit 42) (.node (.node .leaf (nat_lit 18446744073709551920) (nat_lit
  42) .leaf) (nat_lit 18446744073709551921) (nat_lit 42) (.node .leaf (nat_lit
  18446744073709551936) (nat_lit 42) .leaf))) (nat_lit 18446744073709552160) (nat_lit 42) (.node
  (.node (.node (.node .leaf (nat_lit 18446744073709552176) (nat_lit 42) .leaf) (nat_lit
  18446744073709555744) (nat_lit 42) .leaf) (nat_lit 18446744073709555760) (nat_lit 42) (.node
  .leaf (nat_lit 18446744073709617424) (nat_lit 42) .leaf)) (nat_lit 18446744073709617440)
  (nat_lit 43) (.node (.node .leaf (nat_lit 18446744073709617441) (nat_lit 43) .leaf) (nat_lit
  18446744073709617456) (nat_lit 43) (.node .leaf (nat_lit 18446744073709617457) (nat_lit 43)
  .leaf)))) (nat_lit 18446744073709617680) (nat_lit 42) (.node (.node (.node (.node (.node .leaf
  (nat_lit 18446744073709617696) (nat_lit 43) .leaf) (nat_lit 18446744073709617712) (nat_lit 43)
  .leaf) (nat_lit 18446744073709617952) (nat_lit 43) (.node .leaf (nat_lit 18446744073709621520)
  (nat_lit 42) .leaf)) (nat_lit 18446744073709621536) (nat_lit 43) (.node (.node .leaf (nat_lit
  18446744073709621552) (nat_lit 43) .leaf) (nat_lit 18446744073709683216) (nat_lit 43) (.node
  .leaf (nat_lit 18446744073709683232) (nat_lit 43) .leaf))) (nat_lit 18446744073709683472)
  (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 18446744073709683488) (nat_lit 43)
  .leaf) (nat_lit 18446744073709687312) (nat_lit 43) .leaf) (nat_lit 18446744073709687328)
  (nat_lit 43) (.node .leaf (nat_lit 18446744073709687344) (nat_lit 43) .leaf)) (nat_lit
  36893488147419103808) (nat_lit 42) (.node (.node .leaf (nat_lit 36893488147419173424) (nat_lit
  43) .leaf) (nat_lit 36893488147419173440) (nat_lit 43) (.node .leaf (nat_lit
  36893488147419239216) (nat_lit 43) .leaf)))))
theorem hP4 : tP4.all (stepPk (nat_lit 9382499223688) (nat_lit 63) As4 tP4) = true :=
  by decide +kernel
theorem hQ4 : tQ4.all (stepQk (nat_lit 9382499223688) (nat_lit 8947848) (nat_lit 44) Et4 tP4 tQ4)
  = true :=
  by decide +kernel
theorem class4 : PoleClass 3 5 A4 E4 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V4 (nat_lit 44) tP4 tQ4 p l :=
  poleClass_of_checks F4 (As := As4) (nz := (nat_lit 63)) (Es := Es4)
    (Et := Et4) (C := C4) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP4 hQ4 (by decide +kernel)
theorem codes4 : codesOk 3 5 (nat_lit 21) A4 E4 tE4 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 4. -/
def tL4 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit
  69906) (nat_lit 2) .leaf) (nat_lit 69907) (nat_lit 2) (.node (.node .leaf (nat_lit 69908)
  (nat_lit 2) .leaf) (nat_lit 69921) (nat_lit 2) .leaf)) (nat_lit 69922) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 69937) (nat_lit 2) .leaf) (nat_lit 69953) (nat_lit 2) .leaf) (nat_lit
  70161) (nat_lit 2) (.node (.node .leaf (nat_lit 70162) (nat_lit 2) .leaf) (nat_lit 70177)
  (nat_lit 2) .leaf))) (nat_lit 70417) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit
  74001) (nat_lit 1) .leaf) (nat_lit 74002) (nat_lit 1) .leaf) (nat_lit 74017) (nat_lit 1) (.node
  (.node .leaf (nat_lit 74033) (nat_lit 1) .leaf) (nat_lit 74257) (nat_lit 2) .leaf)) (nat_lit
  135441) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 135442) (nat_lit 2) .leaf) (nat_lit
  135457) (nat_lit 2) .leaf) (nat_lit 135473) (nat_lit 2) (.node .leaf (nat_lit 135697) (nat_lit
  2) .leaf)))) (nat_lit 139553) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit
  1118481) (nat_lit 3) .leaf) (nat_lit 1118482) (nat_lit 3) .leaf) (nat_lit 1118483) (nat_lit 2)
  (.node (.node .leaf (nat_lit 1118497) (nat_lit 3) .leaf) (nat_lit 1118498) (nat_lit 2) .leaf))
  (nat_lit 1118513) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 1118737) (nat_lit 3) .leaf)
  (nat_lit 1118738) (nat_lit 2) .leaf) (nat_lit 1118753) (nat_lit 2) (.node (.node .leaf (nat_lit
  1118993) (nat_lit 2) .leaf) (nat_lit 1122593) (nat_lit 2) .leaf))) (nat_lit 1122609) (nat_lit 2)
  (.node (.node (.node (.node .leaf (nat_lit 1184017) (nat_lit 3) .leaf) (nat_lit 1184033)
  (nat_lit 3) .leaf) (nat_lit 1184049) (nat_lit 2) (.node (.node .leaf (nat_lit 1184273) (nat_lit
  3) .leaf) (nat_lit 1188113) (nat_lit 3) .leaf)) (nat_lit 1188129) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 2171169) (nat_lit 3) .leaf) (nat_lit 2171185) (nat_lit 2) .leaf) (nat_lit
  2232609) (nat_lit 3) (.node .leaf (nat_lit 2236705) (nat_lit 3) .leaf)))))
theorem labs4 : tL4.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V4
  (nat_lit 44) tP4 tQ4 (v % 8) (decL 5 y)) = true :=
  by decide +kernel

end QED.FourLoop.SetThree.Num.PoleH0
