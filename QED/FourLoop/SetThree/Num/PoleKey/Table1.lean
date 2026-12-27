/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleKey.Cone1
public import QED.FourLoop.SetThree.Num.PoleKey.Cone2
public import QED.FourLoop.SetThree.Num.PoleKey.Cone3
public import QED.FourLoop.SetThree.Num.PoleKey.Cone4
public import QED.FourLoop.SetThree.Num.PoleKey.Cone5
public import QED.FourLoop.SetThree.Num.PoleKey.Cone6
public import QED.FourLoop.SetThree.Num.PoleKey.Cone7
public import QED.FourLoop.SetThree.Num.PoleKey.Cone8
public import QED.FourLoop.SetThree.Num.PoleKey.Cone9
public import QED.FourLoop.SetThree.Num.PoleKey.Cone10

/-!
# Classes of faces: tables of the pole orders

For the classes 0 to 25 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-- The orders for the states without numerators. -/
def tP0 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ0 : LineCont.Pack.Tab := .leaf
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
def tL0 : LineCont.Pack.Tab := (.node .leaf (nat_lit 819) (nat_lit 0) .leaf)
theorem labs0 : tL0.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2)] [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V0 (nat_lit 28) tP0 tQ0 (v % 8) (decL 3 y)) = true :=
  by decide +kernel
/-- The tables of the class 0 with their checks. -/
noncomputable def cert0 : ClassCert 3 :=
  ⟨(nat_lit 3), (nat_lit 4), A0, E0, tE0, tL0, _, class0, codes0, labs0⟩

/-- The orders for the states without numerators. -/
def tP1 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 0) (nat_lit 0) .leaf) (nat_lit
  1048576) (nat_lit 41) .leaf)
  (nat_lit 1114112) (nat_lit 34) (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf))
/-- The orders for the states with numerators. -/
def tQ1 : LineCont.Pack.Tab := .leaf
theorem hP1 : tP1.all (stepPk (nat_lit 9382499223688) (nat_lit 127) As1 tP1) = true :=
  by decide +kernel
theorem hQ1 : tQ1.all (stepQk (nat_lit 9382499223688) (nat_lit 559240) (nat_lit 44) Et1 tP1 tQ1) =
  true :=
  by decide +kernel
theorem class1 : PoleClass 3 4 A1 E1 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V1 (nat_lit 44)
  tP1 tQ1 p l :=
  poleClass_of_checks F1 (As := As1) (nz := (nat_lit 127)) (Es := Es1)
    (Et := Et1) (C := C1) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP1 hQ1 (by decide +kernel)
theorem codes1 : codesOk 3 4 (nat_lit 8) A1 E1 tE1 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 1. -/
def tL1 : LineCont.Pack.Tab := (.node .leaf (nat_lit 12561) (nat_lit 2) .leaf)
theorem labs1 : tL1.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V1 (nat_lit 44) tP1 tQ1 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 1 with their checks. -/
noncomputable def cert1 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 8), A1, E1, tE1, tL1, _, class1, codes1, labs1⟩

/-- The orders for the states without numerators. -/
def tP2 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ2 : LineCont.Pack.Tab := .leaf
theorem hP2 : tP2.all (stepPk (nat_lit 2290649224) (nat_lit 15) As2 tP2) = true :=
  by decide +kernel
theorem hQ2 : tQ2.all (stepQk (nat_lit 2290649224) (nat_lit 559240) (nat_lit 32) Et2 tP2 tQ2) =
  true :=
  by decide +kernel
theorem class2 : PoleClass 3 4 A2 E2 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V2 (nat_lit 32)
  tP2 tQ2 p l :=
  poleClass_of_checks F2 (As := As2) (nz := (nat_lit 15)) (Es := Es2)
    (Et := Et2) (C := C2) (mk := (nat_lit 1200653599930071594820600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP2 hQ2 (by decide +kernel)
theorem codes2 : codesOk 3 4 (nat_lit 9) A2 E2 tE2 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 2. -/
def tL2 : LineCont.Pack.Tab := (.node .leaf (nat_lit 13089) (nat_lit 0) .leaf)
theorem labs2 : tL2.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V2 (nat_lit 32) tP2 tQ2 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 2 with their checks. -/
noncomputable def cert2 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 9), A2, E2, tE2, tL2, _, class2, codes2, labs2⟩

/-- The orders for the states without numerators. -/
def tP3 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ3 : LineCont.Pack.Tab := .leaf
theorem hP3 : tP3.all (stepPk (nat_lit 586406201480) (nat_lit 63) As3 tP3) = true :=
  by decide +kernel
theorem hQ3 : tQ3.all (stepQk (nat_lit 586406201480) (nat_lit 559240) (nat_lit 40) Et3 tP3 tQ3) =
  true :=
  by decide +kernel
theorem class3 : PoleClass 3 4 A3 E3 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V3 (nat_lit 40)
  tP3 tQ3 p l :=
  poleClass_of_checks F3 (As := As3) (nz := (nat_lit 63)) (Es := Es3)
    (Et := Et3) (C := C3) (mk := (nat_lit 1258976549200274752610606507000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP3 hQ3 (by decide +kernel)
theorem codes3 : codesOk 3 4 (nat_lit 11) A3 E3 tE3 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 3. -/
def tL3 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 12833) (nat_lit 0) .leaf) (nat_lit
  12849) (nat_lit 0) (.node .leaf
  (nat_lit 13089) (nat_lit 0) .leaf))
theorem labs3 : tL3.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V3 (nat_lit 40) tP3 tQ3 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 3 with their checks. -/
noncomputable def cert3 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 11), A3, E3, tE3, tL3, _, class3, codes3, labs3⟩

/-- The orders for the states without numerators. -/
def tP4 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ4 : LineCont.Pack.Tab := .leaf
theorem hP4 : tP4.all (stepPk (nat_lit 586406201480) (nat_lit 63) As4 tP4) = true :=
  by decide +kernel
theorem hQ4 : tQ4.all (stepQk (nat_lit 586406201480) (nat_lit 559240) (nat_lit 40) Et4 tP4 tQ4) =
  true :=
  by decide +kernel
theorem class4 : PoleClass 3 4 A4 E4 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V4 (nat_lit 40)
  tP4 tQ4 p l :=
  poleClass_of_checks F4 (As := As4) (nz := (nat_lit 63)) (Es := Es4)
    (Et := Et4) (C := C4) (mk := (nat_lit 1258976549200274752610606507000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP4 hQ4 (by decide +kernel)
theorem codes4 : codesOk 3 4 (nat_lit 13) A4 E4 tE4 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 4. -/
def tL4 : LineCont.Pack.Tab := (.node .leaf (nat_lit 12578) (nat_lit 0) .leaf)
theorem labs4 : tL4.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V4 (nat_lit 40) tP4 tQ4 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 4 with their checks. -/
noncomputable def cert4 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 13), A4, E4, tE4, tL4, _, class4, codes4, labs4⟩

/-- The orders for the states without numerators. -/
def tP5 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ5 : LineCont.Pack.Tab := .leaf
theorem hP5 : tP5.all (stepPk (nat_lit 2401919801264264) (nat_lit 511) As5 tP5) = true :=
  by decide +kernel
theorem hQ5 : tQ5.all (stepQk (nat_lit 2401919801264264) (nat_lit 559240) (nat_lit 52) Et5 tP5
  tQ5) = true :=
  by decide +kernel
theorem class5 : PoleClass 3 4 A5 E5 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V5 (nat_lit 52)
  tP5 tQ5 p l :=
  poleClass_of_checks F5 (As := As5) (nz := (nat_lit 511)) (Es := Es5)
    (Et := Et5) (C := C5) (mk := (nat_lit 1351815776311528754169261392573515162616))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP5 hQ5 (by decide +kernel)
theorem codes5 : codesOk 3 4 (nat_lit 14) A5 E5 tE5 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 5. -/
def tL5 : LineCont.Pack.Tab := (.node .leaf (nat_lit 8737) (nat_lit 0) .leaf)
theorem labs5 : tL5.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V5 (nat_lit 52) tP5 tQ5 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 5 with their checks. -/
noncomputable def cert5 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 14), A5, E5, tE5, tL5, _, class5, codes5, labs5⟩

/-- The orders for the states without numerators. -/
def tP6 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ6 : LineCont.Pack.Tab := .leaf
theorem hP6 : tP6.all (stepPk (nat_lit 9838263505978427528) (nat_lit 4095) As6 tP6) = true :=
  by decide +kernel
theorem hQ6 : tQ6.all (stepQk (nat_lit 9838263505978427528) (nat_lit 559240) (nat_lit 64) Et6 tP6
  tQ6) = true :=
  by decide +kernel
theorem class6 : PoleClass 3 4 A6 E6 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V6 (nat_lit 64)
  tP6 tQ6 p l :=
  poleClass_of_checks F6 (As := As6) (nz := (nat_lit 4095)) (Es := Es6)
    (Et := Et6) (C := C6) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP6 hQ6 (by decide +kernel)
theorem codes6 : codesOk 3 4 (nat_lit 17) A6 E6 tE6 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 6. -/
def tL6 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 8722) (nat_lit 0) .leaf) (nat_lit
  8737) (nat_lit 0) (.node .leaf
  (nat_lit 12833) (nat_lit 0) .leaf))
theorem labs6 : tL6.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V6 (nat_lit 64) tP6 tQ6 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 6 with their checks. -/
noncomputable def cert6 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 17), A6, E6, tE6, tL6, _, class6, codes6, labs6⟩

/-- The orders for the states without numerators. -/
def tP7 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 0) (nat_lit 0) .leaf) (nat_lit
  65536) (nat_lit 33) .leaf)
  (nat_lit 69632) (nat_lit 26) (.node .leaf (nat_lit 135168) (nat_lit 34) .leaf))
/-- The orders for the states with numerators. -/
def tQ7 : LineCont.Pack.Tab := .leaf
theorem hP7 : tP7.all (stepPk (nat_lit 150119987579016) (nat_lit 127) As7 tP7) = true :=
  by decide +kernel
theorem hQ7 : tQ7.all (stepQk (nat_lit 150119987579016) (nat_lit 8947848) (nat_lit 48) Et7 tP7
  tQ7) = true :=
  by decide +kernel
theorem class7 : PoleClass 3 5 A7 E7 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V7 (nat_lit 48) tP7 tQ7 p l :=
  poleClass_of_checks F7 (As := As7) (nz := (nat_lit 127)) (Es := Es7)
    (Et := Et7) (C := C7) (mk := (nat_lit 1320132594054227298993419328685073400))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP7 hQ7 (by decide +kernel)
theorem codes7 : codesOk 3 5 (nat_lit 19) A7 E7 tE7 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 7. -/
def tL7 : LineCont.Pack.Tab := (.node .leaf (nat_lit 69921) (nat_lit 2) .leaf)
theorem labs7 : tL7.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V7
  (nat_lit 48) tP7 tQ7 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 7 with their checks. -/
noncomputable def cert7 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 19), A7, E7, tE7, tL7, _, class7, codes7, labs7⟩

/-- The orders for the states without numerators. -/
def tP8 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ8 : LineCont.Pack.Tab := .leaf
theorem hP8 : tP8.all (stepPk (nat_lit 9382499223688) (nat_lit 63) As8 tP8) = true :=
  by decide +kernel
theorem hQ8 : tQ8.all (stepQk (nat_lit 9382499223688) (nat_lit 8947848) (nat_lit 44) Et8 tP8 tQ8)
  = true :=
  by decide +kernel
theorem class8 : PoleClass 3 5 A8 E8 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V8 (nat_lit 44) tP8 tQ8 p l :=
  poleClass_of_checks F8 (As := As8) (nz := (nat_lit 63)) (Es := Es8)
    (Et := Et8) (C := C8) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP8 hQ8 (by decide +kernel)
theorem codes8 : codesOk 3 5 (nat_lit 24) A8 E8 tE8 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 8. -/
def tL8 : LineCont.Pack.Tab := (.node .leaf (nat_lit 201233) (nat_lit 0) .leaf)
theorem labs8 : tL8.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V8
  (nat_lit 44) tP8 tQ8 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 8 with their checks. -/
noncomputable def cert8 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 24), A8, E8, tE8, tL8, _, class8, codes8, labs8⟩

/-- The orders for the states without numerators. -/
def tP9 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ9 : LineCont.Pack.Tab := .leaf
theorem hP9 : tP9.all (stepPk (nat_lit 157412216095654840456) (nat_lit 4095) As9 tP9) = true :=
  by decide +kernel
theorem hQ9 : tQ9.all (stepQk (nat_lit 157412216095654840456) (nat_lit 8947848) (nat_lit 68) Et9
  tP9 tQ9) = true :=
  by decide +kernel
theorem class9 : PoleClass 3 5 A9 E9 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V9 (nat_lit 68) tP9 tQ9 p l :=
  poleClass_of_checks F9 (As := As9) (nz := (nat_lit 4095)) (Es := Es9)
    (Et := Et9) (C := C9) (mk := (nat_lit 1486337164665566081771673940372138214195227490509816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP9 hQ9 (by decide +kernel)
theorem codes9 : codesOk 3 5 (nat_lit 26) A9 E9 tE9 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 9. -/
def tL9 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 135697) (nat_lit 0) .leaf) (nat_lit
  139537) (nat_lit 0) (.node
  .leaf (nat_lit 143633) (nat_lit 0) .leaf))
theorem labs9 : tL9.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V9
  (nat_lit 68) tP9 tQ9 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 9 with their checks. -/
noncomputable def cert9 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 26), A9, E9, tE9, tL9, _, class9, codes9, labs9⟩

/-- The orders for the states without numerators. -/
def tP10 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ10 : LineCont.Pack.Tab := .leaf
theorem hP10 : tP10.all (stepPk (nat_lit 38430716820228232) (nat_lit 511) As10 tP10) = true :=
  by decide +kernel
theorem hQ10 : tQ10.all (stepQk (nat_lit 38430716820228232) (nat_lit 8947848) (nat_lit 56) Et10
  tP10 tQ10) = true :=
  by decide +kernel
theorem class10 : PoleClass 3 5 A10 E10 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V10 (nat_lit 56) tP10 tQ10 p l :=
  poleClass_of_checks F10 (As := As10) (nz := (nat_lit 511)) (Es := Es10)
    (Et := Et10) (C := C10) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP10 hQ10 (by decide +kernel)
theorem codes10 : codesOk 3 5 (nat_lit 27) A10 E10 tE10 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 10. -/
def tL10 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf) (nat_lit
  139538) (nat_lit 0) (.node
  .leaf (nat_lit 143633) (nat_lit 0) .leaf))
theorem labs10 : tL10.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V10
  (nat_lit 56) tP10 tQ10 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 10 with their checks. -/
noncomputable def cert10 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 27), A10, E10, tE10, tL10, _, class10, codes10, labs10⟩

/-- The orders for the states without numerators. -/
def tP11 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ11 : LineCont.Pack.Tab := .leaf
theorem hP11 : tP11.all (stepPk (nat_lit 38430716820228232) (nat_lit 511) As11 tP11) = true :=
  by decide +kernel
theorem hQ11 : tQ11.all (stepQk (nat_lit 38430716820228232) (nat_lit 8947848) (nat_lit 56) Et11
  tP11 tQ11) = true :=
  by decide +kernel
theorem class11 : PoleClass 3 5 A11 E11 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V11 (nat_lit 56) tP11 tQ11 p l :=
  poleClass_of_checks F11 (As := As11) (nz := (nat_lit 511)) (Es := Es11)
    (Et := Et11) (C := C11) (mk := (nat_lit 1384259354943005444269323665995279526519800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP11 hQ11 (by decide +kernel)
theorem codes11 : codesOk 3 5 (nat_lit 28) A11 E11 tE11 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 11. -/
def tL11 : LineCont.Pack.Tab := (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf)
theorem labs11 : tL11.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V11
  (nat_lit 56) tP11 tQ11 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 11 with their checks. -/
noncomputable def cert11 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 28), A11, E11, tE11, tL11, _, class11, codes11, labs11⟩

/-- The orders for the states without numerators. -/
def tP12 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ12 : LineCont.Pack.Tab := .leaf
theorem hP12 : tP12.all (stepPk (nat_lit 9382499223688) (nat_lit 63) As12 tP12) = true :=
  by decide +kernel
theorem hQ12 : tQ12.all (stepQk (nat_lit 9382499223688) (nat_lit 8947848) (nat_lit 44) Et12 tP12
  tQ12) = true :=
  by decide +kernel
theorem class12 : PoleClass 3 5 A12 E12 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V12 (nat_lit 44) tP12 tQ12 p l :=
  poleClass_of_checks F12 (As := As12) (nz := (nat_lit 63)) (Es := Es12)
    (Et := Et12) (C := C12) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP12 hQ12 (by decide +kernel)
theorem codes12 : codesOk 3 5 (nat_lit 29) A12 E12 tE12 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 12. -/
def tL12 : LineCont.Pack.Tab := (.node .leaf (nat_lit 74273) (nat_lit 0) .leaf)
theorem labs12 : tL12.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V12
  (nat_lit 44) tP12 tQ12 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 12 with their checks. -/
noncomputable def cert12 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 29), A12, E12, tE12, tL12, _, class12, codes12, labs12⟩

/-- The orders for the states without numerators. -/
def tP13 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ13 : LineCont.Pack.Tab := .leaf
theorem hP13 : tP13.all (stepPk (nat_lit 614891469123651720) (nat_lit 1023) As13 tP13) = true :=
  by decide +kernel
theorem hQ13 : tQ13.all (stepQk (nat_lit 614891469123651720) (nat_lit 8947848) (nat_lit 60) Et13
  tP13 tQ13) = true :=
  by decide +kernel
theorem class13 : PoleClass 3 5 A13 E13 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V13 (nat_lit 60) tP13 tQ13 p l :=
  poleClass_of_checks F13 (As := As13) (nz := (nat_lit 1023)) (Es := Es13)
    (Et := Et13) (C := C13) (mk := (nat_lit 1417481579461637574931787433979166235156276216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP13 hQ13 (by decide +kernel)
theorem codes13 : codesOk 3 5 (nat_lit 32) A13 E13 tE13 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 13. -/
def tL13 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf) (nat_lit
  143633) (nat_lit 0) (.node
  .leaf (nat_lit 205073) (nat_lit 0) .leaf))
theorem labs13 : tL13.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V13
  (nat_lit 60) tP13 tQ13 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 13 with their checks. -/
noncomputable def cert13 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 32), A13, E13, tE13, tL13, _, class13, codes13, labs13⟩

/-- The orders for the states without numerators. -/
def tP14 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ14 : LineCont.Pack.Tab := .leaf
theorem hP14 : tP14.all (stepPk (nat_lit 157412216095654840456) (nat_lit 4095) As14 tP14) = true :=
  by decide +kernel
theorem hQ14 : tQ14.all (stepQk (nat_lit 157412216095654840456) (nat_lit 8947848) (nat_lit 68)
  Et14 tP14 tQ14) = true :=
  by decide +kernel
theorem class14 : PoleClass 3 5 A14 E14 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V14 (nat_lit 68) tP14 tQ14 p l :=
  poleClass_of_checks F14 (As := As14) (nz := (nat_lit 4095)) (Es := Es14)
    (Et := Et14) (C := C14) (mk := (nat_lit 1486337164665566081771673940372138214195227490509816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP14 hQ14 (by decide +kernel)
theorem codes14 : codesOk 3 5 (nat_lit 33) A14 E14 tE14 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 14. -/
def tL14 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf) (nat_lit
  205073) (nat_lit 0) .leaf)
theorem labs14 : tL14.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V14
  (nat_lit 68) tP14 tQ14 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 14 with their checks. -/
noncomputable def cert14 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 33), A14, E14, tE14, tL14, _, class14, codes14, labs14⟩

/-- The orders for the states without numerators. -/
def tP15 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ15 : LineCont.Pack.Tab := .leaf
theorem hP15 : tP15.all (stepPk (nat_lit 157412216095654840456) (nat_lit 4095) As15 tP15) = true :=
  by decide +kernel
theorem hQ15 : tQ15.all (stepQk (nat_lit 157412216095654840456) (nat_lit 8947848) (nat_lit 68)
  Et15 tP15 tQ15) = true :=
  by decide +kernel
theorem class15 : PoleClass 3 5 A15 E15 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)] V15 (nat_lit 68) tP15 tQ15 p l :=
  poleClass_of_checks F15 (As := As15) (nz := (nat_lit 4095)) (Es := Es15)
    (Et := Et15) (C := C15) (mk := (nat_lit 1486337164665566081771673940372138214195227490509816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP15 hQ15 (by decide +kernel)
theorem codes15 : codesOk 3 5 (nat_lit 37) A15 E15 tE15 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 15. -/
def tL15 : LineCont.Pack.Tab := (.node .leaf (nat_lit 139537) (nat_lit 0) .leaf)
theorem labs15 : tL15.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V15
  (nat_lit 68) tP15 tQ15 (v % 8) (decL 5 y)) = true :=
  by decide +kernel
/-- The tables of the class 15 with their checks. -/
noncomputable def cert15 : ClassCert 3 :=
  ⟨(nat_lit 5), (nat_lit 37), A15, E15, tE15, tL15, _, class15, codes15, labs15⟩

/-- The orders for the states without numerators. -/
def tP16 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ16 : LineCont.Pack.Tab := .leaf
theorem hP16 : tP16.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 16383) As16 tP16) =
  true :=
  by decide +kernel
theorem hQ16 : tQ16.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 143165576) (nat_lit
  80) Et16 tP16 tQ16) = true :=
  by decide +kernel
theorem class16 : PoleClass 3 6 A16 E16 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V16 (nat_lit 80) tP16 tQ16 p l :=
  poleClass_of_checks F16 (As := As16) (nz := (nat_lit 16383)) (Es := Es16)
    (Et := Et16) (C := C16) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP16 hQ16 (by decide +kernel)
theorem codes16 : codesOk 3 6 (nat_lit 42) A16 E16 tE16 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 16. -/
def tL16 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 1184017) (nat_lit 0) .leaf) (nat_lit
  2167057) (nat_lit 0) .leaf)
theorem labs16 : tL16.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V16 (nat_lit 80) tP16 tQ16 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 16 with their checks. -/
noncomputable def cert16 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 42), A16, E16, tE16, tL16, _, class16, codes16, labs16⟩

/-- The orders for the states without numerators. -/
def tP17 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ17 : LineCont.Pack.Tab := .leaf
theorem hP17 : tP17.all (stepPk (nat_lit 9838263505978427528) (nat_lit 1023) As17 tP17) = true :=
  by decide +kernel
theorem hQ17 : tQ17.all (stepQk (nat_lit 9838263505978427528) (nat_lit 143165576) (nat_lit 64)
  Et17 tP17 tQ17) = true :=
  by decide +kernel
theorem class17 : PoleClass 3 6 A17 E17 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V17 (nat_lit 64) tP17 tQ17 p l :=
  poleClass_of_checks F17 (As := As17) (nz := (nat_lit 1023)) (Es := Es17)
    (Et := Et17) (C := C17) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP17 hQ17 (by decide +kernel)
theorem codes17 : codesOk 3 6 (nat_lit 44) A17 E17 tE17 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 17. -/
def tL17 : LineCont.Pack.Tab := (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf)
theorem labs17 : tL17.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V17 (nat_lit 64) tP17 tQ17 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 17 with their checks. -/
noncomputable def cert17 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 44), A17, E17, tE17, tL17, _, class17, codes17, labs17⟩

/-- The orders for the states without numerators. -/
def tP18 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ18 : LineCont.Pack.Tab := .leaf
theorem hP18 : tP18.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As18 tP18) = true
  :=
  by decide +kernel
theorem hQ18 : tQ18.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et18 tP18 tQ18) = true :=
  by decide +kernel
theorem class18 : PoleClass 3 6 A18 E18 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V18 (nat_lit 72) tP18 tQ18 p l :=
  poleClass_of_checks F18 (As := As18) (nz := (nat_lit 4095)) (Es := Es18)
    (Et := Et18) (C := C18) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP18 hQ18 (by decide +kernel)
theorem codes18 : codesOk 3 6 (nat_lit 47) A18 E18 tE18 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 18. -/
def tL18 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf) (nat_lit
  2167313) (nat_lit 0) (.node
  .leaf (nat_lit 3215633) (nat_lit 0) .leaf))
theorem labs18 : tL18.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V18 (nat_lit 72) tP18 tQ18 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 18 with their checks. -/
noncomputable def cert18 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 47), A18, E18, tE18, tL18, _, class18, codes18, labs18⟩

/-- The orders for the states without numerators. -/
def tP19 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ19 : LineCont.Pack.Tab := .leaf
theorem hP19 : tP19.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 32767) As19 tP19) =
  true :=
  by decide +kernel
theorem hQ19 : tQ19.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 143165576) (nat_lit
  84) Et19 tP19 tQ19) = true :=
  by decide +kernel
theorem class19 : PoleClass 3 6 A19 E19 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V19 (nat_lit 84) tP19 tQ19 p l :=
  poleClass_of_checks F19 (As := As19) (nz := (nat_lit 32767)) (Es := Es19)
    (Et := Et19) (C := C19) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP19 hQ19 (by decide +kernel)
theorem codes19 : codesOk 3 6 (nat_lit 48) A19 E19 tE19 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 19. -/
def tL19 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 1184017) (nat_lit 0) .leaf) (nat_lit
  2167057) (nat_lit 0) (.node
  .leaf (nat_lit 2171153) (nat_lit 0) .leaf))
theorem labs19 : tL19.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V19 (nat_lit 84) tP19 tQ19 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 19 with their checks. -/
noncomputable def cert19 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 48), A19, E19, tE19, tL19, _, class19, codes19, labs19⟩

/-- The orders for the states without numerators. -/
def tP20 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ20 : LineCont.Pack.Tab := .leaf
theorem hP20 : tP20.all (stepPk (nat_lit 157412216095654840456) (nat_lit 2047) As20 tP20) = true :=
  by decide +kernel
theorem hQ20 : tQ20.all (stepQk (nat_lit 157412216095654840456) (nat_lit 143165576) (nat_lit 68)
  Et20 tP20 tQ20) = true :=
  by decide +kernel
theorem class20 : PoleClass 3 6 A20 E20 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V20 (nat_lit 68) tP20 tQ20 p l :=
  poleClass_of_checks F20 (As := As20) (nz := (nat_lit 2047)) (Es := Es20)
    (Et := Et20) (C := C20) (mk := (nat_lit 1486337164665566081771673940372138214195227490509816))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP20 hQ20 (by decide +kernel)
theorem codes20 : codesOk 3 6 (nat_lit 48) A20 E20 tE20 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 20. -/
def tL20 : LineCont.Pack.Tab := (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf)
theorem labs20 : tL20.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V20 (nat_lit 68) tP20 tQ20 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 20 with their checks. -/
noncomputable def cert20 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 48), A20, E20, tE20, tL20, _, class20, codes20, labs20⟩

/-- The orders for the states without numerators. -/
def tP21 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ21 : LineCont.Pack.Tab := .leaf
theorem hP21 : tP21.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As21 tP21) = true
  :=
  by decide +kernel
theorem hQ21 : tQ21.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et21 tP21 tQ21) = true :=
  by decide +kernel
theorem class21 : PoleClass 3 6 A21 E21 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V21 (nat_lit 72) tP21 tQ21 p l :=
  poleClass_of_checks F21 (As := As21) (nz := (nat_lit 4095)) (Es := Es21)
    (Et := Et21) (C := C21) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP21 hQ21 (by decide +kernel)
theorem codes21 : codesOk 3 6 (nat_lit 49) A21 E21 tE21 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 21. -/
def tL21 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf)
  (nat_lit 2167073) (nat_lit 0)
  .leaf) (nat_lit 2171153) (nat_lit 0) (.node .leaf (nat_lit 3215633) (nat_lit 0) .leaf))
theorem labs21 : tL21.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V21 (nat_lit 72) tP21 tQ21 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 21 with their checks. -/
noncomputable def cert21 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 49), A21, E21, tE21, tL21, _, class21, codes21, labs21⟩

/-- The orders for the states without numerators. -/
def tP22 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ22 : LineCont.Pack.Tab := .leaf
theorem hP22 : tP22.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 8191) As22 tP22) = true
  :=
  by decide +kernel
theorem hQ22 : tQ22.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 143165576) (nat_lit 76)
  Et22 tP22 tQ22) = true :=
  by decide +kernel
theorem class22 : PoleClass 3 6 A22 E22 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V22 (nat_lit 76) tP22 tQ22 p l :=
  poleClass_of_checks F22 (As := As22) (nz := (nat_lit 8191)) (Es := Es22)
    (Et := Et22) (C := C22) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP22 hQ22 (by decide +kernel)
theorem codes22 : codesOk 3 6 (nat_lit 52) A22 E22 tE22 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 22. -/
def tL22 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf) (nat_lit
  3215633) (nat_lit 0) .leaf)
theorem labs22 : tL22.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V22 (nat_lit 76) tP22 tQ22 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 22 with their checks. -/
noncomputable def cert22 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 52), A22, E22, tE22, tL22, _, class22, codes22, labs22⟩

/-- The orders for the states without numerators. -/
def tP23 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ23 : LineCont.Pack.Tab := .leaf
theorem hP23 : tP23.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 8191) As23 tP23) = true
  :=
  by decide +kernel
theorem hQ23 : tQ23.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 143165576) (nat_lit 76)
  Et23 tP23 tQ23) = true :=
  by decide +kernel
theorem class23 : PoleClass 3 6 A23 E23 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V23 (nat_lit 76) tP23 tQ23 p l :=
  poleClass_of_checks F23 (As := As23) (nz := (nat_lit 8191)) (Es := Es23)
    (Et := Et23) (C := C23) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP23 hQ23 (by decide +kernel)
theorem codes23 : codesOk 3 6 (nat_lit 56) A23 E23 tE23 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 23. -/
def tL23 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf) (nat_lit
  2171153) (nat_lit 0) .leaf)
theorem labs23 : tL23.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V23 (nat_lit 76) tP23 tQ23 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 23 with their checks. -/
noncomputable def cert23 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 56), A23, E23, tE23, tL23, _, class23, codes23, labs23⟩

/-- The orders for the states without numerators. -/
def tP24 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ24 : LineCont.Pack.Tab := .leaf
theorem hP24 : tP24.all (stepPk (nat_lit 9838263505978427528) (nat_lit 1023) As24 tP24) = true :=
  by decide +kernel
theorem hQ24 : tQ24.all (stepQk (nat_lit 9838263505978427528) (nat_lit 143165576) (nat_lit 64)
  Et24 tP24 tQ24) = true :=
  by decide +kernel
theorem class24 : PoleClass 3 6 A24 E24 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V24 (nat_lit 64) tP24 tQ24 p l :=
  poleClass_of_checks F24 (As := As24) (nz := (nat_lit 1023)) (Es := Es24)
    (Et := Et24) (C := C24) (mk := (nat_lit 1451501137368716876730150332394666224800026846200))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP24 hQ24 (by decide +kernel)
theorem codes24 : codesOk 3 6 (nat_lit 59) A24 E24 tE24 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 24. -/
def tL24 : LineCont.Pack.Tab := (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf)
theorem labs24 : tL24.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V24 (nat_lit 64) tP24 tQ24 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 24 with their checks. -/
noncomputable def cert24 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 59), A24, E24, tE24, tL24, _, class24, codes24, labs24⟩

/-- The orders for the states without numerators. -/
def tP25 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ25 : LineCont.Pack.Tab := .leaf
theorem hP25 : tP25.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 16383) As25 tP25) =
  true :=
  by decide +kernel
theorem hQ25 : tQ25.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 143165576) (nat_lit
  80) Et25 tP25 tQ25) = true :=
  by decide +kernel
theorem class25 : PoleClass 3 6 A25 E25 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V25 (nat_lit 80) tP25 tQ25 p l :=
  poleClass_of_checks F25 (As := As25) (nz := (nat_lit 16383)) (Es := Es25)
    (Et := Et25) (C := C25) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP25 hQ25 (by decide +kernel)
theorem codes25 : codesOk 3 6 (nat_lit 60) A25 E25 tE25 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 25. -/
def tL25 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 1118737) (nat_lit 0) .leaf) (nat_lit
  1184017) (nat_lit 0) (.node
  .leaf (nat_lit 2167057) (nat_lit 0) .leaf))
theorem labs25 : tL25.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V25 (nat_lit 80) tP25 tQ25 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 25 with their checks. -/
noncomputable def cert25 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 60), A25, E25, tE25, tL25, _, class25, codes25, labs25⟩

end QED.FourLoop.SetThree.Num.PoleKey
