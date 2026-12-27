/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleKey.Cone10
public import QED.FourLoop.SetThree.Num.PoleKey.Cone11
public import QED.FourLoop.SetThree.Num.PoleKey.Cone12
public import QED.FourLoop.SetThree.Num.PoleKey.Cone13
public import QED.FourLoop.SetThree.Num.PoleKey.Cone14
public import QED.FourLoop.SetThree.Num.PoleKey.Cone15
public import QED.FourLoop.SetThree.Num.PoleKey.Cone16
public import QED.FourLoop.SetThree.Num.PoleKey.Cone17
public import QED.FourLoop.SetThree.Num.PoleKey.Cone18
public import QED.FourLoop.SetThree.Num.PoleKey.Cone19

/-!
# Classes of faces: tables of the pole orders

For the classes 26 to 35 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-- The orders for the states without numerators. -/
def tP26 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ26 : LineCont.Pack.Tab := .leaf
theorem hP26 : tP26.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As26 tP26) = true
  :=
  by decide +kernel
theorem hQ26 : tQ26.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et26 tP26 tQ26) = true :=
  by decide +kernel
theorem class26 : PoleClass 3 6 A26 E26 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V26 (nat_lit 72) tP26 tQ26 p l :=
  poleClass_of_checks F26 (As := As26) (nz := (nat_lit 4095)) (Es := Es26)
    (Et := Et26) (C := C26) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP26 hQ26 (by decide +kernel)
theorem codes26 : codesOk 3 6 (nat_lit 61) A26 E26 tE26 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 26. -/
def tL26 : LineCont.Pack.Tab := (.node .leaf (nat_lit 2232593) (nat_lit 0) .leaf)
theorem labs26 : tL26.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V26 (nat_lit 72) tP26 tQ26 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 26 with their checks. -/
noncomputable def cert26 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 61), A26, E26, tE26, tL26, _, class26, codes26, labs26⟩

/-- The orders for the states without numerators. -/
def tP27 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ27 : LineCont.Pack.Tab := .leaf
theorem hP27 : tP27.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 16383) As27 tP27) =
  true :=
  by decide +kernel
theorem hQ27 : tQ27.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 143165576) (nat_lit
  80) Et27 tP27 tQ27) = true :=
  by decide +kernel
theorem class27 : PoleClass 3 6 A27 E27 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V27 (nat_lit 80) tP27 tQ27 p l :=
  poleClass_of_checks F27 (As := As27) (nz := (nat_lit 16383)) (Es := Es27)
    (Et := Et27) (C := C27) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP27 hQ27 (by decide +kernel)
theorem codes27 : codesOk 3 6 (nat_lit 63) A27 E27 tE27 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 27. -/
def tL27 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 1118737) (nat_lit 0) .leaf)
  (nat_lit 1122577) (nat_lit 0)
  .leaf) (nat_lit 2167057) (nat_lit 0) (.node .leaf (nat_lit 2171153) (nat_lit 0) .leaf))
theorem labs27 : tL27.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V27 (nat_lit 80) tP27 tQ27 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 27 with their checks. -/
noncomputable def cert27 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 63), A27, E27, tE27, tL27, _, class27, codes27, labs27⟩

/-- The orders for the states without numerators. -/
def tP28 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ28 : LineCont.Pack.Tab := .leaf
theorem hP28 : tP28.all (stepPk (nat_lit 2518595457530477447304) (nat_lit 4095) As28 tP28) = true
  :=
  by decide +kernel
theorem hQ28 : tQ28.all (stepQk (nat_lit 2518595457530477447304) (nat_lit 143165576) (nat_lit 72)
  Et28 tP28 tQ28) = true :=
  by decide +kernel
theorem class28 : PoleClass 3 6 A28 E28 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V28 (nat_lit 72) tP28 tQ28 p l :=
  poleClass_of_checks F28 (As := As28) (nz := (nat_lit 4095)) (Es := Es28)
    (Et := Et28) (C := C28) (mk := (nat_lit
      1522009256617539667734194114941069531335912950282052600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP28 hQ28 (by decide +kernel)
theorem codes28 : codesOk 3 6 (nat_lit 66) A28 E28 tE28 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 28. -/
def tL28 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 2167057) (nat_lit 0) .leaf)
  (nat_lit 2167313) (nat_lit 0)
  .leaf) (nat_lit 2232593) (nat_lit 0) (.node .leaf (nat_lit 3215633) (nat_lit 0) .leaf))
theorem labs28 : tL28.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V28 (nat_lit 72) tP28 tQ28 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 28 with their checks. -/
noncomputable def cert28 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 66), A28, E28, tE28, tL28, _, class28, codes28, labs28⟩

/-- The orders for the states without numerators. -/
def tP29 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ29 : LineCont.Pack.Tab := .leaf
theorem hP29 : tP29.all (stepPk (nat_lit 644760437127802226509960) (nat_lit 16383) As29 tP29) =
  true :=
  by decide +kernel
theorem hQ29 : tQ29.all (stepQk (nat_lit 644760437127802226509960) (nat_lit 143165576) (nat_lit
  80) Et29 tP29 tQ29) = true :=
  by decide +kernel
theorem class29 : PoleClass 3 6 A29 E29 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V29 (nat_lit 80) tP29 tQ29 p l :=
  poleClass_of_checks F29 (As := As29) (nz := (nat_lit 16383)) (Es := Es29)
    (Et := Et29) (C := C29) (mk := (nat_lit
      1595942378266993274634050328268446924890086257754953588139000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP29 hQ29 (by decide +kernel)
theorem codes29 : codesOk 3 6 (nat_lit 71) A29 E29 tE29 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 29. -/
def tL29 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 1122577) (nat_lit 0) .leaf) (nat_lit
  1184017) (nat_lit 0) (.node
  .leaf (nat_lit 2167057) (nat_lit 0) .leaf))
theorem labs29 : tL29.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V29 (nat_lit 80) tP29 tQ29 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 29 with their checks. -/
noncomputable def cert29 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 71), A29, E29, tE29, tL29, _, class29, codes29, labs29⟩

/-- The orders for the states without numerators. -/
def tP30 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ30 : LineCont.Pack.Tab := .leaf
theorem hP30 : tP30.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 32767) As30 tP30) =
  true :=
  by decide +kernel
theorem hQ30 : tQ30.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 143165576) (nat_lit
  84) Et30 tP30 tQ30) = true :=
  by decide +kernel
theorem class30 : PoleClass 3 6 A30 E30 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V30 (nat_lit 84) tP30 tQ30 p l :=
  poleClass_of_checks F30 (As := As30) (nz := (nat_lit 32767)) (Es := Es30)
    (Et := Et30) (C := C30) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP30 hQ30 (by decide +kernel)
theorem codes30 : codesOk 3 6 (nat_lit 79) A30 E30 tE30 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 30. -/
def tL30 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 1118497) (nat_lit 0) .leaf) (nat_lit
  1122577) (nat_lit 0) .leaf)
theorem labs30 : tL30.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)] V30 (nat_lit 84) tP30 tQ30 (v % 8) (decL 6 y)) = true :=
  by decide +kernel
/-- The tables of the class 30 with their checks. -/
noncomputable def cert30 : ClassCert 3 :=
  ⟨(nat_lit 6), (nat_lit 79), A30, E30, tE30, tL30, _, class30, codes30, labs30⟩

/-- The orders for the states without numerators. -/
def tP31 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ31 : LineCont.Pack.Tab := .leaf
theorem hP31 : tP31.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 16383) As31 tP31) =
  true :=
  by decide +kernel
theorem hQ31 : tQ31.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 2290649224) (nat_lit
  84) Et31 tP31 tQ31) = true :=
  by decide +kernel
theorem class31 : PoleClass 3 7 A31 E31 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V31 (nat_lit 84) tP31 tQ31 p l
  :=
  poleClass_of_checks F31 (As := As31) (nz := (nat_lit 16383)) (Es := Es31)
    (Et := Et31) (C := C31) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP31 hQ31 (by decide +kernel)
theorem codes31 : codesOk 3 7 (nat_lit 84) A31 E31 tE31 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 31. -/
def tL31 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 17895697) (nat_lit 0) .leaf) (nat_lit
  17961233) (nat_lit 0) .leaf)
theorem labs31 : tL31.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V31 (nat_lit 84) tP31 tQ31 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 31 with their checks. -/
noncomputable def cert31 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 84), A31, E31, tE31, tL31, _, class31, codes31, labs31⟩

/-- The orders for the states without numerators. -/
def tP32 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ32 : LineCont.Pack.Tab := .leaf
theorem hP32 : tP32.all (stepPk (nat_lit 40297527320487639156872) (nat_lit 4095) As32 tP32) = true
  :=
  by decide +kernel
theorem hQ32 : tQ32.all (stepQk (nat_lit 40297527320487639156872) (nat_lit 2290649224) (nat_lit
  76) Et32 tP32 tQ32) = true :=
  by decide +kernel
theorem class32 : PoleClass 3 7 A32 E32 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V32 (nat_lit 76) tP32 tQ32 p l
  :=
  poleClass_of_checks F32 (As := As32) (nz := (nat_lit 4095)) (Es := Es32)
    (Et := Et32) (C := C32) (mk := (nat_lit
      1558537478776360619759814773699655200087974861088821863416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP32 hQ32 (by decide +kernel)
theorem codes32 : codesOk 3 7 (nat_lit 86) A32 E32 tE32 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 32. -/
def tL32 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 17895697) (nat_lit 0) .leaf)
  (nat_lit 17895713) (nat_lit 0)
  .leaf) (nat_lit 17961233) (nat_lit 0) (.node (.node .leaf (nat_lit 17961249) (nat_lit 0) .leaf)
  (nat_lit 34672913) (nat_lit 0) .leaf))
theorem labs32 : tL32.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V32 (nat_lit 76) tP32 tQ32 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 32 with their checks. -/
noncomputable def cert32 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 86), A32, E32, tE32, tL32, _, class32, codes32, labs32⟩

/-- The orders for the states without numerators. -/
def tP33 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ33 : LineCont.Pack.Tab := .leaf
theorem hP33 : tP33.all (stepPk (nat_lit 10316166994044835624159368) (nat_lit 16383) As33 tP33) =
  true :=
  by decide +kernel
theorem hQ33 : tQ33.all (stepQk (nat_lit 10316166994044835624159368) (nat_lit 2290649224) (nat_lit
  84) Et33 tP33 tQ33) = true :=
  by decide +kernel
theorem class33 : PoleClass 3 7 A33 E33 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V33 (nat_lit 84) tP33 tQ33 p l
  :=
  poleClass_of_checks F33 (As := As33) (nz := (nat_lit 16383)) (Es := Es33)
    (Et := Et33) (C := C33) (mk := (nat_lit
      1634244995345401113225267536146889651087448327941072474254337016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP33 hQ33 (by decide +kernel)
theorem codes33 : codesOk 3 7 (nat_lit 102) A33 E33 tE33 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 33. -/
def tL33 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 17895697) (nat_lit 0) .leaf)
  (nat_lit 17895698) (nat_lit 0)
  (.node .leaf (nat_lit 17895713) (nat_lit 0) .leaf)) (nat_lit 17899793) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17961233) (nat_lit 0) .leaf) (nat_lit 18944273) (nat_lit 0) .leaf))
theorem labs33 : tL33.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V33 (nat_lit 84) tP33 tQ33 (v % 8) (decL 7
  y)) = true :=
  by decide +kernel
/-- The tables of the class 33 with their checks. -/
noncomputable def cert33 : ClassCert 3 :=
  ⟨(nat_lit 7), (nat_lit 102), A33, E33, tE33, tL33, _, class33, codes33, labs33⟩

/-- The orders for the states without numerators. -/
def tP34 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ34 : LineCont.Pack.Tab := .leaf
theorem hP34 : tP34.all (stepPk (nat_lit 676080320121722347464908376200) (nat_lit 131071) As34
  tP34) = true :=
  by decide +kernel
theorem hQ34 : tQ34.all (stepQk (nat_lit 676080320121722347464908376200) (nat_lit 36650387592)
  (nat_lit 100) Et34 tP34 tQ34) = true :=
  by decide +kernel
theorem class34 : PoleClass 3 8 A34 E34 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V34
  (nat_lit 100) tP34 tQ34 p l :=
  poleClass_of_checks F34 (As := As34) (nz := (nat_lit 131071)) (Es := Es34)
    (Et := Et34) (C := C34) (mk := (nat_lit
      1796871375017003521357956390041955559306608999576778058774573945381838644216))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP34 hQ34 (by decide +kernel)
theorem codes34 : codesOk 3 8 (nat_lit 161) A34 E34 tE34 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 34. -/
def tL34 : LineCont.Pack.Tab := (.node (.node .leaf (nat_lit 286331153) (nat_lit 0) .leaf)
  (nat_lit 286396689) (nat_lit 0)
  (.node .leaf (nat_lit 554766609) (nat_lit 0) .leaf))
theorem labs34 : tL34.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V34 (nat_lit 100)
  tP34 tQ34 (v % 8) (decL 8 y)) = true :=
  by decide +kernel
/-- The tables of the class 34 with their checks. -/
noncomputable def cert34 : ClassCert 3 :=
  ⟨(nat_lit 8), (nat_lit 161), A34, E34, tE34, tL34, _, class34, codes34, labs34⟩

/-- The orders for the states without numerators. -/
def tP35 : LineCont.Pack.Tab := (.node .leaf (nat_lit 0) (nat_lit 0) .leaf)
/-- The orders for the states with numerators. -/
def tQ35 : LineCont.Pack.Tab := .leaf
theorem hP35 : tP35.all (stepPk (nat_lit 42255020007607646716556773512) (nat_lit 65535) As35 tP35)
  = true :=
  by decide +kernel
theorem hQ35 : tQ35.all (stepQk (nat_lit 42255020007607646716556773512) (nat_lit 36650387592)
  (nat_lit 96) Et35 tP35 tQ35) = true :=
  by decide +kernel
theorem class35 : PoleClass 3 8 A35 E35 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3), (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V35
  (nat_lit 96) tP35 tQ35 p l :=
  poleClass_of_checks F35 (As := As35) (nz := (nat_lit 65535)) (Es := Es35)
    (Et := Et35) (C := C35) (mk := (nat_lit
      1754757202165042501326129287150347225885360351149197323022044868536951800))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP35 hQ35 (by decide +kernel)
theorem codes35 : codesOk 3 8 (nat_lit 166) A35 E35 tE35 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 35. -/
def tL35 : LineCont.Pack.Tab := (.node (.node (.node .leaf (nat_lit 286331153) (nat_lit 0) .leaf)
  (nat_lit 286331169) (nat_lit
  0) .leaf) (nat_lit 287379729) (nat_lit 0) (.node .leaf (nat_lit 303108369) (nat_lit 0) .leaf))
theorem labs35 : tL35.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3),
  (nat_lit 4), (nat_lit 5), (nat_lit 6), (nat_lit 7)] [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V35 (nat_lit 96)
  tP35 tQ35 (v % 8) (decL 8 y)) = true :=
  by decide +kernel
/-- The tables of the class 35 with their checks. -/
noncomputable def cert35 : ClassCert 3 :=
  ⟨(nat_lit 8), (nat_lit 166), A35, E35, tE35, tL35, _, class35, codes35, labs35⟩

end QED.FourLoop.SetThree.Num.PoleKey
