/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PoleAll.Cone1
public import QED.FourLoop.SetThree.Num.PoleAll.Cone2

/-!
# Classes of faces: tables of the pole orders

For the classes 0 to 6 of faces, a bound for the order of the pole at `d = 4` for
every power of the lines and every total power of the numerators that occurs in the labels.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-- The orders for the states without numerators. -/
def tP0 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 3) (nat_lit 1) (.node (.node
  .leaf (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 18) (nat_lit 2)
  (.node (.node (.node .leaf (nat_lit 19) (nat_lit 2) .leaf) (nat_lit 32) (nat_lit 9) (.node .leaf
  (nat_lit 33) (nat_lit 10) .leaf)) (nat_lit 34) (nat_lit 2) (.node (.node .leaf (nat_lit 35)
  (nat_lit 2) .leaf) (nat_lit 48) (nat_lit 9) .leaf))) (nat_lit 49) (nat_lit 10) (.node (.node
  (.node (.node .leaf (nat_lit 50) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17) (.node .leaf
  (nat_lit 257) (nat_lit 2) .leaf)) (nat_lit 258) (nat_lit 2) (.node (.node .leaf (nat_lit 259)
  (nat_lit 2) .leaf) (nat_lit 272) (nat_lit 10) .leaf)) (nat_lit 273) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 274) (nat_lit 3) .leaf) (nat_lit 275) (nat_lit 3) .leaf) (nat_lit 288)
  (nat_lit 10) (.node (.node .leaf (nat_lit 289) (nat_lit 11) .leaf) (nat_lit 290) (nat_lit 3)
  .leaf)))) (nat_lit 291) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 305)
  (nat_lit 11) .leaf) (nat_lit 306) (nat_lit 3) (.node .leaf (nat_lit 512) (nat_lit 17) .leaf))
  (nat_lit 513) (nat_lit 18) (.node (.node .leaf (nat_lit 514) (nat_lit 2) .leaf) (nat_lit 515)
  (nat_lit 2) .leaf)) (nat_lit 528) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 529) (nat_lit
  19) .leaf) (nat_lit 530) (nat_lit 3) (.node .leaf (nat_lit 531) (nat_lit 3) .leaf)) (nat_lit
  544) (nat_lit 10) (.node (.node .leaf (nat_lit 545) (nat_lit 11) .leaf) (nat_lit 546) (nat_lit
  3) .leaf))) (nat_lit 547) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 560) (nat_lit
  10) .leaf) (nat_lit 561) (nat_lit 11) (.node .leaf (nat_lit 562) (nat_lit 3) .leaf)) (nat_lit
  768) (nat_lit 17) (.node (.node .leaf (nat_lit 769) (nat_lit 18) .leaf) (nat_lit 770) (nat_lit
  2) .leaf)) (nat_lit 784) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 785) (nat_lit 19)
  .leaf) (nat_lit 786) (nat_lit 3) .leaf) (nat_lit 800) (nat_lit 10) (.node (.node .leaf (nat_lit
  801) (nat_lit 11) .leaf) (nat_lit 802) (nat_lit 3) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ0 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 1099511627827) (nat_lit
  26) .leaf) (nat_lit
  1099511628067) (nat_lit 27) (.node .leaf (nat_lit 1099511628082) (nat_lit 27) .leaf)) (nat_lit
  1099511628083) (nat_lit 27) (.node (.node .leaf (nat_lit 1099511628307) (nat_lit 27) .leaf)
  (nat_lit 1099511628322) (nat_lit 27) (.node .leaf (nat_lit 1099511628323) (nat_lit 27) .leaf)))
  (nat_lit 1099511628339) (nat_lit 27) (.node (.node (.node .leaf (nat_lit 1099511628547) (nat_lit
  26) .leaf) (nat_lit 1099511628562) (nat_lit 27) (.node .leaf (nat_lit 1099511628563) (nat_lit
  27) .leaf)) (nat_lit 1099511628577) (nat_lit 27) (.node (.node .leaf (nat_lit 1099511628579)
  (nat_lit 27) .leaf) (nat_lit 1099511628594) (nat_lit 27) (.node .leaf (nat_lit 1099511628595)
  (nat_lit 27) .leaf))))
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
def tL0 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 273)
  (nat_lit 3) .leaf) (nat_lit 274)
  (nat_lit 3) .leaf) (nat_lit 275) (nat_lit 2) (.node .leaf (nat_lit 276) (nat_lit 2) .leaf))
  (nat_lit 289) (nat_lit 3) (.node (.node .leaf (nat_lit 290) (nat_lit 3) .leaf) (nat_lit 291)
  (nat_lit 2) (.node .leaf (nat_lit 305) (nat_lit 2) .leaf))) (nat_lit 306) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 321) (nat_lit 2) .leaf) (nat_lit 529) (nat_lit 3) (.node .leaf
  (nat_lit 530) (nat_lit 3) .leaf)) (nat_lit 531) (nat_lit 2) (.node (.node .leaf (nat_lit 545)
  (nat_lit 3) .leaf) (nat_lit 546) (nat_lit 3) (.node .leaf (nat_lit 561) (nat_lit 2) .leaf))))
  (nat_lit 785) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 801) (nat_lit 2)
  .leaf) (nat_lit 4369) (nat_lit 3) .leaf) (nat_lit 4370) (nat_lit 3) (.node .leaf (nat_lit 4371)
  (nat_lit 3) .leaf)) (nat_lit 4372) (nat_lit 2) (.node (.node .leaf (nat_lit 4385) (nat_lit 3)
  .leaf) (nat_lit 4386) (nat_lit 3) (.node .leaf (nat_lit 4387) (nat_lit 3) .leaf))) (nat_lit
  4401) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4402) (nat_lit 3) .leaf) (nat_lit 4417)
  (nat_lit 2) (.node .leaf (nat_lit 4625) (nat_lit 3) .leaf)) (nat_lit 4627) (nat_lit 3) (.node
  (.node .leaf (nat_lit 4642) (nat_lit 3) .leaf) (nat_lit 4657) (nat_lit 3) (.node .leaf (nat_lit
  4897) (nat_lit 3) .leaf)))))
theorem labs0 : tL0.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2)] [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)] V0 (nat_lit 28) tP0 tQ0 (v % 8) (decL 3 y)) = true :=
  by decide +kernel
/-- The tables of the class 0 with their checks. -/
noncomputable def cert0 : ClassCert 3 :=
  ⟨(nat_lit 3), (nat_lit 4), A0, E0, tE0, tL0, _, class0, codes0, labs0⟩

/-- The orders for the states without numerators. -/
def tP1 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf
  (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 35) (nat_lit 2) (.node
  .leaf (nat_lit 48) (nat_lit 9) .leaf))) (nat_lit 49) (nat_lit 10) (.node (.node (.node (.node
  .leaf (nat_lit 50) (nat_lit 2) .leaf) (nat_lit 51) (nat_lit 2) .leaf) (nat_lit 256) (nat_lit 17)
  (.node (.node .leaf (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) .leaf)) (nat_lit
  272) (nat_lit 10) (.node (.node (.node .leaf (nat_lit 273) (nat_lit 3) .leaf) (nat_lit 274)
  (nat_lit 3) .leaf) (nat_lit 275) (nat_lit 3) (.node .leaf (nat_lit 288) (nat_lit 10) .leaf))))
  (nat_lit 289) (nat_lit 11) (.node (.node (.node (.node (.node .leaf (nat_lit 290) (nat_lit 3)
  .leaf) (nat_lit 291) (nat_lit 3) .leaf) (nat_lit 292) (nat_lit 3) (.node (.node .leaf (nat_lit
  304) (nat_lit 10) .leaf) (nat_lit 305) (nat_lit 11) .leaf)) (nat_lit 306) (nat_lit 3) (.node
  (.node (.node .leaf (nat_lit 307) (nat_lit 3) .leaf) (nat_lit 308) (nat_lit 3) .leaf) (nat_lit
  512) (nat_lit 17) (.node .leaf (nat_lit 513) (nat_lit 18) .leaf))) (nat_lit 514) (nat_lit 2)
  (.node (.node (.node (.node .leaf (nat_lit 515) (nat_lit 2) .leaf) (nat_lit 528) (nat_lit 18)
  .leaf) (nat_lit 529) (nat_lit 19) (.node (.node .leaf (nat_lit 530) (nat_lit 3) .leaf) (nat_lit
  531) (nat_lit 3) .leaf)) (nat_lit 532) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 544)
  (nat_lit 10) .leaf) (nat_lit 545) (nat_lit 11) .leaf) (nat_lit 546) (nat_lit 3) (.node .leaf
  (nat_lit 547) (nat_lit 3) .leaf))))) (nat_lit 548) (nat_lit 3) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 549) (nat_lit 3) .leaf) (nat_lit 560) (nat_lit 10) .leaf) (nat_lit
  561) (nat_lit 11) (.node (.node .leaf (nat_lit 562) (nat_lit 3) .leaf) (nat_lit 563) (nat_lit 3)
  .leaf)) (nat_lit 564) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 768) (nat_lit 17) .leaf)
  (nat_lit 769) (nat_lit 18) .leaf) (nat_lit 770) (nat_lit 2) (.node .leaf (nat_lit 771) (nat_lit
  2) .leaf))) (nat_lit 784) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 785) (nat_lit
  19) .leaf) (nat_lit 786) (nat_lit 3) .leaf) (nat_lit 787) (nat_lit 3) (.node (.node .leaf
  (nat_lit 788) (nat_lit 3) .leaf) (nat_lit 800) (nat_lit 10) .leaf)) (nat_lit 801) (nat_lit 11)
  (.node (.node (.node .leaf (nat_lit 802) (nat_lit 3) .leaf) (nat_lit 803) (nat_lit 3) .leaf)
  (nat_lit 804) (nat_lit 3) (.node .leaf (nat_lit 4096) (nat_lit 25) .leaf)))) (nat_lit 4112)
  (nat_lit 10) (.node (.node (.node (.node (.node .leaf (nat_lit 4128) (nat_lit 10) .leaf)
  (nat_lit 4144) (nat_lit 10) .leaf) (nat_lit 4352) (nat_lit 18) (.node (.node .leaf (nat_lit
  4368) (nat_lit 11) .leaf) (nat_lit 4384) (nat_lit 11) .leaf)) (nat_lit 4400) (nat_lit 11) (.node
  (.node (.node .leaf (nat_lit 4608) (nat_lit 18) .leaf) (nat_lit 4624) (nat_lit 19) .leaf)
  (nat_lit 4640) (nat_lit 11) (.node .leaf (nat_lit 4656) (nat_lit 11) .leaf))) (nat_lit 4864)
  (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit 4880) (nat_lit 19) .leaf) (nat_lit 4896)
  (nat_lit 11) .leaf) (nat_lit 8208) (nat_lit 26) (.node (.node .leaf (nat_lit 8224) (nat_lit 10)
  .leaf) (nat_lit 8448) (nat_lit 26) .leaf)) (nat_lit 8464) (nat_lit 27) (.node (.node (.node
  .leaf (nat_lit 8480) (nat_lit 11) .leaf) (nat_lit 8704) (nat_lit 18) .leaf) (nat_lit 8720)
  (nat_lit 19) (.node .leaf (nat_lit 8736) (nat_lit 11) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ1 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit 4503599627371058)
  (nat_lit 35) .leaf) (nat_lit
  4503599627371298) (nat_lit 35) .leaf) (nat_lit 4503599627371314) (nat_lit 35) (.node (.node
  .leaf (nat_lit 4503599627371315) (nat_lit 35) .leaf) (nat_lit 4503599627371316) (nat_lit 35)
  .leaf)) (nat_lit 4503599627374897) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  4503599627375137) (nat_lit 35) .leaf) (nat_lit 4503599627375153) (nat_lit 35) .leaf) (nat_lit
  4503599627375154) (nat_lit 35) (.node .leaf (nat_lit 4503599627375377) (nat_lit 35) .leaf)))
  (nat_lit 4503599627375393) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  4503599627375394) (nat_lit 35) .leaf) (nat_lit 4503599627375409) (nat_lit 35) .leaf) (nat_lit
  4503599627375410) (nat_lit 35) (.node .leaf (nat_lit 4503599627378992) (nat_lit 35) .leaf))
  (nat_lit 4503599627379232) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 4503599627379248)
  (nat_lit 35) .leaf) (nat_lit 4503599627379472) (nat_lit 35) .leaf) (nat_lit 4503599627379488)
  (nat_lit 35) (.node .leaf (nat_lit 4503599627379504) (nat_lit 35) .leaf))))
theorem hP1 : tP1.all (stepPk (nat_lit 36650387592) (nat_lit 31) As1 tP1) = true :=
  by decide +kernel
theorem hQ1 : tQ1.all (stepQk (nat_lit 36650387592) (nat_lit 559240) (nat_lit 36) Et1 tP1 tQ1) =
  true :=
  by decide +kernel
theorem class1 : PoleClass 3 4 A1 E1 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V1 (nat_lit 36)
  tP1 tQ1 p l :=
  poleClass_of_checks F1 (As := As1) (nz := (nat_lit 31)) (Es := Es1)
    (Et := Et1) (C := C1) (mk := (nat_lit 1229469286328393313096295416))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP1 hQ1 (by decide +kernel)
theorem codes1 : codesOk 3 4 (nat_lit 7) A1 E1 tE1 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 1. -/
def tL1 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4369)
  (nat_lit 3) .leaf) (nat_lit 4370)
  (nat_lit 3) .leaf) (nat_lit 4371) (nat_lit 3) (.node (.node .leaf (nat_lit 4385) (nat_lit 3)
  .leaf) (nat_lit 4386) (nat_lit 3) .leaf)) (nat_lit 4387) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 4401) (nat_lit 3) .leaf) (nat_lit 4402) (nat_lit 3) .leaf) (nat_lit 4625) (nat_lit 3)
  (.node (.node .leaf (nat_lit 4626) (nat_lit 3) .leaf) (nat_lit 4627) (nat_lit 3) .leaf)))
  (nat_lit 4641) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 4642) (nat_lit 3) .leaf)
  (nat_lit 4657) (nat_lit 3) .leaf) (nat_lit 4881) (nat_lit 2) (.node (.node .leaf (nat_lit 4882)
  (nat_lit 2) .leaf) (nat_lit 4897) (nat_lit 2) .leaf)) (nat_lit 8465) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 8466) (nat_lit 3) .leaf) (nat_lit 8481) (nat_lit 3) .leaf) (nat_lit 8497)
  (nat_lit 3) (.node (.node .leaf (nat_lit 8721) (nat_lit 3) .leaf) (nat_lit 8722) (nat_lit 3)
  .leaf)))) (nat_lit 8737) (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 12561)
  (nat_lit 2) .leaf) (nat_lit 12577) (nat_lit 2) .leaf) (nat_lit 69905) (nat_lit 3) (.node (.node
  .leaf (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) .leaf)) (nat_lit 69921)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 69922) (nat_lit 3) .leaf) (nat_lit 69937)
  (nat_lit 3) .leaf) (nat_lit 70161) (nat_lit 3) (.node (.node .leaf (nat_lit 70162) (nat_lit 3)
  .leaf) (nat_lit 70177) (nat_lit 3) .leaf))) (nat_lit 70193) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 70417) (nat_lit 3) .leaf) (nat_lit 70433) (nat_lit 3) .leaf) (nat_lit
  74001) (nat_lit 3) (.node (.node .leaf (nat_lit 74002) (nat_lit 3) .leaf) (nat_lit 74017)
  (nat_lit 3) .leaf)) (nat_lit 74033) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 74257)
  (nat_lit 3) .leaf) (nat_lit 74273) (nat_lit 3) .leaf) (nat_lit 78097) (nat_lit 3) (.node .leaf
  (nat_lit 78113) (nat_lit 3) .leaf)))))
theorem labs1 : tL1.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V1 (nat_lit 36) tP1 tQ1 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 1 with their checks. -/
noncomputable def cert1 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 7), A1, E1, tE1, tL1, _, class1, codes1, labs1⟩

/-- The orders for the states without numerators. -/
def tP2 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 0) (nat_lit 0) .leaf)
  (nat_lit 1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf)) (nat_lit 18) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 32) (nat_lit 9) .leaf)
  (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 34) (nat_lit 2) (.node .leaf (nat_lit 49) (nat_lit 10)
  .leaf))) (nat_lit 50) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17)
  .leaf) (nat_lit 257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) (.node .leaf (nat_lit 512)
  (nat_lit 17) .leaf)) (nat_lit 513) (nat_lit 18) (.node (.node .leaf (nat_lit 514) (nat_lit 2)
  .leaf) (nat_lit 769) (nat_lit 18) (.node .leaf (nat_lit 770) (nat_lit 2) .leaf)))) (nat_lit
  4096) (nat_lit 25) (.node (.node (.node (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf)
  (nat_lit 4098) (nat_lit 2) .leaf) (nat_lit 4112) (nat_lit 10) (.node .leaf (nat_lit 4113)
  (nat_lit 3) .leaf)) (nat_lit 4114) (nat_lit 3) (.node (.node .leaf (nat_lit 4128) (nat_lit 10)
  .leaf) (nat_lit 4129) (nat_lit 11) (.node .leaf (nat_lit 4130) (nat_lit 3) .leaf))) (nat_lit
  4131) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 4145) (nat_lit 11) .leaf) (nat_lit
  4146) (nat_lit 3) .leaf) (nat_lit 4147) (nat_lit 3) (.node .leaf (nat_lit 4352) (nat_lit 18)
  .leaf)) (nat_lit 4353) (nat_lit 3) (.node (.node .leaf (nat_lit 4354) (nat_lit 3) .leaf)
  (nat_lit 4370) (nat_lit 3) (.node .leaf (nat_lit 4371) (nat_lit 3) .leaf))))) (nat_lit 4608)
  (nat_lit 18) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4609) (nat_lit 19) .leaf)
  (nat_lit 4610) (nat_lit 3) .leaf) (nat_lit 4611) (nat_lit 3) (.node .leaf (nat_lit 4865)
  (nat_lit 19) .leaf)) (nat_lit 4866) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 4867)
  (nat_lit 3) .leaf) (nat_lit 8192) (nat_lit 25) .leaf) (nat_lit 8193) (nat_lit 26) (.node .leaf
  (nat_lit 8194) (nat_lit 2) .leaf))) (nat_lit 8208) (nat_lit 26) (.node (.node (.node (.node
  .leaf (nat_lit 8209) (nat_lit 27) .leaf) (nat_lit 8210) (nat_lit 3) .leaf) (nat_lit 8211)
  (nat_lit 3) (.node .leaf (nat_lit 8224) (nat_lit 10) .leaf)) (nat_lit 8225) (nat_lit 11) (.node
  (.node .leaf (nat_lit 8226) (nat_lit 3) .leaf) (nat_lit 8227) (nat_lit 3) (.node .leaf (nat_lit
  8241) (nat_lit 11) .leaf)))) (nat_lit 8242) (nat_lit 3) (.node (.node (.node (.node (.node .leaf
  (nat_lit 8243) (nat_lit 3) .leaf) (nat_lit 8244) (nat_lit 3) .leaf) (nat_lit 8448) (nat_lit 26)
  (.node .leaf (nat_lit 8449) (nat_lit 27) .leaf)) (nat_lit 8450) (nat_lit 3) (.node (.node .leaf
  (nat_lit 8466) (nat_lit 3) .leaf) (nat_lit 8467) (nat_lit 3) (.node .leaf (nat_lit 8484)
  (nat_lit 3) .leaf))) (nat_lit 8704) (nat_lit 18) (.node (.node (.node (.node .leaf (nat_lit
  8705) (nat_lit 19) .leaf) (nat_lit 8706) (nat_lit 3) .leaf) (nat_lit 8707) (nat_lit 3) (.node
  .leaf (nat_lit 8724) (nat_lit 3) .leaf)) (nat_lit 8961) (nat_lit 19) (.node (.node .leaf
  (nat_lit 8962) (nat_lit 3) .leaf) (nat_lit 8963) (nat_lit 3) (.node .leaf (nat_lit 8964)
  (nat_lit 3) .leaf)))))) (nat_lit 12288) (nat_lit 25) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 12289) (nat_lit 26) .leaf) (nat_lit 12290) (nat_lit 2) .leaf) (nat_lit
  12304) (nat_lit 26) (.node .leaf (nat_lit 12305) (nat_lit 27) .leaf)) (nat_lit 12306) (nat_lit
  3) (.node (.node (.node .leaf (nat_lit 12307) (nat_lit 3) .leaf) (nat_lit 12320) (nat_lit 10)
  .leaf) (nat_lit 12321) (nat_lit 11) (.node .leaf (nat_lit 12322) (nat_lit 3) .leaf))) (nat_lit
  12323) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 12324) (nat_lit 3) .leaf) (nat_lit
  12337) (nat_lit 11) .leaf) (nat_lit 12338) (nat_lit 3) (.node .leaf (nat_lit 12339) (nat_lit 3)
  .leaf)) (nat_lit 12340) (nat_lit 3) (.node (.node .leaf (nat_lit 12544) (nat_lit 26) .leaf)
  (nat_lit 12545) (nat_lit 27) (.node .leaf (nat_lit 12546) (nat_lit 3) .leaf)))) (nat_lit 12562)
  (nat_lit 3) (.node (.node (.node (.node (.node .leaf (nat_lit 12801) (nat_lit 19) .leaf)
  (nat_lit 12802) (nat_lit 3) .leaf) (nat_lit 65536) (nat_lit 33) (.node .leaf (nat_lit 69632)
  (nat_lit 26) .leaf)) (nat_lit 73728) (nat_lit 26) (.node (.node .leaf (nat_lit 77824) (nat_lit
  26) .leaf) (nat_lit 135168) (nat_lit 34) (.node .leaf (nat_lit 139264) (nat_lit 26) .leaf)))
  (nat_lit 1048576) (nat_lit 41) (.node (.node (.node (.node .leaf (nat_lit 1048592) (nat_lit 10)
  .leaf) (nat_lit 1048832) (nat_lit 18) .leaf) (nat_lit 1052672) (nat_lit 26) (.node .leaf
  (nat_lit 1052688) (nat_lit 11) .leaf)) (nat_lit 1052704) (nat_lit 11) (.node (.node .leaf
  (nat_lit 1052928) (nat_lit 19) .leaf) (nat_lit 1053184) (nat_lit 19) (.node .leaf (nat_lit
  1056768) (nat_lit 26) .leaf))))) (nat_lit 1056784) (nat_lit 27) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 1056800) (nat_lit 11) .leaf) (nat_lit 1057024) (nat_lit 27) .leaf)
  (nat_lit 1057280) (nat_lit 19) (.node .leaf (nat_lit 1060864) (nat_lit 26) .leaf)) (nat_lit
  1060880) (nat_lit 27) (.node (.node .leaf (nat_lit 1061120) (nat_lit 27) .leaf) (nat_lit
  1114112) (nat_lit 34) (.node .leaf (nat_lit 1118208) (nat_lit 27) .leaf))) (nat_lit 1122304)
  (nat_lit 27) (.node (.node (.node (.node .leaf (nat_lit 1126400) (nat_lit 27) .leaf) (nat_lit
  1183744) (nat_lit 35) .leaf) (nat_lit 1187840) (nat_lit 27) (.node .leaf (nat_lit 2097152)
  (nat_lit 41) .leaf)) (nat_lit 2097168) (nat_lit 42) (.node (.node .leaf (nat_lit 2101248)
  (nat_lit 42) .leaf) (nat_lit 2101264) (nat_lit 43) (.node .leaf (nat_lit 2101504) (nat_lit 43)
  .leaf)))) (nat_lit 2105344) (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit
  2105360) (nat_lit 27) .leaf) (nat_lit 2105600) (nat_lit 27) .leaf) (nat_lit 2109440) (nat_lit
  26) (.node .leaf (nat_lit 2162688) (nat_lit 42) .leaf)) (nat_lit 2166784) (nat_lit 43) (.node
  (.node .leaf (nat_lit 2170880) (nat_lit 27) .leaf) (nat_lit 2174976) (nat_lit 27) (.node .leaf
  (nat_lit 2228224) (nat_lit 34) .leaf))) (nat_lit 2232320) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 2236416) (nat_lit 27) .leaf) (nat_lit 3149824) (nat_lit 42) .leaf)
  (nat_lit 3211264) (nat_lit 42) (.node .leaf (nat_lit 3215360) (nat_lit 43) .leaf)) (nat_lit
  3219456) (nat_lit 27) (.node (.node .leaf (nat_lit 3276800) (nat_lit 34) .leaf) (nat_lit
  3280896) (nat_lit 35) (.node .leaf (nat_lit 3284992) (nat_lit 27) .leaf)))))))
/-- The orders for the states with numerators. -/
def tQ2 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 1152921504606859316)
  (nat_lit 35) .leaf) (nat_lit
  1152921504607907874) (nat_lit 35) (.node .leaf (nat_lit 1152921504607908114) (nat_lit 35)
  .leaf)) (nat_lit 1152921504607908354) (nat_lit 35) (.node (.node .leaf (nat_lit
  1152921504607973393) (nat_lit 35) .leaf) (nat_lit 1152921504607973633) (nat_lit 35) (.node .leaf
  (nat_lit 1152921504608038912) (nat_lit 35) .leaf))) (nat_lit 1152921504609017872) (nat_lit 35)
  (.node (.node (.node .leaf (nat_lit 1152921504609021968) (nat_lit 35) .leaf) (nat_lit
  1152921504609022208) (nat_lit 35) (.node .leaf (nat_lit 1152921504609083392) (nat_lit 35)
  .leaf)) (nat_lit 1152921504609087488) (nat_lit 35) (.node (.node .leaf (nat_lit
  1152921504610127872) (nat_lit 35) .leaf) (nat_lit 1152921504610131968) (nat_lit 35) (.node .leaf
  (nat_lit 1152921504610136064) (nat_lit 35) .leaf))))
theorem hP2 : tP2.all (stepPk (nat_lit 9382499223688) (nat_lit 127) As2 tP2) = true :=
  by decide +kernel
theorem hQ2 : tQ2.all (stepQk (nat_lit 9382499223688) (nat_lit 559240) (nat_lit 44) Et2 tP2 tQ2) =
  true :=
  by decide +kernel
theorem class2 : PoleClass 3 4 A2 E2 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V2 (nat_lit 44)
  tP2 tQ2 p l :=
  poleClass_of_checks F2 (As := As2) (nz := (nat_lit 127)) (Es := Es2)
    (Et := Et2) (C := C2) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP2 hQ2 (by decide +kernel)
theorem codes2 : codesOk 3 4 (nat_lit 8) A2 E2 tE2 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 2. -/
def tL2 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4369)
  (nat_lit 3) .leaf) (nat_lit 4370)
  (nat_lit 3) .leaf) (nat_lit 4371) (nat_lit 3) (.node (.node .leaf (nat_lit 4372) (nat_lit 3)
  .leaf) (nat_lit 4385) (nat_lit 3) .leaf)) (nat_lit 4386) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 4387) (nat_lit 3) .leaf) (nat_lit 4401) (nat_lit 3) .leaf) (nat_lit 4402) (nat_lit 3)
  (.node (.node .leaf (nat_lit 4417) (nat_lit 3) .leaf) (nat_lit 4625) (nat_lit 3) .leaf)))
  (nat_lit 4626) (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 4627) (nat_lit 3) .leaf)
  (nat_lit 4641) (nat_lit 3) .leaf) (nat_lit 4642) (nat_lit 3) (.node (.node .leaf (nat_lit 4657)
  (nat_lit 3) .leaf) (nat_lit 4881) (nat_lit 2) .leaf)) (nat_lit 8465) (nat_lit 3) (.node (.node
  (.node .leaf (nat_lit 8466) (nat_lit 3) .leaf) (nat_lit 8467) (nat_lit 3) .leaf) (nat_lit 8481)
  (nat_lit 3) (.node .leaf (nat_lit 8482) (nat_lit 3) .leaf)))) (nat_lit 8497) (nat_lit 3) (.node
  (.node (.node (.node (.node .leaf (nat_lit 8721) (nat_lit 3) .leaf) (nat_lit 8722) (nat_lit 3)
  .leaf) (nat_lit 12561) (nat_lit 2) (.node (.node .leaf (nat_lit 12562) (nat_lit 2) .leaf)
  (nat_lit 12577) (nat_lit 2) .leaf)) (nat_lit 12817) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 69905) (nat_lit 3) .leaf) (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit
  3) (.node .leaf (nat_lit 69908) (nat_lit 3) .leaf))) (nat_lit 69921) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 69922) (nat_lit 3) .leaf) (nat_lit 69937) (nat_lit 3) .leaf)
  (nat_lit 70161) (nat_lit 3) (.node (.node .leaf (nat_lit 70162) (nat_lit 3) .leaf) (nat_lit
  70177) (nat_lit 3) .leaf)) (nat_lit 70417) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  74001) (nat_lit 3) .leaf) (nat_lit 74002) (nat_lit 3) .leaf) (nat_lit 74257) (nat_lit 3) (.node
  .leaf (nat_lit 78097) (nat_lit 3) .leaf)))))
theorem labs2 : tL2.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V2 (nat_lit 44) tP2 tQ2 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 2 with their checks. -/
noncomputable def cert2 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 8), A2, E2, tE2, tL2, _, class2, codes2, labs2⟩

/-- The orders for the states without numerators. -/
def tP3 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit 1)
  (nat_lit 1) .leaf) (nat_lit 2) (nat_lit 1) (.node .leaf (nat_lit 3) (nat_lit 1) .leaf)) (nat_lit
  16) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 17) (nat_lit 2) .leaf) (nat_lit 18) (nat_lit
  2) .leaf) (nat_lit 19) (nat_lit 2) (.node .leaf (nat_lit 32) (nat_lit 9) .leaf))) (nat_lit 33)
  (nat_lit 10) (.node (.node (.node (.node .leaf (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 35)
  (nat_lit 2) .leaf) (nat_lit 48) (nat_lit 9) (.node .leaf (nat_lit 49) (nat_lit 10) .leaf))
  (nat_lit 50) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit
  257) (nat_lit 2) .leaf) (nat_lit 258) (nat_lit 2) (.node .leaf (nat_lit 259) (nat_lit 2)
  .leaf)))) (nat_lit 272) (nat_lit 10) (.node (.node (.node (.node (.node .leaf (nat_lit 273)
  (nat_lit 3) .leaf) (nat_lit 274) (nat_lit 3) .leaf) (nat_lit 275) (nat_lit 3) (.node .leaf
  (nat_lit 288) (nat_lit 10) .leaf)) (nat_lit 289) (nat_lit 11) (.node (.node (.node .leaf
  (nat_lit 290) (nat_lit 3) .leaf) (nat_lit 291) (nat_lit 3) .leaf) (nat_lit 304) (nat_lit 10)
  (.node .leaf (nat_lit 305) (nat_lit 11) .leaf))) (nat_lit 306) (nat_lit 3) (.node (.node (.node
  (.node .leaf (nat_lit 512) (nat_lit 17) .leaf) (nat_lit 513) (nat_lit 18) .leaf) (nat_lit 514)
  (nat_lit 2) (.node .leaf (nat_lit 528) (nat_lit 18) .leaf)) (nat_lit 529) (nat_lit 19) (.node
  (.node (.node .leaf (nat_lit 530) (nat_lit 3) .leaf) (nat_lit 544) (nat_lit 10) .leaf) (nat_lit
  545) (nat_lit 11) (.node .leaf (nat_lit 546) (nat_lit 3) .leaf)))))
/-- The orders for the states with numerators. -/
def tQ3 : LineCont.Pack.Tab := (.node (.node (.node (.node .leaf (nat_lit 281474976710691)
  (nat_lit 34) .leaf) (nat_lit
  281474976710706) (nat_lit 34) (.node .leaf (nat_lit 281474976710707) (nat_lit 34) .leaf))
  (nat_lit 281474976710931) (nat_lit 34) (.node (.node .leaf (nat_lit 281474976710946) (nat_lit
  35) .leaf) (nat_lit 281474976710947) (nat_lit 35) (.node .leaf (nat_lit 281474976710962)
  (nat_lit 35) .leaf))) (nat_lit 281474976710963) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  281474976711171) (nat_lit 34) .leaf) (nat_lit 281474976711186) (nat_lit 35) (.node .leaf
  (nat_lit 281474976711187) (nat_lit 35) .leaf)) (nat_lit 281474976711202) (nat_lit 35) (.node
  (.node .leaf (nat_lit 281474976711203) (nat_lit 35) .leaf) (nat_lit 281474976711218) (nat_lit
  35) (.node .leaf (nat_lit 281474976711219) (nat_lit 35) .leaf))))
theorem hP3 : tP3.all (stepPk (nat_lit 2290649224) (nat_lit 15) As3 tP3) = true :=
  by decide +kernel
theorem hQ3 : tQ3.all (stepQk (nat_lit 2290649224) (nat_lit 559240) (nat_lit 32) Et3 tP3 tQ3) =
  true :=
  by decide +kernel
theorem class3 : PoleClass 3 4 A3 E3 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V3 (nat_lit 32)
  tP3 tQ3 p l :=
  poleClass_of_checks F3 (As := As3) (nz := (nat_lit 15)) (Es := Es3)
    (Et := Et3) (C := C3) (mk := (nat_lit 1200653599930071594820600))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP3 hQ3 (by decide +kernel)
theorem codes3 : codesOk 3 4 (nat_lit 9) A3 E3 tE3 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 3. -/
def tL3 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4369)
  (nat_lit 3) .leaf) (nat_lit 4370)
  (nat_lit 2) (.node .leaf (nat_lit 4371) (nat_lit 2) .leaf)) (nat_lit 4372) (nat_lit 2) (.node
  (.node .leaf (nat_lit 4385) (nat_lit 2) .leaf) (nat_lit 4386) (nat_lit 2) .leaf)) (nat_lit 4387)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4401) (nat_lit 2) .leaf) (nat_lit 4402) (nat_lit
  2) (.node .leaf (nat_lit 4417) (nat_lit 2) .leaf)) (nat_lit 4625) (nat_lit 3) (.node (.node
  .leaf (nat_lit 4626) (nat_lit 2) .leaf) (nat_lit 4627) (nat_lit 2) .leaf))) (nat_lit 4641)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 4642) (nat_lit 2) .leaf) (nat_lit 4657)
  (nat_lit 2) (.node .leaf (nat_lit 4881) (nat_lit 2) .leaf)) (nat_lit 4882) (nat_lit 1) (.node
  (.node .leaf (nat_lit 4897) (nat_lit 1) .leaf) (nat_lit 5137) (nat_lit 2) .leaf)) (nat_lit 8465)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 8466) (nat_lit 2) .leaf) (nat_lit 8481) (nat_lit
  2) .leaf) (nat_lit 8497) (nat_lit 2) (.node (.node .leaf (nat_lit 8721) (nat_lit 3) .leaf)
  (nat_lit 8737) (nat_lit 2) .leaf)))) (nat_lit 12561) (nat_lit 2) (.node (.node (.node (.node
  (.node .leaf (nat_lit 12817) (nat_lit 2) .leaf) (nat_lit 69905) (nat_lit 3) (.node .leaf
  (nat_lit 69906) (nat_lit 3) .leaf)) (nat_lit 69907) (nat_lit 2) (.node (.node .leaf (nat_lit
  69921) (nat_lit 3) .leaf) (nat_lit 69922) (nat_lit 2) .leaf)) (nat_lit 69923) (nat_lit 2) (.node
  (.node (.node .leaf (nat_lit 69937) (nat_lit 2) .leaf) (nat_lit 69938) (nat_lit 2) (.node .leaf
  (nat_lit 69953) (nat_lit 2) .leaf)) (nat_lit 70161) (nat_lit 3) (.node (.node .leaf (nat_lit
  70162) (nat_lit 3) .leaf) (nat_lit 70163) (nat_lit 2) .leaf))) (nat_lit 70177) (nat_lit 3)
  (.node (.node (.node (.node .leaf (nat_lit 70178) (nat_lit 2) .leaf) (nat_lit 70193) (nat_lit 2)
  (.node .leaf (nat_lit 70417) (nat_lit 3) .leaf)) (nat_lit 70418) (nat_lit 2) (.node (.node .leaf
  (nat_lit 70433) (nat_lit 2) .leaf) (nat_lit 70673) (nat_lit 2) .leaf)) (nat_lit 74001) (nat_lit
  3) (.node (.node (.node .leaf (nat_lit 74017) (nat_lit 3) .leaf) (nat_lit 74033) (nat_lit 2)
  .leaf) (nat_lit 74257) (nat_lit 3) (.node (.node .leaf (nat_lit 74273) (nat_lit 3) .leaf)
  (nat_lit 74513) (nat_lit 3) .leaf)))))
theorem labs3 : tL3.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V3 (nat_lit 32) tP3 tQ3 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 3 with their checks. -/
noncomputable def cert3 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 9), A3, E3, tE3, tL3, _, class3, codes3, labs3⟩

/-- The orders for the states without numerators. -/
def tP4 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) .leaf) (nat_lit 16) (nat_lit 9) (.node (.node .leaf (nat_lit 17) (nat_lit 2)
  .leaf) (nat_lit 18) (nat_lit 2) .leaf)) (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf
  (nat_lit 33) (nat_lit 10) .leaf) (nat_lit 34) (nat_lit 2) .leaf) (nat_lit 35) (nat_lit 2) (.node
  (.node .leaf (nat_lit 48) (nat_lit 9) .leaf) (nat_lit 49) (nat_lit 10) .leaf))) (nat_lit 50)
  (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit 272)
  (nat_lit 10) .leaf) (nat_lit 288) (nat_lit 10) (.node (.node .leaf (nat_lit 304) (nat_lit 10)
  .leaf) (nat_lit 512) (nat_lit 17) .leaf)) (nat_lit 528) (nat_lit 18) (.node (.node (.node .leaf
  (nat_lit 544) (nat_lit 10) .leaf) (nat_lit 4096) (nat_lit 25) .leaf) (nat_lit 4112) (nat_lit 10)
  (.node .leaf (nat_lit 4128) (nat_lit 10) .leaf)))) (nat_lit 4144) (nat_lit 10) (.node (.node
  (.node (.node (.node .leaf (nat_lit 8208) (nat_lit 26) .leaf) (nat_lit 8224) (nat_lit 10) .leaf)
  (nat_lit 65536) (nat_lit 33) (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit
  65552) (nat_lit 10) .leaf)) (nat_lit 65553) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  65554) (nat_lit 3) .leaf) (nat_lit 65568) (nat_lit 10) .leaf) (nat_lit 65569) (nat_lit 11)
  (.node .leaf (nat_lit 65570) (nat_lit 3) .leaf))) (nat_lit 65584) (nat_lit 10) (.node (.node
  (.node (.node .leaf (nat_lit 65585) (nat_lit 11) .leaf) (nat_lit 65792) (nat_lit 18) .leaf)
  (nat_lit 65808) (nat_lit 11) (.node (.node .leaf (nat_lit 65824) (nat_lit 11) .leaf) (nat_lit
  65840) (nat_lit 11) .leaf)) (nat_lit 66048) (nat_lit 18) (.node (.node (.node .leaf (nat_lit
  66064) (nat_lit 19) .leaf) (nat_lit 66080) (nat_lit 11) .leaf) (nat_lit 69632) (nat_lit 26)
  (.node .leaf (nat_lit 69648) (nat_lit 11) .leaf))))) (nat_lit 69664) (nat_lit 11) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 69680) (nat_lit 11) .leaf) (nat_lit 73728) (nat_lit
  26) .leaf) (nat_lit 73744) (nat_lit 27) (.node (.node .leaf (nat_lit 73760) (nat_lit 11) .leaf)
  (nat_lit 131072) (nat_lit 33) .leaf)) (nat_lit 131073) (nat_lit 34) (.node (.node (.node .leaf
  (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit 131089) (nat_lit 35) .leaf) (nat_lit 131104)
  (nat_lit 10) (.node .leaf (nat_lit 131105) (nat_lit 11) .leaf))) (nat_lit 131328) (nat_lit 34)
  (.node (.node (.node (.node .leaf (nat_lit 131344) (nat_lit 35) .leaf) (nat_lit 131360) (nat_lit
  11) .leaf) (nat_lit 131376) (nat_lit 11) (.node (.node .leaf (nat_lit 131584) (nat_lit 18)
  .leaf) (nat_lit 131600) (nat_lit 19) .leaf)) (nat_lit 131616) (nat_lit 11) (.node (.node (.node
  .leaf (nat_lit 135168) (nat_lit 34) .leaf) (nat_lit 135184) (nat_lit 35) .leaf) (nat_lit 135200)
  (nat_lit 11) (.node .leaf (nat_lit 135216) (nat_lit 11) .leaf)))) (nat_lit 135424) (nat_lit 34)
  (.node (.node (.node (.node (.node .leaf (nat_lit 135440) (nat_lit 35) .leaf) (nat_lit 135456)
  (nat_lit 11) .leaf) (nat_lit 135472) (nat_lit 11) (.node (.node .leaf (nat_lit 139264) (nat_lit
  26) .leaf) (nat_lit 139280) (nat_lit 27) .leaf)) (nat_lit 139296) (nat_lit 11) (.node (.node
  (.node .leaf (nat_lit 196864) (nat_lit 34) .leaf) (nat_lit 196880) (nat_lit 35) .leaf) (nat_lit
  197136) (nat_lit 19) (.node .leaf (nat_lit 200704) (nat_lit 34) .leaf))) (nat_lit 200720)
  (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 200960) (nat_lit 34) .leaf) (nat_lit
  200976) (nat_lit 35) .leaf) (nat_lit 200992) (nat_lit 11) (.node (.node .leaf (nat_lit 201216)
  (nat_lit 18) .leaf) (nat_lit 201232) (nat_lit 19) .leaf)) (nat_lit 201248) (nat_lit 11) (.node
  (.node (.node .leaf (nat_lit 204816) (nat_lit 27) .leaf) (nat_lit 205056) (nat_lit 26) .leaf)
  (nat_lit 205072) (nat_lit 27) (.node .leaf (nat_lit 205088) (nat_lit 11) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ4 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit
  72057594037928240) (nat_lit 34) .leaf)
  (nat_lit 72057594037928241) (nat_lit 34) (.node .leaf (nat_lit 72057594037928480) (nat_lit 34)
  .leaf)) (nat_lit 72057594037928496) (nat_lit 34) (.node (.node .leaf (nat_lit 72057594037932080)
  (nat_lit 34) .leaf) (nat_lit 72057594037993522) (nat_lit 35) .leaf)) (nat_lit 72057594037993777)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 72057594037994016) (nat_lit 35) .leaf) (nat_lit
  72057594037994032) (nat_lit 35) .leaf) (nat_lit 72057594037997617) (nat_lit 35) (.node (.node
  .leaf (nat_lit 72057594037997856) (nat_lit 35) .leaf) (nat_lit 72057594037997872) (nat_lit 35)
  .leaf))) (nat_lit 72057594038001712) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit
  72057594038063393) (nat_lit 35) .leaf) (nat_lit 72057594038063409) (nat_lit 35) (.node .leaf
  (nat_lit 72057594038063632) (nat_lit 35) .leaf)) (nat_lit 72057594038063648) (nat_lit 35) (.node
  (.node .leaf (nat_lit 72057594038063664) (nat_lit 35) .leaf) (nat_lit 72057594038067472)
  (nat_lit 35) .leaf)) (nat_lit 72057594038067488) (nat_lit 35) (.node (.node (.node .leaf
  (nat_lit 72057594038067504) (nat_lit 35) .leaf) (nat_lit 72057594038133248) (nat_lit 34) .leaf)
  (nat_lit 72057594038133264) (nat_lit 35) (.node (.node .leaf (nat_lit 72057594038133280)
  (nat_lit 35) .leaf) (nat_lit 72057594038133296) (nat_lit 35) .leaf))))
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
theorem codes4 : codesOk 3 4 (nat_lit 11) A4 E4 tE4 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 4. -/
def tL4 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4369) (nat_lit 3) .leaf)
  (nat_lit 4370) (nat_lit 3) .leaf) (nat_lit 4371) (nat_lit 2) (.node (.node .leaf (nat_lit 4372)
  (nat_lit 2) .leaf) (nat_lit 4385) (nat_lit 3) .leaf)) (nat_lit 4386) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 4387) (nat_lit 2) .leaf) (nat_lit 4401) (nat_lit 2) .leaf) (nat_lit 4402)
  (nat_lit 2) (.node .leaf (nat_lit 4403) (nat_lit 2) .leaf))) (nat_lit 4417) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 4418) (nat_lit 2) .leaf) (nat_lit 4433) (nat_lit 2) .leaf)
  (nat_lit 4625) (nat_lit 3) (.node .leaf (nat_lit 4626) (nat_lit 2) .leaf)) (nat_lit 4627)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4641) (nat_lit 1) .leaf) (nat_lit 4642) (nat_lit
  2) .leaf) (nat_lit 4657) (nat_lit 1) (.node .leaf (nat_lit 4658) (nat_lit 2) .leaf)))) (nat_lit
  4673) (nat_lit 1) (.node (.node (.node (.node (.node .leaf (nat_lit 4881) (nat_lit 2) .leaf)
  (nat_lit 4882) (nat_lit 2) .leaf) (nat_lit 4897) (nat_lit 1) (.node .leaf (nat_lit 4898)
  (nat_lit 2) .leaf)) (nat_lit 4913) (nat_lit 1) (.node (.node (.node .leaf (nat_lit 5137)
  (nat_lit 2) .leaf) (nat_lit 5153) (nat_lit 1) .leaf) (nat_lit 8465) (nat_lit 3) (.node .leaf
  (nat_lit 8466) (nat_lit 3) .leaf))) (nat_lit 8467) (nat_lit 2) (.node (.node (.node (.node .leaf
  (nat_lit 8481) (nat_lit 3) .leaf) (nat_lit 8482) (nat_lit 2) .leaf) (nat_lit 8497) (nat_lit 2)
  (.node .leaf (nat_lit 8513) (nat_lit 2) .leaf)) (nat_lit 8721) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 8722) (nat_lit 2) .leaf) (nat_lit 8737) (nat_lit 1) .leaf) (nat_lit 8753)
  (nat_lit 1) (.node .leaf (nat_lit 8977) (nat_lit 2) .leaf))))) (nat_lit 8993) (nat_lit 1) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 9233) (nat_lit 2) .leaf) (nat_lit 12561)
  (nat_lit 2) .leaf) (nat_lit 12562) (nat_lit 2) (.node (.node .leaf (nat_lit 12577) (nat_lit 2)
  .leaf) (nat_lit 12593) (nat_lit 1) .leaf)) (nat_lit 12817) (nat_lit 2) (.node (.node (.node
  .leaf (nat_lit 12833) (nat_lit 0) .leaf) (nat_lit 12849) (nat_lit 0) .leaf) (nat_lit 13073)
  (nat_lit 1) (.node .leaf (nat_lit 13089) (nat_lit 0) .leaf))) (nat_lit 16657) (nat_lit 2) (.node
  (.node (.node (.node .leaf (nat_lit 16673) (nat_lit 2) .leaf) (nat_lit 69905) (nat_lit 3) .leaf)
  (nat_lit 69906) (nat_lit 3) (.node .leaf (nat_lit 69907) (nat_lit 3) .leaf)) (nat_lit 69921)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 69922) (nat_lit 3) .leaf) (nat_lit 69937)
  (nat_lit 3) .leaf) (nat_lit 69938) (nat_lit 2) (.node .leaf (nat_lit 69953) (nat_lit 2)
  .leaf)))) (nat_lit 69954) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 69969)
  (nat_lit 2) .leaf) (nat_lit 70161) (nat_lit 3) .leaf) (nat_lit 70162) (nat_lit 3) (.node .leaf
  (nat_lit 70177) (nat_lit 3) .leaf)) (nat_lit 70193) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 70209) (nat_lit 2) .leaf) (nat_lit 70417) (nat_lit 3) .leaf) (nat_lit 70433) (nat_lit
  2) (.node .leaf (nat_lit 74001) (nat_lit 3) .leaf))) (nat_lit 74002) (nat_lit 3) (.node (.node
  (.node (.node .leaf (nat_lit 74017) (nat_lit 3) .leaf) (nat_lit 74033) (nat_lit 3) .leaf)
  (nat_lit 74049) (nat_lit 2) (.node .leaf (nat_lit 74257) (nat_lit 3) .leaf)) (nat_lit 74273)
  (nat_lit 3) (.node (.node (.node .leaf (nat_lit 78097) (nat_lit 3) .leaf) (nat_lit 78113)
  (nat_lit 3) .leaf) (nat_lit 78353) (nat_lit 3) (.node .leaf (nat_lit 82193) (nat_lit 2)
  .leaf))))))
theorem labs4 : tL4.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V4 (nat_lit 40) tP4 tQ4 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 4 with their checks. -/
noncomputable def cert4 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 11), A4, E4, tE4, tL4, _, class4, codes4, labs4⟩

/-- The orders for the states without numerators. -/
def tP5 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 3) (nat_lit 1) (.node
  (.node .leaf (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) (.node .leaf (nat_lit 18)
  (nat_lit 2) .leaf))) (nat_lit 32) (nat_lit 9) (.node (.node (.node .leaf (nat_lit 33) (nat_lit
  10) .leaf) (nat_lit 4096) (nat_lit 25) (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf)) (nat_lit
  4098) (nat_lit 2) (.node (.node .leaf (nat_lit 4112) (nat_lit 10) .leaf) (nat_lit 4352) (nat_lit
  18) .leaf))) (nat_lit 8192) (nat_lit 25) (.node (.node (.node (.node .leaf (nat_lit 8193)
  (nat_lit 26) .leaf) (nat_lit 8448) (nat_lit 26) (.node .leaf (nat_lit 12544) (nat_lit 26)
  .leaf)) (nat_lit 65536) (nat_lit 33) (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf)
  (nat_lit 65552) (nat_lit 10) .leaf)) (nat_lit 65792) (nat_lit 18) (.node (.node (.node .leaf
  (nat_lit 131072) (nat_lit 33) .leaf) (nat_lit 131328) (nat_lit 34) (.node .leaf (nat_lit
  1048576) (nat_lit 41) .leaf)) (nat_lit 1048577) (nat_lit 2) (.node (.node .leaf (nat_lit
  1048578) (nat_lit 2) .leaf) (nat_lit 1048579) (nat_lit 2) .leaf)))) (nat_lit 1048592) (nat_lit
  10) (.node (.node (.node (.node (.node .leaf (nat_lit 1048593) (nat_lit 3) .leaf) (nat_lit
  1048594) (nat_lit 3) (.node .leaf (nat_lit 1048608) (nat_lit 10) .leaf)) (nat_lit 1052672)
  (nat_lit 26) (.node (.node .leaf (nat_lit 1052673) (nat_lit 3) .leaf) (nat_lit 1052674) (nat_lit
  3) .leaf)) (nat_lit 1052688) (nat_lit 11) (.node (.node (.node .leaf (nat_lit 1052704) (nat_lit
  11) .leaf) (nat_lit 1056768) (nat_lit 26) (.node .leaf (nat_lit 1056769) (nat_lit 27) .leaf))
  (nat_lit 1056784) (nat_lit 27) (.node (.node .leaf (nat_lit 1057024) (nat_lit 26) .leaf)
  (nat_lit 1061120) (nat_lit 26) .leaf))) (nat_lit 1061376) (nat_lit 18) (.node (.node (.node
  (.node .leaf (nat_lit 1114112) (nat_lit 34) .leaf) (nat_lit 1114113) (nat_lit 3) (.node .leaf
  (nat_lit 1114114) (nat_lit 3) .leaf)) (nat_lit 1114128) (nat_lit 11) (.node (.node .leaf
  (nat_lit 1114144) (nat_lit 11) .leaf) (nat_lit 1118464) (nat_lit 19) .leaf)) (nat_lit 1122816)
  (nat_lit 19) (.node (.node (.node .leaf (nat_lit 1179648) (nat_lit 34) .leaf) (nat_lit 1179904)
  (nat_lit 34) (.node .leaf (nat_lit 1184256) (nat_lit 19) .leaf)) (nat_lit 1245440) (nat_lit 34)
  (.node (.node .leaf (nat_lit 2097152) (nat_lit 41) .leaf) (nat_lit 2097153) (nat_lit 42)
  .leaf))))) (nat_lit 2097154) (nat_lit 2) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 2097168) (nat_lit 42) .leaf) (nat_lit 2097169) (nat_lit 43) (.node .leaf (nat_lit
  2097184) (nat_lit 10) .leaf)) (nat_lit 2101248) (nat_lit 42) (.node (.node .leaf (nat_lit
  2101249) (nat_lit 43) .leaf) (nat_lit 2101250) (nat_lit 3) .leaf)) (nat_lit 2101264) (nat_lit
  43) (.node (.node (.node .leaf (nat_lit 2101280) (nat_lit 11) .leaf) (nat_lit 2105344) (nat_lit
  26) (.node .leaf (nat_lit 2105345) (nat_lit 27) .leaf)) (nat_lit 2105360) (nat_lit 27) (.node
  (.node .leaf (nat_lit 2109696) (nat_lit 26) .leaf) (nat_lit 2162688) (nat_lit 42) .leaf)))
  (nat_lit 2162689) (nat_lit 43) (.node (.node (.node (.node .leaf (nat_lit 2162690) (nat_lit 3)
  .leaf) (nat_lit 2162704) (nat_lit 43) (.node .leaf (nat_lit 2162720) (nat_lit 11) .leaf))
  (nat_lit 2166784) (nat_lit 42) (.node (.node .leaf (nat_lit 2166785) (nat_lit 43) .leaf)
  (nat_lit 2166800) (nat_lit 43) .leaf)) (nat_lit 2171136) (nat_lit 27) (.node (.node (.node .leaf
  (nat_lit 2175488) (nat_lit 19) .leaf) (nat_lit 2228224) (nat_lit 34) (.node .leaf (nat_lit
  2228225) (nat_lit 35) .leaf)) (nat_lit 2228240) (nat_lit 35) (.node (.node .leaf (nat_lit
  2232576) (nat_lit 35) .leaf) (nat_lit 2236928) (nat_lit 19) .leaf)))) (nat_lit 2294016) (nat_lit
  34) (.node (.node (.node (.node (.node .leaf (nat_lit 2298368) (nat_lit 19) .leaf) (nat_lit
  3145728) (nat_lit 41) (.node .leaf (nat_lit 3149824) (nat_lit 42) .leaf)) (nat_lit 3211264)
  (nat_lit 42) (.node (.node .leaf (nat_lit 3215360) (nat_lit 42) .leaf) (nat_lit 3215361)
  (nat_lit 43) .leaf)) (nat_lit 3215376) (nat_lit 43) (.node (.node (.node .leaf (nat_lit 3219456)
  (nat_lit 26) .leaf) (nat_lit 3219457) (nat_lit 27) (.node .leaf (nat_lit 3219472) (nat_lit 27)
  .leaf)) (nat_lit 3223808) (nat_lit 27) (.node (.node .leaf (nat_lit 3276800) (nat_lit 34) .leaf)
  (nat_lit 3280896) (nat_lit 34) .leaf))) (nat_lit 3280897) (nat_lit 35) (.node (.node (.node
  (.node .leaf (nat_lit 3280912) (nat_lit 35) .leaf) (nat_lit 3285248) (nat_lit 27) (.node .leaf
  (nat_lit 3289600) (nat_lit 19) .leaf)) (nat_lit 3342336) (nat_lit 34) (.node (.node .leaf
  (nat_lit 3346688) (nat_lit 35) .leaf) (nat_lit 3351040) (nat_lit 19) .leaf)) (nat_lit 4263936)
  (nat_lit 42) (.node (.node (.node .leaf (nat_lit 4329472) (nat_lit 34) .leaf) (nat_lit 4333568)
  (nat_lit 26) (.node .leaf (nat_lit 4337920) (nat_lit 27) .leaf)) (nat_lit 4395008) (nat_lit 34)
  (.node (.node .leaf (nat_lit 4399360) (nat_lit 27) .leaf) (nat_lit 4403712) (nat_lit 19)
  .leaf))))))
/-- The orders for the states with numerators. -/
def tQ5 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit
  1152921504607895555) (nat_lit 34) .leaf)
  (nat_lit 1152921504607895570) (nat_lit 35) .leaf) (nat_lit 1152921504607899650) (nat_lit 35)
  (.node .leaf (nat_lit 1152921504607904001) (nat_lit 35) .leaf)) (nat_lit 1152921504609013762)
  (nat_lit 35) (.node (.node .leaf (nat_lit 1152921504609013777) (nat_lit 35) .leaf) (nat_lit
  1152921504609013792) (nat_lit 35) (.node .leaf (nat_lit 1152921504609018113) (nat_lit 35)
  .leaf))) (nat_lit 1152921504609018128) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  1152921504609022464) (nat_lit 35) .leaf) (nat_lit 1152921504609083904) (nat_lit 35) (.node .leaf
  (nat_lit 1152921504610132225) (nat_lit 35) .leaf)) (nat_lit 1152921504610132240) (nat_lit 35)
  (.node (.node .leaf (nat_lit 1152921504610136576) (nat_lit 35) .leaf) (nat_lit
  1152921504610198016) (nat_lit 35) (.node .leaf (nat_lit 1152921504611250688) (nat_lit 35)
  .leaf))))
theorem hP5 : tP5.all (stepPk (nat_lit 9382499223688) (nat_lit 127) As5 tP5) = true :=
  by decide +kernel
theorem hQ5 : tQ5.all (stepQk (nat_lit 9382499223688) (nat_lit 559240) (nat_lit 44) Et5 tP5 tQ5) =
  true :=
  by decide +kernel
theorem class5 : PoleClass 3 4 A5 E5 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V5 (nat_lit 44)
  tP5 tQ5 p l :=
  poleClass_of_checks F5 (As := As5) (nz := (nat_lit 127)) (Es := Es5)
    (Et := Et5) (C := C5) (mk := (nat_lit 1289191986381081346673261063169016))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP5 hQ5 (by decide +kernel)
theorem codes5 : codesOk 3 4 (nat_lit 11) A5 E5 tE5 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 5. -/
def tL5 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4369)
  (nat_lit 3) .leaf) (nat_lit 4370)
  (nat_lit 3) .leaf) (nat_lit 4371) (nat_lit 2) (.node (.node .leaf (nat_lit 4372) (nat_lit 1)
  .leaf) (nat_lit 4385) (nat_lit 3) .leaf)) (nat_lit 4386) (nat_lit 3) (.node (.node (.node .leaf
  (nat_lit 4387) (nat_lit 2) .leaf) (nat_lit 4401) (nat_lit 2) .leaf) (nat_lit 4402) (nat_lit 2)
  (.node (.node .leaf (nat_lit 4625) (nat_lit 3) .leaf) (nat_lit 4626) (nat_lit 3) .leaf)))
  (nat_lit 4627) (nat_lit 1) (.node (.node (.node (.node .leaf (nat_lit 4641) (nat_lit 3) .leaf)
  (nat_lit 4642) (nat_lit 2) .leaf) (nat_lit 4657) (nat_lit 1) (.node (.node .leaf (nat_lit 4881)
  (nat_lit 2) .leaf) (nat_lit 4882) (nat_lit 2) .leaf)) (nat_lit 4897) (nat_lit 2) (.node (.node
  (.node .leaf (nat_lit 8465) (nat_lit 3) .leaf) (nat_lit 8466) (nat_lit 3) .leaf) (nat_lit 8467)
  (nat_lit 1) (.node .leaf (nat_lit 8481) (nat_lit 3) .leaf)))) (nat_lit 8482) (nat_lit 2) (.node
  (.node (.node (.node (.node .leaf (nat_lit 8497) (nat_lit 1) .leaf) (nat_lit 8721) (nat_lit 3)
  .leaf) (nat_lit 8722) (nat_lit 1) (.node (.node .leaf (nat_lit 8737) (nat_lit 1) .leaf) (nat_lit
  8977) (nat_lit 2) .leaf)) (nat_lit 12561) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 69905)
  (nat_lit 3) .leaf) (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node (.node
  .leaf (nat_lit 69908) (nat_lit 2) .leaf) (nat_lit 69921) (nat_lit 3) .leaf))) (nat_lit 69922)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 69923) (nat_lit 3) .leaf) (nat_lit 69937)
  (nat_lit 3) .leaf) (nat_lit 70161) (nat_lit 3) (.node (.node .leaf (nat_lit 70162) (nat_lit 3)
  .leaf) (nat_lit 70163) (nat_lit 3) .leaf)) (nat_lit 70177) (nat_lit 3) (.node (.node (.node
  .leaf (nat_lit 70417) (nat_lit 3) .leaf) (nat_lit 70418) (nat_lit 3) .leaf) (nat_lit 74001)
  (nat_lit 3) (.node .leaf (nat_lit 74257) (nat_lit 3) .leaf)))))
theorem labs5 : tL5.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V5 (nat_lit 44) tP5 tQ5 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 5 with their checks. -/
noncomputable def cert5 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 11), A5, E5, tE5, tL5, _, class5, codes5, labs5⟩

/-- The orders for the states without numerators. -/
def tP6 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 0)
  (nat_lit 0) .leaf) (nat_lit
  1) (nat_lit 1) (.node .leaf (nat_lit 2) (nat_lit 1) .leaf)) (nat_lit 3) (nat_lit 1) (.node
  (.node .leaf (nat_lit 16) (nat_lit 9) .leaf) (nat_lit 17) (nat_lit 2) .leaf)) (nat_lit 18)
  (nat_lit 2) (.node (.node (.node .leaf (nat_lit 19) (nat_lit 2) .leaf) (nat_lit 33) (nat_lit 10)
  .leaf) (nat_lit 34) (nat_lit 2) (.node (.node .leaf (nat_lit 256) (nat_lit 17) .leaf) (nat_lit
  257) (nat_lit 2) .leaf))) (nat_lit 258) (nat_lit 2) (.node (.node (.node (.node .leaf (nat_lit
  259) (nat_lit 2) .leaf) (nat_lit 513) (nat_lit 18) (.node .leaf (nat_lit 514) (nat_lit 2)
  .leaf)) (nat_lit 4096) (nat_lit 25) (.node (.node .leaf (nat_lit 4097) (nat_lit 2) .leaf)
  (nat_lit 4098) (nat_lit 2) .leaf)) (nat_lit 4099) (nat_lit 2) (.node (.node (.node .leaf
  (nat_lit 8193) (nat_lit 26) .leaf) (nat_lit 8194) (nat_lit 2) .leaf) (nat_lit 65536) (nat_lit
  33) (.node (.node .leaf (nat_lit 65537) (nat_lit 2) .leaf) (nat_lit 65538) (nat_lit 2) .leaf))))
  (nat_lit 65539) (nat_lit 2) (.node (.node (.node (.node (.node .leaf (nat_lit 65552) (nat_lit
  10) .leaf) (nat_lit 65553) (nat_lit 3) (.node .leaf (nat_lit 65554) (nat_lit 3) .leaf)) (nat_lit
  65555) (nat_lit 3) (.node (.node .leaf (nat_lit 65569) (nat_lit 11) .leaf) (nat_lit 65570)
  (nat_lit 3) .leaf)) (nat_lit 65792) (nat_lit 18) (.node (.node (.node .leaf (nat_lit 65793)
  (nat_lit 3) .leaf) (nat_lit 65794) (nat_lit 3) .leaf) (nat_lit 65795) (nat_lit 3) (.node (.node
  .leaf (nat_lit 66048) (nat_lit 18) .leaf) (nat_lit 66049) (nat_lit 19) .leaf))) (nat_lit 66050)
  (nat_lit 3) (.node (.node (.node (.node .leaf (nat_lit 69632) (nat_lit 26) .leaf) (nat_lit
  69633) (nat_lit 3) (.node .leaf (nat_lit 69634) (nat_lit 3) .leaf)) (nat_lit 69635) (nat_lit 3)
  (.node (.node .leaf (nat_lit 73729) (nat_lit 27) .leaf) (nat_lit 73730) (nat_lit 3) .leaf))
  (nat_lit 131072) (nat_lit 33) (.node (.node (.node .leaf (nat_lit 131073) (nat_lit 34) .leaf)
  (nat_lit 131088) (nat_lit 34) .leaf) (nat_lit 131089) (nat_lit 35) (.node (.node .leaf (nat_lit
  131090) (nat_lit 3) .leaf) (nat_lit 131104) (nat_lit 10) .leaf))))) (nat_lit 131105) (nat_lit
  11) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 131106) (nat_lit 3) .leaf) (nat_lit
  131328) (nat_lit 34) (.node .leaf (nat_lit 131329) (nat_lit 35) .leaf)) (nat_lit 131330)
  (nat_lit 3) (.node (.node .leaf (nat_lit 131344) (nat_lit 34) .leaf) (nat_lit 131345) (nat_lit
  35) .leaf)) (nat_lit 131346) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 131347) (nat_lit 3)
  .leaf) (nat_lit 131584) (nat_lit 18) .leaf) (nat_lit 131585) (nat_lit 19) (.node (.node .leaf
  (nat_lit 131586) (nat_lit 3) .leaf) (nat_lit 135168) (nat_lit 34) .leaf))) (nat_lit 135169)
  (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 135170) (nat_lit 3) .leaf) (nat_lit
  135184) (nat_lit 34) (.node .leaf (nat_lit 135185) (nat_lit 35) .leaf)) (nat_lit 135186)
  (nat_lit 3) (.node (.node .leaf (nat_lit 135187) (nat_lit 3) .leaf) (nat_lit 135424) (nat_lit
  34) .leaf)) (nat_lit 135425) (nat_lit 35) (.node (.node (.node .leaf (nat_lit 135426) (nat_lit
  3) .leaf) (nat_lit 135427) (nat_lit 3) .leaf) (nat_lit 135440) (nat_lit 34) (.node (.node .leaf
  (nat_lit 135441) (nat_lit 35) .leaf) (nat_lit 135442) (nat_lit 3) .leaf)))) (nat_lit 139264)
  (nat_lit 26) (.node (.node (.node (.node (.node .leaf (nat_lit 139265) (nat_lit 27) .leaf)
  (nat_lit 139266) (nat_lit 3) (.node .leaf (nat_lit 196880) (nat_lit 34) .leaf)) (nat_lit 196881)
  (nat_lit 35) (.node (.node .leaf (nat_lit 196897) (nat_lit 11) .leaf) (nat_lit 197137) (nat_lit
  19) .leaf)) (nat_lit 200720) (nat_lit 34) (.node (.node (.node .leaf (nat_lit 200721) (nat_lit
  35) .leaf) (nat_lit 200737) (nat_lit 11) .leaf) (nat_lit 200960) (nat_lit 34) (.node (.node
  .leaf (nat_lit 200961) (nat_lit 35) .leaf) (nat_lit 200976) (nat_lit 34) .leaf))) (nat_lit
  200977) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 200992) (nat_lit 10) .leaf)
  (nat_lit 200993) (nat_lit 11) (.node .leaf (nat_lit 200994) (nat_lit 3) .leaf)) (nat_lit 201217)
  (nat_lit 19) (.node (.node .leaf (nat_lit 201232) (nat_lit 18) .leaf) (nat_lit 201233) (nat_lit
  19) .leaf)) (nat_lit 201234) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 204817) (nat_lit
  27) .leaf) (nat_lit 205057) (nat_lit 27) .leaf) (nat_lit 205072) (nat_lit 26) (.node (.node
  .leaf (nat_lit 205073) (nat_lit 27) .leaf) (nat_lit 205074) (nat_lit 3) .leaf))))))
/-- The orders for the states with numerators. -/
def tQ6 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node .leaf (nat_lit
  72057594037927939) (nat_lit 33) .leaf)
  (nat_lit 72057594037927955) (nat_lit 34) (.node .leaf (nat_lit 72057594037927971) (nat_lit 34)
  .leaf)) (nat_lit 72057594037928195) (nat_lit 34) (.node (.node .leaf (nat_lit 72057594037928451)
  (nat_lit 34) .leaf) (nat_lit 72057594037932035) (nat_lit 34) .leaf)) (nat_lit 72057594037993507)
  (nat_lit 35) (.node (.node (.node .leaf (nat_lit 72057594037993746) (nat_lit 35) .leaf) (nat_lit
  72057594037993747) (nat_lit 35) (.node .leaf (nat_lit 72057594037993986) (nat_lit 35) .leaf))
  (nat_lit 72057594037993987) (nat_lit 35) (.node (.node .leaf (nat_lit 72057594037997586)
  (nat_lit 35) .leaf) (nat_lit 72057594037997587) (nat_lit 35) .leaf))) (nat_lit
  72057594037997826) (nat_lit 35) (.node (.node (.node (.node .leaf (nat_lit 72057594037997827)
  (nat_lit 35) .leaf) (nat_lit 72057594038001667) (nat_lit 35) (.node .leaf (nat_lit
  72057594038063394) (nat_lit 35) .leaf)) (nat_lit 72057594038063395) (nat_lit 35) (.node (.node
  .leaf (nat_lit 72057594038063633) (nat_lit 35) .leaf) (nat_lit 72057594038063634) (nat_lit 35)
  .leaf)) (nat_lit 72057594038063635) (nat_lit 35) (.node (.node (.node .leaf (nat_lit
  72057594038067474) (nat_lit 35) .leaf) (nat_lit 72057594038067475) (nat_lit 35) .leaf) (nat_lit
  72057594038133281) (nat_lit 35) (.node (.node .leaf (nat_lit 72057594038133282) (nat_lit 35)
  .leaf) (nat_lit 72057594038133283) (nat_lit 35) .leaf))))
theorem hP6 : tP6.all (stepPk (nat_lit 586406201480) (nat_lit 63) As6 tP6) = true :=
  by decide +kernel
theorem hQ6 : tQ6.all (stepQk (nat_lit 586406201480) (nat_lit 559240) (nat_lit 40) Et6 tP6 tQ6) =
  true :=
  by decide +kernel
theorem class6 : PoleClass 3 4 A6 E6 fun p l => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2),
  (nat_lit 3)] [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V6 (nat_lit 40)
  tP6 tQ6 p l :=
  poleClass_of_checks F6 (As := As6) (nz := (nat_lit 63)) (Es := Es6)
    (Et := Et6) (C := C6) (mk := (nat_lit 1258976549200274752610606507000))
    rfl rfl (nodup_of_chain enc (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hP6 hQ6 (by decide +kernel)
theorem codes6 : codesOk 3 4 (nat_lit 13) A6 E6 tE6 := by
  unfold codesOk
  decide +kernel
/-- The orders of the labels of the class 6. -/
def tL6 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node .leaf (nat_lit 4369)
  (nat_lit 3) .leaf) (nat_lit 4370)
  (nat_lit 3) (.node .leaf (nat_lit 4371) (nat_lit 2) .leaf)) (nat_lit 4372) (nat_lit 2) (.node
  (.node .leaf (nat_lit 4385) (nat_lit 3) .leaf) (nat_lit 4386) (nat_lit 1) (.node .leaf (nat_lit
  4387) (nat_lit 1) .leaf))) (nat_lit 4401) (nat_lit 2) (.node (.node (.node .leaf (nat_lit 4402)
  (nat_lit 1) .leaf) (nat_lit 4417) (nat_lit 2) (.node .leaf (nat_lit 4625) (nat_lit 3) .leaf))
  (nat_lit 4626) (nat_lit 1) (.node (.node .leaf (nat_lit 4627) (nat_lit 1) .leaf) (nat_lit 4641)
  (nat_lit 1) (.node .leaf (nat_lit 4642) (nat_lit 1) .leaf)))) (nat_lit 4657) (nat_lit 1) (.node
  (.node (.node (.node .leaf (nat_lit 4881) (nat_lit 2) .leaf) (nat_lit 4882) (nat_lit 1) (.node
  .leaf (nat_lit 4897) (nat_lit 1) .leaf)) (nat_lit 5137) (nat_lit 2) (.node (.node .leaf (nat_lit
  8465) (nat_lit 3) .leaf) (nat_lit 8466) (nat_lit 3) (.node .leaf (nat_lit 8467) (nat_lit 2)
  .leaf))) (nat_lit 8481) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 8482) (nat_lit 1) .leaf)
  (nat_lit 8497) (nat_lit 2) (.node .leaf (nat_lit 8721) (nat_lit 3) .leaf)) (nat_lit 8722)
  (nat_lit 1) (.node (.node .leaf (nat_lit 8737) (nat_lit 1) .leaf) (nat_lit 8977) (nat_lit 2)
  (.node .leaf (nat_lit 12561) (nat_lit 2) .leaf))))) (nat_lit 12562) (nat_lit 2) (.node (.node
  (.node (.node (.node .leaf (nat_lit 12577) (nat_lit 2) .leaf) (nat_lit 12817) (nat_lit 2) (.node
  .leaf (nat_lit 16657) (nat_lit 2) .leaf)) (nat_lit 69905) (nat_lit 3) (.node (.node .leaf
  (nat_lit 69906) (nat_lit 3) .leaf) (nat_lit 69907) (nat_lit 3) (.node .leaf (nat_lit 69908)
  (nat_lit 2) .leaf))) (nat_lit 69921) (nat_lit 3) (.node (.node (.node .leaf (nat_lit 69922)
  (nat_lit 3) .leaf) (nat_lit 69923) (nat_lit 2) (.node .leaf (nat_lit 69937) (nat_lit 3) .leaf))
  (nat_lit 69938) (nat_lit 2) (.node (.node .leaf (nat_lit 69953) (nat_lit 2) .leaf) (nat_lit
  70161) (nat_lit 3) (.node .leaf (nat_lit 70162) (nat_lit 3) .leaf)))) (nat_lit 70177) (nat_lit
  3) (.node (.node (.node (.node .leaf (nat_lit 70178) (nat_lit 1) .leaf) (nat_lit 70193) (nat_lit
  2) (.node .leaf (nat_lit 70417) (nat_lit 3) .leaf)) (nat_lit 70418) (nat_lit 2) (.node (.node
  .leaf (nat_lit 70433) (nat_lit 2) .leaf) (nat_lit 74001) (nat_lit 3) (.node .leaf (nat_lit
  74002) (nat_lit 3) .leaf))) (nat_lit 74017) (nat_lit 3) (.node (.node (.node .leaf (nat_lit
  74018) (nat_lit 3) .leaf) (nat_lit 74033) (nat_lit 3) (.node .leaf (nat_lit 74257) (nat_lit 3)
  .leaf)) (nat_lit 74258) (nat_lit 3) (.node (.node .leaf (nat_lit 74273) (nat_lit 3) .leaf)
  (nat_lit 78097) (nat_lit 3) (.node .leaf (nat_lit 78113) (nat_lit 3) .leaf))))))
theorem labs6 : tL6.all (fun y v => labK [(nat_lit 0), (nat_lit 1), (nat_lit 2), (nat_lit 3)]
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)] V6 (nat_lit 40) tP6 tQ6 (v %
  8) (decL 4 y)) = true :=
  by decide +kernel
/-- The tables of the class 6 with their checks. -/
noncomputable def cert6 : ClassCert 3 :=
  ⟨(nat_lit 4), (nat_lit 13), A6, E6, tE6, tL6, _, class6, codes6, labs6⟩

end QED.FourLoop.SetThree.Num.PoleAll
