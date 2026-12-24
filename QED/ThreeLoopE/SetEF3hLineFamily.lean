/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetSym
public import QED.DimReg.FacetLineFamily
public import QED.ThreeLoopE.SetEF3hFacet

/-!
# The line family of `f3h`

The facet family of `f3h` as a line family, and as a jet family on its own six variables. The
integration by parts and the checked relabellings of `JetFamily.jetVal` apply to it. The
numerators of `f3h` are not included here.
-/

@[expose] public section

open QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The line family of `f3h`. -/
noncomputable def f3hLine : LineCont.LineFamily 6 := f3hFacet.toLineFamily

/-- The family of `f3h` in its six variables. -/
noncomputable def f3hJet : JetFamily 6 6 where
  F := f3hLine
  g := Function.Embedding.refl _
  P := jetPoly 6 (ZPoly.ofN f3hFacetG)
  face x := jetPoly_face (Function.Embedding.refl _) _ f3hFacetG (by decide +kernel) x
  deg := jetPoly_deg _ 4 (by decide +kernel)

/-- Integration by parts for the values of `f3h`. -/
theorem f3hJet_ibp (D : ℤ) (L : List (JetTerm 6))
    (hL : (L.map fun t => t.poly D 4 (jetPoly 6 (ZPoly.ofN f3hFacetG))).sum = 0)
    (n : Fin 6 → ℤ) {d : ℂ} (hd : Irr d) :
    (L.map fun t => t.coef D (fun b => (n b : ℂ)) d * f3hJet.jetVal (t.lab n) d).sum = 0 :=
  f3hJet.jetVal_ibp D L hL (fun b hb => absurd ⟨b, rfl⟩ hb) hd

private theorem f3hSym : JetFamily.symOk 6 6 [0, 1, 2, 3, 4, 5] (ZPoly.ofN f3hFacetG) f3hFacetG
    [1, 2, 1, 1, 1, 1] [1, 1, 2, 1, 1, 1] 0 0 0 [0, 2, 1, 3, 5, 4]
    [(0, [0, 0, -1, -1, -1, 0]), (2, [-1, 0, 0, 0, 1, 0]), (3, [1, 0, 0, 1, 0, 0]),
      (7, [-1, -1, 0, 0, 0, -1]), (8, [0, 0, 1, 0, 0, 1]), (25, [0, 1, 0, 0, 0, 0]),
      (31, [1, 0, 0, 0, 0, 0])] = true := by
  decide +kernel

/-- The exchange of the lines `2, 5` and `3, 6` of `f3h`, at one label. -/
theorem f3hJet_sym {d : ℂ} (hd : Irr d) :
    f3hJet.jetVal (toVec 6 [1, 1, 2, 1, 1, 1]) d = f3hJet.jetVal (toVec 6 [1, 2, 1, 1, 1, 1]) d :=
  f3hJet.jetVal_eq_of_check rfl rfl (by decide +kernel) f3hSym hd

end QED.ThreeLoopE
