/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetPoly
public import QED.DimReg.FacetLine

/-!
# Facet families are line families

`FacetFamily.toLineFamily`: a Lee–Pomeransky polynomial with a complete list of facet rows gives
the data that the relations, the symmetries and the values along lines use, without sectors.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.F3cJet

namespace QED.DimReg.LineCont.FacetFamily

variable {N : ℕ}

/-- **The line family of a facet family.** -/
noncomputable def toLineFamily (F : FacetFamily N) : LineFamily N where
  S := ⟨F.G⟩
  w := F.w
  one_le_w := F.one_le_w
  h := F.h
  one_le_h := F.one_le_h
  Lp := F.Lp
  G' b x := ZPoly.eval (ZPoly.diff b (ZPoly.ofN F.G)) x
  pos _ hx := F.g_pos hx
  deriv b x _ := by
    simpa only [ZPoly.eval_ofN] using ZPoly.hasDerivAt_eval_update (ZPoly.ofN F.G) x b
  R i := ZPoly.toML (jetRaise i (ZPoly.ofN F.G))
  raise i x := by rw [ZPoly.polyEval_toML, jetRaise_eval]
  raise_spec i := jetRaise_spec (ZPoly.ofN F.G) F.Lp (fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact F.deg u hu) i
  Jline := F.Jline
  meromorphicOn_Jline := F.meromorphicOn_Jline
  eventually_Jline_eq := F.eventually_Jline_eq
  continuousAt_Jline_pos := F.continuousAt_Jline_pos
  exists_lpLine_pos_of_eventually_converges := F.exists_lpLine_pos_of_eventually_converges

end QED.DimReg.LineCont.FacetFamily
