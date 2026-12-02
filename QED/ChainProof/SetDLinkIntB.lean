/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetALinkInt
public import QED.ChainProof.SetDLinkReps
import QED.ChainProof.SetDLinkIntBCrit0
import QED.ChainProof.SetDLinkIntBCrit1
import QED.ChainProof.SetDLinkIntBCrit2
import QED.ChainProof.SetDLinkIntBCrit3
import QED.ChainProof.SetDLinkIntBCrit4
import QED.ChainProof.SetDLinkIntBCrit5

/-!
# Set (d) representative integrability

The six light-by-light representatives have a four-line closed fermion loop. The
line classes and exponent checks of `QED/ChainProof/SetDLinkIntBData.lean` supply
the basis and pattern hypotheses of `QED.ChainProof.SetALinkV.jef_nsClosed3`.
-/

public section

namespace QED.ChainProof.SetDLink

open QED.WickModel QED.GradedProof.X0 QED.ChainProof.SetALink QED.ChainProof.SetALinkV

private theorem shapeOK_repSD : ∀ i, ShapeOK (repSD i) (zOf (repSD i)) := by decide +kernel

private theorem card_zSet_repSD : ∀ i, (zSet (repSD i)).card ≤ 4 := by decide +kernel

private theorem isTree_repSD : ∀ i l, isZL (repSD i) l = false → isTree (repSD i) l = false := by
  decide +kernel

private theorem row3_repSD : ∀ i l, row3 (repSD i) l = rowsSD i (clsSD i l) ∨
    row3 (repSD i) l = -rowsSD i (clsSD i l) := by
  decide +kernel

private theorem basisCrit_esSD (i : Fin 6) : ∀ E ∈ esSD, BasisCrit (rowsSD i) E 5 := by
  fin_cases i
  exacts [basisCrit_esSD0, basisCrit_esSD1, basisCrit_esSD2,
    basisCrit_esSD3, basisCrit_esSD4, basisCrit_esSD5]

private theorem allPatOK3_repSD (i : Fin 6) : AllPatOK3 (repSD i) (clsSD i) esSD := by
  fin_cases i
  exacts [allPatOK3_repSD0, allPatOK3_repSD1, allPatOK3_repSD2,
    allPatOK3_repSD3, allPatOK3_repSD4, allPatOK3_repSD5]

/-- The class obligations of the six set (d) representatives. -/
theorem classIntA_repSD : ∀ i : Fin 6, ClassIntA (repSD i) 0 := by
  intro i P F _ _ Φ D rep hH pOut pIn kIn _ αOut βIn μ
  obtain ⟨s1, s2, s3⟩ := shapeOK_repSD i
  have hC : ClosedShape (repSD i) (zOf (repSD i)) := ⟨s1, fun t ht => s2 t ht not_false, s3⟩
  exact jef_nsClosed3 P Φ D rep hH.hrep hH.hPV₁ hH.hPV₂ hH.hε (fun _ => rfl) (repSD i)
    (repSD_loopCount i) hC (card_zSet_repSD i) (isTree_repSD i) (clsSD i) esSD (rowsSD i)
    (row3_repSD i) (basisCrit_esSD i) (allPatOK3_repSD i) pOut pIn kIn αOut βIn μ

end QED.ChainProof.SetDLink

end
