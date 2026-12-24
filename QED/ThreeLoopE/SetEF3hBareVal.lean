/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FixedCheck
public import QED.DimReg.SchwingerJetVal
public import QED.ThreeLoopE.SetEF3hJet9
public import QED.ThreeLoopE.SetEF3hSharpLift

/-!
# The value of the unsubtracted density of `f3h`

`f3h_gU`, `f3h_gF`: the generated polynomials of `f3hSplit9` are the Symanzik polynomials of the
nine denominators of `f3h`.
-/

public section

open QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetEF3h

namespace QED.ThreeLoopE

theorem f3h_gU (β : Fin 9 → ℝ) : gU fhLine β = ZPoly.eval f3hU9 β := by
  simp [gU, gMat, fhLine, Matrix.det_fin_three, Fin.sum_univ_succ, f3hU9, mono, Fin.prod_univ_succ]
  ring

theorem f3h_gF (β : Fin 9 → ℝ) : gF fhLine fhExt β = ZPoly.eval f3hΦ9 β := by
  simp [gF, gVec, gMat, fhLine, fhExt, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f3hΦ9, mono,
    Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

theorem f3h_fixOk : fixOk 6 3 2 f3hSplit.U f3hSplit.Φ = true := by decide +kernel

end QED.ThreeLoopE
