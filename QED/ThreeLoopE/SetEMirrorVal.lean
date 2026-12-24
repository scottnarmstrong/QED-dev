/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3bBareVal
public import QED.ThreeLoopE.SetEF3dBareVal

/-!
# The mirror families `f3e` and `f3f`

`f3eVal` and `f3fVal` are, by definition, the values of `f3b` and `f3d` at the relabelled indices.
The target values are values of the densities of `f3b` and `f3d`, to which `familyDiagLink_f3e` and
`familyDiagLink_f3f` reduce the diagrams.
-/

public section

open MeasureTheory QED.Algebra.IBPCert QED.DimReg.DilVal QED.DimReg.Sector QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEF3b QED.ThreeLoopE.SetEF3d
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The value function of `f3e`: that of `f3b` at the relabelled indices. -/
@[expose] noncomputable def f3eVal : (Fin f3e.nProp → ℤ) → ℂ → ℂ := fun n =>
  f3bVal fun i => vecGet n (f3eSigma.getD i 0)

/-- The value function of `f3f`: that of `f3d` at the relabelled indices. -/
/-- The value function of `f3f`: that of `f3d` at the relabelled indices. -/
@[expose] noncomputable def f3fVal : (Fin f3f.nProp → ℤ) → ℂ → ℂ := fun n =>
  f3dVal fun i => vecGet n (f3fSigma.getD i 0)

theorem f3eVal_mirror (d : ℂ) : f3eMirrorHold f3eVal f3bVal d := fun ν =>
  congrArg (f3bVal · d) (funext fun i => by fin_cases i <;> rfl)

theorem f3fVal_mirror (d : ℂ) : f3fMirrorHold f3fVal f3dVal d := fun ν =>
  congrArg (f3dVal · d) (funext fun i => by fin_cases i <;> rfl)

theorem f3eVal_target (d : ℂ) :
    setETargetValue f3e f3eTarget f3eVal d = setETargetValue f3b f3bTarget f3bVal d :=
  (sum_relabel _ _ f3eSigma f3eVal f3bVal d (Poly.eval d) f3eTarget
    fun t _ => f3eVal_mirror d t.1).trans (by rw [f3eTarget_map]; rfl)

theorem f3fVal_target (d : ℂ) :
    setETargetValue f3f f3fTarget f3fVal d = setETargetValue f3d f3dTarget f3dVal d :=
  (sum_relabel _ _ f3fSigma f3fVal f3dVal d (Poly.eval d) f3fTarget
    fun t _ => f3fVal_mirror d t.1).trans (by rw [f3fTarget_map]; rfl)

/-- **The target value of `f3e`** is half the value of the unsubtracted density of `f3b`. -/
theorem hasVal_eRho {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 4), bBare d (Fin.append a y))
      (2 * setETargetValue f3e f3eTarget f3eVal d) := by
  rw [f3eVal_target]; exact hasVal_bRho hd h4

/-- **The target value of `f3f`** is the value of the unsubtracted density of `f3d`. -/
theorem hasVal_fRho {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 5), dTerm .one d (Fin.append a y))
      (setETargetValue f3f f3fTarget f3fVal d) := by
  rw [f3fVal_target]; exact hasVal_dRho hd h4

end QED.ThreeLoopE
