/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cJ
public import QED.ThreeLoopE.SetEF3dVal
public import QED.ThreeLoopE.SetEF3iVal
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit
import QED.ThreeLoopE.SetEI4Value

/-!
# The master `I₄` in the families `f3c`, `f3d` and `f3i`

The value at the label `[1, 1, 1, 0, 1, 1, 1, 0, 0]` is the physical master `I₄`, up to
`Γ(1 + ε)³`, at all `ε ≠ 0` near `0` with `4 - 2 ε` irrational. In each family the label is a face
with six lines, and its Lee–Pomeransky polynomial is that of `I₄` after a relabelling.

* `f3cJ_I4`, `f3dVal_I4`, `f3iVal_I4`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private def i4Emb : Fin 6 ↪ Fin 6 := ⟨![3, 4, 5, 0, 1, 2], by decide⟩

private theorem i4LP_eq (x : Fin 6 → ℝ) :
    i4LP x = (i4FacetU ++ i4FacetF).eval (mellinZeroExtend i4Emb x) := by
  have h (i : Fin 6) : mellinZeroExtend i4Emb x (i4Emb i) = x i := mellinZeroExtend_apply _ _ _
  rw [NPoly.eval, List.map_append, List.sum_append]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (i4FacetU_eval _).symm (i4FacetF_eval _).symm)
  rw [show mellinZeroExtend i4Emb x 0 = x 3 from h 3,
    show mellinZeroExtend i4Emb x 1 = x 4 from h 4,
    show mellinZeroExtend i4Emb x 2 = x 5 from h 5, show mellinZeroExtend i4Emb x 3 = x 0 from h 0,
    show mellinZeroExtend i4Emb x 4 = x 1 from h 1, show mellinZeroExtend i4Emb x 5 = x 2 from h 2]
  rfl

private theorem eventually_near : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ‖ε‖ < 1 / 100 := by
  filter_upwards [nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 100))] with ε hε
  simpa only [Metric.mem_ball, dist_zero_right] using hε

/-! ### The family `f3d` -/

private def embd : Fin 6 ↪ Fin 8 := ⟨![0, 1, 2, 4, 5, 6], by decide⟩

private theorem polyd (x : Fin 6 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend embd x) = i4LP x := by
  rw [i4LP_eq, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₄` as a value of `f3d`.** -/
theorem f3dVal_I4 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [1, 1, 1, 0, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I4 ε := by
  filter_upwards [eventually_near] with ε hε hd
  refine (certVal_of_normalized hd (setEMasterI4_eq_of_irr hε hd
    (certVal_isUnitValue_of_irr f3dSplit9.jet rfl (G := f3dFacetG) rfl f3cLRI4
    [1, 1, 1, 0, 1, 1, 1, 0, 0] (by decide +kernel) [1, 1, 1, 0, 1, 1, 1, 0] (by decide +kernel)
    embd (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9, [-1, -1, -1, 0, -1, -1, -1, 0]),
     (11, [0, 0, 0, 0, 0, 0, 1, 0]),
     (13, [0, 0, 0, 0, 0, 1, 0, 0]),
     (16, [0, 0, 0, 0, 1, 0, 0, 0]),
     (50, [0, 0, 1, 0, 0, 0, 0, 0]),
     (77, [0, 1, 0, 0, 0, 0, 0, 0]),
     (111, [1, 0, 0, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) polyd hd))).trans ?_
  rw [show f3cLRI4.sum = 6 by decide +kernel, setEPhysicalMasters_I4]
  ring

/-! ### The family `f3i` -/

private def embi : Fin 6 ↪ Fin 7 := ⟨![1, 0, 2, 4, 5, 6], by decide⟩

private theorem polyi (x : Fin 6 → ℝ) :
    f3iFacetG.eval (mellinZeroExtend embi x) = i4LP x := by
  rw [i4LP_eq, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₄` as a value of `f3i`.** -/
theorem f3iVal_I4 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3iVal (toVec f3i.nProp [1, 1, 1, 0, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I4 ε := by
  filter_upwards [eventually_near] with ε hε hd
  refine (certVal_of_normalized hd (setEMasterI4_eq_of_irr hε hd
    (certVal_isUnitValue_of_irr f3iSplit9.jet rfl (G := f3iFacetG) rfl f3cLRI4
    [1, 1, 1, 0, 1, 1, 1, 0, 0] (by decide +kernel) [1, 1, 1, 0, 1, 1, 1] (by decide +kernel)
    embi (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0, [-1, -1, -1, 0, -1, -1, -1]),
     (1, [0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 1, 0]),
     (3, [0, 0, 0, 0, 1, 0, 0]),
     (22, [0, 0, 1, 0, 0, 0, 0]),
     (36, [0, 1, 0, 0, 0, 0, 0]),
     (69, [1, 0, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) polyi hd))).trans ?_
  rw [show f3cLRI4.sum = 6 by decide +kernel, setEPhysicalMasters_I4]
  ring

/-! ### The family `f3c` -/

private def embc : Fin 6 ↪ Fin 8 := ⟨![0, 1, 2, 4, 5, 6], by decide⟩

private theorem polyc (x : Fin 6 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend embc x) = i4LP x := by
  rw [i4LP_eq, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₄` as a value of `f3c`.** -/
theorem f3cJ_I4 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI4) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I4 ε := by
  filter_upwards [eventually_near] with ε hε hd
  rw [f3cJ_of_ninth (by decide +kernel)]
  refine (certVal_of_normalized hd (setEMasterI4_eq_of_irr hε hd
    (certVal_isUnitValue_of_irr f3cSplit9.jet rfl (G := f3cFacetG) rfl f3cLRI4
    [1, 1, 1, 0, 1, 1, 1, 0, 0] (by decide +kernel) [1, 1, 1, 0, 1, 1, 1, 0] (by decide +kernel)
    embc (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(7, [-1, -1, -1, 0, -1, -1, -1, 0]),
     (9, [0, 0, 0, 0, 0, 0, 1, 0]),
     (10, [0, 0, 0, 0, 0, 1, 0, 0]),
     (12, [0, 0, 0, 0, 1, 0, 0, 0]),
     (42, [0, 0, 1, 0, 0, 0, 0, 0]),
     (70, [0, 1, 0, 0, 0, 0, 0, 0]),
     (113, [1, 0, 0, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) polyc hd))).trans ?_
  rw [show f3cLRI4.sum = 6 by decide +kernel, setEPhysicalMasters_I4]
  ring

end QED.ThreeLoopE
