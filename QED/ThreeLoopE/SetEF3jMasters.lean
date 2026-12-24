/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jVal
public import QED.ThreeLoopE.SetEF3cI10
public import QED.ThreeLoopE.SetEF3cI17
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The masters of `f3j`

The values `f3jVal` at the master labels of the certificate are the physical masters, up to
`Γ(1 + ε)³` and the Minkowski sign, at all `ε ≠ 0` near `0` with `4 - 2 ε` irrational. Each label is
a face of the 6 lines, and its Lee–Pomeransky polynomial is that of the master.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-! ### `I₁₇` -/

private def emb17 : Fin 4 ↪ Fin 6 := ⟨![5, 0, 1, 2], by decide⟩

private theorem poly17 (x : Fin 4 → ℝ) :
    f3jFacetG.eval (mellinZeroExtend emb17 x) = f3cI17Active x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([2, 0, 1, 1], 1),
    ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI17Active]
  ring

/-- **`I₁₇` as a value of `f3j`.** -/
theorem f3jVal_I17 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3jVal (toVec f3j.nProp [1, 1, 1, 0, 0, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEMasterI17 ε := by
  filter_upwards [setEMasterI17_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3jSplit9.jet rfl
    (G := f3jFacetG) rfl f3cLRI17 [1, 1, 1, 0, 0, 1, 0, 0, 0] (by decide +kernel)
    [1, 1, 1, 0, 0, 1] (by decide +kernel) emb17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(18, [-2, -1, -1, 0, 0, -1]), (19, [1, 1, 1, 0, 0, 1]), (30, [0, -1, 0, 0, 0, 0]),
     (35, [0, 0, -1, 0, 0, 0]), (37, [1, 1, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly17 hd))).trans ?_
  rw [show f3cLRI17.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₄` -/

private def emb14 : Fin 4 ↪ Fin 6 := ⟨![3, 5, 1, 2], by decide⟩

private theorem poly14 (x : Fin 4 → ℝ) :
    f3jFacetG.eval (mellinZeroExtend emb14 x) = i14ActivePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),
    ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),
    ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

/-- **`I₁₄` as a value of `f3j`.** -/
theorem f3jVal_I14 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3jVal (toVec f3j.nProp [0, 1, 1, 1, 0, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI14 ε := by
  filter_upwards [setDMasterI14_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3jSplit9.jet rfl
    (G := f3jFacetG) rfl f3cLRI14 [0, 1, 1, 1, 0, 1, 0, 0, 0] (by decide +kernel)
    [0, 1, 1, 1, 0, 1] (by decide +kernel) emb14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(4, [0, -1, 0, -1, 0, -1]), (5, [0, 0, 0, 0, 0, 1]), (9, [0, 0, 0, 1, 0, 0]),
     (14, [0, 0, -1, 0, 0, 0]), (24, [0, 1, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly14 hd))).trans ?_
  rw [show f3cLRI14.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₆` -/

private def emb16 : Fin 4 ↪ Fin 6 := ⟨![5, 4, 0, 1], by decide⟩

private theorem poly16 (x : Fin 4 → ℝ) :
    f3jFacetG.eval (mellinZeroExtend emb16 x) = d8I16Poly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1),
    ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly]
  ring

/-- **`I₁₆` as a value of `f3j`.** -/
theorem f3jVal_I16 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3jVal (toVec f3j.nProp [1, 1, 0, 0, 1, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI16 ε := by
  filter_upwards [setDMasterI16_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3jSplit9.jet rfl
    (G := f3jFacetG) rfl f3cLRI16 [1, 1, 0, 0, 1, 1, 0, 0, 0] (by decide +kernel)
    [1, 1, 0, 0, 1, 1] (by decide +kernel) emb16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(11, [-2, -1, 0, 0, -1, -1]), (12, [0, 0, 0, 0, 0, 1]), (13, [1, 1, 0, 0, 1, 0]),
     (27, [0, -1, 0, 0, 0, 0]), (35, [1, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly16 hd))).trans ?_
  rw [show f3cLRI16.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₈` -/

private def emb18 : Fin 3 ↪ Fin 6 := ⟨![3, 4, 5], by decide⟩

private theorem poly18 (x : Fin 3 → ℝ) :
    f3jFacetG.eval (mellinZeroExtend emb18 x) = tadpoleCubePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

/-- **`I₁₈` as a value of `f3j`.** -/
theorem f3jVal_I18 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3jVal (toVec f3j.nProp [0, 0, 0, 1, 1, 1, 0, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI18 ε) := by
  filter_upwards [setDMasterI18_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3jSplit9.jet rfl
    (G := f3jFacetG) rfl f3cLRI18 [0, 0, 0, 1, 1, 1, 0, 0, 0] (by decide +kernel)
    [0, 0, 0, 1, 1, 1] (by decide +kernel) emb18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(0, [0, 0, 0, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 1, 0]),
     (3, [0, 0, 0, 1, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly18 hd))).trans ?_
  rw [show f3cLRI18.sum = 3 by decide +kernel]
  ring

end QED.ThreeLoopE
