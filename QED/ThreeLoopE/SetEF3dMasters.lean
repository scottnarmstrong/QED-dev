/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3dVal
public import QED.ThreeLoopE.SetEF3cI10
public import QED.ThreeLoopE.SetEF3cI17
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The masters of `f3d`

The values `f3dVal` at the master labels of the certificate are the physical masters, up to
`Γ(1 + ε)³` and the Minkowski sign, at all `ε ≠ 0` near `0` with `4 - 2 ε` irrational. Each label is
a face of the 8 lines, and its Lee–Pomeransky polynomial is that of the master.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-! ### `I₁₆` -/

private def emb16 : Fin 4 ↪ Fin 8 := ⟨![3, 6, 1, 2], by decide⟩

private theorem poly16 (x : Fin 4 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb16 x) = d8I16Poly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1),
    ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly]
  ring

/-- **`I₁₆` as a value of `f3d`.** -/
theorem f3dVal_I16 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [0, 1, 1, 1, 0, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI16 ε := by
  filter_upwards [setDMasterI16_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI16 [0, 1, 1, 1, 0, 0, 1, 0, 0] (by decide +kernel)
    [0, 1, 1, 1, 0, 0, 1, 0] (by decide +kernel) emb16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(55, [0, -2, -1, -1, 0, 0, -1, 0]), (57, [0, 1, 1, 0, 0, 0, 1, 0]),
     (68, [0, 0, 0, 1, 0, 0, 0, 0]), (81, [0, 0, -1, 0, 0, 0, 0, 0]),
     (95, [0, 1, 1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly16 hd))).trans ?_
  rw [show f3cLRI16.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₈` -/

private def emb18 : Fin 3 ↪ Fin 8 := ⟨![3, 6, 7], by decide⟩

private theorem poly18 (x : Fin 3 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb18 x) = tadpoleCubePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

/-- **`I₁₈` as a value of `f3d`.** -/
theorem f3dVal_I18 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [0, 0, 0, 1, 0, 0, 1, 1, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI18 ε) := by
  filter_upwards [setDMasterI18_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI18 [0, 0, 0, 1, 0, 0, 1, 1, 0] (by decide +kernel)
    [0, 0, 0, 1, 0, 0, 1, 1] (by decide +kernel) emb18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(17, [0, 0, 0, -1, 0, 0, -1, -1]), (18, [0, 0, 0, 0, 0, 0, 0, 1]),
     (19, [0, 0, 0, 0, 0, 0, 1, 0]), (33, [0, 0, 0, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly18 hd))).trans ?_
  rw [show f3cLRI18.sum = 3 by decide +kernel]
  ring

/-! ### `I₁₄` -/

private def emb14 : Fin 4 ↪ Fin 8 := ⟨![4, 6, 0, 2], by decide⟩

private theorem poly14 (x : Fin 4 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb14 x) = i14ActivePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),
    ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),
    ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

/-- **`I₁₄` as a value of `f3d`.** -/
theorem f3dVal_I14 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [1, 0, 1, 0, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI14 ε := by
  filter_upwards [setDMasterI14_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI14 [1, 0, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel)
    [1, 0, 1, 0, 1, 0, 1, 0] (by decide +kernel) emb14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(46, [-1, 0, 0, 0, -1, 0, -1, 0]), (48, [0, 0, 0, 0, 0, 0, 1, 0]),
     (52, [0, 0, 0, 0, 1, 0, 0, 0]), (106, [0, 0, -1, 0, 0, 0, 0, 0]),
     (126, [1, 0, 1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly14 hd))).trans ?_
  rw [show f3cLRI14.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₀` -/

private def emb10 : Fin 5 ↪ Fin 8 := ⟨![0, 4, 2, 6, 1], by decide⟩

private theorem poly10 (x : Fin 5 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb10 x) = f3cI10Active x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 0, 1, 1], 1), ([0, 1, 0, 2, 1], 1), ([0, 1, 1, 0, 1], 1), ([0, 1, 1, 1, 0], 1),
    ([0, 1, 1, 2, 0], 1), ([0, 2, 0, 1, 1], 1), ([0, 2, 1, 0, 1], 1), ([0, 2, 1, 1, 0], 1),
    ([1, 0, 0, 1, 1], 1), ([1, 0, 0, 2, 1], 1), ([1, 0, 1, 0, 1], 1), ([1, 0, 1, 1, 0], 1),
    ([1, 0, 1, 2, 0], 1), ([1, 1, 0, 1, 0], 1), ([1, 1, 0, 2, 0], 1), ([1, 1, 1, 0, 0], 1),
    ([1, 1, 1, 1, 0], 2), ([1, 2, 0, 1, 0], 1), ([1, 2, 1, 0, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI10Active]
  ring

/-- **`I₁₀` as a value of `f3d`.** -/
theorem f3dVal_I10 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [1, 1, 1, 0, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEMasterI10 ε) := by
  filter_upwards [setEMasterI10_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI10 [1, 1, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel)
    [1, 1, 1, 0, 1, 0, 1, 0] (by decide +kernel) emb10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(46, [-1, -1, 0, 0, -1, 0, -1, 0]), (48, [0, 0, 0, 0, 0, 0, 1, 0]),
     (52, [0, 0, 0, 0, 1, 0, 0, 0]), (74, [0, 1, 0, 0, 0, 0, 0, 0]),
     (106, [0, -1, -1, 0, 0, 0, 0, 0]), (126, [1, 1, 1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly10 hd))).trans ?_
  rw [show f3cLRI10.sum = 5 by decide +kernel]
  ring

/-! ### `I₁₂` -/

private def emb12 : Fin 4 ↪ Fin 8 := ⟨![3, 4, 2, 6], by decide⟩

private theorem poly12 (x : Fin 4 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb12 x) = (bananaPoly false).eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₁₂` as a value of `f3d`.** -/
theorem f3dVal_I12 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [0, 0, 1, 1, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI12 ε := by
  filter_upwards [setDMasterI12_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI12 [0, 0, 1, 1, 1, 0, 1, 0, 0] (by decide +kernel)
    [0, 0, 1, 1, 1, 0, 1, 0] (by decide +kernel) emb12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(24, [0, 0, -1, -1, -1, 0, -1, 0]), (26, [0, 0, 0, 0, 0, 0, 1, 0]),
     (31, [0, 0, 0, 0, 1, 0, 0, 0]), (35, [0, 0, 0, 1, 0, 0, 0, 0]),
     (64, [0, 0, 1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly12 hd))).trans ?_
  rw [show f3cLRI12.sum = 4 by decide +kernel]
  ring

/-! ### `I₇` -/

private def emb7 : Fin 6 ↪ Fin 8 := ⟨![6, 4, 3, 2, 1, 0], by decide⟩

private theorem poly7 (x : Fin 6 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb7 x) = i7SixLine.G.eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₇` as a value of `f3d`.** -/
theorem f3dVal_I7 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [1, 1, 1, 1, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEMasterI7 ε := by
  filter_upwards [near_zero, self_mem_nhdsWithin] with ε hε h0 hd
  refine (certVal_of_normalized hd (setEMasterI7_eq_f3cNormalized hε h0 (certVal_isLineValue_of_irr
    i7SixLine f3dSplit9.jet rfl (G := f3dFacetG) rfl f3cLRI7 [1, 1, 1, 1, 1, 0, 1, 0, 0]
    (by decide +kernel) [1, 1, 1, 1, 1, 0, 1, 0] (by decide +kernel) emb7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) poly7 hd))).trans ?_
  rw [show f3cLRI7.sum = 6 by decide +kernel]
  ring

/-! ### `I₁₅` -/

private def emb15 : Fin 4 ↪ Fin 8 := ⟨![3, 6, 4, 7], by decide⟩

private theorem poly15 (x : Fin 4 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb15 x) = setDFacePoly setEI15Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₁₅` as a value of `f3d`.** -/
theorem f3dVal_I15 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [0, 0, 0, 1, 1, 0, 1, 1, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI15 ε := by
  filter_upwards [setDMasterI15_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI15 [0, 0, 0, 1, 1, 0, 1, 1, 0] (by decide +kernel)
    [0, 0, 0, 1, 1, 0, 1, 1] (by decide +kernel) emb15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(4, [0, 0, 0, -1, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 0, 1]),
     (6, [0, 0, 0, 0, 0, 0, 1, 0]), (14, [0, 0, 0, 0, 1, 0, 0, 0]), (25, [0, 0, 0, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly15 hd))).trans ?_
  rw [show f3cLRI15.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₇` -/

private def emb17 : Fin 4 ↪ Fin 8 := ⟨![5, 0, 1, 2], by decide⟩

private theorem poly17 (x : Fin 4 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb17 x) = f3cI17Active x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([2, 0, 1, 1], 1),
    ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI17Active]
  ring

/-- **`I₁₇` as a value of `f3d`.** -/
theorem f3dVal_I17 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [1, 1, 1, 0, 0, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEMasterI17 ε := by
  filter_upwards [setEMasterI17_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI17 [1, 1, 1, 0, 0, 1, 0, 0, 0] (by decide +kernel)
    [1, 1, 1, 0, 0, 1, 0, 0] (by decide +kernel) emb17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(90, [-2, -1, -1, 0, 0, -1, 0, 0]), (91, [1, 1, 1, 0, 0, 1, 0, 0]),
     (120, [0, -1, 0, 0, 0, 0, 0, 0]), (131, [0, 0, -1, 0, 0, 0, 0, 0]),
     (134, [1, 1, 1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly17 hd))).trans ?_
  rw [show f3cLRI17.sum = 4 by decide +kernel]
  ring

/-! ### `I₆` -/

private def emb6 : Fin 6 ↪ Fin 8 := ⟨![3, 5, 7, 0, 2, 1], by decide⟩

private theorem poly6 (x : Fin 6 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb6 x) = i6SixLine.G.eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₆` as a value of `f3d`.** -/
theorem f3dVal_I6 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [1, 1, 1, 1, 0, 1, 0, 1, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEMasterI6 ε := by
  filter_upwards [near_zero, self_mem_nhdsWithin] with ε hε h0 hd
  refine (certVal_of_normalized hd (setEMasterI6_eq_f3cNormalized hε h0 (certVal_isLineValue_of_irr
    i6SixLine f3dSplit9.jet rfl (G := f3dFacetG) rfl f3cLRI6 [1, 1, 1, 1, 0, 1, 0, 1, 0]
    (by decide +kernel) [1, 1, 1, 1, 0, 1, 0, 1] (by decide +kernel) emb6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) poly6 hd))).trans ?_
  rw [show f3cLRI6.sum = 6 by decide +kernel]
  ring

/-! ### `I₉` -/

private def emb9 : Fin 5 ↪ Fin 8 := ⟨![1, 2, 6, 3, 5], by decide⟩

private theorem poly9 (x : Fin 5 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb9 x) = setDFacePoly setEI9Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₉` as a value of `f3d`.** -/
theorem f3dVal_I9 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [0, 1, 1, 1, 0, 1, 1, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI9 ε) := by
  filter_upwards [setDMasterI9_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI9 [0, 1, 1, 1, 0, 1, 1, 0, 0] (by decide +kernel)
    [0, 1, 1, 1, 0, 1, 1, 0] (by decide +kernel) emb9 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(39, [0, 0, 0, -1, 0, -1, 0, 0]), (43, [0, 0, 0, 0, 0, 1, 0, 0]),
     (58, [0, -1, 0, 0, 0, 0, -1, 0]), (60, [0, 0, 0, 1, 0, 0, 1, 0]),
     (83, [0, 0, -1, 0, 0, 0, 0, 0]), (96, [0, 1, 1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly9 hd))).trans ?_
  rw [show f3cLRI9.sum = 5 by decide +kernel]
  ring

/-! ### `I₅` -/

private def emb5 : Fin 6 ↪ Fin 8 := ⟨![2, 1, 6, 7, 3, 5], by decide⟩

private theorem poly5 (x : Fin 6 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb5 x) = setDFacePoly setEI5Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₅` as a value of `f3d`.** -/
theorem f3dVal_I5 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [0, 1, 1, 1, 0, 1, 1, 1, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI5 ε := by
  filter_upwards [setDMasterI5_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI5 [0, 1, 1, 1, 0, 1, 1, 1, 0] (by decide +kernel)
    [0, 1, 1, 1, 0, 1, 1, 1] (by decide +kernel) emb5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(0, [0, -2, -1, -1, 0, -1, -1, -1]), (1, [0, 1, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (3, [0, 0, 0, 0, 0, 1, 0, 0]), (22, [0, 0, 0, 1, 0, 0, 0, 0]),
     (40, [0, 0, 1, 0, 0, 0, 0, 0]), (71, [0, 1, 0, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly5 hd))).trans ?_
  rw [show f3cLRI5.sum = 6 by decide +kernel]
  ring

/-! ### `I₄`: no value theorem here. Where its value is needed, it is an explicit hypothesis.
Lines [0, 1, 2, 4, 5, 6], face polynomial of 48 terms. -/

/-! ### `I₂` -/

private def emb2 : Fin 6 ↪ Fin 8 := ⟨![1, 2, 6, 5, 3, 4], by decide⟩

private theorem poly2 (x : Fin 6 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb2 x) = setDFacePoly setEI2Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₂` as a value of `f3d`.** -/
theorem f3dVal_I2 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [0, 1, 1, 1, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI2 ε := by
  filter_upwards [setDMasterI2_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI2 [0, 1, 1, 1, 1, 1, 1, 0, 0] (by decide +kernel)
    [0, 1, 1, 1, 1, 1, 1, 0] (by decide +kernel) emb2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(9, [0, -1, -1, -1, -1, -1, -1, 0]), (11, [0, 0, 0, 0, 0, 0, 1, 0]),
     (13, [0, 0, 0, 0, 0, 1, 0, 0]), (16, [0, 0, 0, 0, 1, 0, 0, 0]),
     (29, [0, 0, 0, 1, 0, 0, 0, 0]), (50, [0, 0, 1, 0, 0, 0, 0, 0]),
     (77, [0, 1, 0, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly2 hd))).trans ?_
  rw [show f3cLRI2.sum = 6 by decide +kernel]
  ring

/-! ### `I₁₃` -/

private def emb13 : Fin 4 ↪ Fin 8 := ⟨![4, 5, 6, 7], by decide⟩

private theorem poly13 (x : Fin 4 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb13 x) = setDFacePoly setEI13Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₁₃` as a value of `f3d`.** -/
theorem f3dVal_I13 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [0, 0, 0, 0, 1, 1, 1, 1, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI13 ε := by
  filter_upwards [setDMasterI13_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI13 [0, 0, 0, 0, 1, 1, 1, 1, 0] (by decide +kernel)
    [0, 0, 0, 0, 1, 1, 1, 1] (by decide +kernel) emb13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(0, [0, 0, 0, 0, -1, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (3, [0, 0, 0, 0, 0, 1, 0, 0]), (10, [0, 0, 0, 0, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly13 hd))).trans ?_
  rw [show f3cLRI13.sum = 4 by decide +kernel]
  ring

/-! ### `I₈` -/

private def emb8 : Fin 5 ↪ Fin 8 := ⟨![4, 5, 3, 7, 6], by decide⟩

private theorem poly8 (x : Fin 5 → ℝ) :
    f3dFacetG.eval (mellinZeroExtend emb8 x) = setDFacePoly setEI8Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₈` as a value of `f3d`.** -/
theorem f3dVal_I8 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3dVal (toVec f3d.nProp [0, 0, 0, 1, 1, 1, 1, 1, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI8 ε) := by
  filter_upwards [setDMasterI8_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3dSplit9.jet rfl
    (G := f3dFacetG) rfl f3cLRI8 [0, 0, 0, 1, 1, 1, 1, 1, 0] (by decide +kernel)
    [0, 0, 0, 1, 1, 1, 1, 1] (by decide +kernel) emb8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(0, [0, 0, 0, -1, -1, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (3, [0, 0, 0, 0, 0, 1, 0, 0]), (10, [0, 0, 0, 0, 1, 0, 0, 0]),
     (22, [0, 0, 0, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly8 hd))).trans ?_
  rw [show f3cLRI8.sum = 5 by decide +kernel]
  ring

end QED.ThreeLoopE
