/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bVal
public import QED.ThreeLoopE.SetEF3cI10
public import QED.ThreeLoopE.SetEF3cI17
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The masters of `f3b`

The values `f3bVal` at the master labels of the certificate are the physical masters, up to
`Γ(1 + ε)³` and the Minkowski sign, at all `ε ≠ 0` near `0` with `4 - 2 ε` irrational. Each label is
a face of the 7 lines, and its Lee–Pomeransky polynomial is that of the master.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-! ### `I₁₆` -/

private def emb16 : Fin 4 ↪ Fin 7 := ⟨![3, 6, 1, 2], by decide⟩

private theorem poly16 (x : Fin 4 → ℝ) :
    f3bFacetG.eval (mellinZeroExtend emb16 x) = d8I16Poly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1),
    ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly]
  ring

/-- **`I₁₆` as a value of `f3b`.** -/
theorem f3bVal_I16 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3bVal (toVec f3b.nProp [0, 1, 1, 1, 0, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI16 ε := by
  filter_upwards [setDMasterI16_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3bSplit9.jet rfl
    (G := f3bFacetG) rfl f3cLRI16 [0, 1, 1, 1, 0, 0, 1, 0, 0] (by decide +kernel)
    [0, 1, 1, 1, 0, 0, 1] (by decide +kernel) emb16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(20, [0, -2, -1, -1, 0, 0, -1]), (21, [0, 1, 1, 0, 0, 0, 1]), (29, [0, 0, 0, 1, 0, 0, 0]),
     (35, [0, 0, -1, 0, 0, 0, 0]), (41, [0, 1, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly16 hd))).trans ?_
  rw [show f3cLRI16.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₈` -/

private def emb18 : Fin 3 ↪ Fin 7 := ⟨![3, 5, 6], by decide⟩

private theorem poly18 (x : Fin 3 → ℝ) :
    f3bFacetG.eval (mellinZeroExtend emb18 x) = tadpoleCubePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

/-- **`I₁₈` as a value of `f3b`.** -/
theorem f3bVal_I18 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3bVal (toVec f3b.nProp [0, 0, 0, 1, 0, 1, 1, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI18 ε) := by
  filter_upwards [setDMasterI18_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3bSplit9.jet rfl
    (G := f3bFacetG) rfl f3cLRI18 [0, 0, 0, 1, 0, 1, 1, 0, 0] (by decide +kernel)
    [0, 0, 0, 1, 0, 1, 1] (by decide +kernel) emb18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(4, [0, 0, 0, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 0, 1, 0]),
     (11, [0, 0, 0, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly18 hd))).trans ?_
  rw [show f3cLRI18.sum = 3 by decide +kernel]
  ring

/-! ### `I₁₄` -/

private def emb14 : Fin 4 ↪ Fin 7 := ⟨![4, 6, 0, 2], by decide⟩

private theorem poly14 (x : Fin 4 → ℝ) :
    f3bFacetG.eval (mellinZeroExtend emb14 x) = i14ActivePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),
    ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),
    ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

/-- **`I₁₄` as a value of `f3b`.** -/
theorem f3bVal_I14 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3bVal (toVec f3b.nProp [1, 0, 1, 0, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI14 ε := by
  filter_upwards [setDMasterI14_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3bSplit9.jet rfl
    (G := f3bFacetG) rfl f3cLRI14 [1, 0, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel)
    [1, 0, 1, 0, 1, 0, 1] (by decide +kernel) emb14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(13, [-1, 0, 0, 0, -1, 0, -1]), (14, [0, 0, 0, 0, 0, 0, 1]), (18, [0, 0, 0, 0, 1, 0, 0]),
     (47, [0, 0, -1, 0, 0, 0, 0]), (57, [1, 0, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly14 hd))).trans ?_
  rw [show f3cLRI14.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₀` -/

private def emb10 : Fin 5 ↪ Fin 7 := ⟨![0, 4, 2, 6, 1], by decide⟩

private theorem poly10 (x : Fin 5 → ℝ) :
    f3bFacetG.eval (mellinZeroExtend emb10 x) = f3cI10Active x := by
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

/-- **`I₁₀` as a value of `f3b`.** -/
theorem f3bVal_I10 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3bVal (toVec f3b.nProp [1, 1, 1, 0, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEMasterI10 ε) := by
  filter_upwards [setEMasterI10_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3bSplit9.jet rfl
    (G := f3bFacetG) rfl f3cLRI10 [1, 1, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel)
    [1, 1, 1, 0, 1, 0, 1] (by decide +kernel) emb10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(13, [-1, -1, 0, 0, -1, 0, -1]), (14, [0, 0, 0, 0, 0, 0, 1]), (18, [0, 0, 0, 0, 1, 0, 0]),
     (32, [0, 1, 0, 0, 0, 0, 0]), (47, [0, -1, -1, 0, 0, 0, 0]), (57, [1, 1, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly10 hd))).trans ?_
  rw [show f3cLRI10.sum = 5 by decide +kernel]
  ring

/-! ### `I₁₂` -/

private def emb12 : Fin 4 ↪ Fin 7 := ⟨![3, 4, 2, 6], by decide⟩

private theorem poly12 (x : Fin 4 → ℝ) :
    f3bFacetG.eval (mellinZeroExtend emb12 x) = (bananaPoly false).eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₁₂` as a value of `f3b`.** -/
theorem f3bVal_I12 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3bVal (toVec f3b.nProp [0, 0, 1, 1, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI12 ε := by
  filter_upwards [setDMasterI12_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3bSplit9.jet rfl
    (G := f3bFacetG) rfl f3cLRI12 [0, 0, 1, 1, 1, 0, 1, 0, 0] (by decide +kernel)
    [0, 0, 1, 1, 1, 0, 1] (by decide +kernel) emb12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(7, [0, 0, -1, -1, -1, 0, -1]), (8, [0, 0, 0, 0, 0, 0, 1]), (10, [0, 0, 0, 0, 1, 0, 0]),
     (12, [0, 0, 0, 1, 0, 0, 0]), (26, [0, 0, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly12 hd))).trans ?_
  rw [show f3cLRI12.sum = 4 by decide +kernel]
  ring

/-! ### `I₇` -/

private def emb7 : Fin 6 ↪ Fin 7 := ⟨![6, 4, 3, 2, 1, 0], by decide⟩

private theorem poly7 (x : Fin 6 → ℝ) :
    f3bFacetG.eval (mellinZeroExtend emb7 x) = i7SixLine.G.eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₇` as a value of `f3b`.** -/
theorem f3bVal_I7 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3bVal (toVec f3b.nProp [1, 1, 1, 1, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEMasterI7 ε := by
  filter_upwards [near_zero, self_mem_nhdsWithin] with ε hε h0 hd
  refine (certVal_of_normalized hd (setEMasterI7_eq_f3cNormalized hε h0 (certVal_isLineValue_of_irr
    i7SixLine f3bSplit9.jet rfl (G := f3bFacetG) rfl f3cLRI7 [1, 1, 1, 1, 1, 0, 1, 0, 0]
    (by decide +kernel) [1, 1, 1, 1, 1, 0, 1] (by decide +kernel) emb7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) poly7 hd))).trans ?_
  rw [show f3cLRI7.sum = 6 by decide +kernel]
  ring

/-! ### `I₁₅` -/

private def emb15 : Fin 4 ↪ Fin 7 := ⟨![3, 6, 4, 5], by decide⟩

private theorem poly15 (x : Fin 4 → ℝ) :
    f3bFacetG.eval (mellinZeroExtend emb15 x) = setDFacePoly setEI15Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₁₅` as a value of `f3b`.** -/
theorem f3bVal_I15 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3bVal (toVec f3b.nProp [0, 0, 0, 1, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI15 ε := by
  filter_upwards [setDMasterI15_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3bSplit9.jet rfl
    (G := f3bFacetG) rfl f3cLRI15 [0, 0, 0, 1, 1, 1, 1, 0, 0] (by decide +kernel)
    [0, 0, 0, 1, 1, 1, 1] (by decide +kernel) emb15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(0, [0, 0, 0, -1, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 1, 0]),
     (3, [0, 0, 0, 0, 1, 0, 0]), (9, [0, 0, 0, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly15 hd))).trans ?_
  rw [show f3cLRI15.sum = 4 by decide +kernel]
  ring

end QED.ThreeLoopE
