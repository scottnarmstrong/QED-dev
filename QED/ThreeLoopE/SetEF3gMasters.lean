/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gVal
public import QED.ThreeLoopE.SetEF3cI10
public import QED.ThreeLoopE.SetEF3cI17
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The masters of `f3g`

The values `f3gVal` at the master labels of the certificate are the physical masters, up to
`Γ(1 + ε)³` and the Minkowski sign, at all `ε ≠ 0` near `0` with `4 - 2 ε` irrational. Each label is
a face of the 7 lines, and its Lee–Pomeransky polynomial is that of the master.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-! ### `I₁₇` -/

private def emb17 : Fin 4 ↪ Fin 7 := ⟨![5, 0, 1, 2], by decide⟩

private theorem poly17 (x : Fin 4 → ℝ) :
    f3gFacetG.eval (mellinZeroExtend emb17 x) = f3cI17Active x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([2, 0, 1, 1], 1),
    ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI17Active]
  ring

/-- **`I₁₇` as a value of `f3g`.** -/
theorem f3gVal_I17 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3gVal (toVec f3g.nProp [1, 1, 1, 0, 0, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEMasterI17 ε := by
  filter_upwards [setEMasterI17_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3gSplit9.jet rfl
    (G := f3gFacetG) rfl f3cLRI17 [1, 1, 1, 0, 0, 1, 0, 0, 0] (by decide +kernel)
    [1, 1, 1, 0, 0, 1, 0] (by decide +kernel) emb17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(39, [-2, -1, -1, 0, 0, -1, 0]), (40, [1, 1, 1, 0, 0, 1, 0]), (57, [0, -1, 0, 0, 0, 0, 0]),
     (64, [0, 0, -1, 0, 0, 0, 0]), (66, [1, 1, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly17 hd))).trans ?_
  rw [show f3cLRI17.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₄` -/

private def emb14 : Fin 4 ↪ Fin 7 := ⟨![3, 5, 1, 2], by decide⟩

private theorem poly14 (x : Fin 4 → ℝ) :
    f3gFacetG.eval (mellinZeroExtend emb14 x) = i14ActivePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),
    ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),
    ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

/-- **`I₁₄` as a value of `f3g`.** -/
theorem f3gVal_I14 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3gVal (toVec f3g.nProp [0, 1, 1, 1, 0, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI14 ε := by
  filter_upwards [setDMasterI14_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3gSplit9.jet rfl
    (G := f3gFacetG) rfl f3cLRI14 [0, 1, 1, 1, 0, 1, 0, 0, 0] (by decide +kernel)
    [0, 1, 1, 1, 0, 1, 0] (by decide +kernel) emb14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(22, [0, -1, 0, -1, 0, -1, 0]), (24, [0, 0, 0, 0, 0, 1, 0]), (30, [0, 0, 0, 1, 0, 0, 0]),
     (35, [0, 0, -1, 0, 0, 0, 0]), (45, [0, 1, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly14 hd))).trans ?_
  rw [show f3cLRI14.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₈` -/

private def emb18 : Fin 3 ↪ Fin 7 := ⟨![3, 5, 6], by decide⟩

private theorem poly18 (x : Fin 3 → ℝ) :
    f3gFacetG.eval (mellinZeroExtend emb18 x) = tadpoleCubePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

/-- **`I₁₈` as a value of `f3g`.** -/
theorem f3gVal_I18 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3gVal (toVec f3g.nProp [0, 0, 0, 1, 0, 1, 1, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI18 ε) := by
  filter_upwards [setDMasterI18_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3gSplit9.jet rfl
    (G := f3gFacetG) rfl f3cLRI18 [0, 0, 0, 1, 0, 1, 1, 0, 0] (by decide +kernel)
    [0, 0, 0, 1, 0, 1, 1] (by decide +kernel) emb18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(4, [0, 0, 0, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 0, 1, 0]),
     (11, [0, 0, 0, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly18 hd))).trans ?_
  rw [show f3cLRI18.sum = 3 by decide +kernel]
  ring

/-! ### `I₁₂` -/

private def emb12 : Fin 4 ↪ Fin 7 := ⟨![3, 5, 2, 6], by decide⟩

private theorem poly12 (x : Fin 4 → ℝ) :
    f3gFacetG.eval (mellinZeroExtend emb12 x) = (bananaPoly false).eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₁₂` as a value of `f3g`.** -/
theorem f3gVal_I12 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3gVal (toVec f3g.nProp [0, 0, 1, 1, 0, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI12 ε := by
  filter_upwards [setDMasterI12_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3gSplit9.jet rfl
    (G := f3gFacetG) rfl f3cLRI12 [0, 0, 1, 1, 0, 1, 1, 0, 0] (by decide +kernel)
    [0, 0, 1, 1, 0, 1, 1] (by decide +kernel) emb12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(4, [0, 0, -1, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 0, 1, 0]),
     (11, [0, 0, 0, 1, 0, 0, 0]), (23, [0, 0, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly12 hd))).trans ?_
  rw [show f3cLRI12.sum = 4 by decide +kernel]
  ring

/-! ### `I₆` -/

private def emb6 : Fin 6 ↪ Fin 7 := ⟨![3, 5, 6, 0, 2, 1], by decide⟩

private theorem poly6 (x : Fin 6 → ℝ) :
    f3gFacetG.eval (mellinZeroExtend emb6 x) = i6SixLine.G.eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₆` as a value of `f3g`.** -/
theorem f3gVal_I6 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3gVal (toVec f3g.nProp [1, 1, 1, 1, 0, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEMasterI6 ε := by
  filter_upwards [near_zero, self_mem_nhdsWithin] with ε hε h0 hd
  refine (certVal_of_normalized hd (setEMasterI6_eq_f3cNormalized hε h0 (certVal_isLineValue_of_irr
    i6SixLine f3gSplit9.jet rfl (G := f3gFacetG) rfl f3cLRI6 [1, 1, 1, 1, 0, 1, 1, 0, 0]
    (by decide +kernel) [1, 1, 1, 1, 0, 1, 1] (by decide +kernel) emb6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) poly6 hd))).trans ?_
  rw [show f3cLRI6.sum = 6 by decide +kernel]
  ring

/-! ### `I₁₆` -/

private def emb16 : Fin 4 ↪ Fin 7 := ⟨![5, 4, 0, 1], by decide⟩

private theorem poly16 (x : Fin 4 → ℝ) :
    f3gFacetG.eval (mellinZeroExtend emb16 x) = d8I16Poly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1),
    ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly]
  ring

/-- **`I₁₆` as a value of `f3g`.** -/
theorem f3gVal_I16 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3gVal (toVec f3g.nProp [1, 1, 0, 0, 1, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI16 ε := by
  filter_upwards [setDMasterI16_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3gSplit9.jet rfl
    (G := f3gFacetG) rfl f3cLRI16 [1, 1, 0, 0, 1, 1, 0, 0, 0] (by decide +kernel)
    [1, 1, 0, 0, 1, 1, 0] (by decide +kernel) emb16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(32, [-2, -1, 0, 0, -1, -1, 0]), (33, [0, 0, 0, 0, 0, 1, 0]), (34, [1, 1, 0, 0, 1, 0, 0]),
     (51, [0, -1, 0, 0, 0, 0, 0]), (64, [1, 1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly16 hd))).trans ?_
  rw [show f3cLRI16.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₅` -/

private def emb15 : Fin 4 ↪ Fin 7 := ⟨![3, 5, 4, 6], by decide⟩

private theorem poly15 (x : Fin 4 → ℝ) :
    f3gFacetG.eval (mellinZeroExtend emb15 x) = setDFacePoly setEI15Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₁₅` as a value of `f3g`.** -/
theorem f3gVal_I15 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3gVal (toVec f3g.nProp [0, 0, 0, 1, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI15 ε := by
  filter_upwards [setDMasterI15_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3gSplit9.jet rfl
    (G := f3gFacetG) rfl f3cLRI15 [0, 0, 0, 1, 1, 1, 1, 0, 0] (by decide +kernel)
    [0, 0, 0, 1, 1, 1, 1] (by decide +kernel) emb15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(0, [0, 0, 0, -1, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 1, 0]),
     (3, [0, 0, 0, 0, 1, 0, 0]), (8, [0, 0, 0, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly15 hd))).trans ?_
  rw [show f3cLRI15.sum = 4 by decide +kernel]
  ring

end QED.ThreeLoopE
