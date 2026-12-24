/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iVal
public import QED.ThreeLoopE.SetEF3cI10
public import QED.ThreeLoopE.SetEF3cI17
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The masters of `f3i`

The values `f3iVal` at the master labels of the certificate are the physical masters, up to
`Γ(1 + ε)³` and the Minkowski sign, at all `ε ≠ 0` near `0` with `4 - 2 ε` irrational. Each label is
a face of the 7 lines, and its Lee–Pomeransky polynomial is that of the master.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-! ### `I₁₆` -/

private def emb16 : Fin 4 ↪ Fin 7 := ⟨![6, 4, 0, 1], by decide⟩

private theorem poly16 (x : Fin 4 → ℝ) :
    f3iFacetG.eval (mellinZeroExtend emb16 x) = d8I16Poly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1),
    ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly]
  ring

/-- **`I₁₆` as a value of `f3i`.** -/
theorem f3iVal_I16 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3iVal (toVec f3i.nProp [1, 1, 0, 0, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI16 ε := by
  filter_upwards [setDMasterI16_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3iSplit9.jet rfl
    (G := f3iFacetG) rfl f3cLRI16 [1, 1, 0, 0, 1, 0, 1, 0, 0] (by decide +kernel)
    [1, 1, 0, 0, 1, 0, 1] (by decide +kernel) emb16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(33, [-2, -1, 0, 0, -1, 0, -1]), (34, [0, 0, 0, 0, 0, 0, 1]), (38, [1, 1, 0, 0, 1, 0, 0]),
     (66, [0, -1, 0, 0, 0, 0, 0]), (78, [1, 1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly16 hd))).trans ?_
  rw [show f3cLRI16.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₄` -/

private def emb14 : Fin 4 ↪ Fin 7 := ⟨![4, 6, 1, 2], by decide⟩

private theorem poly14 (x : Fin 4 → ℝ) :
    f3iFacetG.eval (mellinZeroExtend emb14 x) = i14ActivePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),
    ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),
    ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

/-- **`I₁₄` as a value of `f3i`.** -/
theorem f3iVal_I14 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3iVal (toVec f3i.nProp [0, 1, 1, 0, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI14 ε := by
  filter_upwards [setDMasterI14_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3iSplit9.jet rfl
    (G := f3iFacetG) rfl f3cLRI14 [0, 1, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel)
    [0, 1, 1, 0, 1, 0, 1] (by decide +kernel) emb14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(20, [0, -1, 0, 0, -1, 0, -1]), (21, [0, 0, 0, 0, 0, 0, 1]), (23, [0, 0, 0, 0, 1, 0, 0]),
     (33, [0, 0, -1, 0, 0, 0, 0]), (55, [0, 1, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly14 hd))).trans ?_
  rw [show f3cLRI14.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₀` -/

private def emb10 : Fin 5 ↪ Fin 7 := ⟨![1, 4, 2, 6, 0], by decide⟩

private theorem poly10 (x : Fin 5 → ℝ) :
    f3iFacetG.eval (mellinZeroExtend emb10 x) = f3cI10Active x := by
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

/-- **`I₁₀` as a value of `f3i`.** -/
theorem f3iVal_I10 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3iVal (toVec f3i.nProp [1, 1, 1, 0, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEMasterI10 ε) := by
  filter_upwards [setEMasterI10_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3iSplit9.jet rfl
    (G := f3iFacetG) rfl f3cLRI10 [1, 1, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel)
    [1, 1, 1, 0, 1, 0, 1] (by decide +kernel) emb10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(20, [-1, -1, 0, 0, -1, 0, -1]), (21, [0, 0, 0, 0, 0, 0, 1]), (23, [0, 0, 0, 0, 1, 0, 0]),
     (33, [-1, 0, -1, 0, 0, 0, 0]), (55, [1, 1, 1, 0, 0, 0, 0]), (66, [1, 0, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly10 hd))).trans ?_
  rw [show f3cLRI10.sum = 5 by decide +kernel]
  ring

/-! ### `I₁₈` -/

private def emb18 : Fin 3 ↪ Fin 7 := ⟨![3, 4, 6], by decide⟩

private theorem poly18 (x : Fin 3 → ℝ) :
    f3iFacetG.eval (mellinZeroExtend emb18 x) = tadpoleCubePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

/-- **`I₁₈` as a value of `f3i`.** -/
theorem f3iVal_I18 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3iVal (toVec f3i.nProp [0, 0, 0, 1, 1, 0, 1, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI18 ε) := by
  filter_upwards [setDMasterI18_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3iSplit9.jet rfl
    (G := f3iFacetG) rfl f3cLRI18 [0, 0, 0, 1, 1, 0, 1, 0, 0] (by decide +kernel)
    [0, 0, 0, 1, 1, 0, 1] (by decide +kernel) emb18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(7, [0, 0, 0, -1, -1, 0, -1]), (8, [0, 0, 0, 0, 0, 0, 1]), (12, [0, 0, 0, 0, 1, 0, 0]),
     (15, [0, 0, 0, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly18 hd))).trans ?_
  rw [show f3cLRI18.sum = 3 by decide +kernel]
  ring

/-! ### `I₁₇` -/

private def emb17 : Fin 4 ↪ Fin 7 := ⟨![5, 0, 1, 2], by decide⟩

private theorem poly17 (x : Fin 4 → ℝ) :
    f3iFacetG.eval (mellinZeroExtend emb17 x) = f3cI17Active x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([2, 0, 1, 1], 1),
    ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI17Active]
  ring

/-- **`I₁₇` as a value of `f3i`.** -/
theorem f3iVal_I17 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3iVal (toVec f3i.nProp [1, 1, 1, 0, 0, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEMasterI17 ε := by
  filter_upwards [setEMasterI17_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3iSplit9.jet rfl
    (G := f3iFacetG) rfl f3cLRI17 [1, 1, 1, 0, 0, 1, 0, 0, 0] (by decide +kernel)
    [1, 1, 1, 0, 0, 1, 0] (by decide +kernel) emb17 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(51, [-2, -1, -1, 0, 0, -1, 0]), (53, [1, 1, 1, 0, 0, 1, 0]), (73, [0, -1, 0, 0, 0, 0, 0]),
     (80, [0, 0, -1, 0, 0, 0, 0]), (83, [1, 1, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly17 hd))).trans ?_
  rw [show f3cLRI17.sum = 4 by decide +kernel]
  ring

/-! ### `I₁₂` -/

private def emb12 : Fin 4 ↪ Fin 7 := ⟨![4, 5, 0, 6], by decide⟩

private theorem poly12 (x : Fin 4 → ℝ) :
    f3iFacetG.eval (mellinZeroExtend emb12 x) = (bananaPoly false).eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₁₂` as a value of `f3i`.** -/
theorem f3iVal_I12 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3iVal (toVec f3i.nProp [1, 0, 0, 0, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI12 ε := by
  filter_upwards [setDMasterI12_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3iSplit9.jet rfl
    (G := f3iFacetG) rfl f3cLRI12 [1, 0, 0, 0, 1, 1, 1, 0, 0] (by decide +kernel)
    [1, 0, 0, 0, 1, 1, 1] (by decide +kernel) emb12 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(0, [-1, 0, 0, 0, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 1, 0]),
     (3, [0, 0, 0, 0, 1, 0, 0]), (69, [1, 0, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly12 hd))).trans ?_
  rw [show f3cLRI12.sum = 4 by decide +kernel]
  ring

/-! ### `I₄`: no value theorem here. Where its value is needed, it is an explicit hypothesis.
Lines [1, 0, 2, 4, 5, 6], face polynomial of 48 terms. -/

/-! ### `I₁₃` -/

private def emb13 : Fin 4 ↪ Fin 7 := ⟨![3, 4, 5, 6], by decide⟩

private theorem poly13 (x : Fin 4 → ℝ) :
    f3iFacetG.eval (mellinZeroExtend emb13 x) = setDFacePoly setEI13Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

/-- **`I₁₃` as a value of `f3i`.** -/
theorem f3iVal_I13 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3iVal (toVec f3i.nProp [0, 0, 0, 1, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI13 ε := by
  filter_upwards [setDMasterI13_eq_f3cNormalized_of_irr] with ε h hd
  refine (certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3iSplit9.jet rfl
    (G := f3iFacetG) rfl f3cLRI13 [0, 0, 0, 1, 1, 1, 1, 0, 0] (by decide +kernel)
    [0, 0, 0, 1, 1, 1, 1] (by decide +kernel) emb13 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(0, [0, 0, 0, -1, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 1, 0]),
     (3, [0, 0, 0, 0, 1, 0, 0]), (10, [0, 0, 0, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly13 hd))).trans ?_
  rw [show f3cLRI13.sum = 4 by decide +kernel]
  ring

end QED.ThreeLoopE
