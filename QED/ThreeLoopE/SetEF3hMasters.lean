/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hVal
public import QED.ThreeLoopE.SetEF3cI10
import QED.ThreeLoopE.SetEJetUnit

/-!
# The four masters of `f3h`

The values `f3hVal` at the four master labels of the certificate are the physical masters
`I₁₆, I₁₄, I₁₀, I₁₈`, up to `Γ(1 + ε)³` and the Minkowski sign, at all `ε ≠ 0` near `0` with
`4 - 2 ε` irrational. Each label is a face of the six lines, and its Lee–Pomeransky polynomial is
that of the master. No value function of `f3c` is used.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- `Γ(1 + ε) ≠ 0` at irrational dimensions. -/
theorem gamma_one_add_ne_zero_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε)) : Gamma (1 + ε) ≠ 0 := by
  refine Gamma_ne_zero fun m hm => hd (4 + 2 * (1 + m)) ?_
  push_cast
  linear_combination -2 * hm

private theorem value_of_normalized {v M ε : ℂ} (hd : Irr (4 - 2 * ε)) {n : List ℤ}
    {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} (h : M = f3cNormalized I n ε)
    (hv : I (toVec f3c.nProp n) (4 - 2 * ε) = v := by rfl) :
    v = (-1) ^ n.sum * (Gamma (1 + ε) ^ 3 * M) := by
  have h1 : ((-1 : ℂ) ^ n.sum) * (-1) ^ n.sum = 1 := by
    rw [← mul_zpow]
    norm_num
  rw [h, f3cNormalized, hv, mul_div_cancel₀ _ (pow_ne_zero 3 (gamma_one_add_ne_zero_of_irr hd)),
    ← mul_assoc, h1, one_mul]

/-! ### `I16` -/

private def emb16 : Fin 4 ↪ Fin 6 := ⟨![5, 4, 0, 1], by decide⟩

private theorem poly16 (x : Fin 4 → ℝ) :
    f3hFacetG.eval (mellinZeroExtend emb16 x) = d8I16Poly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q :=
    [([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0],
    1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly]
  ring

/-- **`I16` as a value of `f3h`.** -/
theorem f3hVal_I16 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3hVal (toVec f3h.nProp [1, 1, 0, 0, 1, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI16 ε := by
  filter_upwards [setDMasterI16_eq_f3cNormalized_of_irr] with ε h hd
  refine (value_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3hSplit9.jet rfl
    (G := f3hFacetG) rfl f3cLRI16 [1, 1, 0, 0, 1, 1, 0, 0, 0] (by decide +kernel)
    [1, 1, 0, 0, 1, 1] (by decide +kernel) emb16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(11, [-2, -1, 0, 0, -1, -1]), (12, [0, 0, 0, 0, 0, 1]), (13, [1, 1, 0, 0, 1, 0]), (27, [0,
    -1, 0, 0, 0, 0]), (32, [1, 1, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly16 hd))).trans ?_
  rw [show f3cLRI16.sum = 4 by decide +kernel]
  ring

/-! ### `I14` -/

private def emb14 : Fin 4 ↪ Fin 6 := ⟨![4, 5, 1, 2], by decide⟩

private theorem poly14 (x : Fin 4 → ℝ) :
    f3hFacetG.eval (mellinZeroExtend emb14 x) = i14ActivePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q :=
    [([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0],
    1), ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1],
    1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

/-- **`I14` as a value of `f3h`.** -/
theorem f3hVal_I14 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3hVal (toVec f3h.nProp [0, 1, 1, 0, 1, 1, 0, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setDMasterI14 ε := by
  filter_upwards [setDMasterI14_eq_f3cNormalized_of_irr] with ε h hd
  refine (value_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3hSplit9.jet rfl
    (G := f3hFacetG) rfl f3cLRI14 [0, 1, 1, 0, 1, 1, 0, 0, 0] (by decide +kernel)
    [0, 1, 1, 0, 1, 1] (by decide +kernel) emb14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(4, [0, -1, 0, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 1, 0]), (11, [0, 0, -1,
    0, 0, 0]), (21, [0, 1, 1, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly14 hd))).trans ?_
  rw [show f3cLRI14.sum = 4 by decide +kernel]
  ring

/-! ### `I10` -/

private def emb10 : Fin 5 ↪ Fin 6 := ⟨![1, 4, 2, 5, 0], by decide⟩

private theorem poly10 (x : Fin 5 → ℝ) :
    f3hFacetG.eval (mellinZeroExtend emb10 x) = f3cI10Active x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q :=
    [([0, 1, 0, 1, 1], 1), ([0, 1, 0, 2, 1], 1), ([0, 1, 1, 0, 1], 1), ([0, 1, 1, 1, 0], 1), ([0,
    1, 1, 2, 0], 1), ([0, 2, 0, 1, 1], 1), ([0, 2, 1, 0, 1], 1), ([0, 2, 1, 1, 0], 1), ([1, 0, 0,
    1, 1], 1), ([1, 0, 0, 2, 1], 1), ([1, 0, 1, 0, 1], 1), ([1, 0, 1, 1, 0], 1), ([1, 0, 1, 2, 0],
    1), ([1, 1, 0, 1, 0], 1), ([1, 1, 0, 2, 0], 1), ([1, 1, 1, 0, 0], 1), ([1, 1, 1, 1, 0], 2),
    ([1, 2, 0, 1, 0], 1), ([1, 2, 1, 0, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI10Active]
  ring

/-- **`I10` as a value of `f3h`.** -/
theorem f3hVal_I10 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3hVal (toVec f3h.nProp [1, 1, 1, 0, 1, 1, 0, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEMasterI10 ε) := by
  filter_upwards [setEMasterI10_eq_f3cNormalized_of_irr] with ε h hd
  refine (value_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3hSplit9.jet rfl
    (G := f3hFacetG) rfl f3cLRI10 [1, 1, 1, 0, 1, 1, 0, 0, 0] (by decide +kernel)
    [1, 1, 1, 0, 1, 1] (by decide +kernel) emb10 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(4, [-1, -1, 0, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 1]), (6, [0, 0, 0, 0, 1, 0]), (11, [-1, 0,
    -1, 0, 0, 0]), (21, [1, 1, 1, 0, 0, 0]), (27, [1, 0, 0, 0, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly10 hd))).trans ?_
  rw [show f3cLRI10.sum = 5 by decide +kernel]
  ring

/-! ### `I18` -/

private def emb18 : Fin 3 ↪ Fin 6 := ⟨![3, 4, 5], by decide⟩

private theorem poly18 (x : Fin 3 → ℝ) :
    f3hFacetG.eval (mellinZeroExtend emb18 x) = tadpoleCubePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q :=
    [([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

/-- **`I18` as a value of `f3h`.** -/
theorem f3hVal_I18 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3hVal (toVec f3h.nProp [0, 0, 0, 1, 1, 1, 0, 0, 0]) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setDMasterI18 ε) := by
  filter_upwards [setDMasterI18_eq_f3cNormalized_of_irr] with ε h hd
  refine (value_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3hSplit9.jet rfl
    (G := f3hFacetG) rfl f3cLRI18 [0, 0, 0, 1, 1, 1, 0, 0, 0] (by decide +kernel)
    [0, 0, 0, 1, 1, 1] (by decide +kernel) emb18 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    [(0, [0, 0, 0, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 1, 0]), (3, [0, 0, 0,
    1, 0, 0])]
    (by decide +kernel) (by decide +kernel) poly18 hd))).trans ?_
  rw [show f3cLRI18.sum = 3 by decide +kernel]
  ring

end QED.ThreeLoopE
