/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cJ
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEF3cI10
import QED.ThreeLoopE.SetEF3cI17
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The masters of `f3c` (generated)

The values `f3cJ` at the labels `f3cLRIk`, `k = 2, 3, 5–10, 12–18`, are the physical masters, up to
`Γ(1 + ε)³` and the Minkowski sign, at all `ε ≠ 0` near `0` with `4 - 2 ε` irrational. Each label is
a face of the lines 1–8, and its Lee–Pomeransky polynomial is that of the master. For `I₁` see
`f3cJ_I1_physical`, for `I₄` see `f3cJ_I4`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- A master which is the normalized unit value of a label with ninth power zero. -/
private theorem of_unit {M : ℕ} {P : (Fin M → ℝ) → ℝ} {m : ℂ → ℂ} (n : List ℤ) (g : Fin M ↪ Fin 8)
    (B : List (ℕ × List ℤ)) (hP : ∀ x, f3cFacetG.eval (mellinZeroExtend g x) = P x)
    (hM : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
      F3cIsUnitValue P (fun _ d => f3cSplit9.jet.certVal (toVec 9 n) d) n ε →
      m ε = f3cNormalized (fun _ d => f3cSplit9.jet.certVal (toVec 9 n) d) n ε)
    (h9 : vecGet (toVec f3c.nProp n) 8 ≤ 0 := by decide +kernel)
    (hn : ∑ b, toVec 9 n b = n.sum ∧ ∀ b, 0 ≤ toVec 9 n b := by decide +kernel)
    (hq : ∀ i, toVec 9 n (f3cSplit9.jet.g i) = toVec 8 n i := by decide +kernel)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < toVec 8 n j := by decide +kernel)
    (h1 : (∀ i, toVec 8 n (g i) = 1) ∧ (∀ i, 0 ≤ toVec 8 n i) ∧ ∀ i, max 1 (toVec 8 n i) = 1 := by
      decide +kernel)
    (hs : ∑ i, toVec 8 n i = M := by decide +kernel)
    (hB : lineFaceBasisOk 8 f3cFacetG (lineFaceActive 8 n) B = true := by decide +kernel)
    (hl : lineFaceHasLinearTerms 8 f3cFacetG n = true := by decide +kernel) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
      f3cJ (toVec f3c.nProp n) (4 - 2 * ε) = (-1) ^ n.sum * (Gamma (1 + ε) ^ 3 * m ε) := by
  filter_upwards [hM] with ε h hd
  rw [f3cJ_of_ninth h9]
  exact certVal_of_normalized hd (h hd (certVal_isUnitValue_of_irr f3cSplit9.jet rfl
    (G := f3cFacetG) rfl n n hn n hq g ha h1 hs B hB hl hP hd))

/-! ### `I₂` -/

private def emb2 : Fin 6 ↪ Fin 8 := ⟨![1, 2, 6, 5, 3, 4], by decide⟩

private theorem poly2 (x : Fin 6 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb2 x) = setDFacePoly setEI2Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I2 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI2) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I2 ε := by
  filter_upwards [of_unit f3cLRI2 emb2
    [(7, [0, -1, -1, -1, -1, -1, -1, 0]), (9, [0, 0, 0, 0, 0, 0, 1, 0]),
     (10, [0, 0, 0, 0, 0, 1, 0, 0]), (12, [0, 0, 0, 0, 1, 0, 0, 0]),
     (27, [0, 0, 0, 1, 0, 0, 0, 0]), (42, [0, 0, 1, 0, 0, 0, 0, 0]),
     (70, [0, 1, 0, 0, 0, 0, 0, 0])]
    poly2 setDMasterI2_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI2.sum = 6 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₃` -/

private def emb3 : Fin 6 ↪ Fin 8 := ⟨![0, 2, 3, 7, 4, 6], by decide⟩

private theorem poly3 (x : Fin 6 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb3 x) = setDFacePoly setEI3Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I3 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI3) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I3 ε := by
  filter_upwards [of_unit f3cLRI3 emb3
    [(4, [-1, 0, 0, -2, -1, 0, -1, -1]), (5, [0, 0, 0, 1, 0, 0, 0, 1]),
     (6, [0, 0, 0, 0, 0, 0, 1, 0]), (11, [0, 0, 0, 0, 1, 0, 0, 0]),
     (22, [0, 0, -1, 1, 0, 0, 0, 0]), (50, [0, 0, 1, 0, 0, 0, 0, 0]),
     (109, [1, 0, 0, 0, 0, 0, 0, 0])]
    poly3 setDMasterI3_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI3.sum = 6 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₅` -/

private def emb5 : Fin 6 ↪ Fin 8 := ⟨![1, 2, 6, 7, 3, 5], by decide⟩

private theorem poly5 (x : Fin 6 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb5 x) = setDFacePoly setEI5Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I5 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI5) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I5 ε := by
  filter_upwards [of_unit f3cLRI5 emb5
    [(0, [0, -1, -2, -1, 0, -1, -1, -1]), (1, [0, 0, 1, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (3, [0, 0, 0, 0, 0, 1, 0, 0]), (18, [0, 0, 0, 1, 0, 0, 0, 0]),
     (37, [0, 0, 1, 0, 0, 0, 0, 0]), (59, [0, 1, 0, 0, 0, 0, 0, 0])]
    poly5 setDMasterI5_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI5.sum = 6 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₆` -/

private def emb6 : Fin 6 ↪ Fin 8 := ⟨![3, 5, 7, 0, 1, 2], by decide⟩

private theorem poly6 (x : Fin 6 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb6 x) = i6SixLine.G.eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I6 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI6) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I6 ε := by
  filter_upwards [near_zero, self_mem_nhdsWithin] with ε hε h0 hd
  rw [f3cJ_of_ninth (by decide +kernel)]
  refine (certVal_of_normalized hd (setEMasterI6_eq_f3cNormalized hε h0 (certVal_isLineValue_of_irr
    i6SixLine f3cSplit9.jet rfl (G := f3cFacetG) rfl f3cLRI6 f3cLRI6 (by decide +kernel) f3cLRI6
    (by decide +kernel) emb6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) poly6 hd))).trans ?_
  rw [show f3cLRI6.sum = 6 by decide +kernel, setEPhysicalMasters]
  ring

/-! ### `I₇` -/

private def emb7 : Fin 6 ↪ Fin 8 := ⟨![4, 6, 7, 0, 1, 2], by decide⟩

private theorem poly7 (x : Fin 6 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb7 x) = i7SixLine.G.eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I7 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI7) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I7 ε := by
  filter_upwards [near_zero, self_mem_nhdsWithin] with ε hε h0 hd
  rw [f3cJ_of_ninth (by decide +kernel)]
  refine (certVal_of_normalized hd (setEMasterI7_eq_f3cNormalized hε h0 (certVal_isLineValue_of_irr
    i7SixLine f3cSplit9.jet rfl (G := f3cFacetG) rfl f3cLRI7 f3cLRI7 (by decide +kernel) f3cLRI7
    (by decide +kernel) emb7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) poly7 hd))).trans ?_
  rw [show f3cLRI7.sum = 6 by decide +kernel, setEPhysicalMasters]
  ring

/-! ### `I₈` -/

private def emb8 : Fin 5 ↪ Fin 8 := ⟨![3, 4, 5, 6, 7], by decide⟩

private theorem poly8 (x : Fin 5 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb8 x) = setDFacePoly setEI8Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I8 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI8) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I8 ε) := by
  filter_upwards [of_unit f3cLRI8 emb8
    [(0, [0, 0, 0, -1, -1, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (3, [0, 0, 0, 0, 0, 1, 0, 0]), (8, [0, 0, 0, 0, 1, 0, 0, 0]),
     (18, [0, 0, 0, 1, 0, 0, 0, 0])]
    poly8 setDMasterI8_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI8.sum = 5 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₉` -/

private def emb9 : Fin 5 ↪ Fin 8 := ⟨![0, 1, 4, 5, 7], by decide⟩

private theorem poly9 (x : Fin 5 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb9 x) = setDFacePoly setEI9Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I9 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI9) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I9 ε) := by
  filter_upwards [of_unit f3cLRI9 emb9
    [(56, [-1, 0, 0, 0, -1, -1, 0, -1]), (57, [0, 0, 0, 0, 0, 0, 0, 1]),
     (61, [0, 0, 0, 0, 0, 1, 0, 0]), (69, [0, 0, 0, 0, 1, 0, 0, 0]),
     (102, [0, -1, 0, 0, 0, 0, 0, 0]), (133, [1, 1, 0, 0, 0, 0, 0, 0])]
    poly9 setDMasterI9_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI9.sum = 5 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₁₀` -/

private def emb10 : Fin 5 ↪ Fin 8 := ⟨![0, 4, 2, 6, 1], by decide⟩

private theorem poly10 (x : Fin 5 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb10 x) = f3cI10Active x := by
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

theorem f3cJ_I10 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI10) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I10 ε) := by
  filter_upwards [of_unit f3cLRI10 emb10
    [(40, [-1, -1, 0, 0, -1, 0, -1, 0]), (41, [0, 0, 0, 0, 0, 0, 1, 0]),
     (43, [0, 0, 0, 0, 1, 0, 0, 0]), (65, [0, 1, 0, 0, 0, 0, 0, 0]),
     (108, [0, -1, -1, 0, 0, 0, 0, 0]), (124, [1, 1, 1, 0, 0, 0, 0, 0])]
    poly10 setEMasterI10_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI10.sum = 5 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₁₂` -/

private def emb12 : Fin 4 ↪ Fin 8 := ⟨![3, 5, 1, 7], by decide⟩

private theorem poly12 (x : Fin 4 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb12 x) = (bananaPoly false).eval x := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I12 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI12) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I12 ε := by
  filter_upwards [of_unit f3cLRI12 emb12
    [(16, [0, -1, 0, -1, 0, -1, 0, -1]), (17, [0, 0, 0, 0, 0, 0, 0, 1]),
     (19, [0, 0, 0, 0, 0, 1, 0, 0]), (33, [0, 0, 0, 1, 0, 0, 0, 0]),
     (81, [0, 1, 0, 0, 0, 0, 0, 0])]
    poly12 setDMasterI12_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI12.sum = 4 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₁₃` -/

private def emb13 : Fin 4 ↪ Fin 8 := ⟨![3, 4, 6, 7], by decide⟩

private theorem poly13 (x : Fin 4 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb13 x) = setDFacePoly setEI13Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I13 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI13) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I13 ε := by
  filter_upwards [of_unit f3cLRI13 emb13
    [(4, [0, 0, 0, -1, -1, 0, -1, -1]), (5, [0, 0, 0, 0, 0, 0, 0, 1]),
     (6, [0, 0, 0, 0, 0, 0, 1, 0]), (11, [0, 0, 0, 0, 1, 0, 0, 0]), (23, [0, 0, 0, 1, 0, 0, 0, 0])]
    poly13 setDMasterI13_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI13.sum = 4 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₁₄` -/

private def emb14 : Fin 4 ↪ Fin 8 := ⟨![5, 7, 0, 1], by decide⟩

private theorem poly14 (x : Fin 4 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb14 x) = i14ActivePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1),
    ([1, 1, 1, 1], 2), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1), ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1),
    ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [i14ActivePoly]
  ring

theorem f3cJ_I14 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI14) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I14 ε := by
  filter_upwards [of_unit f3cLRI14 emb14
    [(56, [-1, 0, 0, 0, 0, -1, 0, -1]), (57, [0, 0, 0, 0, 0, 0, 0, 1]),
     (61, [0, 0, 0, 0, 0, 1, 0, 0]), (102, [0, -1, 0, 0, 0, 0, 0, 0]),
     (133, [1, 1, 0, 0, 0, 0, 0, 0])]
    poly14 setDMasterI14_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI14.sum = 4 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₁₅` -/

private def emb15 : Fin 4 ↪ Fin 8 := ⟨![4, 6, 5, 7], by decide⟩

private theorem poly15 (x : Fin 4 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb15 x) = setDFacePoly setEI15Emb x := by
  rw [setDFacePoly, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

theorem f3cJ_I15 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI15) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I15 ε := by
  filter_upwards [of_unit f3cLRI15 emb15
    [(0, [0, 0, 0, 0, -1, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
     (2, [0, 0, 0, 0, 0, 0, 1, 0]), (3, [0, 0, 0, 0, 0, 1, 0, 0]), (8, [0, 0, 0, 0, 1, 0, 0, 0])]
    poly15 setDMasterI15_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI15.sum = 4 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₁₆` -/

private def emb16 : Fin 4 ↪ Fin 8 := ⟨![5, 6, 1, 2], by decide⟩

private theorem poly16 (x : Fin 4 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb16 x) = d8I16Poly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1),
    ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [d8I16Poly]
  ring

theorem f3cJ_I16 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI16) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I16 ε := by
  filter_upwards [of_unit f3cLRI16 emb16
    [(37, [0, -2, -1, 0, 0, -1, -1, 0]), (38, [0, 1, 1, 0, 0, 0, 1, 0]),
     (39, [0, 0, 0, 0, 0, 1, 0, 0]), (58, [0, 0, -1, 0, 0, 0, 0, 0]),
     (90, [0, 1, 1, 0, 0, 0, 0, 0])]
    poly16 setDMasterI16_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI16.sum = 4 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₁₇` -/

private def emb17 : Fin 4 ↪ Fin 8 := ⟨![5, 0, 1, 2], by decide⟩

private theorem poly17 (x : Fin 4 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb17 x) = f3cI17Active x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1), ([2, 0, 1, 1], 1),
    ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [f3cI17Active]
  ring

theorem f3cJ_I17 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI17) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I17 ε := by
  filter_upwards [of_unit f3cLRI17 emb17
    [(90, [-2, -1, -1, 0, 0, -1, 0, 0]), (91, [1, 1, 1, 0, 0, 1, 0, 0]),
     (120, [0, -1, 0, 0, 0, 0, 0, 0]), (132, [0, 0, -1, 0, 0, 0, 0, 0]),
     (136, [1, 1, 1, 0, 0, 0, 0, 0])]
    poly17 setEMasterI17_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI17.sum = 4 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

/-! ### `I₁₈` -/

private def emb18 : Fin 3 ↪ Fin 8 := ⟨![3, 6, 7], by decide⟩

private theorem poly18 (x : Fin 3 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend emb18 x) = tadpoleCubePoly x := by
  rw [← ZPoly.eval_ofN, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB (Q := [
    ([1, 1, 1], 1), ([1, 1, 2], 1), ([1, 2, 1], 1), ([2, 1, 1], 1)]) (by decide +kernel)]
  simp only [ZPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_succ]
  norm_num [tadpoleCubePoly]
  ring

theorem f3cJ_I18 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    f3cJ (toVec f3c.nProp f3cLRI18) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I18 ε) := by
  filter_upwards [of_unit f3cLRI18 emb18
    [(13, [0, 0, 0, -1, 0, 0, -1, -1]), (14, [0, 0, 0, 0, 0, 0, 0, 1]),
     (15, [0, 0, 0, 0, 0, 0, 1, 0]), (32, [0, 0, 0, 1, 0, 0, 0, 0])]
    poly18 setDMasterI18_eq_f3cNormalized_of_irr] with ε h hd
  rw [h hd, show f3cLRI18.sum = 3 by decide +kernel]
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

end QED.ThreeLoopE
