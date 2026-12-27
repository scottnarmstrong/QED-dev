/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetCheck
public import QED.FourLoop.SetOneD.Num.Statement
public import QED.ThreeLoopD.SetDMastersI13Def
public import QED.ThreeLoopD.SetDMastersGamma
public import QED.ThreeLoopD.SetDMastersGamma2
import all QED.ThreeLoopE.SetECtMasters
import QED.DimReg.GaussReal
import QED.FourLoop.SetOneD.Num.StartMassLimit
import QED.ThreeLoopD.SetDMastersI3IdentifyI13
import QED.ThreeLoopD.SetDMastersI3IdentifyI14

/-!
# The values at rest of the vacuum integrals

At `s = 0` three labels with three loop momenta are values of known functions of `d = 4 - 2 ε`:

* `cube_val`: three massive tadpoles, `I₁₈`,
* `vacTwo_val`: two massless and two massive lines between two points, `I₁₄`,
* `vacFour_val`: four massive lines between two points, `I₁₃`.

The functions are those of the three-loop calculation (`setDMasterI18`, …), whose expansions at
`ε = 0` are proved there. The factor `loopGamma d ^ 3` of a point is the one in their definition.
-/

@[expose] public section

open Filter Topology QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.ThreeLoopD QED.ThreeLoopE
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num

/-! ### The facet families -/

/-- The first Symanzik polynomial of four lines between two points. -/
def vacU : NPoly := [
  ([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1)]

/-- The second Symanzik polynomial of the vacuum integral with two massless and two massive
lines. -/
def vacTwoΦ : NPoly := [
  ([0, 1, 1, 2], 1), ([0, 1, 2, 1], 1), ([1, 0, 1, 2], 1), ([1, 0, 2, 1], 1), ([1, 1, 0, 2], 1),
  ([1, 1, 1, 1], 2), ([1, 1, 2, 0], 1)]

/-- The rows of its facets. -/
def vacTwoRows : List (List ℤ) := [
  [-1, -1, -1, -1, 4], [-1, 0, 0, 0, 1], [0, -1, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0,
  1, 0, 0, 0], [1, 0, 0, 0, 0], [1, 1, 0, 0, -1], [1, 1, 0, 1, -2], [1, 1, 1, 0, -2], [1, 1, 1,
  1, -3]]

/-- **The facet family** of the vacuum integral with two massless and two massive lines. -/
def vacTwoFacet : FacetFamily 4 := .ofCheck (vacU ++ vacTwoΦ) vacTwoRows
  ![2, 2, 3, 3] 3 4 [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 3, 0, 0, 1], [1, 0, 3, 0, 1], [1,
    0, 0, 3, 1]]), ([0, -1, 0, 0, 1], [[0, 1, 0, 0, 1], [0, 1, 3, 0, 1], [0, 1, 0, 3, 1], [1, 1,
    0, 0, 1], [1, 1, 2, 0, 1], [1, 1, 0, 2, 1]]), ([1, 1, 0, 0, -1], []), ([1, 1, 0, 1, -2],
    [[1, 0, 0, 1, 1], [1, 0, 2, 1, 1], [0, 1, 0, 1, 1], [0, 1, 2, 1, 1]]), ([1, 1, 1, 0, -2],
    [[1, 0, 1, 2, 1], [1, 0, 1, 1, 1], [0, 1, 1, 2, 1], [0, 1, 1, 1, 1]]), ([1, 1, 1, 1, -3],
    [[1, 1, 1, 0, 1], [1, 1, 0, 1, 1]])] (by decide +kernel)

/-- The second Symanzik polynomial of the vacuum integral with four massive lines. -/
def vacFourΦ : NPoly := [
  ([0, 1, 1, 2], 1), ([0, 1, 2, 1], 1), ([0, 2, 1, 1], 1), ([1, 0, 1, 2], 1), ([1, 0, 2, 1], 1),
  ([1, 1, 0, 2], 1), ([1, 1, 1, 1], 4), ([1, 1, 2, 0], 1), ([1, 2, 0, 1], 1), ([1, 2, 1, 0], 1),
  ([2, 0, 1, 1], 1), ([2, 1, 0, 1], 1), ([2, 1, 1, 0], 1)]

/-- The rows of its facets. -/
def vacFourRows : List (List ℤ) := [
  [-1, -1, -1, -1, 4], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 1, 1, -1], [0, 1, 0, 0, 0], [0,
  1, 0, 1, -1], [0, 1, 1, 0, -1], [0, 1, 1, 1, -2], [1, 0, 0, 0, 0], [1, 0, 0, 1, -1], [1, 0, 1,
  0, -1], [1, 0, 1, 1, -2], [1, 1, 0, 0, -1], [1, 1, 0, 1, -2], [1, 1, 1, 0, -2], [1, 1, 1, 1,
  -3]]

/-- **The facet family** of the vacuum integral with four massive lines. -/
def vacFourFacet : FacetFamily 4 := .ofCheck (vacU ++ vacFourΦ) vacFourRows
  ![1, 2, 2, 2] 2 4 [([0, 0, 1, 1, -1], [[0, 0, 1, 0, 1], [3, 0, 1, 0, 1], [0, 3, 1, 0, 1], [0,
    0, 0, 1, 1], [3, 0, 0, 1, 1], [0, 3, 0, 1, 1]]), ([0, 1, 0, 1, -1], [[0, 0, 3, 1, 1], [0, 1,
    3, 0, 1], [0, 1, 1, 0, 1], [2, 1, 1, 0, 1]]), ([0, 1, 1, 0, -1], [[0, 1, 0, 3, 1], [0, 1, 0,
    1, 1], [2, 1, 0, 1, 1], [0, 0, 1, 3, 1], [0, 0, 1, 1, 1], [2, 0, 1, 1, 1], [0, 1, 1, 1, 2],
    [5, 1, 1, 1, 2]]), ([0, 1, 1, 1, -2], []), ([1, 0, 0, 1, -1], [[1, 2, 1, 0, 1], [1, 1, 2, 0,
    1], [1, 1, 1, 0, 1]]), ([1, 0, 1, 0, -1], [[0, 2, 1, 1, 1], [1, 2, 0, 1, 1], [1, 1, 0, 2,
    1], [1, 1, 0, 1, 1], [1, 5, 1, 1, 2], [1, 2, 1, 1, 2]]), ([1, 0, 1, 1, -2], []), ([1, 1, 0,
    1, -2], [[0, 0, 2, 2, 1], [0, 0, 1, 2, 1], [1, 0, 2, 1, 1], [1, 0, 1, 1, 1], [0, 1, 2, 1,
    1], [0, 1, 1, 1, 1], [1, 1, 1, 2, 2]]), ([1, 1, 1, 1, -3], []), ([1, 1, 1, 0, -2], [[1, 0,
    1, 2, 1], [0, 1, 1, 2, 1]]), ([1, 1, 0, 0, -1], [])] (by decide +kernel)

/-- The split of `vacTwoFacet`. -/
def vacTwoSplit : vacTwoFacet.Split := .ofCheck 3 vacU vacTwoΦ (by decide +kernel)

/-- The split of `vacFourFacet`. -/
def vacFourSplit : vacFourFacet.Split := .ofCheck 3 vacU vacFourΦ (by decide +kernel)

private def embTwo : Fin 4 ↪ Fin 9 := ⟨![1, 2, 5, 6], by decide⟩

private def embFour : Fin 4 ↪ Fin 9 := ⟨![3, 4, 6, 7], by decide⟩

/-- `I₁₄` is the unit value of `vacTwoFacet`. -/
theorem vacTwo_one : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    vacTwoFacet.one (4 - 2 * ε) = Complex.Gamma (1 + ε) ^ 3 * setDMasterI14 ε := by
  refine Eventually.of_forall fun ε hd => ?_
  have hn : ([1, 1, 1, 1] : List ℤ).sum = (4 : ℕ) := by decide
  refine one_of_normalized hd hn ((setDMasterI14_eq_val8Normalized_of_irr hd).trans
    ((isUnitValue_one vacTwoFacet rfl hd hn).eq_val8Normalized_of_irr hd _ embTwo
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun x => ?_)
      fun x hx => vacTwoFacet.g_pos hx).symm)
  rw [lpPoly_eq_lit, ← ZPoly.eval_ofN, jetFacePoly_eval,
    ZPoly.eval_eq_of_isZeroB (Q := ZPoly.ofN vacTwoFacet.G) (by decide +kernel), ZPoly.eval_ofN]

/-- `I₁₃` is the unit value of `vacFourFacet`. -/
theorem vacFour_one : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    vacFourFacet.one (4 - 2 * ε) = Complex.Gamma (1 + ε) ^ 3 * setDMasterI13 ε := by
  filter_upwards [setDMasterI13_eq_val8Normalized_of_irr] with ε h hd
  have hn : ([1, 1, 1, 1] : List ℤ).sum = (4 : ℕ) := by decide
  refine one_of_normalized hd hn ((h hd).trans
    ((isUnitValue_one vacFourFacet rfl hd hn).eq_val8Normalized_of_irr hd _ embFour
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun x => ?_)
      fun x hx => vacFourFacet.g_pos hx).symm)
  rw [lpPoly_eq_lit, ← ZPoly.eval_ofN, jetFacePoly_eval,
    ZPoly.eval_eq_of_isZeroB (Q := ZPoly.ofN vacFourFacet.G) (by decide +kernel), ZPoly.eval_ofN]

/-! ### The labels -/

/-- Three massive tadpoles. -/
def cube : Label := ⟨⟨3, [(1, [0, 0, 1, 0]), (1, [0, 1, 0, 0]), (1, [1, 0, 0, 0])],
  [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]⟩, [1, 1, 1], [0, 0, 0, 0, 0, 0]⟩

/-- Two massless and two massive lines between two points. -/
def vacTwo : Label := ⟨⟨3, [(0, [0, 1, 0, 0]), (0, [1, 0, 0, 0]), (1, [0, 0, 1, 0]),
  (1, [1, -1, -1, 0])], [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)]⟩, [1, 1, 1, 1], [0, 0, 0, 0, 0]⟩

/-- Four massive lines between two points. -/
def vacFour : Label := ⟨⟨3, [(1, [0, 0, 1, 0]), (1, [0, 1, 0, 0]), (1, [1, -1, -1, 0]),
  (1, [1, 0, 0, 0])], [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)]⟩, [1, 1, 1, 1], [0, 0, 0, 0, 0]⟩

/-- A real function with the complex value `v` has the real part of `v` as its value. -/
private theorem val_of_hasVal {l : Label} {d s : ℝ} {v : ℂ}
    (h : HasVal (fun x => (l.dens d s x : ℂ)) v) : (l.val d s : ℂ) = v := by
  have h2 := h.ofReal_re
  rw [← h2] at h ⊢
  rw [Label.val_eq h]

/-- The density at rest of a label without numerators and with the powers `1` is the Schwinger
density of a facet family with the same two polynomials. -/
private theorem val_rest {l : Label} {N : ℕ} (hN : l.sector.lines.length = N) {F : FacetFamily N}
    (S : F.Split) {d : ℝ} (hd : Irr d) (h0 : 0 < d) (hs : 0 < S.s (fun _ => 1) d)
    (h1 : l.slots = []) (h2 : ∀ i : Fin N, l.den.getD i 0 = 1)
    (hU : ∀ x : Fin N → ℝ,
      ((Label.form l.sector fun k => if h : k < N then x ⟨k, h⟩ else 0).submatrix
        Fin.castSucc Fin.castSucc).det = S.U.eval x)
    (hΦ : ∀ x : Fin N → ℝ,
      (∑ i : Fin N, ((l.sector.lines.getD i (0, [])).1 : ℝ) * x i) * S.U.eval x = S.Φ.eval x) :
    (l.val d 0 : ℂ) = F.one d := by
  subst hN
  refine val_of_hasVal ((S.hasVal_one hd h0 hs).congr fun x hx => ?_)
  have hp := S.U_pos hx
  simp only [Label.dens, h1, Label.lower, Label.gauss, hU, h2, FacetFamily.Split.schw, zero_mul,
    sub_zero, Finset.sum_range, Fin.is_lt, dite_true, Fin.eta, ← hΦ x, Nat.sub_self, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, Finset.prod_const_one, sub_self, zpow_zero,
    neg_div]
  rw [mul_div_cancel_right₀ _ hp.ne', mul_assoc]

private theorem slack {N : ℕ} {F : FacetFamily N} (S : F.Split) (h : F.Lp = 4) (hN : N ≤ 4) {d : ℝ}
    (hd : 3 < d) : 0 < S.s (fun _ => 1) d := by
  have h2 : (N : ℝ) ≤ 4 := by exact_mod_cast hN
  simp only [FacetFamily.Split.s, h, Int.cast_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  linarith

theorem cube_eq_one {d : ℝ} (hd : Irr d) (h3 : 3 < d) :
    (cube.val d 0 : ℂ) = ctTTTFacet.one d := by
  refine val_rest (l := cube) (N := 3) rfl ctTTTSplit hd (by linarith)
    (slack _ rfl (by decide) h3) (by decide) (by decide) (fun x => ?_) fun x => ?_
  · change Matrix.det (n := Fin 3) _ = _
    simp [Label.form, cube, Matrix.det_fin_three, Finset.sum_range_succ, ctTTTSplit,
      FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, ctTTTU]
    ring
  · simp [cube, ctTTTSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.sum_univ_succ,
      Fin.prod_univ_succ, ctTTTU, ctTTTΦ]
    ring

theorem vacTwo_eq_one {d : ℝ} (hd : Irr d) (h3 : 3 < d) :
    (vacTwo.val d 0 : ℂ) = vacTwoFacet.one d := by
  refine val_rest (l := vacTwo) (N := 4) rfl vacTwoSplit hd (by linarith)
    (slack _ rfl (by decide) h3) (by decide) (by decide) (fun x => ?_) fun x => ?_
  · change Matrix.det (n := Fin 3) _ = _
    simp [Label.form, vacTwo, Matrix.det_fin_three, Finset.sum_range_succ, vacTwoSplit,
      FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, vacU]
    ring
  · simp [vacTwo, vacTwoSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.sum_univ_succ,
      Fin.prod_univ_succ, vacU, vacTwoΦ]
    ring

theorem vacFour_eq_one {d : ℝ} (hd : Irr d) (h3 : 3 < d) :
    (vacFour.val d 0 : ℂ) = vacFourFacet.one d := by
  refine val_rest (l := vacFour) (N := 4) rfl vacFourSplit hd (by linarith)
    (slack _ rfl (by decide) h3) (by decide) (by decide) (fun x => ?_) fun x => ?_
  · change Matrix.det (n := Fin 3) _ = _
    simp [Label.form, vacFour, Matrix.det_fin_three, Finset.sum_range_succ, vacFourSplit,
      FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.prod_univ_succ, vacU]
    ring
  · simp [vacFour, vacFourSplit, FacetFamily.Split.ofCheck, NPoly.eval, mono, Fin.sum_univ_succ,
      Fin.prod_univ_succ, vacU, vacFourΦ]
    ring

/-! ### The values -/

theorem tendsto_eps : Tendsto (fun d : ℝ => (((4 - d) / 2 : ℝ) : ℂ)) toFour (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, toFour_dims.mono fun d hd => ?_⟩
  · have h : ContinuousAt (fun d : ℝ => (((4 - d) / 2 : ℝ) : ℂ)) 4 := by fun_prop
    have h' := h.tendsto
    rw [sub_self, zero_div, Complex.ofReal_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  · have := hd.2.1
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
    linarith

private theorem point_val {l : Label} (hl : l.sector.loops = 3) {G I : ℂ → ℂ}
    (h1 : ∀ d : ℝ, Irr d → 3 < d → (l.val d 0 : ℂ) = G d)
    (h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
      G (4 - 2 * ε) = Complex.Gamma (1 + ε) ^ 3 * I ε) :
    ∀ᶠ d in toFour, ∀ s, ((Point.mk l true).val d s : ℂ) = I ((4 - d) / 2 : ℝ) := by
  filter_upwards [tendsto_eps.eventually h2, toFour_dims] with d h hd s
  have h3 : 3 < d := by linarith [hd.1]
  have h4 := hd.2.1
  have hi : Irr (d : ℂ) := irr_of_dims hd
  have e : (4 : ℂ) - 2 * (((4 - d) / 2 : ℝ) : ℂ) = d := by push_cast; ring
  rw [e] at h
  have hg : 0 < loopGamma d := Real.Gamma_pos_of_pos (by linarith)
  have e2 : Complex.Gamma (1 + (((4 - d) / 2 : ℝ) : ℂ)) = loopGamma d := by
    rw [loopGamma, ← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  have hg' : (loopGamma d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne'
  simp only [Point.val, hl, ite_true]
  push_cast
  rw [h1 d hi h3, h hi, e2, mul_div_cancel_left₀ _ (pow_ne_zero 3 hg')]
  push_cast
  rfl

/-- **Three massive tadpoles** are `I₁₈`. -/
theorem cube_val : ∀ᶠ d in toFour, ∀ s,
    ((Point.mk cube true).val d s : ℂ) = setDMasterI18 ((4 - d) / 2 : ℝ) :=
  point_val rfl (fun _ => cube_eq_one) ctTTT_eq_I18

/-- **Two massless and two massive lines** at rest are `I₁₄`. -/
theorem vacTwo_val : ∀ᶠ d in toFour, ∀ s,
    ((Point.mk vacTwo true).val d s : ℂ) = setDMasterI14 ((4 - d) / 2 : ℝ) :=
  point_val rfl (fun _ => vacTwo_eq_one) vacTwo_one

/-- **Four massive lines** at rest are `I₁₃`. -/
theorem vacFour_val : ∀ᶠ d in toFour, ∀ s,
    ((Point.mk vacFour true).val d s : ℂ) = setDMasterI13 ((4 - d) / 2 : ℝ) :=
  point_val rfl (fun _ => vacFour_eq_one) vacFour_one

end QED.FourLoop.QuenchedLoop.Num

end
