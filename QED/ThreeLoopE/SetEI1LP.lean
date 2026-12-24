/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetProjective
public import QED.ThreeLoopE.SetEMastersI1Def
public import QED.ThreeLoopE.SetEF3cFacet

/-!
# The projective integral of `I₁` as a combination of Lee–Pomeransky integrals

The parameters `y₀, …, y₇` of `i1U`, `i1F`, `i1Q` belong to the lines `D₄, …, D₈, D₁, D₂, D₃` of
`f3c`. In dimension `6 - 2ε` the integral of each monomial of the numerator `i1Q` converges near
`ε = 0`, by the facet family of `f3c`. Their combination is `i1PInt` times Gamma factors.

The link to the four labels of `f3cLRI1` is not part of this file.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.Integration.ChengWu (openSimplex simplexSet_ae_eq_openSimplex)
open QED.Integration.Feynman (simplexPoint simplexSet)

namespace QED.ThreeLoopE

/-- The terms of `i1U` (generated). -/
def i1FacetU : NPoly := [
  ([0, 0, 0, 0, 0, 1, 1, 1], 1), ([0, 0, 0, 0, 1, 1, 1, 0], 1), ([0, 0, 0, 1, 0, 1, 0, 1], 1),
  ([0, 0, 0, 1, 0, 1, 1, 0], 1), ([0, 0, 0, 1, 1, 1, 0, 0], 1), ([0, 0, 1, 0, 0, 0, 1, 1], 1),
  ([0, 0, 1, 0, 0, 1, 0, 1], 1), ([0, 0, 1, 0, 0, 1, 1, 0], 1), ([0, 0, 1, 0, 1, 0, 1, 0], 1),
  ([0, 0, 1, 0, 1, 1, 0, 0], 1), ([0, 0, 1, 1, 0, 0, 0, 1], 1), ([0, 0, 1, 1, 0, 0, 1, 0], 1),
  ([0, 0, 1, 1, 1, 0, 0, 0], 1), ([0, 1, 0, 0, 0, 0, 1, 1], 1), ([0, 1, 0, 0, 0, 1, 0, 1], 1),
  ([0, 1, 0, 0, 1, 0, 1, 0], 1), ([0, 1, 0, 0, 1, 1, 0, 0], 1), ([0, 1, 0, 1, 0, 0, 0, 1], 1),
  ([0, 1, 0, 1, 0, 0, 1, 0], 1), ([0, 1, 0, 1, 0, 1, 0, 0], 1), ([0, 1, 0, 1, 1, 0, 0, 0], 1),
  ([0, 1, 1, 0, 0, 0, 1, 0], 1), ([0, 1, 1, 0, 0, 1, 0, 0], 1), ([0, 1, 1, 1, 0, 0, 0, 0], 1),
  ([1, 0, 0, 0, 0, 0, 1, 1], 1), ([1, 0, 0, 0, 1, 0, 1, 0], 1), ([1, 0, 0, 1, 0, 0, 0, 1], 1),
  ([1, 0, 0, 1, 0, 0, 1, 0], 1), ([1, 0, 0, 1, 1, 0, 0, 0], 1), ([1, 0, 1, 0, 0, 0, 0, 1], 1),
  ([1, 0, 1, 0, 0, 0, 1, 0], 1), ([1, 0, 1, 0, 1, 0, 0, 0], 1), ([1, 1, 0, 0, 0, 0, 0, 1], 1),
  ([1, 1, 0, 0, 1, 0, 0, 0], 1), ([1, 1, 0, 1, 0, 0, 0, 0], 1), ([1, 1, 1, 0, 0, 0, 0, 0], 1)]

/-- The terms of `i1F` (generated). -/
def i1FacetF : NPoly := [
  ([0, 0, 0, 0, 2, 1, 1, 0], 1), ([0, 0, 0, 1, 1, 1, 1, 0], 2), ([0, 0, 0, 1, 2, 1, 0, 0], 1),
  ([0, 0, 0, 2, 0, 1, 0, 1], 1), ([0, 0, 0, 2, 0, 1, 1, 0], 1), ([0, 0, 0, 2, 1, 1, 0, 0], 1),
  ([0, 0, 1, 0, 1, 1, 1, 0], 2), ([0, 0, 1, 0, 2, 0, 1, 0], 1), ([0, 0, 1, 0, 2, 1, 0, 0], 1),
  ([0, 0, 1, 1, 0, 1, 0, 1], 2), ([0, 0, 1, 1, 0, 1, 1, 0], 2), ([0, 0, 1, 1, 1, 0, 1, 0], 2),
  ([0, 0, 1, 1, 1, 1, 0, 0], 2), ([0, 0, 1, 1, 2, 0, 0, 0], 1), ([0, 0, 1, 2, 0, 0, 0, 1], 1),
  ([0, 0, 1, 2, 0, 0, 1, 0], 1), ([0, 0, 1, 2, 1, 0, 0, 0], 1), ([0, 0, 2, 0, 0, 0, 1, 1], 1),
  ([0, 0, 2, 0, 0, 1, 0, 1], 1), ([0, 0, 2, 0, 0, 1, 1, 0], 1), ([0, 0, 2, 0, 1, 0, 1, 0], 1),
  ([0, 0, 2, 0, 1, 1, 0, 0], 1), ([0, 0, 2, 1, 0, 0, 0, 1], 1), ([0, 0, 2, 1, 0, 0, 1, 0], 1),
  ([0, 0, 2, 1, 1, 0, 0, 0], 1), ([0, 1, 0, 0, 2, 0, 1, 0], 1), ([0, 1, 0, 0, 2, 1, 0, 0], 1),
  ([0, 1, 0, 1, 0, 1, 0, 1], 2), ([0, 1, 0, 1, 1, 0, 1, 0], 2), ([0, 1, 0, 1, 1, 1, 0, 0], 2),
  ([0, 1, 0, 1, 2, 0, 0, 0], 1), ([0, 1, 0, 2, 0, 0, 0, 1], 1), ([0, 1, 0, 2, 0, 0, 1, 0], 1),
  ([0, 1, 0, 2, 0, 1, 0, 0], 1), ([0, 1, 0, 2, 1, 0, 0, 0], 1), ([0, 1, 1, 0, 0, 0, 1, 1], 2),
  ([0, 1, 1, 0, 0, 1, 0, 1], 2), ([0, 1, 1, 0, 1, 0, 1, 0], 2), ([0, 1, 1, 0, 1, 1, 0, 0], 2),
  ([0, 1, 1, 1, 0, 0, 0, 1], 2), ([0, 1, 1, 1, 0, 0, 1, 0], 2), ([0, 1, 1, 1, 0, 1, 0, 0], 2),
  ([0, 1, 1, 1, 1, 0, 0, 0], 2), ([0, 1, 1, 2, 0, 0, 0, 0], 1), ([0, 1, 2, 0, 0, 0, 1, 0], 1),
  ([0, 1, 2, 0, 0, 1, 0, 0], 1), ([0, 1, 2, 1, 0, 0, 0, 0], 1), ([0, 2, 0, 0, 0, 0, 1, 1], 1),
  ([0, 2, 0, 0, 0, 1, 0, 1], 1), ([0, 2, 0, 0, 1, 0, 1, 0], 1), ([0, 2, 0, 0, 1, 1, 0, 0], 1),
  ([0, 2, 0, 1, 0, 0, 0, 1], 1), ([0, 2, 0, 1, 0, 0, 1, 0], 1), ([0, 2, 0, 1, 0, 1, 0, 0], 1),
  ([0, 2, 0, 1, 1, 0, 0, 0], 1), ([0, 2, 1, 0, 0, 0, 1, 0], 1), ([0, 2, 1, 0, 0, 1, 0, 0], 1),
  ([0, 2, 1, 1, 0, 0, 0, 0], 1), ([1, 0, 0, 0, 2, 0, 1, 0], 1), ([1, 0, 0, 1, 1, 0, 1, 0], 2),
  ([1, 0, 0, 1, 2, 0, 0, 0], 1), ([1, 0, 0, 2, 0, 0, 0, 1], 1), ([1, 0, 0, 2, 0, 0, 1, 0], 1),
  ([1, 0, 0, 2, 1, 0, 0, 0], 1), ([1, 0, 1, 0, 0, 0, 1, 1], 2), ([1, 0, 1, 0, 1, 0, 1, 0], 2),
  ([1, 0, 1, 0, 2, 0, 0, 0], 1), ([1, 0, 1, 1, 0, 0, 0, 1], 2), ([1, 0, 1, 1, 0, 0, 1, 0], 2),
  ([1, 0, 1, 1, 1, 0, 0, 0], 2), ([1, 0, 2, 0, 0, 0, 0, 1], 1), ([1, 0, 2, 0, 0, 0, 1, 0], 1),
  ([1, 0, 2, 0, 1, 0, 0, 0], 1), ([1, 1, 0, 0, 0, 0, 1, 1], 2), ([1, 1, 0, 0, 1, 0, 1, 0], 2),
  ([1, 1, 0, 0, 2, 0, 0, 0], 1), ([1, 1, 0, 1, 0, 0, 0, 1], 2), ([1, 1, 0, 1, 0, 0, 1, 0], 2),
  ([1, 1, 0, 1, 1, 0, 0, 0], 4), ([1, 1, 0, 2, 0, 0, 0, 0], 1), ([1, 1, 1, 0, 0, 0, 0, 1], 2),
  ([1, 1, 1, 0, 0, 0, 1, 0], 2), ([1, 1, 1, 0, 1, 0, 0, 0], 2), ([1, 1, 1, 1, 0, 0, 0, 0], 2),
  ([1, 1, 2, 0, 0, 0, 0, 0], 1), ([1, 2, 0, 0, 0, 0, 0, 1], 1), ([1, 2, 0, 0, 1, 0, 0, 0], 1),
  ([1, 2, 0, 1, 0, 0, 0, 0], 1), ([1, 2, 1, 0, 0, 0, 0, 0], 1), ([2, 0, 0, 0, 0, 0, 1, 1], 1),
  ([2, 0, 0, 0, 1, 0, 1, 0], 1), ([2, 0, 0, 1, 0, 0, 0, 1], 1), ([2, 0, 0, 1, 0, 0, 1, 0], 1),
  ([2, 0, 0, 1, 1, 0, 0, 0], 1), ([2, 0, 1, 0, 0, 0, 0, 1], 1), ([2, 0, 1, 0, 0, 0, 1, 0], 1),
  ([2, 0, 1, 0, 1, 0, 0, 0], 1), ([2, 1, 0, 0, 0, 0, 0, 1], 1), ([2, 1, 0, 0, 1, 0, 0, 0], 1),
  ([2, 1, 0, 1, 0, 0, 0, 0], 1), ([2, 1, 1, 0, 0, 0, 0, 0], 1)]

/-- The terms of the numerator `i1Q` (generated). -/
def i1QList : ZPoly := [
  ([0, 0, 0, 1, 0, 1, 0, 1], 1), ([0, 0, 1, 0, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 0, 0, 0, 1], 1),
  ([0, 1, 0, 0, 0, 1, 0, 1], 1), ([0, 1, 0, 0, 1, 1, 0, 0], 1), ([0, 1, 0, 1, 0, 0, 0, 1], 1),
  ([0, 1, 0, 1, 0, 1, 0, 0], 1), ([0, 1, 1, 0, 0, 1, 0, 0], 1), ([0, 1, 1, 1, 0, 0, 0, 0], 1),
  ([1, 0, 0, 1, 0, 0, 0, 1], 1), ([1, 0, 1, 0, 1, 0, 0, 0], -1)]
/-- The terms `(q, α)` of `i1Q = Σ q y ^ α`. -/
def i1QTerms : MonoList 8 := ZPoly.toML i1QList

/-- The Lee–Pomeransky polynomial of the triple cross, `y i` on `D_(i+1)` of LR96. -/
def i1LP (y : Fin 8 → ℝ) : ℝ := i1U y + i1F y

theorem i1FacetU_eval (y : Fin 8 → ℝ) : i1FacetU.eval y = i1U y := by
  simp [i1FacetU, NPoly.eval, mono, Fin.prod_univ_succ, i1U]
  ring

theorem i1FacetF_eval (y : Fin 8 → ℝ) : i1FacetF.eval y = i1F y := by
  simp [i1FacetF, NPoly.eval, mono, Fin.prod_univ_succ, i1F]
  ring

theorem i1QList_eval (y : Fin 8 → ℝ) : ZPoly.eval i1QList y = i1Q y := by
  simp [i1QList, ZPoly.eval, mono, Fin.prod_univ_succ, i1Q]
  ring

theorem i1LP_eq_eval : i1LP = fun y => (i1FacetU ++ i1FacetF).eval y := by
  funext y
  rw [i1LP, ← i1FacetU_eval, ← i1FacetF_eval]
  simp only [NPoly.eval, List.map_append, List.sum_append]

/-- The line `D_(i+1)` of `f3c` carries the parameter `y (i + 5)`. -/
def i1Perm : Equiv.Perm (Fin 8) := Equiv.addRight 5

/-- **`i1U + i1F` is the polynomial of `f3c`** after the relabelling. -/
theorem i1LP_eq_f3c : i1LP = fun y => f3cFacet.g (y ∘ i1Perm) := by
  rw [i1LP_eq_eval]
  funext y
  change _ = f3cFacetG.eval (y ∘ i1Perm)
  rw [NPoly.eval_comp_perm, ← ZPoly.eval_ofN, ← ZPoly.eval_ofN (N := 8)]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) y

/-- **Each monomial of the numerator converges** near `ε = 0`. -/
theorem i1_lpConvergent {ε : ℂ} (hε : |ε.re| < 1 / 10) :
    ∀ t ∈ i1QList, LPConvergent i1LP (onePlus 8 t.1) (6 - 2 * ε) := by
  intro t ht
  rw [i1LP_eq_f3c, lpConvergent_perm i1Perm f3cFacet.g]
  have he : onePlus 8 t.1 ∘ i1Perm = onePlus 8 (permExp i1Perm t.1) := by
    funext i
    simp only [onePlus, natShift, expFn, Function.comp_apply, getD_permExp]
  rw [he, show 6 - 2 * ε = 2 * ((3 : ℤ) : ℂ) - 2 * ε by push_cast; ring]
  have h : ∀ t ∈ i1QList, ∀ u ∈ f3cFacetU, 1 ≤ ∑ i : Fin 8, u.getD i 0 *
      (1 + ((permExp i1Perm t.1).getD i 0 : ℤ)) + u.getD 8 0 * 3 ∧ |u.getD 8 0| ≤ 10 := by
    decide +kernel
  exact f3cFacet.lpConvergent_of_slack fun u hu => re_slack_pos hε (h t ht u hu)

/-- **The projective integral of `I₁`** as a combination of convergent integrals in dimension
`6 - 2ε`, one for each term of the numerator. -/
theorem i1_lp_eq_i1PInt {ε : ℂ} (hε : |ε.re| < 1 / 10) :
    (i1QTerms.map fun t => (t.1 : ℂ) *
        lpIntegral i1LP (fun i => 1 + (t.2 i : ℂ)) (6 - 2 * ε)).sum =
      -(Gamma (2 + 3 * ε) * Gamma (1 - 4 * ε) / Gamma (3 - ε)) * i1PInt ε := by
  have hr := abs_lt.1 hε
  have h := (sum_lpIntegral_eq_proj (m := 7) 3 3 i1FacetU i1FacetF (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (D := 6 - 2 * ε) (a := 2 + 3 * ε) (b := 1 - 4 * ε) (by push_cast; ring)
    (by push_cast; ring) (by simp; linarith) (by simp; linarith) i1QList fun t ht =>
      ⟨(by decide +kernel : ∀ t ∈ i1QList, ∑ i : Fin 8, t.1.getD i 0 = 3) t ht,
        i1LP_eq_eval ▸ i1_lpConvergent hε t ht⟩).2
  rw [← i1LP_eq_eval, show (6 - 2 * ε) / 2 = 3 - ε by ring] at h
  rw [i1QTerms, ZPoly.toML, List.map_map]
  refine h.trans ?_
  rw [neg_mul, ← mul_neg, i1PInt, ← integral_neg,
    setIntegral_congr_set (simplexSet_ae_eq_openSimplex (0 : Fin 7))]
  refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  simp only [npolyProj, i1FacetU_eval, i1FacetF_eval, i1QList_eval]
  rw [show -(1 - 4 * ε) = -1 + 4 * ε by ring, show -(2 + 3 * ε) = -2 - 3 * ε by ring]
  ring

end QED.ThreeLoopE
