/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeLine
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The projected ladder density as a sum of projective monomials

The common factors in the two scalar sums of
\`QED/DimReg/LadderBridgeLine.lean\` can be factored out in the
convergence region. The scalar term has homogeneous degree \(-4\),
so the summed density also has the homogeneity required for
Cheng–Wu normalization.
-/

public section

open MeasureTheory Set Complex

namespace QED.DimReg.LadderBridge

open QED.DimReg.LineCont QED.DimReg.TwoLoopRainbow QED.DimReg.LPChange
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.ChengWu (openSimplex)

/-- The projective density summed over the four-line scalar monomials. -/
@[expose] noncomputable def ladderLineGraph (d l : ℂ) (z : Fin 4 → ℝ) : ℂ :=
  (ladderMonomialsNoPair.map (fun m => ladderLineMonomial d l m z)).sum +
    (ladderMonomialsOnePair.map (fun m => ladderLineMonomial d l m z)).sum

private theorem ladderLineList_eq_projective {j : ℕ} (hj : j = 1 ∨ j = 2)
    {d l : ℂ} (hd : |d.re - 4| < 1 / 4) (hl : 2 * |d.re - 4| < l.re)
    (L : List LadderMonomial)
    (hc : ∀ m ∈ L, rainbowLabelOK (ladderScalarLabel m) = true)
    (he : ∀ m ∈ L, ∑ i, m.2 i = j + 4) :
    IntegrableOn (fun y => (L.map (fun m => ladderLineMonomial d l m (simplexPoint y))).sum)
      (openSimplex 3) ∧
      (L.map (ladderLineTerm d l)).sum =
        ∫ y in openSimplex 3, (L.map (fun m => ladderLineMonomial d l m (simplexPoint y))).sum := by
  induction L with
  | nil => simp
  | cons m L ih =>
    obtain ⟨hm,hv⟩ := ladderLineTerm_eq_projective (hc m List.mem_cons_self) hj
      (he m List.mem_cons_self) hd hl
    obtain ⟨hL,hLv⟩ := ih (fun n hn => hc n (List.mem_cons_of_mem _ hn))
      (fun n hn => he n (List.mem_cons_of_mem _ hn))
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact hm.add hL
    · simp only [List.map_cons, List.sum_cons]
      rw [integral_add hm hL, hv, hLv]

/-- The projective integral equals the continued scalar sum on the common convergence region. -/
theorem ladderLineValue_eq_projective {d l : ℂ} (hd : |d.re - 4| < 1 / 4)
    (hl : 2 * |d.re - 4| < l.re) :
    IntegrableOn (fun y => ladderLineGraph d l (simplexPoint y)) (openSimplex 3) ∧
      ladderLineValue d l = ∫ y in openSimplex 3, ladderLineGraph d l (simplexPoint y) := by
  obtain ⟨h0,hv0⟩ := ladderLineList_eq_projective (j := 2) (.inr rfl) hd hl ladderMonomialsNoPair
    (List.all_eq_true.mp ladderMonomialsNoPair_labels) ladderMonomialsNoPair_degree
  obtain ⟨h1,hv1⟩ := ladderLineList_eq_projective (j := 1) (.inl rfl) hd hl ladderMonomialsOnePair
    (List.all_eq_true.mp ladderMonomialsOnePair_labels) ladderMonomialsOnePair_degree
  refine ⟨h0.add h1, ?_⟩
  rw [ladderLineValue, hv0, hv1]
  simp only [ladderLineGraph]
  rw [integral_add h0 h1]

private theorem ladderNatPow_cpow {t : ℝ} (ht : 0 < t) (n : ℕ) (c : ℂ) :
    (↑(t ^ n) : ℂ) ^ c = (t : ℂ) ^ ((n : ℂ) * c) := by
  rw [cpow_ofReal_pos (pow_pos ht _), cpow_ofReal_pos ht, Real.log_pow]
  push_cast
  ring_nf

private theorem ladderLineMonomial_homogeneous (d l : ℂ) (m : LadderMonomial)
    (z : Fin 4 → ℝ) (hz : ∀ i, 0 < z i) (t : ℝ) (ht : 0 < t) :
    ladderLineMonomial d l m (t • z) = (t ^ 4)⁻¹ • ladderLineMonomial d l m z := by
  let ν := lineNu rainbowFamily.w (ladderScalarLabel m) l
  let D := lineD rainbowFamily.h (d + 6) l
  let a := rainbowLPFamily.projA ν D
  let b := rainbowLPFamily.projB ν D
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hu := rainbowLPFamily_U_pos z hz
  have hf := rainbowLPFamily_F_pos z hz
  have hU : MvPolynomial.eval (t • z) rainbowLPFamily.U =
      t ^ 2 * MvPolynomial.eval z rainbowLPFamily.U :=
    eval_smul_of_isHomogeneous rainbowLPFamily_homogeneous.1 t z
  have hF : MvPolynomial.eval (t • z) rainbowLPFamily.F =
      t ^ 3 * MvPolynomial.eval z rainbowLPFamily.F :=
    eval_smul_of_isHomogeneous rainbowLPFamily_homogeneous.2 t z
  have hp (i : Fin 4) : ((t • z) i : ℂ) ^ (ν i - 1) =
      (t : ℂ) ^ (ν i - 1) * (z i : ℂ) ^ (ν i - 1) := by
    rw [Pi.smul_apply, smul_eq_mul, ofReal_mul]
    exact mul_cpow_ofReal_nonneg ht.le (hz i).le _
  have hν :
      (ν 0 - 1) + (ν 1 - 1) + (ν 2 - 1) + (ν 3 - 1) + 2 * -b + 3 * -a = -4 := by
    unfold a b FeynmanFamily.projA FeynmanFamily.projB
    rw [Fin.sum_univ_four]
    simp only [rainbowLPFamily]
    push_cast
    ring
  unfold ladderLineMonomial
  change _ * _ * (∏ i, ((t • z) i : ℂ) ^ (ν i - 1)) *
    (MvPolynomial.eval (t • z) rainbowLPFamily.U : ℂ) ^ (-b) *
    (MvPolynomial.eval (t • z) rainbowLPFamily.F : ℂ) ^ (-a) = _
  rw [hU, hF, ofReal_mul, ofReal_mul, mul_cpow_ofReal_nonneg (pow_nonneg ht.le _) hu.le,
    mul_cpow_ofReal_nonneg (pow_nonneg ht.le _) hf.le, ladderNatPow_cpow ht, ladderNatPow_cpow ht]
  simp only [hp, Finset.prod_mul_distrib, Fin.prod_univ_four]
  rw [← cpow_add _ _ ht', ← cpow_add _ _ ht', ← cpow_add _ _ ht']
  have hfactors : (t : ℂ) ^
      ((ν 0 - 1) + (ν 1 - 1) + (ν 2 - 1) + (ν 3 - 1) + 2 * -b + 3 * -a) = (t ^ 4 : ℂ)⁻¹ := by
    rw [hν, cpow_neg, show (4 : ℂ) = (4 : ℕ) by norm_num, cpow_natCast]
  rw [cpow_add _ _ ht', cpow_add _ _ ht'] at hfactors
  simp only [Complex.real_smul, ofReal_inv, ofReal_pow]
  rw [← hfactors]
  dsimp only [ν, a, b, D]
  ring

/-- Homogeneity with respect to the common positive scale. -/
theorem ladderLineGraph_homogeneous (d l : ℂ) (z : Fin 4 → ℝ) (hz : ∀ i, 0 < z i)
    (t : ℝ) (ht : 0 < t) :
    ladderLineGraph d l (t • z) = (t ^ 4)⁻¹ • ladderLineGraph d l z := by
  have hsum (L : List LadderMonomial) :
      (L.map (fun m => ladderLineMonomial d l m (t • z))).sum =
        (t ^ 4)⁻¹ • (L.map (fun m => ladderLineMonomial d l m z)).sum := by
    induction L with
    | nil => simp
    | cons m L ih =>
      simp only [List.map_cons, List.sum_cons, ladderLineMonomial_homogeneous d l m z hz t ht, ih,
        smul_add]
  rw [ladderLineGraph, ladderLineGraph, hsum, hsum, smul_add]

/-- Measurability of the summed projective density on the full real coordinate space. -/
theorem measurable_ladderLineGraph (d l : ℂ) : Measurable (ladderLineGraph d l) := by
  have h (m : LadderMonomial) : Measurable (ladderLineMonomial d l m) := by
    unfold ladderLineMonomial
    dsimp only
    refine ((Measurable.mul measurable_const (Finset.measurable_prod _ fun i _ =>
      (measurable_ofReal.comp (measurable_pi_apply i)).pow_const _)).mul ?_).mul ?_
    · exact (measurable_ofReal.comp (MvPolynomial.continuous_eval _).measurable).pow_const _
    · exact (measurable_ofReal.comp (MvPolynomial.continuous_eval _).measurable).pow_const _
  have h' (L : List LadderMonomial) :
      Measurable (fun z => (L.map (fun m => ladderLineMonomial d l m z)).sum) := by
    induction L with
    | nil => exact measurable_const
    | cons m L ih => exact (h m).add ih
  exact (h' _).add (h' _)

end QED.DimReg.LadderBridge
