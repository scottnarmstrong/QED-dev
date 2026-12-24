/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelMerged
public import QED.DimReg.Basic
import QED.ChainProof.SetDDomAssemble
import QED.ChainProof.SetDDomCertA
import QED.ChainProof.SetDDomCertB
import QED.ChainProof.SetDDomWeight
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An integrable majorant for the merged set (d) density

After summation over the completed numerator, the set (d) Schwinger density has an integrable
majorant which is uniform for the coefficient dimension near four and the regulator in a bounded
set with real part above a fixed negative number. No angular subtraction is needed.
-/

public section

open Complex MeasureTheory
open QED.Algebra.IBPCert (Poly)
open QED.DimReg (posOrthant)
open QED.ThreeLoopD.SetDLift (sdMergedNumerator sdParent)

namespace QED.ChainProof.SetDModel

private theorem parent_values (i : Fin 8) : sdParent i.castSucc = domParent i := by
  fin_cases i <;> rfl

/-- The reciprocal Gamma factors are bounded on bounded sets. -/
private theorem gamma_bound (L : ℝ) : ∃ K, 0 ≤ K ∧ ∀ lam : ℂ, ‖lam‖ ≤ L → ∀ i : Fin 8,
    ‖(Gamma ((sdParent i.castSucc : ℂ) + 2 * lam))⁻¹‖ ≤ K := by
  have h (i : Fin 8) : ∃ K, ∀ lam ∈ Metric.closedBall (0 : ℂ) L,
      ‖(Gamma ((sdParent i.castSucc : ℂ) + 2 * lam))⁻¹‖ ≤ K :=
    (isCompact_closedBall (0 : ℂ) L).exists_bound_of_continuousOn
      (differentiable_one_div_Gamma.continuous.comp (by fun_prop)).continuousOn
  choose K hK using h
  refine ⟨∑ i, |K i|, by positivity, fun lam hl i => ?_⟩
  refine (hK i lam (by simpa using hl)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun i => |K i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

private theorem density_eq (d₀ lam : ℂ) (x : Fin 8 → ℝ) : sdMergedIntegrand d₀ lam x =
    (∏ i : Fin 8, (x i : ℂ) ^ ((sdParent i.castSucc : ℂ) + 2 * lam - 1) /
      Gamma ((sdParent i.castSucc : ℂ) + 2 * lam)) *
        domDensity sdMergedNumerator d₀ (d₀ + 10 * lam) (Fin.snoc x 0) := rfl

/-- The merged set (d) density has a uniform integrable majorant on the orthant. -/
theorem sdMerged_dominated : ∃ δ > 0, ∀ L : ℝ, ∃ g : (Fin 8 → ℝ) → ℝ,
    IntegrableOn g (posOrthant 8) ∧ ∀ d₀ lam : ℂ, ‖d₀ - 4‖ < δ → -δ < lam.re → ‖lam‖ ≤ L →
      ∀ x ∈ posOrthant 8, ‖sdMergedIntegrand d₀ lam x‖ ≤ g x := by
  refine ⟨1 / 1000, by norm_num, fun L => ?_⟩
  obtain ⟨C, hC, hb⟩ := domDensity_bound domCheck_merged domCheck_mirror (abs_nonneg L)
  obtain ⟨K, hK, hG⟩ := gamma_bound L
  refine ⟨fun x => K ^ 8 * C * ∏ i, domTail (x i),
    (domTail_prod_integrable 8).const_mul _, fun d₀ lam hd hl hL x hx => ?_⟩
  have hx0 := QED.DimReg.mem_posOrthant.mp hx
  have h1 := hb d₀ lam hd.le hl.le (hL.trans (le_abs_self L)) _ (domFace_snoc hx0)
  have hxi : 0 ≤ ∏ i, (x i)⁻¹ := Finset.prod_nonneg fun i _ =>
    inv_nonneg.mpr (hx0 i).le
  rw [density_eq, norm_mul, norm_prod]
  simp only [div_eq_mul_inv, norm_mul]
  have hp : ∏ i : Fin 8, ‖(x i : ℂ) ^ ((sdParent i.castSucc : ℂ) + 2 * lam - 1)‖ =
      Real.exp (domDegree lam.re (Fin.snoc x 0)) * ∏ i, (x i)⁻¹ := by
    simp only [parent_values]
    exact domPower_norm hx0 lam
  rw [Finset.prod_mul_distrib, hp]
  have h2 : ∏ i : Fin 8, ‖(Gamma ((sdParent i.castSucc : ℂ) + 2 * lam))⁻¹‖ ≤ K ^ 8 := by
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hG lam hL i).trans_eq ?_
    simp
  have h3 := mul_le_mul_of_nonneg_right h1 hxi
  calc _ = (∏ i : Fin 8, ‖(Gamma ((sdParent i.castSucc : ℂ) + 2 * lam))⁻¹‖) *
        (Real.exp (domDegree lam.re (Fin.snoc x 0)) *
          ‖domDensity sdMergedNumerator d₀ (d₀ + 10 * lam) (Fin.snoc x 0)‖ *
            ∏ i, (x i)⁻¹) := by ring
    _ ≤ K ^ 8 * (C * Real.exp (-(1 / 32) * domSize (Fin.snoc x 0)) * ∏ i, (x i)⁻¹) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc C, domTail_prod]; ring

end QED.ChainProof.SetDModel
