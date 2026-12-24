/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDIdentKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The regulated merged integral

At large real part of the regulator the integral of the merged density is the certified
combination of regulated face integrals. Pointwise on the orthant the density is entire in the
regulator and in the coefficient dimension.
-/

public section

open Complex MvPolynomial Filter MeasureTheory Set
open QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.DimReg.LPLift
open QED.DimReg.TwoLoopSESector (atRe eventually_list)
open QED.ThreeLoopD.SetDCert (lbl)
open QED.ThreeLoopD.SetDCertFull (sdTarget)
open QED.ThreeLoopD.SetDLift
open QED.ChainProof.SetDModel

namespace QED.ChainProof.SetDModel

/-- Uniform domination of the merged density for the coefficient dimension near four and the
regulator in bounded parts of a half-plane containing zero. -/
@[expose] def SdMergedDominated : Prop :=
  ∃ δ > 0, ∀ L : ℝ, ∃ g : (Fin 8 → ℝ) → ℝ, IntegrableOn g (posOrthant 8) ∧
    ∀ d₀ lam : ℂ, ‖d₀ - 4‖ < δ → -δ < lam.re → ‖lam‖ ≤ L → ∀ x ∈ posOrthant 8,
      ‖sdMergedIntegrand d₀ lam x‖ ≤ g x

end QED.ChainProof.SetDModel

namespace QED.ChainProof.SetDIdent

private def parent8 (i : Fin 8) : ℤ := sdParent i.castSucc

/-- The mixed derivative of the merged kernel attached to a numerator term. -/
private noncomputable def termJet (a : Fin 9 → ℕ) (d : ℂ) : (Fin 9 → ℝ) → ℂ :=
  sdModelSchwingerDiff a (sdModelSchwingerKernel d)

private theorem lineNu_parent (l : ℂ) (i : Fin 8) :
    (sdParent i.castSucc : ℂ) + 2 * l = lineNu w8 parent8 l i := by
  have hw : w8 i = 2 := by fin_cases i <;> rfl
  simp [lineNu, parent8, hw]

private theorem lineD_eq (d₀ l : ℂ) : d₀ + 10 * l = lineD h8 d₀ l := by
  norm_num [lineD, h8]

private theorem mergedIntegrand_eq (d₀ l : ℂ) (x : Fin 8 → ℝ) :
    sdMergedIntegrand d₀ l x = (sdMergedNumerator.map fun t => Poly.eval d₀ t.2 *
      ((∏ i, Gamma (lineNu w8 parent8 l i))⁻¹ *
        ((∏ i, (x i : ℂ) ^ (lineNu w8 parent8 l i - 1)) *
          termJet t.1 (lineD h8 d₀ l) (Fin.snoc x 0)))).sum := by
  simp only [sdMergedIntegrand, lineNu_parent, lineD_eq, Finset.prod_div_distrib]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [termJet, div_eq_mul_inv]
  ring

private theorem integral_list_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : List ι) (f : ι → α → ℂ) (h : ∀ t ∈ L, Integrable (f t) μ) :
    Integrable (fun x => (L.map fun t => f t x).sum) μ ∧
      ∫ x, (L.map fun t => f t x).sum ∂μ = (L.map fun t => ∫ x, f t x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have ht := h t List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨ht.add h1, by rw [integral_add ht h1, h2]⟩

/-- At large real part of the regulator the merged integral is the certified combination of the
regulated face integrals. -/
theorem eventually_integral_merged (d₀ : ℂ) :
    ∀ᶠ l in atRe, ((sdTarget ++ sdScaleless).map fun t =>
      Poly.eval d₀ t.2 * Iline8 (toVec lbl.nProp t.1) d₀ l).sum =
        ∫ x in posOrthant 8, sdMergedIntegrand d₀ l x := by
  let a (t : List ℤ × Poly) : Fin 9 → ℕ := fun i => (sdParent i - toVec lbl.nProp t.1 i).toNat
  have hI (t : List ℤ × Poly) : ∀ᶠ l in atRe, t ∈ sdTarget ++ sdScaleless →
      Iline8 (toVec lbl.nProp t.1) d₀ l = faceIntegral (termJet (a t)) parent8 d₀ l := by
    by_cases ht : t ∈ sdTarget ++ sdScaleless
    · exact (eventually_Iline8_eq_faceIntegral (toVec lbl.nProp t.1) sdParent
        (sdCompleted_le_parent t ht) rfl d₀).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h ht
  filter_upwards [eventually_list (sdTarget ++ sdScaleless) hI,
    eventually_list (sdTarget ++ sdScaleless) fun t =>
      (isSetDJet_schwingerDiff (a t)).eventually_integrable parent8 d₀] with l h1 h2
  simp only [mergedIntegrand_eq]
  rw [(integral_list_sum sdMergedNumerator _ fun s hs => ?_).2]
  · rw [sdMergedNumerator, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply]
    rw [h1 t ht ht, integral_const_mul, integral_const_mul]
    rfl
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact ((h2 t ht).const_mul _).const_mul _

/-- The merged density is measurable on the orthant. -/
theorem aestronglyMeasurable_merged (d₀ l : ℂ) :
    AEStronglyMeasurable (sdMergedIntegrand d₀ l) (volume.restrict (posOrthant 8)) := by
  have h : sdMergedIntegrand d₀ l = fun x => _ := funext (mergedIntegrand_eq d₀ l)
  rw [h]
  induction sdMergedNumerator with
  | nil => simpa using aestronglyMeasurable_const
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((((measurable_mellinWeight _).aestronglyMeasurable.mul
      ((isSetDJet_schwingerDiff t.1).aestronglyMeasurable _)).const_mul _).const_mul _).add ih

private theorem differentiable_list_sum {ι : Type*} (L : List ι) (f : ι → ℂ → ℂ)
    (h : ∀ t, Differentiable ℂ (f t)) : Differentiable ℂ fun l => (L.map fun t => f t l).sum := by
  induction L with
  | nil => simp
  | cons t L ih => simpa only [List.map_cons, List.sum_cons] using (h t).fun_add ih

/-- At each point of the orthant the merged density is entire in the regulator. -/
theorem differentiable_merged_regulator (d₀ : ℂ) {x : Fin 8 → ℝ} (hx : x ∈ posOrthant 8) :
    Differentiable ℂ fun l => sdMergedIntegrand d₀ l x := by
  simp only [mergedIntegrand_eq]
  refine differentiable_list_sum _ _ fun t => Differentiable.const_mul ?_ _
  refine Differentiable.fun_mul ?_ (Differentiable.fun_mul ?_ ?_)
  · simp only [← Finset.prod_inv_distrib]
    exact Differentiable.fun_finsetProd fun i _ =>
      differentiable_one_div_Gamma.comp (differentiable_lineNu w8 parent8 i)
  · refine Differentiable.fun_finsetProd fun i _ l => ?_
    exact ((differentiable_lineNu w8 parent8 i l).sub_const 1).const_cpow
      (Or.inl (ofReal_ne_zero.mpr (mem_posOrthant.mp hx i).ne'))
  · exact ((isSetDJet_schwingerDiff t.1).differentiable _ _
      (setDProjectiveFamily_U_pos_snoc hx le_rfl)).comp (differentiable_lineD h8 d₀)

private theorem differentiable_polyEval (p : Poly) :
    Differentiable ℂ fun d : ℂ => Poly.eval d p := by
  induction p with
  | nil => simp [Poly.eval]
  | cons a p ih =>
    simp only [Poly.eval]
    exact (differentiable_const _).fun_add (differentiable_id.fun_mul ih)

/-- At each point of the orthant the merged density is continuous in the coefficient dimension. -/
theorem continuous_merged_dimension {x : Fin 8 → ℝ} (hx : x ∈ posOrthant 8) :
    Continuous fun d₀ => sdMergedIntegrand d₀ 0 x := by
  refine Differentiable.continuous (𝕜 := ℂ) ?_
  simp only [mergedIntegrand_eq]
  refine differentiable_list_sum _ _ fun t => (differentiable_polyEval t.2).fun_mul ?_
  refine Differentiable.const_mul (Differentiable.const_mul ?_ _) _
  exact ((isSetDJet_schwingerDiff t.1).differentiable _ _
    (setDProjectiveFamily_U_pos_snoc hx le_rfl)).comp
      (by unfold lineD; fun_prop : Differentiable ℂ fun d₀ => lineD h8 d₀ 0)

end QED.ChainProof.SetDIdent
