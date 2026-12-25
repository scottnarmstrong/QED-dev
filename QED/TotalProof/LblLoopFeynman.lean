/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.FeynmanParameterGeneral
import QED.ChainProof.SetDModelCopies
import QED.ChainProof.SetDWardParamFeynman
import QED.Integration.SimplexMerge
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Feynman parameters for five denominators on three lines

Three positive functions `a₀, a₁, a₂`, two of them (`p` and `q`, possibly equal) repeated once more.
The five-fold Feynman formula is merged to the triangle, where every parameter carries its power over
the factorial (`lblFeynman_merged`). For a numerator with an absolutely convergent momentum integral,
the parameter integral and the momentum integral can be exchanged (`lblFeynman_fubini`).
-/

public section

open MeasureTheory Set Complex
open QED.Integration.Feynman
open QED.ChainProof.SetDModel QED.ChainProof.SetDWard

namespace QED.TotalProof.Lbl

/-- The weight `∏ z_r ^ n_r / n_r!`. -/
@[expose] noncomputable def lblWeight (n : Fin 3 → ℕ) (z : Fin 3 → ℝ) : ℝ :=
  ∏ r, z r ^ n r / ((n r).factorial : ℝ)

/-- The number of extra copies of a line. -/
@[expose] def lblCopies (p q r : Fin 3) : ℕ := [q, p].count r

theorem lblWeight_nonneg (n : Fin 3 → ℕ) {z : Fin 3 → ℝ} (hz : ∀ r, 0 ≤ z r) :
    0 ≤ lblWeight n z :=
  Finset.prod_nonneg fun r _ => div_nonneg (pow_nonneg (hz r) _) (Nat.cast_nonneg _)

private theorem sum_merge {m : ℕ} (i : Fin (m + 1)) (z : Fin (m + 2) → ℝ) (f : Fin (m + 1) → ℝ) :
    (∑ j, z j * Fin.snoc (α := fun _ => ℝ) f (f i) j) = ∑ j, sdModelMerge i z j * f j := by
  classical
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun j => z j.castSucc * f j)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase (s := Finset.univ) (f := fun j => sdModelMerge i z j * f j)
      (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, sdModelMerge i z j * f j) =
       ∑ j ∈ Finset.univ.erase i, z j.castSucc * f j :=
    Finset.sum_congr rfl fun j hj => by
      simp only [sdModelMerge, Function.update_of_ne (Finset.ne_of_mem_erase hj), Fin.init]
  rw [he, sdModelMerge, Function.update_self]
  ring

private theorem sum_collapse (a : Fin 3 → ℝ) (p q : Fin 3) (z : Fin 5 → ℝ) :
    (∑ j, z j * (sdModelAppendCopies a a [q, p] : Fin 5 → ℝ) j) =
      ∑ r, sdModelCollapseCopies [q, p] z r * a r := by
  have h1 := sum_merge (m := 3) q.castSucc z (Fin.snoc (α := fun _ => ℝ) a (a p))
  rw [Fin.snoc_castSucc (α := fun _ => ℝ)] at h1
  exact h1.trans (sum_merge (m := 2) p _ a)

/-- **Merged Feynman formula** for the lines `0, 1, 2, p, q`. -/
theorem lblFeynman_merged (a : Fin 3 → ℝ) (ha : ∀ r, 0 < a r) (p q : Fin 3) :
    ((∏ r, a r) * a p * a q)⁻¹ = 24 * ∫ x in simplexSet 2,
      lblWeight (lblCopies p q) (simplexPoint x) * ((∑ r, simplexPoint x r * a r) ^ 5)⁻¹ := by
  let b : Fin 5 → ℝ := sdModelAppendCopies a a [q, p]
  have hb : b = ![a 0, a 1, a 2, a p, a q] := by
    funext j
    fin_cases j <;> rfl
  have hbp (j : Fin 5) : 0 < b j := by
    rw [hb]
    fin_cases j
    exacts [ha 0, ha 1, ha 2, ha p, ha q]
  have h := sd_prod_inv_eq_simplex_of_pos b hbp
  have hl : ∏ j, (b j)⁻¹ = ((∏ r, a r) * a p * a q)⁻¹ := by
    rw [Finset.prod_inv_distrib, hb]
    simp [Fin.prod_univ_succ, mul_assoc]
  rw [hl] at h
  rw [h]
  norm_num only [Nat.factorial]
  congr 1
  let f : (Fin 3 → ℝ) → ℂ := fun z => (((∑ r, z r * a r) ^ 5)⁻¹ : ℝ)
  have hf : Measurable f := by
    refine continuous_ofReal.measurable.comp (Measurable.inv ?_)
    exact Continuous.measurable (by fun_prop)
  have hm := sdModel_integral_simplex_collapseCopies (m := 2) [q, p] 0 f hf
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  refine Eq.trans ?_ (hm.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hw : sdModelWeight (fun j => sdModelAppendCopies (0 : Fin 3 → ℕ) 0 [q, p] j + 1)
        (simplexPoint x) = 1 := by
      have h0 (j : Fin 5) : (sdModelAppendCopies (0 : Fin 3 → ℕ) 0 [q, p] : Fin 5 → ℕ) j = 0 := by
        fin_cases j <;> rfl
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Nat.add_sub_cancel, show sdModelAppendCopies (0 : Fin 3 → ℕ) 0 [q, p] j = 0 from h0 j]
      simp
    dsimp only
    rw [hw, one_mul]
    simp only [f]
    rw [← sum_collapse a p q (simplexPoint x)]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [f, sdModelWeight, lblWeight, lblCopies, Pi.zero_apply, zero_add, Nat.add_sub_cancel]
    push_cast
    rfl

theorem lbl_continuous_simplexPoint {m : ℕ} :
    Continuous (simplexPoint : (Fin m → ℝ) → Fin (m + 1) → ℝ) :=
  continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint

/-- The barycentric point of `(x, y)`. -/
theorem lbl_simplexPoint (x y : ℝ) : simplexPoint ![x, y] = ![x, y, 1 - x - y] := by
  funext r
  induction r using Fin.lastCases with
  | last =>
    rw [QED.Integration.TwoLoop.simplexPoint_last, Fin.sum_univ_two]
    exact (sub_sub 1 x y).symm
  | cast r =>
    rw [QED.Integration.TwoLoop.simplexPoint_castSucc]
    fin_cases r <;> rfl

/-- **Exchange of the parameter and momentum integrals.** -/
theorem lblFeynman_fubini {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y] {ν : Measure Y} [SFinite ν]
    {a : Fin 3 → Y → ℝ} (hac : ∀ r, Continuous (a r)) (ha : ∀ r y, 0 < a r y)
    {φ : Y → ℂ} (hφ : Continuous φ) (p q : Fin 3)
    (hi : Integrable (fun y => φ y * (((∏ r, a r y) * a p y * a q y : ℝ) : ℂ)⁻¹) ν) :
    IntegrableOn (fun x => (lblWeight (lblCopies p q) (simplexPoint x) : ℂ) *
        ∫ y, φ y * (((∑ r, simplexPoint x r * a r y) ^ 5 : ℝ) : ℂ)⁻¹ ∂ν) (simplexSet 2) ∧
      ∫ y, φ y * (((∏ r, a r y) * a p y * a q y : ℝ) : ℂ)⁻¹ ∂ν =
        ∫ x in simplexSet 2, 24 * ((lblWeight (lblCopies p q) (simplexPoint x) : ℂ) *
          ∫ y, φ y * (((∑ r, simplexPoint x r * a r y) ^ 5 : ℝ) : ℂ)⁻¹ ∂ν) := by
  let w : (Fin 2 → ℝ) → ℝ := fun x => lblWeight (lblCopies p q) (simplexPoint x)
  let s : (Fin 2 → ℝ) → Y → ℝ := fun x y => ((∑ r, simplexPoint x r * a r y) ^ 5)⁻¹
  let K : (Fin 2 → ℝ) × Y → ℂ := fun z => φ z.2 * ((w z.1 * s z.1 z.2 : ℝ) : ℂ)
  have hz (r : Fin 3) : Continuous fun x : Fin 2 → ℝ => simplexPoint x r :=
    (continuous_apply r).comp lbl_continuous_simplexPoint
  have hwc : Continuous w := by
    unfold w lblWeight
    exact continuous_finsetProd _ fun r _ => ((hz r).pow _).div_const _
  have hdc : Continuous fun z : (Fin 2 → ℝ) × Y => (∑ r, simplexPoint z.1 r * a r z.2) ^ 5 :=
    (continuous_finsetSum _ fun r _ =>
      ((hz r).comp continuous_fst).mul ((hac r).comp continuous_snd)).pow 5
  have hKm : Measurable K :=
    (hφ.comp continuous_snd).measurable.mul (continuous_ofReal.measurable.comp
      ((hwc.comp continuous_fst).measurable.mul hdc.measurable.inv))
  have hform (y : Y) : (((∏ r, a r y) * a p y * a q y : ℝ) : ℂ)⁻¹ =
      24 * ((∫ x in simplexSet 2, w x * s x y : ℝ) : ℂ) := by
    rw [← ofReal_inv, lblFeynman_merged (fun r => a r y) (fun r => ha r y) p q]
    push_cast
    rfl
  have hws (y : Y) : IntegrableOn (fun x => w x * s x y) (simplexSet 2) := by
    refine ContinuousOn.integrableOn_compact (isCompact_simplexSet 2) ?_
    refine hwc.continuousOn.mul (ContinuousOn.inv₀ ?_ fun x hx => pow_ne_zero _
      (sd_positive_simplexDenom (fun r => a r y) (fun r => ha r y) hx).ne')
    exact (hdc.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hnn (y : Y) {x : Fin 2 → ℝ} (hx : x ∈ simplexSet 2) : 0 ≤ w x * s x y :=
    mul_nonneg (lblWeight_nonneg _ (simplexPoint_mem_stdSimplex hx).1) (inv_nonneg.mpr
      (pow_nonneg (sd_positive_simplexDenom (fun r => a r y) (fun r => ha r y) hx).le _))
  have hK : Integrable K ((volume.restrict (simplexSet 2)).prod ν) := by
    refine (integrable_prod_iff' hKm.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun y => (hws y).ofReal.const_mul (φ y), ?_⟩
    have he (y : Y) : (∫ x in simplexSet 2, ‖K (x, y)‖) =
        (24 : ℝ)⁻¹ * ‖φ y * (((∏ r, a r y) * a p y * a q y : ℝ) : ℂ)⁻¹‖ := by
      have h1 : (∫ x in simplexSet 2, ‖K (x, y)‖) =
          ‖φ y‖ * ∫ x in simplexSet 2, w x * s x y := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_simplexSet 2) fun x hx => ?_
        simp only [K, norm_mul (φ y), norm_real, Real.norm_of_nonneg (hnn y hx)]
      rw [h1, hform, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg
        (setIntegral_nonneg (measurableSet_simplexSet 2) fun x hx => hnn y hx)]
      norm_num
      ring
    simp only [he]
    exact hi.norm.const_mul _
  have hin (x : Fin 2 → ℝ) : ∫ y, K (x, y) ∂ν = (w x : ℂ) *
      ∫ y, φ y * (((∑ r, simplexPoint x r * a r y) ^ 5 : ℝ) : ℂ)⁻¹ ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [K, s]
    push_cast
    ring
  constructor
  · exact hK.integral_prod_left.congr (Filter.Eventually.of_forall hin)
  · calc _ = ∫ y, 24 * (∫ x in simplexSet 2, K (x, y)) ∂ν := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [K]
          rw [hform, integral_const_mul, integral_complex_ofReal]
          ring
      _ = 24 * ∫ x in simplexSet 2, ∫ y, K (x, y) ∂ν := by
          rw [integral_const_mul, integral_integral_swap (f := fun y x => K (x, y)) hK.swap]
      _ = _ := by
          rw [← integral_const_mul]
          simp only [hin, w]

/-- The integral over the triangle as an iterated integral. -/
theorem lbl_integral_triangle {g : (Fin 2 → ℝ) → ℂ} (hg : IntegrableOn g (simplexSet 2)) :
    ∫ x in simplexSet 2, g x = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), g ![x, y] := by
  rw [(QED.Integration.SimplexMerge.integral_simplexSet_succ one_pos hg).2]
  have hs : simplexSet 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc (0 : ℝ) 1 := by
    ext x
    rw [QED.Integration.SimplexMerge.mem_simplexSet_iff_le one_pos]
    simp [MeasurableEquiv.funUnique]
  rw [hs, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding _ _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hv (t : ℝ) : (Fin.snoc y t : Fin 2 → ℝ) = ![y 0, t] := by
    funext i
    fin_cases i <;> rfl
  simp [hv, MeasurableEquiv.funUnique]

end QED.TotalProof.Lbl

end
