/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelCopies
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted measures for duplicate lines

The integral of any measurable angular test identifies the two finite
pushforward measures. The measure form also transports absolute convergence
of a joint angular and momentum kernel.
-/

public section

open MeasureTheory Set Complex Filter
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex
  measurableSet_simplexSet)

namespace QED.ChainProof.SetDModel

private theorem collapse_continuous {m : ℕ} (copies : List (Fin (m + 1))) :
    Continuous (sdModelCollapseCopies copies) := by
  induction copies with
  | nil => exact continuous_id
  | cons i copies ih =>
    refine ih.comp (continuous_pi fun j => ?_)
    by_cases hj : j = sdModelRepresentative copies.length i
    · subst j
      simp only [sdModelMerge, Function.update_self]
      fun_prop
    · simp only [sdModelMerge, Function.update_of_ne hj, Fin.init]
      fun_prop

private theorem appendCopies_zero {m : ℕ} (copies : List (Fin (m + 1)))
    (j : Fin (m + copies.length + 1)) : sdModelAppendCopies 0 0 copies j = (0 : ℕ) := by
  induction copies with
  | nil => rfl
  | cons i copies ih =>
    induction j using Fin.lastCases with
    | last => simp only [sdModelAppendCopies, Fin.snoc_last, Pi.zero_apply]
    | cast j => simpa only [sdModelAppendCopies, Fin.snoc_castSucc] using ih j

private theorem weight_on_unitCube {N : ℕ} (b : Fin N → ℕ) {z : Fin N → ℝ}
    (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) :
    (sdModelWeight (fun i => b i + 1) z).re = ‖sdModelWeight (fun i => b i + 1) z‖ ∧
      ‖sdModelWeight (fun i => b i + 1) z‖ ≤ 1 := by
  let r : ℝ := ∏ i : Fin N, z i ^ (b i) / ((b i).factorial : ℝ)
  have he : sdModelWeight (fun i => b i + 1) z = (r : ℂ) := by
    simp only [sdModelWeight, Nat.add_sub_cancel, r]
    push_cast
    rfl
  have hn : 0 ≤ r := Finset.prod_nonneg fun i _ =>
    div_nonneg (pow_nonneg (hz i).1 _) (Nat.cast_nonneg _)
  rw [he, ofReal_re, norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  refine ⟨rfl, Finset.prod_le_one₀ (fun i _ =>
    div_nonneg (pow_nonneg (hz i).1 _) (Nat.cast_nonneg _)) fun i _ => ?_⟩
  have hfac : (1 : ℝ) ≤ ((b i).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (b i)
  apply (div_le_one (lt_of_lt_of_le zero_lt_one hfac)).mpr
  exact (pow_le_one₀ (hz i).1 (hz i).2).trans hfac

/-- Duplicate collapse pushes the unweighted simplex measure to the barycentric
measure with the factorial weights of the merged powers. -/
theorem sdModel_map_collapseCopies {m : ℕ} (copies : List (Fin (m + 1))) :
    (volume.restrict (simplexSet (m + copies.length))).map
        (sdModelCollapseCopies copies ∘ simplexPoint) =
      ((volume.restrict (simplexSet m)).map simplexPoint).withDensity
        (fun z => ENNReal.ofReal ‖sdModelWeight (fun i => copies.count i + 1) z‖) := by
  let μ : Measure (Fin m → ℝ) := volume.restrict (simplexSet m)
  let ν : Measure (Fin (m + copies.length) → ℝ) :=
    volume.restrict (simplexSet (m + copies.length))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (QED.Integration.Feynman.isCompact_simplexSet m).measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (QED.Integration.Feynman.isCompact_simplexSet _).measure_lt_top.ne
  let C := sdModelCollapseCopies copies ∘ simplexPoint
  let W := sdModelWeight (fun i => copies.count i + 1)
  let f (z : Fin (m + 1) → ℝ) := ENNReal.ofReal ‖W z‖
  have hZ {n : ℕ} : Measurable (simplexPoint : (Fin n → ℝ) → Fin (n + 1) → ℝ) :=
    (continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint).measurable
  have hC : Measurable C := (collapse_continuous copies).measurable.comp hZ
  have hW : Continuous W := by
    unfold W sdModelWeight
    exact continuous_finsetProd _ fun i _ =>
      ((continuous_ofReal.comp (continuous_apply i)).pow _).div_const _
  have hf : Measurable f := hW.measurable.norm.ennreal_ofReal
  have hw : ∀ᵐ x ∂μ, (W (simplexPoint x)).re = ‖W (simplexPoint x)‖ ∧
      ‖W (simplexPoint x)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_simplexSet m)] with x hx
    have hz := simplexPoint_mem_stdSimplex hx
    refine weight_on_unitCube (fun i => copies.count i) fun i => ⟨hz.1 i, ?_⟩
    rw [← hz.2]
    exact Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)
  have hf₁ : ∀ᵐ z ∂μ.map simplexPoint, f z ≤ 1 := by
    rw [ae_map_iff hZ.aemeasurable (measurableSet_le hf measurable_const)]
    filter_upwards [hw] with x hx using ENNReal.ofReal_le_one.mpr hx.2
  have htop : ∀ s, ((μ.map simplexPoint).withDensity f) s ≠ ⊤ := by
    intro s
    apply ne_of_lt
    calc
      _ ≤ ((μ.map simplexPoint).withDensity f) univ := measure_mono (subset_univ _)
      _ ≤ μ univ := by
        rw [withDensity_apply f MeasurableSet.univ, Measure.restrict_univ]
        refine (lintegral_mono_ae hf₁).trans_eq ?_
        rw [lintegral_const, one_mul, Measure.map_apply hZ MeasurableSet.univ, preimage_univ]
      _ < ⊤ := measure_lt_top _ _
  ext s hs
  change ν.map C s = ((μ.map simplexPoint).withDensity f) s
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top (ν.map C) _) (htop s) |>.mp
  let I : (Fin (m + 1) → ℝ) → ℂ := s.indicator 1
  have hI : Measurable I := measurable_const.indicator hs
  have h := sdModel_integral_simplex_collapseCopies copies 0 I hI
  have hunit (x : Fin (m + copies.length) → ℝ) :
      sdModelWeight (fun j => sdModelAppendCopies 0 0 copies j + 1) (simplexPoint x) = 1 := by
    simp [sdModelWeight, appendCopies_zero]
  simp only [hunit, Pi.zero_apply, zero_add, one_mul] at h
  have h₁ : ((∫ z, I z ∂ν.map C).re) = (ν.map C s).toReal := by
    change (∫ z, s.indicator (fun _ => (1 : ℂ)) z ∂ν.map C).re = _
    rw [integral_indicator_const _ hs, measureReal_def]
    simp
  have h₂ : (((μ.map simplexPoint).withDensity f) s).toReal =
      (∫ x, W (simplexPoint x) * I (simplexPoint x) ∂μ).re := by
    rw [← measureReal_def, ← integral_indicator_one hs, integral_withDensity_eq_integral_toReal_smul
      hf (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul]
    rw [integral_map (f := fun z => (f z).toReal * s.indicator 1 z) hZ.aemeasurable
      ((hf.ennreal_toReal.mul (measurable_const.indicator hs)).aestronglyMeasurable)]
    change _ = RCLike.re (∫ x, W (simplexPoint x) * I (simplexPoint x) ∂μ)
    rw [← integral_re]
    · refine integral_congr_ae ?_
      filter_upwards [hw] with x hx
      by_cases hsx : simplexPoint x ∈ s
      · simp [f, I, hsx, hx.1]
      · simp [I, hsx]
    · have hcont : Continuous fun x : Fin m → ℝ => W (simplexPoint x) :=
        hW.comp (continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint)
      have hi := hcont.continuousOn.integrableOn_compact (μ := volume)
        (QED.Integration.Feynman.isCompact_simplexSet m)
      refine hi.norm.mono' ((hW.measurable.comp hZ).mul (hI.comp hZ)).aestronglyMeasurable ?_
      exact Eventually.of_forall fun x => by
        by_cases hsx : simplexPoint x ∈ s <;> simp [I, hsx]
  rw [← h₁, h₂, integral_map hC.aemeasurable hI.aestronglyMeasurable]
  exact congrArg Complex.re h

/-- Joint absolute integrability is preserved when the simplex multiplicities are merged. -/
theorem sdModel_integrable_collapseCopies_iff {m : ℕ} {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite ν] (copies : List (Fin (m + 1)))
    (f : (Fin (m + 1) → ℝ) × Y → ℂ) (hf : Measurable f) :
    Integrable (fun q : (Fin (m + copies.length) → ℝ) × Y =>
      f (sdModelCollapseCopies copies (simplexPoint q.1), q.2))
      ((volume.restrict (simplexSet (m + copies.length))).prod ν) ↔
    Integrable (fun q : (Fin m → ℝ) × Y =>
      sdModelWeight (fun i => copies.count i + 1) (simplexPoint q.1) *
        f (simplexPoint q.1, q.2)) ((volume.restrict (simplexSet m)).prod ν) := by
  let μ : Measure (Fin m → ℝ) := volume.restrict (simplexSet m)
  let μ' : Measure (Fin (m + copies.length) → ℝ) :=
    volume.restrict (simplexSet (m + copies.length))
  let C := sdModelCollapseCopies copies ∘ simplexPoint
  let W := sdModelWeight (fun i => copies.count i + 1)
  let D (z : Fin (m + 1) → ℝ) := ENNReal.ofReal ‖W z‖
  let T (q : (Fin m → ℝ) × Y) := (simplexPoint q.1, q.2)
  have hZ {n : ℕ} : Measurable (simplexPoint : (Fin n → ℝ) → Fin (n + 1) → ℝ) :=
    (continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint).measurable
  have hC : Measurable C := (collapse_continuous copies).measurable.comp hZ
  have hT : Measurable T := (hZ.comp measurable_fst).prodMk measurable_snd
  have hW : Measurable W := by
    unfold W sdModelWeight
    exact Finset.measurable_prod _ fun i _ =>
      ((continuous_ofReal.measurable.comp (measurable_pi_apply i)).pow_const _).div_const _
  have hD : Measurable D := hW.norm.ennreal_ofReal
  let T' (q : (Fin (m + copies.length) → ℝ) × Y) := (C q.1, q.2)
  have hT' : Measurable T' := (hC.comp measurable_fst).prodMk measurable_snd
  have hmC : (μ'.map C).prod ν = (μ'.prod ν).map T' := by
    have he : Prod.map C id = T' := by funext q; cases q; rfl
    simpa only [Measure.map_id, he] using
      Measure.map_prod_map μ' ν hC measurable_id
  have hmT : (μ.map simplexPoint).prod ν = (μ.prod ν).map T := by
    have he : Prod.map simplexPoint id = T := by funext q; cases q; rfl
    simpa only [Measure.map_id, he] using
      Measure.map_prod_map μ ν hZ measurable_id
  have h₁ :
      Integrable (fun q : (Fin (m + copies.length) → ℝ) × Y => f (C q.1, q.2)) (μ'.prod ν) ↔
        Integrable f (((μ.map simplexPoint).withDensity D).prod ν) := by
    rw [← sdModel_map_collapseCopies copies, hmC]
    exact (integrable_map_measure hf.aestronglyMeasurable hT'.aemeasurable).symm
  let d (q : (Fin (m + 1) → ℝ) × Y) := D q.1
  let G (q : (Fin (m + 1) → ℝ) × Y) := (d q).toReal • f q
  have hd : Measurable d := hD.comp measurable_fst
  have hG : Measurable G := hd.ennreal_toReal.smul hf
  have h₂ : Integrable f (((μ.map simplexPoint).withDensity D).prod ν) ↔
      Integrable (G ∘ T) (μ.prod ν) := by
    rw [prod_withDensity_left hD]
    change Integrable f (((μ.map simplexPoint).prod ν).withDensity d) ↔ _
    rw [integrable_withDensity_iff_integrable_smul' hd
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    change Integrable G ((μ.map simplexPoint).prod ν) ↔ _
    rw [hmT]
    exact integrable_map_measure hG.aestronglyMeasurable hT.aemeasurable
  let B (q : (Fin m → ℝ) × Y) := W (simplexPoint q.1) * f (T q)
  have hB : Measurable B := ((hW.comp hZ).comp measurable_fst).mul (hf.comp hT)
  have h₃ : Integrable (G ∘ T) (μ.prod ν) ↔ Integrable B (μ.prod ν) := by
    rw [← integrable_norm_iff (hG.comp hT).aestronglyMeasurable,
      ← integrable_norm_iff hB.aestronglyMeasurable]
    have he (q : (Fin m → ℝ) × Y) : ‖(G ∘ T) q‖ = ‖B q‖ := by
      simp only [G, d, D, B, T, Function.comp_apply, ENNReal.toReal_ofReal (norm_nonneg _),
        norm_smul, norm_norm, norm_mul]
    simp only [he]
  exact h₁.trans (h₂.trans h₃)

end QED.ChainProof.SetDModel
