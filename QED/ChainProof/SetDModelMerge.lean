/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamLimit
import QED.Integration.SimplexMerge
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Merging repeated lines in a Feynman simplex

The collapse of a pair of line parameters pushes the simplex measure forward
to the measure with density equal to the combined parameter.
-/

public section

open MeasureTheory Set Matrix Complex
open scoped ENNReal
open QED.Integration.TwoLoop (simplexPoint_last simplexPoint_castSucc)
open QED.Integration.Feynman
open QED.Integration.LoopParam
open QED.Integration.LoopWick (euclQuad wickArg)

namespace QED.ChainProof.SetDModel

/-- Add the last parameter to parameter `i` and discard the last slot. -/
@[expose] def sdModelMerge {m : ℕ} (i : Fin (m + 1)) (z : Fin (m + 2) → ℝ) :
    Fin (m + 1) → ℝ :=
  Function.update (Fin.init z) i (z i.castSucc + z (Fin.last (m + 1)))

private theorem merge_last_simplexPoint {m : ℕ} (x : Fin (m + 1) → ℝ) :
    sdModelMerge (Fin.last m) (simplexPoint x) = simplexPoint (Fin.init x) := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    simp only [sdModelMerge, Function.update_self, simplexPoint_last,
      simplexPoint_castSucc, Fin.sum_univ_castSucc, Fin.init]
    ring
  | cast j =>
    simp only [sdModelMerge, Function.update_of_ne (Fin.castSucc_ne_last j),
      Fin.init, simplexPoint_castSucc]

private theorem lintegral_Icc_pow_of_nonneg (d : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (∫⁻ t in Icc (0 : ℝ) b, ENNReal.ofReal (t ^ d)) =
      ENNReal.ofReal (b ^ (d + 1) / (d + 1 : ℝ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb, integral_pow]
    simp
  · exact (continuous_id.pow d).continuousOn.integrableOn_compact isCompact_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact pow_nonneg ht.1 _

private theorem map_init_restrict_simplex_pow (m d : ℕ) :
    Measure.map Fin.init
      ((volume.restrict (simplexSet (m + 1))).withDensity
        (fun x => ENNReal.ofReal (x (Fin.last m) ^ d))) =
      (volume.restrict (simplexSet m)).withDensity
        (fun y => ENNReal.ofReal (simplexPoint y (Fin.last m) ^ (d + 1) / (d + 1 : ℝ))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last m)
  have hsymm (q : ℝ × (Fin m → ℝ)) : e.symm q = Fin.snoc q.2 q.1 := by
    simp [e, Fin.snocEquiv]
  have hi : Measurable (Fin.init : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  ext s hs
  rw [Measure.map_apply hi hs, withDensity_apply _ (hi hs), withDensity_apply _ hs,
    Measure.restrict_restrict (hi hs)]
  have hpre : MeasurableSet (Fin.init ⁻¹' s ∩ simplexSet (m + 1)) :=
    (hi hs).inter (measurableSet_simplexSet _)
  rw [← lintegral_indicator hpre,
    ← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  let g : ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun q =>
    (Fin.init ⁻¹' s ∩ simplexSet (m + 1)).indicator
      (fun x => ENNReal.ofReal (x (Fin.last m) ^ d)) (e.symm q)
  have hg : Measurable g :=
    (((measurable_pi_apply _).pow_const _).ennreal_ofReal.indicator hpre).comp
      e.symm.measurable
  change (∫⁻ q, g q ∂volume.prod volume) = _
  rw [lintegral_prod_symm' g hg]
  have hf (y : Fin m → ℝ) :
      (∫⁻ t : ℝ, (Fin.init ⁻¹' s ∩ simplexSet (m + 1)).indicator
        (fun x => ENNReal.ofReal (x (Fin.last m) ^ d)) (e.symm (t, y))) =
        (s ∩ simplexSet m).indicator
          (fun y => ENNReal.ofReal (simplexPoint y (Fin.last m) ^ (d + 1) / (d + 1 : ℝ))) y := by
    have hmem (t : ℝ) :
        e.symm (t,y) ∈ Fin.init ⁻¹' s ∩ simplexSet (m + 1) ↔
          y ∈ s ∩ simplexSet m ∧ t ∈ Icc 0 (1 - ∑ i, y i) := by
      rw [hsymm]
      have hbase : y ∈ simplexSet m ↔ (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ 1 := by
        cases m with
        | zero =>
          rw [← snoc_smul_mem_simplexSet_iff (t := 1 / 2)
            (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) y, snoc_mem_simplexSet_iff]
          norm_num
        | succ m => exact QED.Integration.SimplexMerge.mem_simplexSet_iff_le (by omega) y
      simp only [mem_inter_iff, mem_preimage, Fin.init_snoc,
        snoc_mem_simplexSet_iff, hbase, mem_Icc]
      constructor
      · rintro ⟨hy, h1, h2, h3⟩
        exact ⟨⟨hy, h1, by linarith⟩, h2, by linarith⟩
      · rintro ⟨⟨hy, h1, _⟩, h2, h3⟩
        exact ⟨hy, h1, h2, by linarith⟩
    by_cases hy : y ∈ s ∩ simplexSet m
    · simp only [indicator_of_mem hy, simplexPoint_last]
      have hfun (t : ℝ) :
          (Fin.init ⁻¹' s ∩ simplexSet (m + 1)).indicator
            (fun x => ENNReal.ofReal (x (Fin.last m) ^ d)) (e.symm (t, y)) =
            (Icc 0 (1 - ∑ i, y i)).indicator (fun t => ENNReal.ofReal (t ^ d)) t := by
        by_cases ht : t ∈ Icc 0 (1 - ∑ i, y i)
        · rw [indicator_of_mem ((hmem t).mpr ⟨hy, ht⟩), indicator_of_mem ht,
            hsymm, Fin.snoc_last]
        · rw [indicator_of_notMem (fun h => ht ((hmem t).mp h).2), indicator_of_notMem ht]
      simp only [hfun, lintegral_indicator measurableSet_Icc]
      have hb : 0 ≤ simplexPoint y (Fin.last m) := (simplexPoint_mem_stdSimplex hy.2).1 _
      rw [simplexPoint_last] at hb
      exact lintegral_Icc_pow_of_nonneg d hb
    · have hnot (t : ℝ) : e.symm (t,y) ∉ Fin.init ⁻¹' s ∩ simplexSet (m + 1) :=
        fun ht => hy ((hmem t).mp ht).1
      simp only [indicator_of_notMem hy, indicator_of_notMem (hnot _), lintegral_zero]
  dsimp only [g]
  simp only [hf, lintegral_indicator (hs.inter (measurableSet_simplexSet m))]
  rw [Measure.restrict_restrict hs]

private theorem integral_merge_last_pow {m : ℕ} (d : ℕ) (f : (Fin (m + 1) → ℝ) → ℂ)
    (hf : Measurable f) :
    (∫ x in simplexSet (m + 1), (simplexPoint x (Fin.last m).castSucc : ℂ) ^ d *
      f (sdModelMerge (Fin.last m) (simplexPoint x))) =
      ∫ y in simplexSet m, (simplexPoint y (Fin.last m) : ℂ) ^ (d + 1) / (d + 1 : ℂ) *
        f (simplexPoint y) := by
  simp only [merge_last_simplexPoint, simplexPoint_castSucc]
  let μ := volume.restrict (simplexSet (m + 1))
  let w : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (x (Fin.last m) ^ d)
  let ν := volume.restrict (simplexSet m)
  let v : (Fin m → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (simplexPoint y (Fin.last m) ^ (d + 1) / (d + 1 : ℝ))
  have hi : Measurable (Fin.init : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hs : Continuous (simplexPoint : (Fin m → ℝ) → Fin (m + 1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  have hw : Measurable w := ((measurable_pi_apply _).pow_const _).ennreal_ofReal
  have hv : Measurable v := ((((measurable_pi_apply _).comp hs.measurable).pow_const
    (d + 1)).div_const (d + 1 : ℝ)).ennreal_ofReal
  calc
    _ = ∫ x, f (simplexPoint (Fin.init x)) ∂μ.withDensity w := by
      rw [integral_withDensity_eq_integral_toReal_smul hw (Filter.Eventually.of_forall
        fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_simplexSet (m + 1))] with x hx
      have hb : 0 ≤ x (Fin.last m) := (simplexPoint_castSucc x (Fin.last m)) ▸
        (simplexPoint_mem_stdSimplex hx).1 _
      rw [show (w x).toReal = x (Fin.last m) ^ d from ENNReal.toReal_ofReal (pow_nonneg hb _),
        Complex.real_smul, ofReal_pow]
    _ = ∫ y, f (simplexPoint y) ∂Measure.map Fin.init (μ.withDensity w) :=
      (integral_map hi.aemeasurable (hf.comp hs.measurable).aestronglyMeasurable).symm
    _ = _ := by
      rw [show Measure.map Fin.init (μ.withDensity w) = ν.withDensity v from
        map_init_restrict_simplex_pow m d,
        integral_withDensity_eq_integral_toReal_smul hv (Filter.Eventually.of_forall
          fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_simplexSet m)] with y hy
      have hb : 0 ≤ simplexPoint y (Fin.last m) := (simplexPoint_mem_stdSimplex hy).1 _
      rw [show (v y).toReal = _ from ENNReal.toReal_ofReal
        (div_nonneg (pow_nonneg hb _) (by positivity)), Complex.real_smul]
      push_cast
      rfl

private theorem merge_swap {m : ℕ} (i : Fin (m + 1)) (z : Fin (m + 2) → ℝ) :
    sdModelMerge (Fin.last m) (z ∘ Equiv.swap i.castSucc (Fin.last m).castSucc) ∘
        Equiv.swap i (Fin.last m) = sdModelMerge i z := by
  funext j
  simp only [Function.comp_apply, sdModelMerge]
  by_cases hj : j = i
  · subst j
    simp only [Equiv.swap_apply_left, Function.update_self, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
      (Fin.castSucc_ne_last _).symm]
  · rw [Function.update_of_ne hj, Function.update_of_ne]
    · simp only [Fin.init, Function.comp_apply]
      rw [Function.Injective.swap_apply (Fin.castSucc_injective _), Equiv.swap_apply_self]
    · intro h
      exact hj ((Equiv.swap i (Fin.last m)).injective (h.trans (Equiv.swap_apply_left _ _).symm))

/-- The measure identity for combining two parameters when one already carries a power. -/
theorem sdModel_integral_simplex_merge_pow {m : ℕ} (i : Fin (m + 1)) (d : ℕ)
    (f : (Fin (m + 1) → ℝ) → ℂ) (hf : Measurable f) :
    (∫ x in simplexSet (m + 1), (simplexPoint x i.castSucc : ℂ) ^ d *
      f (sdModelMerge i (simplexPoint x))) =
      ∫ y in simplexSet m, (simplexPoint y i : ℂ) ^ (d + 1) / (d + 1 : ℂ) *
        f (simplexPoint y) := by
  let σ := Equiv.swap i (Fin.last m)
  let τ := Equiv.swap i.castSucc (Fin.last m).castSucc
  let g : (Fin (m + 1) → ℝ) → ℂ := fun z => f (z ∘ σ)
  have hg : Measurable g := hf.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  calc
    _ = ∫ x in simplexSet (m + 1),
          ((simplexPoint x ∘ τ) (Fin.last m).castSucc : ℂ) ^ d *
            g (sdModelMerge (Fin.last m) (simplexPoint x ∘ τ)) := by
      simp only [g, σ, τ, merge_swap, Function.comp_apply, Equiv.swap_apply_right]
    _ = ∫ x in simplexSet (m + 1), (simplexPoint x (Fin.last m).castSucc : ℂ) ^ d *
          g (sdModelMerge (Fin.last m) (simplexPoint x)) :=
      QED.Integration.SimplexMerge.integral_simplex_comp_perm τ
        (fun z => (z (Fin.last m).castSucc : ℂ) ^ d * g (sdModelMerge (Fin.last m) z))
    _ = ∫ y in simplexSet m, (simplexPoint y (Fin.last m) : ℂ) ^ (d + 1) / (d + 1 : ℂ) *
          g (simplexPoint y) := integral_merge_last_pow d _ hg
    _ = _ := by
      symm
      simpa only [g, σ, Function.comp_apply, Equiv.swap_apply_right, Equiv.swap_apply_self,
        Function.comp_def] using
        (QED.Integration.SimplexMerge.integral_simplex_comp_perm σ
          (fun z => (z (Fin.last m) : ℂ) ^ (d + 1) / (d + 1 : ℂ) * g z))

/-- The measure identity for combining two parameters, with the combined parameter as density. -/
theorem sdModel_integral_simplex_merge {m : ℕ} (i : Fin (m + 1))
    (f : (Fin (m + 1) → ℝ) → ℂ) (hf : Measurable f) :
    (∫ x in simplexSet (m + 1), f (sdModelMerge i (simplexPoint x))) =
      ∫ y in simplexSet m, (simplexPoint y i : ℂ) * f (simplexPoint y) := by
  simpa only [pow_zero, one_mul, Nat.zero_add, pow_one, Nat.cast_zero, zero_add, div_one] using
    sdModel_integral_simplex_merge_pow i 0 f hf

/-- Merge a fresh parameter into a line that already carries its factorial weight. -/
theorem sdModel_integral_simplex_merge_factorials {m : ℕ} (i : Fin (m + 1))
    (d : Fin (m + 1) → ℕ) (f : (Fin (m + 1) → ℝ) → ℂ) (hf : Measurable f) :
    (∫ x in simplexSet (m + 1),
      (∏ j : Fin (m + 1), (simplexPoint x j.castSucc : ℂ) ^ d j / ((d j).factorial : ℂ)) *
        f (sdModelMerge i (simplexPoint x))) =
      ∫ y in simplexSet m,
        (∏ j : Fin (m + 1), (simplexPoint y j : ℂ) ^ Function.update d i (d i + 1) j /
          ((Function.update d i (d i + 1) j).factorial : ℂ)) * f (simplexPoint y) := by
  let g (z : Fin (m + 1) → ℝ) :=
    ((d i).factorial : ℂ)⁻¹ *
      (∏ j ∈ Finset.univ.erase i, (z j : ℂ) ^ d j / ((d j).factorial : ℂ)) * f z
  have hg : Measurable g := by
    refine (measurable_const.mul (Finset.measurable_prod _ fun j _ => ?_)).mul hf
    exact ((continuous_ofReal.measurable.comp (measurable_pi_apply j)).pow_const _).div_const _
  calc
    _ = ∫ x in simplexSet (m + 1), (simplexPoint x i.castSucc : ℂ) ^ d i *
        g (sdModelMerge i (simplexPoint x)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have he (j : Fin (m + 1)) (hj : j ∈ Finset.univ.erase i) :
          sdModelMerge i (simplexPoint x) j = simplexPoint x j.castSucc := by
        simp only [sdModelMerge, Function.update_of_ne (Finset.ne_of_mem_erase hj), Fin.init]
      unfold g
      conv_rhs => rw [Finset.prod_congr rfl fun j hj => by rw [he j hj]]
      ring
    _ = ∫ y in simplexSet m, (simplexPoint y i : ℂ) ^ (d i + 1) / (d i + 1 : ℂ) *
        g (simplexPoint y) := sdModel_integral_simplex_merge_pow i _ g hg
    _ = _ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have he (j : Fin (m + 1)) (hj : j ∈ Finset.univ.erase i) :
          Function.update d i (d i + 1) j = d j :=
        Function.update_of_ne (Finset.ne_of_mem_erase hj) ..
      unfold g
      conv_rhs => rw [Finset.prod_congr rfl fun j hj => by rw [he j hj]]
      simp only [Function.update_self, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        div_eq_mul_inv, mul_inv]
      ring

private theorem sum_repeat_parameter {m : ℕ} (i : Fin (m + 1)) (z : Fin (m + 2) → ℝ)
    (f : Fin (m + 1) → ℝ) :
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

/-- The translation used to complete the Wick-rotated square. -/
@[expose] noncomputable def sdModelBarycentricShift {L m : ℕ} (α : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (z : Fin (m + 1) → ℝ) : Fin L → Fin 4 → ℝ :=
  loopMomenta (energyShift α p z) (spatialShift α p z)

/-- The regulator-free Wick kernel in full barycentric coordinates, with the original power. -/
@[expose] noncomputable def sdModelBarycentricKernel {L m : ℕ}
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (n : ℕ)
    (z : Fin (m + 1) → ℝ) (ℓ : Fin L → Fin 4 → ℝ) : ℂ :=
  MvPolynomial.eval (fun j => wickArg ℓ j - (sdModelBarycentricShift α p z j.1 j.2 : ℂ)) P *
    (((euclQuad (symanzikMatrix α z) ℓ : ℂ) + (symanzikV α p M z : ℂ)) ^ n)⁻¹

/-- Joint measurability in barycentric and loop coordinates. -/
theorem sdModel_measurable_barycentricKernel {L m : ℕ}
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (n : ℕ) :
    Measurable (fun q : (Fin (m + 1) → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdModelBarycentricKernel α p M P n q.1 q.2) := by
  have hA : Continuous (symanzikMatrix α) := by
    refine continuous_matrix fun s t => ?_
    simp only [symanzikMatrix, of_apply]
    fun_prop
  have hInv : Measurable fun z => (symanzikMatrix α z)⁻¹ := by
    refine Matrix.measurable_iff.mpr fun s t => ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hA.matrix_det.measurable.inv.mul (hA.matrix_adjugate.matrix_elem s t).measurable
  have hS (s : Fin L) (μ : Fin 4) : Measurable fun z => sdModelBarycentricShift α p z s μ := by
    induction μ using Fin.cases with
    | zero =>
      simp only [sdModelBarycentricShift, loopMomenta, Fin.cons_zero, energyShift, mulVec,
        dotProduct, coefVec]
      exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)
    | succ μ =>
      simp only [sdModelBarycentricShift, loopMomenta, Fin.cons_succ, spatialShift, mulVec,
        dotProduct, coefVec]
      exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)
  have hV : Measurable (fun z => symanzikV α p M z) := by
    simp only [symanzikV, symanzikVector, QED.Integration.TwoLoop.minkowski_dot_eq]
    refine Measurable.sub (by fun_prop) (Finset.measurable_sum _ fun s _ =>
      Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul ?_)
    fun_prop
  have hQ : Continuous fun q : (Fin (m + 1) → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix α q.1) q.2 := by
    simp only [euclQuad, symanzikMatrix, of_apply]
    fun_prop
  have hW (j : Fin L × Fin 4) : Continuous fun ℓ => wickArg ℓ j := by
    by_cases hj : j.2 = 0 <;> simp only [wickArg, hj, ite_true, ite_false] <;> fun_prop
  unfold sdModelBarycentricKernel
  refine Measurable.mul ((MvPolynomial.continuous_eval P).measurable.comp ?_) ?_
  · refine measurable_pi_iff.mpr fun j => ?_
    exact ((hW j).measurable.comp measurable_snd).sub
      (continuous_ofReal.measurable.comp ((hS j.1 j.2).comp measurable_fst))
  · exact (((continuous_ofReal.measurable.comp hQ.measurable).add
      (continuous_ofReal.measurable.comp (hV.comp measurable_fst))).pow_const n).inv

/-- The full Wick kernel depends on a repeated line only through the sum of its parameters. -/
theorem sdModel_barycentricKernel_repeat {L m : ℕ} (i : Fin (m + 1))
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) (n : ℕ)
    (z : Fin (m + 2) → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    sdModelBarycentricKernel (Fin.snoc α (α i)) (Fin.snoc p (p i)) (Fin.snoc M (M i))
        P n z ℓ = sdModelBarycentricKernel α p M P n (sdModelMerge i z) ℓ := by
  let w := sdModelMerge i z
  let a : Fin (m + 2) → Fin L → ℝ := Fin.snoc α (α i)
  let b : Fin (m + 2) → Fin 4 → ℝ := Fin.snoc p (p i)
  let c : Fin (m + 2) → ℝ := Fin.snoc M (M i)
  have hsum (f : (Fin L → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ) :
      (∑ j, z j * f (a j) (b j) (c j)) = ∑ j, w j * f (α j) (p j) (M j) := by
    have he : ∀ j, f (a j) (b j) (c j) =
        Fin.snoc (α := fun _ => ℝ) (fun j => f (α j) (p j) (M j)) (f (α i) (p i) (M i)) j := by
      intro j
      induction j using Fin.lastCases <;> simp [a, b, c]
    simp only [he]
    exact sum_repeat_parameter i z _
  have hA : symanzikMatrix a z = symanzikMatrix α w := by
    ext s t
    simpa only [symanzikMatrix, of_apply, mul_assoc] using hsum (fun aj _ _ => aj s * aj t)
  have hB (s : Fin L) (μ : Fin 4) : symanzikVector a b z s μ = symanzikVector α p w s μ := by
    simpa only [symanzikVector, mul_assoc] using hsum (fun aj bj _ => aj s * bj μ)
  have hE (μ : Fin 4) : coefVec a z (fun j => b j μ) = coefVec α w (fun j => p j μ) := by
    funext s
    exact hB s μ
  have hS : sdModelBarycentricShift a b z = sdModelBarycentricShift α p w := by
    unfold sdModelBarycentricShift energyShift spatialShift
    simp only [hA, hE]
  have hV : symanzikV a b c z = symanzikV α p M w := by
    unfold symanzikV
    rw [hsum (fun _ pj mj => mj ^ 2 + QED.Minkowski.dot pj pj), hA]
    have hv (s : Fin L) : symanzikVector a b z s = symanzikVector α p w s :=
      funext (hB s)
    simp only [hv]
  change sdModelBarycentricKernel a b c P n z ℓ = sdModelBarycentricKernel α p M P n w ℓ
  rw [sdModelBarycentricKernel, sdModelBarycentricKernel, hS, hA, hV]

/-- Merging a duplicate line preserves the parametric value with the combined line weight. -/
theorem sdModel_pvL_merge {L m : ℕ} (i : Fin (m + 1))
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    pvL (Fin.snoc α (α i)) (Fin.snoc p (p i)) (Fin.snoc M (M i)) P =
      ((m + 1).factorial : ℂ) * ∫ x in simplexSet m,
        (simplexPoint x i : ℂ) * (I ^ L * ∫ ℓ, sdModelBarycentricKernel
          α p M P (m + 2) (simplexPoint x) ℓ) := by
  unfold pvL
  congr 1
  let f := fun z => I ^ L * ∫ ℓ, sdModelBarycentricKernel α p M P (m + 2) z ℓ
  have hInt : StronglyMeasurable (fun z => ∫ ℓ, sdModelBarycentricKernel α p M P (m + 2) z ℓ) :=
    (sdModel_measurable_barycentricKernel α p M P _).stronglyMeasurable.integral_prod_right'
  have hf : Measurable f := measurable_const.mul hInt.measurable
  rw [← sdModel_integral_simplex_merge i f hf]
  apply integral_congr_ae
  filter_upwards with x
  have hk (ℓ : Fin L → Fin 4 → ℝ) :
      euclNumeratorKernelLoopParam (Fin.snoc α (α i)) (Fin.snoc p (p i)) (Fin.snoc M (M i))
          P 0 x ℓ =
        sdModelBarycentricKernel (Fin.snoc α (α i)) (Fin.snoc p (p i)) (Fin.snoc M (M i))
          P (m + 2) (simplexPoint x) ℓ := by
    simp only [euclNumeratorKernelLoopParam, sdModelBarycentricKernel, sdModelBarycentricShift,
      loopParamShift, ofReal_zero, zero_mul, sub_zero]
  simp only [f, hk, sdModel_barycentricKernel_repeat]

end QED.ChainProof.SetDModel
