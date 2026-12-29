/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Layout
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Lower bound for the determinant

* `Layout.exp_cost_le_det`: the determinant is at least the product of the photon parameters times
  `exp (2 ∫ cost)`, where the cost counts, at each height, the short photons without a short
  direction of their own.
* `Layout.sum_abs_le_mismatch`: the logarithmic variables of the gaps are bounded by the integral of
  the mismatch between short gaps and short photons, and by the logarithms of the long gaps.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Set Submodule Matrix

namespace QED.FourLoop.ProperTime

noncomputable section

/-- The indicator of the positive heights below an endpoint. -/
private def heightStep (h : ℝ) : ℝ → ℝ :=
  (Ioo 0 h).indicator (fun _ => 1)

/-- Every height indicator is integrable, including those with nonpositive endpoint. -/
private theorem heightStep_integrable (h : ℝ) : Integrable (heightStep h) := by
  apply (integrable_indicator_iff measurableSet_Ioo).2
  exact integrableOn_const (by simp [Real.volume_Ioo])

/-- The length of the height interval is the positive part of its endpoint. -/
private theorem integral_heightStep (h : ℝ) :
    (∫ a in Ioi 0, heightStep h a) = max 0 h := by
  rw [heightStep, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  rw [inter_eq_left.mpr (Ioo_subset_Ioi_self : Ioo (0 : ℝ) h ⊆ Ioi 0)]
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo, sub_zero, max_comm]

/-- The height at which the active axes of a gap stop meeting the hard set. -/
private def gapHeight (L : Layout) (t : Times) (j : Fin L.gapCount) : ℝ :=
  -Real.log (min 1 (L.gapLength t j))

/-- The gap height is the largest of the active axis heights. -/
private theorem gapHeight_maximum (L : Layout) (t : Times) (ht : ∀ i, 0 < t i)
    (j : Fin L.gapCount) :
    (∃ i ∈ L.active j, gapHeight L t j = Layout.photonHeight t i) ∧
      (∀ i ∈ L.active j, Layout.photonHeight t i ≤ gapHeight L t j) := by
  obtain ⟨i, hi, he, hle⟩ := Layout.exists_gapLength_eq_sqrt t j
  have hmin : ∀ k ∈ L.active j, L.gapLength t j ≤ Real.sqrt (t k) :=
    fun k hk => he.le.trans (hle k hk)
  have hp : 0 < L.gapLength t j := he ▸ Real.sqrt_pos.2 (ht i)
  have hlog (r : ℝ) (hr : 0 < r) :
      -Real.log (min 1 (Real.sqrt r)) = max 0 (-Real.log r / 2) := by
    have hs := Real.sqrt_pos.2 hr
    by_cases h : Real.sqrt r ≤ 1
    · rw [min_eq_right h]
      have h₀ : Real.log (Real.sqrt r) ≤ 0 := Real.log_nonpos hs.le h
      rw [Real.log_sqrt hr.le] at h₀ ⊢
      rw [max_eq_right (by linarith)]
      ring
    · have h₀ := Real.log_nonneg (le_of_not_ge h : 1 ≤ Real.sqrt r)
      rw [Real.log_sqrt hr.le] at h₀
      rw [min_eq_left (le_of_not_ge h), Real.log_one, neg_zero, max_eq_left (by linarith)]
  refine ⟨⟨i, hi, ?_⟩, fun k hk => ?_⟩
  · rw [gapHeight, he, Layout.photonHeight, hlog (t i) (ht i)]
  · rw [Layout.photonHeight, ← hlog (t k) (ht k)]
    exact neg_le_neg (Real.log_le_log (lt_min zero_lt_one hp) (min_le_min_left 1 (hmin k hk)))

/-- Membership in the covered set is a height threshold for each gap. -/
private theorem mem_covered_height (L : Layout) (t : Times) (ht : ∀ i, 0 < t i)
    (j : Fin L.gapCount) (a : ℝ) :
    j ∈ L.coveredGaps (Layout.photonsAbove t a) ↔ a < gapHeight L t j := by
  obtain ⟨⟨i, hi, he⟩, hmax⟩ := gapHeight_maximum L t ht j
  simp only [Layout.coveredGaps, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.Nonempty, Finset.mem_inter, Layout.photonsAbove]
  exact ⟨fun ⟨k, hk, ha⟩ => ha.trans_le (hmax k hk), fun ha => ⟨i, hi, he ▸ ha⟩⟩

/-- The scaled fibre logarithm is the displacement from the gap height. -/
private theorem log_scaled_fibre (L : Layout) (t : Times) (ht : ∀ i, 0 < t i)
    (z : L.GapVars) (j : Fin L.gapCount) :
    Real.log (L.relTime t (L.gapTimes t z) j) / 2 = z j - gapHeight L t j := by
  obtain ⟨i, _, hi, _⟩ := Layout.exists_gapLength_eq_sqrt t j
  have hp : 0 < L.gapLength t j := hi ▸ Real.sqrt_pos.2 (ht i)
  have hm : 0 < min 1 (L.gapLength t j) := lt_min zero_lt_one hp
  have hM : max 1 (L.gapLength t j) ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  have hv : L.relTime t (L.gapTimes t z) j = (min 1 (L.gapLength t j)) ^ 2 * Real.exp (2 * z j) :=
      by
    unfold Layout.relTime Layout.gapTimes Layout.gapScale
    rw [mul_right_comm, mul_div_cancel_right₀ _ hM]
  rw [hv, Real.log_mul (pow_ne_zero _ hm.ne') (Real.exp_ne_zero _), Real.log_pow,
    Real.log_exp, gapHeight]
  push_cast
  ring

/-- Absolute difference of the two gap indicators at one height. -/
private def gapMismatch (x y : ℝ) (a : ℝ) : ℝ := |heightStep x a - heightStep y a|

/-- The mismatch is integrable because both height intervals have finite length. -/
private theorem gapMismatch_integrable (x y : ℝ) : Integrable (gapMismatch x y) :=
  ((heightStep_integrable x).sub (heightStep_integrable y)).abs

/-- The integral of a gap mismatch bounds the absolute difference of interval lengths. -/
private theorem height_diff_le_integral (x y : ℝ) :
    |max 0 x - max 0 y| ≤ ∫ a in Ioi 0, gapMismatch x y a := by
  rw [← integral_heightStep x, ← integral_heightStep y,
    ← integral_sub (heightStep_integrable x).integrableOn (heightStep_integrable y).integrableOn]
  exact abs_integral_le_integral_abs

/-- A finite sum of single-gap mismatches allows a measurable test for any mismatch. -/
private theorem integral_offScale (L : Layout) (t : Times) (ht : ∀ i, 0 < t i)
    (u : L.GapVars) :
    IntegrableOn (L.mismatch t u) (Ioi 0) ∧
      ∀ j, (∫ a in Ioi 0, gapMismatch (gapHeight L t j)
        (-Real.log (L.relTime t u j) / 2) a) ≤ ∫ a in Ioi 0, L.mismatch t u a := by
  classical
  let g (j : Fin L.gapCount) := gapMismatch (gapHeight L t j) (-Real.log (L.relTime t u j) / 2)
  have hg (j : Fin L.gapCount) : Integrable (g j) := gapMismatch_integrable _ _
  have hstep (j : Fin L.gapCount) (a : ℝ) (ha : 0 < a) :
      g j a = if (j ∈ L.gapsAbove t u a) ↔ (j ∈ L.coveredGaps (Layout.photonsAbove t a))
        then 0 else 1 := by
    simp only [mem_covered_height L t ht, Layout.gapsAbove, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hx : a < gapHeight L t j <;> by_cases hy : a < -Real.log (L.relTime t u j) / 2 <;>
      simp [g, gapMismatch, heightStep, ha, hx, hy, abs_of_nonpos]
  let bad : Set ℝ := ⋃ j, {a | g j a ≠ 0}
  have hmeas (h : ℝ) : Measurable (heightStep h) :=
    measurable_const.indicator measurableSet_Ioo
  have hbad : MeasurableSet bad := by
    refine MeasurableSet.iUnion fun j => ?_
    exact (((hmeas _).sub (hmeas _)).abs (measurableSet_singleton (0 : ℝ))).compl
  have hEq (a : ℝ) (ha : a ∈ Ioi 0) :
      L.mismatch t u a = bad.indicator (fun _ => 1) a := by
    have hs : a ∈ bad ↔ L.gapsAbove t u a ≠ L.coveredGaps (Layout.photonsAbove t a) := by
      simp only [bad, mem_iUnion, mem_ofPred_eq, hstep _ _ ha, ne_eq, ite_eq_left_iff,
        one_ne_zero, imp_false]
      rw [Finset.ext_iff]
      push Not
      rfl
    simp only [Layout.mismatch, Set.indicator, hs]
    split_ifs <;> simp_all
  have hdom (a : ℝ) (ha : a ∈ Ioi 0) :
      ‖bad.indicator (fun _ => (1 : ℝ)) a‖ ≤ ‖∑ j, g j a‖ := by
    have hnon (j : Fin L.gapCount) : 0 ≤ g j a := abs_nonneg _
    have hsum : 0 ≤ ∑ j, g j a := Finset.sum_nonneg fun j _ => hnon j
    rw [Real.norm_of_nonneg hsum]
    by_cases hb : a ∈ bad
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hb
      have hj₁ : g j a = 1 := by
        change g j a ≠ 0 at hj
        rw [hstep j a ha] at hj ⊢
        split_ifs at hj ⊢ <;> simp_all
      simpa [Set.indicator_of_mem hb, ← hj₁, abs_of_nonneg (hnon j)] using
        (Finset.single_le_sum (f := fun k => g k a) (fun k _ => hnon k) (Finset.mem_univ j))
    · simpa [Set.indicator_of_notMem hb] using hsum
  have hmodel : IntegrableOn (bad.indicator (fun _ => (1 : ℝ))) (Ioi 0) := by
    refine (integrable_finsetSum Finset.univ (fun j _ => (hg j).integrableOn)).mono
      ((measurable_const.indicator hbad).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi hdom)
  have hoff : IntegrableOn (L.mismatch t u) (Ioi 0) :=
    hmodel.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => (hEq a ha).symm)
  refine ⟨hoff, fun j => integral_mono_ae (hg j).integrableOn hoff ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_
  change g j a ≤ L.mismatch t u a
  rw [hstep j a ha, Layout.mismatch]
  by_cases he : L.gapsAbove t u a = L.coveredGaps (Layout.photonsAbove t a)
  · simp [he]
  · rw [ite_eq_right he]
    split_ifs <;> norm_num

/-- The displacement splits into the positive-height discrepancy and the excess above zero log. -/
private theorem displacement_eq (x b : ℝ) (hb : 0 ≤ b) :
    |x| = |max 0 b - max 0 (-(x - b))| + max 0 (x - b) := by
  rw [max_eq_right hb]
  by_cases h : 0 ≤ x - b
  · rw [max_eq_right h, max_eq_left (by linarith), sub_zero, abs_of_nonneg hb,
      abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_left (le_of_not_ge h), max_eq_right (by linarith), add_zero]
    congr 1
    ring

/-- Integrating the mismatch controls the total displacement of all the gaps. -/
theorem Layout.sum_abs_le_mismatch (L : Layout) {t : Times} (ht : t ∈ orth Photon)
    (z : L.GapVars) :
    (∑ j, |z j|) ≤ 9 * (∫ a in Ioi 0, L.mismatch t (L.gapTimes t z) a) +
      ∑ j, max 0 (Real.log (L.relTime t (L.gapTimes t z) j) / 2) := by
  have ht' := mem_orth.1 ht
  obtain ⟨_, hle⟩ := integral_offScale L t ht' (L.gapTimes t z)
  have hnon : 0 ≤ ∫ a in Ioi 0, L.mismatch t (L.gapTimes t z) a := by
    exact integral_nonneg (fun a => by unfold Layout.mismatch; split_ifs <;> norm_num)
  have hgap (j : Fin L.gapCount) :
      |z j| ≤ (∫ a in Ioi 0, L.mismatch t (L.gapTimes t z) a) +
        max 0 (Real.log (L.relTime t (L.gapTimes t z) j) / 2) := by
    have hlog := log_scaled_fibre L t ht' z j
    have hb : 0 ≤ gapHeight L t j := by
      obtain ⟨⟨i, _, hi⟩, _⟩ := gapHeight_maximum L t ht' j
      rw [hi]
      exact le_max_left _ _
    rw [displacement_eq (z j) _ hb, hlog]
    apply add_le_add_left
    have hneg : -Real.log (L.relTime t (L.gapTimes t z) j) / 2 = -(z j - gapHeight L t j) := by
      linarith
    rw [← hneg]
    exact (height_diff_le_integral _ _).trans (hle j)
  refine (Finset.sum_le_sum fun j _ => hgap j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : (L.gapCount : ℝ) ≤ 9 := by exact_mod_cast L.gapCount_le
  exact add_le_add_left (mul_le_mul_of_nonneg_right hm hnon) _

/-- Adding the identity to a positive semidefinite matrix gives determinant at least one. -/
private theorem one_le_det_one_add {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) : 1 ≤ (1 + C).det := by
  let U := hC.isHermitian.eigenvectorUnitary
  let D : Matrix n n ℝ := Matrix.diagonal hC.isHermitian.eigenvalues
  have hD : C = Unitary.conjStarAlgAut ℝ _ U D := by
    simpa [U, D, Function.comp_def] using hC.isHermitian.spectral_theorem
  have hsum : 1 + C = Unitary.conjStarAlgAut ℝ _ U (1 + D) := by
    rw [map_add, map_one, ← hD]
  rw [hsum, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
  calc
    1 = ∏ i : n, (1 : ℝ) := by simp
    _ ≤ ∏ i : n, (1 + hC.isHermitian.eigenvalues i) :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => by
        linarith [hC.eigenvalues_nonneg i])
    _ = ((U : Matrix n n ℝ)).det * (1 + D).det * (star ((U : Matrix n n ℝ))).det := by
      have hU : ((U : Matrix n n ℝ)).det * (star ((U : Matrix n n ℝ))).det = 1 := by
        rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
      have hdiag : 1 + D = Matrix.diagonal (fun i => 1 + hC.isHermitian.eigenvalues i) := by
        rw [← Matrix.diagonal_add, Matrix.diagonal_one]
      rw [mul_right_comm, hU, one_mul, hdiag, Matrix.det_diagonal]

/-- A positive semidefinite remainder only increases the determinant of an invertible Gram matrix.
-/
private theorem gram_det_le {n : Type*} [Fintype n] [DecidableEq n]
    (R C : Matrix n n ℝ) (hR : IsUnit R.det) (hC : C.PosSemidef) :
    R.det ^ 2 ≤ (R * Rᵀ + C).det := by
  let K := R⁻¹ * C * (R⁻¹)ᵀ
  have hK : K.PosSemidef := by
    simpa [K, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.mul_mul_conjTranspose_same R⁻¹
  have hRt : IsUnit Rᵀ.det := by simpa using hR
  have hFactor : R * (1 + K) * Rᵀ = R * Rᵀ + C := by
    have hc : R * K * Rᵀ = C := calc
      _ = (R * R⁻¹) * C * ((R⁻¹)ᵀ * Rᵀ) := by simp only [K, Matrix.mul_assoc]
      _ = C := by
        rw [Matrix.mul_nonsing_inv R hR, one_mul, Matrix.transpose_nonsing_inv,
          Matrix.nonsing_inv_mul _ hRt, mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, mul_one, hc]
  rw [← hFactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, ← sq]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_det_one_add hK)

/-- Integer entries make the square of a nonzero minor at least one. -/
private theorem integer_minor_sq {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (Z : Matrix n n ℤ)
    (hBZ : (Int.castRingHom ℝ).mapMatrix Z = B) (hB : B.det ≠ 0) :
    1 ≤ B.det ^ 2 := by
  rw [← hBZ, ← RingHom.map_det] at hB ⊢
  change (Z.det : ℝ) ≠ 0 at hB
  change 1 ≤ (Z.det : ℝ) ^ 2
  have hZ : Z.det ≠ 0 := by exact_mod_cast hB
  have h1 : (1 : ℤ) ≤ Z.det ^ 2 :=
    Int.add_one_le_of_lt (sq_pos_of_ne_zero hZ)
  exact_mod_cast h1

/-- The determinant of a weighted Gram sum dominates the weight product of an integer basis. -/
private theorem det_ge_basis_product {α n : Type*} [Fintype α] [Fintype n] [DecidableEq n]
    (v : α → n → ℝ) (w : α → ℝ) (hw : ∀ x, 0 < w x)
    (J : n ↪ α) (hJ : LinearIndependent ℝ (v ∘ J))
    (hInt : ∀ x i, ∃ z : ℤ, (z : ℝ) = v x i) :
    (∏ i, w (J i)) ≤ (∑ x, w x • vecMulVec (v x) (v x)).det := by
  classical
  let B : Matrix n n ℝ := Matrix.of (fun i j => v (J j) i)
  let D : Matrix n n ℝ := diagonal (fun i => Real.sqrt (w (J i)))
  let R := B * D
  let C := ∑ x ∈ Finset.univ.filter (fun x => x ∉ Set.range J), w x • vecMulVec (v x) (v x)
  have hB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1
    ((Matrix.linearIndependent_col_iff_isUnit (A := B)).1 hJ)
  have hD : 0 < D.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => Real.sqrt_pos.2 (hw (J i))
  have hR : IsUnit R.det := by
    rw [Matrix.det_mul]
    exact hB.mul (isUnit_iff_ne_zero.2 hD.ne')
  have hC : C.PosSemidef :=
    Matrix.posSemidef_sum _ fun x _ => by
      have hx : (vecMulVec (v x) (v x)).PosSemidef := by
        simpa using Matrix.posSemidef_vecMulVec_self_star (v x)
      exact hx.smul (hw x).le
  have hRR : R * Rᵀ = ∑ i, w (J i) • vecMulVec (v (J i)) (v (J i)) := by
    ext a b
    change (∑ i, (B * D) a i * (B * D) b i) = _
    simp only [D, Matrix.mul_diagonal, B, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination (v (J i) a * v (J i) b) * Real.sq_sqrt (hw (J i)).le
  have hSplit : R * Rᵀ + C = ∑ x, w x • vecMulVec (v x) (v x) := by
    simp only [hRR, C]
    rw [← Finset.sum_image (s := Finset.univ) (f := fun x => w x • vecMulVec (v x) (v x))
      J.injective.injOn]
    have hr : Finset.univ.image J = Finset.univ.filter fun x => x ∈ Set.range J := by
      ext x
      simp [Set.mem_range]
    rw [hr, Finset.sum_filter_add_sum_filter_not]
  choose Z hZ using hInt
  have hZB : (Int.castRingHom ℝ).mapMatrix (Matrix.of (fun i j => Z (J j) i)) = B := by
    ext i j
    exact hZ (J j) i
  calc
    (∏ i, w (J i)) = D.det ^ 2 := by
      rw [Matrix.det_diagonal, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (Real.sq_sqrt (hw (J i)).le).symm
    _ ≤ R.det ^ 2 := by
      rw [Matrix.det_mul, mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (integer_minor_sq B _ hZB (isUnit_iff_ne_zero.1 hB))
    _ ≤ _ := hSplit ▸ gram_det_le R C hR hC

/-- A greedy independent subset spans every lower sublevel of the original family. -/
private theorem greedy_sublevels {α V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : α → V) (h : α → ℝ) (S : Finset α) :
    ∃ B ⊆ S, LinearIndepOn ℝ v (B : Set α) ∧
      ∀ a, span ℝ (v '' ↑(B.filter fun x => h x ≤ a)) =
        span ℝ (v '' ↑(S.filter fun x => h x ≤ a)) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S h hS
      obtain ⟨B, hB, hli, hs⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
      have hBS : B ⊆ S := hB.trans (Finset.erase_subset _ _)
      by_cases hm : v x ∈ span ℝ (v '' (B : Set α))
      · refine ⟨B, hBS, hli, fun a => le_antisymm (span_mono (Set.image_mono ?_)) ?_⟩
        · exact Finset.coe_subset.mpr (Finset.filter_subset_filter _ hBS)
        · apply span_le.2
          rintro _ ⟨y, hy, rfl⟩
          have ⟨hyS, hya⟩ := Finset.mem_filter.1 hy
          by_cases hyx : y = x
          · subst y
            have hf : B.filter (fun z => h z ≤ a) = B :=
              Finset.filter_true_of_mem fun z hz => (hmax z (hBS hz)).trans hya
            rw [hf]
            exact hm
          · rw [hs]
            exact subset_span ⟨y, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hyx, hyS⟩, hya⟩, rfl⟩
      · have hin : insert x B ⊆ S := Finset.insert_subset hx hBS
        refine ⟨insert x B, hin, by simpa using hli.insert hm,
          fun a => le_antisymm (span_mono (Set.image_mono ?_)) ?_⟩
        · exact Finset.coe_subset.mpr (Finset.filter_subset_filter _ hin)
        · apply span_le.2
          rintro _ ⟨y, hy, rfl⟩
          have ⟨hyS, hya⟩ := Finset.mem_filter.1 hy
          by_cases hyx : y = x
          · subst y
            exact subset_span ⟨x, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hya⟩, rfl⟩
          · have hyspan : v y ∈ span ℝ (v '' ↑(B.filter fun z => h z ≤ a)) := by
              rw [hs]
              exact subset_span
                ⟨y, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hyx, hyS⟩, hya⟩, rfl⟩
            exact span_mono (Set.image_mono (Finset.coe_subset.mpr
              (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))) hyspan
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
      subst S
      exact ⟨∅, Finset.Subset.rfl, by simp, fun _ => rfl⟩

/-- The rank of a finite subfamily of independent vectors equals its cardinality. -/
private theorem finrank_indep_image {α V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : α → V) (B : Finset α) (hB : LinearIndepOn ℝ v (B : Set α)) :
    Module.finrank ℝ (span ℝ (v '' (B : Set α))) = B.card := by
  classical
  have hr : Set.range (fun i : (B : Set α) => v i) = v '' (B : Set α) := by
    ext y
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
  rw [← hr, finrank_span_eq_card hB]
  exact Fintype.card_coe B

/-- The slot heights use the untruncated axis logarithms and capped fibre weights. -/
private def slotHeight (L : Layout) (t : Times) (u : L.GapVars) : L.Slot → ℝ :=
  Sum.elim (fun i => -Real.log (t i) / 2) (fun j => max 0 (-Real.log (L.relTime t u j) / 2))

/-- All slots outside the hard and small sets are exactly the slots in the height sublevel. -/
private theorem slow_eq_sublevel (L : Layout) (t : Times) (u : L.GapVars) {a : ℝ} (ha : 0 < a) :
    L.slowSpan (Layout.photonsAbove t a) (L.gapsAbove t u a) =
      span ℝ (L.slotVec '' ↑(Finset.univ.filter fun x => slotHeight L t u x ≤ a)) := by
  unfold Layout.slowSpan
  congr 2
  ext x
  change (¬ L.IsFast (Layout.photonsAbove t a) (L.gapsAbove t u a) x) ↔
    x ∈ Finset.univ.filter (fun y => slotHeight L t u y ≤ a)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases x with
  | inl i =>
    change (¬ i ∈ Layout.photonsAbove t a) ↔ -Real.log (t i) / 2 ≤ a
    simp [Layout.photonsAbove, Layout.photonHeight, ha.le]
  | inr j =>
    change (¬ j ∈ L.gapsAbove t u a) ↔ max 0 (-Real.log (L.relTime t u j) / 2) ≤ a
    simp [Layout.gapsAbove, ha.le]

/-- The axis slots include the standard basis, so the entire slot family spans the space. -/
private theorem slot_span_top (L : Layout) : span ℝ (Set.range L.slotVec) = ⊤ := by
  apply (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℝ Photon)).2
  intro i
  exact subset_span ⟨Sum.inl i, by simp [Layout.slotVec, Layout.axis, Pi.basisFun_apply]⟩

/-- The greedy basis of the full slot family has four members. -/
private theorem greedy_slot_card (L : Layout) (h : L.Slot → ℝ) (B : Finset L.Slot)
    (hli : LinearIndepOn ℝ L.slotVec (B : Set L.Slot))
    (hs : ∀ a, span ℝ (L.slotVec '' ↑(B.filter fun x => h x ≤ a)) =
      span ℝ (L.slotVec '' ↑(Finset.univ.filter fun x => h x ≤ a))) : B.card = 4 := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset L.Slot) h
    ⟨Sum.inl 0, Finset.mem_univ _⟩
  have he := hs (h x)
  rw [Finset.filter_true_of_mem (fun y _ => hx y (Finset.mem_univ y)),
    Finset.filter_true_of_mem hx, Finset.coe_univ, Set.image_univ, slot_span_top] at he
  rw [← finrank_indep_image L.slotVec B hli, he, finrank_top, Module.finrank_pi_fintype]
  simp [Photon]

/-- Every negative height axis belongs to the greedy basis, since its sublevel contains only axes.
-/
private theorem neg_axis_mem (L : Layout) (t : Times) (u : L.GapVars) (B : Finset L.Slot)
    (hs : ∀ a, span ℝ (L.slotVec '' ↑(B.filter fun x => slotHeight L t u x ≤ a)) =
      span ℝ (L.slotVec '' ↑(Finset.univ.filter fun x => slotHeight L t u x ≤ a)))
    (i : Photon) (hi : slotHeight L t u (.inl i) < 0) : Sum.inl i ∈ B := by
  let a := slotHeight L t u (.inl i)
  let E : Set Photon := {k | Sum.inl k ∈ B}
  have hspan : L.slotVec (.inl i) ∈ span ℝ (L.slotVec '' ↑(B.filter fun x => slotHeight L t u x ≤
      a)) := by
    rw [hs]
    exact subset_span ⟨.inl i, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
  have hsub : L.slotVec '' ↑(B.filter fun x => slotHeight L t u x ≤ a) ⊆
      (Pi.basisFun ℝ Photon) '' E := by
    rintro _ ⟨x, hx, rfl⟩
    have ⟨hxB, hxa⟩ := Finset.mem_filter.1 hx
    cases x with
    | inl k => exact ⟨k, hxB, by simp [Layout.slotVec, Layout.axis, Pi.basisFun_apply]⟩
    | inr j => exact False.elim ((not_le_of_gt hi) ((le_max_left _ _).trans hxa))
  change i ∈ E
  apply (Pi.basisFun ℝ Photon).self_mem_span_image.1
  simpa only [Pi.basisFun_apply, Layout.axis, Layout.slotVec, Sum.elim_inl]
    using span_mono hsub hspan

/-- The number of selected slots above a positive height is the complementary rank. -/
private theorem dim_eq_count (L : Layout) (t : Times) (u : L.GapVars) (B : Finset L.Slot)
    (hli : LinearIndepOn ℝ L.slotVec (B : Set L.Slot)) (hc : B.card = 4)
    (hs : ∀ a, Submodule.span ℝ (L.slotVec '' ↑(B.filter fun x => slotHeight L t u x ≤ a)) =
      Submodule.span ℝ (L.slotVec '' ↑(Finset.univ.filter fun x => slotHeight L t u x ≤ a)))
    {a : ℝ} (ha : 0 < a) :
    L.fastDim (Layout.photonsAbove t a) (L.gapsAbove t u a) = (B.filter fun x =>
        a < slotHeight L t u x).card := by
  classical
  rw [Layout.fastDim, slow_eq_sublevel L t u ha, ← hs a, finrank_indep_image L.slotVec _
    (hli.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))), ← hc]
  have he := Finset.card_filter_add_card_filter_not (s := B) (p := fun x => slotHeight L t u x ≤ a)
  simp only [not_le] at he
  omega

/-- Casting a height count to the reals gives a finite sum of height indicators. -/
private theorem height_count {α : Type*} (S : Finset α) (h : α → ℝ) {a : ℝ} (ha : 0 < a) :
    ((S.filter fun x => a < h x).card : ℝ) = ∑ x ∈ S, heightStep (h x) a := by
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun x _ => by simp [heightStep, Set.indicator, ha]

/-- The integral of the cutoff cost is the difference of the two sums of positive heights. -/
private theorem integral_cost_eq (L : Layout) (t : Times) (u : L.GapVars) (B : Finset L.Slot)
    (hli : LinearIndepOn ℝ L.slotVec (B : Set L.Slot)) (hc : B.card = 4)
    (hs : ∀ a, Submodule.span ℝ (L.slotVec '' ↑(B.filter fun x => slotHeight L t u x ≤ a)) =
      Submodule.span ℝ (L.slotVec '' ↑(Finset.univ.filter fun x => slotHeight L t u x ≤ a))) :
    (∫ a in Ioi 0, L.cost t u a) =
      (∑ i, Layout.photonHeight t i) - ∑ x ∈ B, max 0 (slotHeight L t u x) := by
  have he (a : ℝ) (ha : a ∈ Ioi 0) :
      L.cost t u a = (∑ i, heightStep (Layout.photonHeight t i) a) -
        ∑ x ∈ B, heightStep (slotHeight L t u x) a := by
    rw [Layout.cost, dim_eq_count L t u B hli hc hs ha, height_count B _ ha,
      Layout.photonsAbove, height_count Finset.univ _ ha]
  have hInt {α : Type} (S : Finset α) (h : α → ℝ) :
      Integrable (fun a => ∑ x ∈ S, heightStep (h x) a) (volume.restrict (Ioi 0)) :=
    integrable_finsetSum S fun x _ => (heightStep_integrable (h x)).integrableOn
  have hsum {α : Type} (S : Finset α) (h : α → ℝ) :
      (∫ a in Ioi 0, ∑ x ∈ S, heightStep (h x) a) = ∑ x ∈ S, max 0 (h x) := by
    rw [integral_finsetSum S (f := fun x => heightStep (h x))
      (fun x _ => (heightStep_integrable (h x)).integrableOn)]
    simp only [integral_heightStep]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_sub (f := fun a => ∑ i, heightStep (Layout.photonHeight t i) a)
      (g := fun a => ∑ x ∈ B, heightStep (slotHeight L t u x) a)
      (hInt Finset.univ (Layout.photonHeight t)) (hInt B (slotHeight L t u)),
    hsum Finset.univ (Layout.photonHeight t), hsum B (slotHeight L t u)]
  simp only [Layout.photonHeight, max_eq_right (le_max_left (0 : ℝ) _)]

/-- Negative slot heights contribute only through the axes, all of which are retained if negative.
-/
private theorem sum_negative_heights (L : Layout) (t : Times) (u : L.GapVars) (B : Finset L.Slot)
    (hs : ∀ a, Submodule.span ℝ (L.slotVec '' ↑(B.filter fun x => slotHeight L t u x ≤ a)) =
      Submodule.span ℝ (L.slotVec '' ↑(Finset.univ.filter fun x => slotHeight L t u x ≤ a))) :
    (∑ x ∈ B, min 0 (slotHeight L t u x)) =
      ∑ i : Photon, min 0 (slotHeight L t u (.inl i)) := by
  classical
  rw [Finset.sum_subset (Finset.subset_univ B), Fintype.sum_sum_type]
  · simp [slotHeight]
  · intro x _ hx
    apply min_eq_left
    cases x with
    | inl i => exact le_of_not_gt fun hi => hx (neg_axis_mem L t u B hs i hi)
    | inr j => exact le_max_left _ _

/-- Combining the baseline axis product with the integrated cost gives the selected weight product.
-/
private theorem exp_cost_eq_basis_product (L : Layout) (t : Times) (ht : ∀ i, 0 < t i)
    (u : L.GapVars) (B : Finset L.Slot)
    (hli : LinearIndepOn ℝ L.slotVec (B : Set L.Slot)) (hc : B.card = 4)
    (hs : ∀ a, Submodule.span ℝ (L.slotVec '' ↑(B.filter fun x => slotHeight L t u x ≤ a)) =
      Submodule.span ℝ (L.slotVec '' ↑(Finset.univ.filter fun x => slotHeight L t u x ≤ a))) :
    (∏ i, t i) * Real.exp (2 * ∫ a in Ioi 0, L.cost t u a) =
      ∏ x ∈ B, Real.exp (-2 * slotHeight L t u x) := by
  have hprod : (∏ i, t i) = Real.exp (∑ i, Real.log (t i)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (ht i)).symm
  rw [hprod, ← Real.exp_add, ← Real.exp_sum, integral_cost_eq L t u B hli hc hs]
  congr 1
  have haxis : (∑ i, Real.log (t i)) + 2 * (∑ i, Layout.photonHeight t i) =
      -2 * ∑ i, min 0 (slotHeight L t u (.inl i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change Real.log (t i) + 2 * max 0 (-Real.log (t i) / 2) =
      -2 * min 0 (-Real.log (t i) / 2)
    linarith [min_add_max (0 : ℝ) (-Real.log (t i) / 2)]
  have hsplit : (∑ x ∈ B, min 0 (slotHeight L t u x)) +
      (∑ x ∈ B, max 0 (slotHeight L t u x)) = ∑ x ∈ B, slotHeight L t u x := by
    simp only [← Finset.sum_add_distrib, min_add_max, zero_add]
  rw [← Finset.mul_sum]
  linarith [sum_negative_heights L t u B hs]

/-- The slot weights dominate the exponentials used in the greedy calculation. -/
private theorem exp_height_le_weight (L : Layout) (t : Times) (ht : ∀ i, 0 < t i)
    (u : L.GapVars) (hu : ∀ j, 0 < u j) (x : L.Slot) :
    Real.exp (-2 * slotHeight L t u x) ≤ L.slotWeight t u x := by
  cases x with
  | inl i =>
    change Real.exp (-2 * (-Real.log (t i) / 2)) ≤ t i
    rw [show -2 * (-Real.log (t i) / 2) = Real.log (t i) by ring, Real.exp_log (ht i)]
  | inr j =>
    change Real.exp (-2 * max 0 (-Real.log (L.relTime t u j) / 2)) ≤ u j
    have hmax : 1 ≤ max 1 (L.gapLength t j) := le_max_left _ _
    have hv : 0 < L.relTime t u j := div_pos (hu j) (zero_lt_one.trans_le hmax)
    calc
      _ ≤ Real.exp (Real.log (L.relTime t u j)) := by
        apply Real.exp_le_exp.2
        linarith [le_max_right (0 : ℝ) (-Real.log (L.relTime t u j) / 2)]
      _ = L.relTime t u j := Real.exp_log hv
      _ ≤ u j := div_le_self (hu j).le hmax

/-- Every slot vector entry is an integer. -/
private theorem slot_int (L : Layout) (x : L.Slot) (i : Photon) :
    ∃ z : ℤ, (z : ℝ) = L.slotVec x i := by
  cases x with
  | inl k =>
    by_cases h : i = k
    · exact ⟨1, by simp [Layout.slotVec, Layout.axis, h]⟩
    · exact ⟨0, by simp [Layout.slotVec, Layout.axis, Pi.single_eq_of_ne h]⟩
  | inr j =>
    by_cases h : i ∈ L.active j
    · exact ⟨1, by simp [Layout.slotVec, Layout.gapVec, h]⟩
    · exact ⟨0, by simp [Layout.slotVec, Layout.gapVec, h]⟩

/-- **Lower bound for the determinant.** It follows from the greedy height basis and its integer
minor. -/
theorem Layout.exp_cost_le_det (L : Layout) {t : Times} (ht : t ∈ orth Photon)
    {u : L.GapVars} (hu : u ∈ orth (Fin L.gapCount)) :
    (∏ i, t i) * Real.exp (2 * ∫ a in Ioi 0, L.cost t u a) ≤ (L.gram t u).det := by
  classical
  have ht' := mem_orth.1 ht
  have hu' := mem_orth.1 hu
  obtain ⟨B, _, hli, hs⟩ :=
    greedy_sublevels L.slotVec (slotHeight L t u) Finset.univ
  have hc := greedy_slot_card L _ B hli hs
  let e : Photon ≃ ↥B := Fintype.equivOfCardEq (by simp [Fintype.card_coe, hc])
  let J : Photon ↪ L.Slot := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  have hJ : LinearIndependent ℝ (L.slotVec ∘ J) := hli.comp e e.injective
  have hImage : Finset.univ.image J = B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property,
      fun hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  have hpos (x : L.Slot) : 0 < L.slotWeight t u x := by
    cases x with
    | inl i => exact ht' i
    | inr j => exact hu' j
  rw [exp_cost_eq_basis_product L t ht' u B hli hc hs]
  calc
    _ ≤ ∏ x ∈ B, L.slotWeight t u x := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      fun x _ => exp_height_le_weight L t ht' u hu' x
    _ = ∏ i, L.slotWeight t u (J i) := by rw [← hImage, Finset.prod_image J.injective.injOn]
    _ ≤ (L.gram t u).det := det_ge_basis_product L.slotVec (L.slotWeight t u) hpos J hJ (slot_int L)

end

end QED.FourLoop.ProperTime

end
