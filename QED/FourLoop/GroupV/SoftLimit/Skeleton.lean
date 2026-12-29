/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Strip
import Mathlib.MeasureTheory.Integral.Pi

/-!
# One skeleton integral

A word has a function for each of its lines (`LineAlgebra.skeletonIntegral`). The functions are
bounded like a line, in a strip that leaves room for the photons of the word. Then the integral over
the photons of `U` exists and is continuous in the momentum that flows through the word. Its size is
the square of the scale for each integrated photon, and for each line the inverse of the largest
scale over it. A difference in the momentum costs one more inverse scale. The constants depend on
the times and not on the scales.

* `LineAlgebra.norm_skeletonIntegral_le`: this statement.

The momentum of a line has a height that is at least one sixteenth of the largest scale over it
(`lineMomentum_bounds`). So each line has the inverse of this scale as a bound, and all aspects
together are at most the product of the aspects of the single photons. The Gaussian weights have all
moments, and this gives an integrable majorant.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section Momentum

variable {D : ℕ} [NeZero D]

/-- One real vector for each photon of `U`. -/
private abbrev LoopSample (D : ℕ) (U : Finset Photon) := U → Fin D → ℝ

/-- The momentum that flows through a word has a height, or it is zero. -/
private theorem height_nonneg {h : ℝ} {K : Momentum D} (hK : IsInStripOrZero h K) :
    0 ≤ height K := by
  rcases hK with rfl | hs
  · simp [height]
  · exact hs.1.le

private theorem one_le_aspect {K : Momentum D} (hK : 0 ≤ height K) : 1 ≤ aspect K := by
  unfold aspect
  linarith [div_nonneg (norm_nonneg K) hK]

private theorem height_add (K l : Momentum D) : height (K + l) = height K + height l := by
  simp [height, Pi.add_apply, Complex.add_im]

private theorem continuous_scaledMomentum (u : ℝ) : Continuous (scaledMomentum (D := D) u) := by
  apply continuous_pi
  intro j
  exact continuous_const.mul
    ((Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const)

/-- The vectors `y` for the photons of `U` and `x` for the others. -/
private def insertSample (x : MomentumSample D) (U : Finset Photon) (y : LoopSample D U)
    (i : Photon) : Fin D → ℝ :=
  if hi : i ∈ U then y ⟨i, hi⟩ else x i

private theorem continuous_photonFlow (u : Times) (x : MomentumSample D) (U : Finset Photon)
    (i : Photon) : Continuous (fun y : LoopSample D U => photonFlow u x U y i) := by
  change Continuous (fun y : LoopSample D U => scaledMomentum (u i) (insertSample x U y i))
  apply (continuous_scaledMomentum (u i)).comp
  by_cases hi : i ∈ U
  · simpa only [insertSample, dite_eq_left hi] using
      (continuous_apply (⟨i, hi⟩ : U) :
        Continuous (fun y : LoopSample D U => y ⟨i, hi⟩))
  · simpa only [insertSample, dite_eq_right hi] using
      (continuous_const : Continuous (fun _ : LoopSample D U => x i))

/-- The product of the aspects of the photons that are not integrated. -/
private def outerAspect (x : MomentumSample D) (v : List (Point 4)) (U : Finset Photon) : ℝ :=
  ∏ i ∈ outerPhotons v U, aspect (scaledMomentum 1 (x i))

/-- The product of the aspects of the integrated photons. -/
private def innerAspect {U : Finset Photon} (y : LoopSample D U) : ℝ :=
  ∏ i : U, aspect (scaledMomentum 1 (y i))

/-- The aspect of a photon is at least one. -/
private theorem one_le_photonAspect (z : Fin D → ℝ) : 1 ≤ aspect (scaledMomentum 1 z) :=
  one_le_aspect (height_add_scaledMomentum D 1 z zero_lt_one).2.1.1.le

private theorem one_le_outerAspect (x : MomentumSample D) (v : List (Point 4)) (U : Finset Photon) :
    1 ≤ outerAspect x v U :=
  Finset.one_le_prod₀ fun i _ => one_le_photonAspect (x i)

private theorem one_le_innerAspect {U : Finset Photon} (y : LoopSample D U) :
    1 ≤ innerAspect y :=
  Finset.one_le_prod₀ fun i _ => one_le_photonAspect (y i)

/-- A sum of photon momenta adds the heights, and its aspect is at most the product of the
aspects. -/
private theorem add_sum_scaledMomentum_bounds (u : Times) (hu : ∀ i, 0 < u i) (z : MomentumSample D)
    (s : Finset Photon) {h : ℝ} (hh : 0 ≤ h) {K : Momentum D} (hK : IsInStripOrZero h K) :
    IsInStripOrZero (h + ∑ i ∈ s, u i / 16) (K + ∑ i ∈ s, scaledMomentum (u i) (z i)) ∧
    height (K + ∑ i ∈ s, scaledMomentum (u i) (z i)) = height K + ∑ i ∈ s, u i / 16 ∧
    aspect (K + ∑ i ∈ s, scaledMomentum (u i) (z i)) ≤ aspect K *
      ∏ i ∈ s, aspect (scaledMomentum 1 (z i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using hK
  | @insert i s hi ih =>
    have hh' : 0 ≤ h + ∑ j ∈ s, u j / 16 :=
      add_nonneg hh (Finset.sum_nonneg fun j _ => div_nonneg (hu j).le (by norm_num))
    obtain ⟨_, _, hs, hheight, hasp⟩ :=
      (height_add_scaledMomentum D (u i) (z i) (hu i)).2.2.2 _ _ hh' ih.1
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    have kv : K + (scaledMomentum (u i) (z i) + ∑ j ∈ s, scaledMomentum (u j) (z j)) =
        (K + ∑ j ∈ s, scaledMomentum (u j) (z j)) + scaledMomentum (u i) (z i) := by abel
    rw [kv]
    refine ⟨Or.inr ⟨hs.1, ?_, hs.2.2⟩, ?_, ?_⟩
    · exact hs.2.1.trans_eq (by abel)
    · rw [hheight, ih.2.1]
      abel
    · calc
        _ ≤ aspect (K + ∑ j ∈ s, scaledMomentum (u j) (z j)) * aspect (scaledMomentum 1 (z i)) :=
          hasp
        _ ≤ (aspect K * ∏ j ∈ s, aspect (scaledMomentum 1 (z j))) *
          aspect (scaledMomentum 1 (z i)) :=
          mul_le_mul_of_nonneg_right ih.2.2 (zero_le_one.trans (one_le_photonAspect _))
        _ = _ := by ring

/-- A photon over a line is a photon of the word. -/
private theorem photonsOver_subset_wordPhotons (v : List (Point 4)) (e : ℕ) :
    photonsOver v e ⊆ wordPhotons v := by
  intro i hi
  have hc := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    List.mem_of_mem_take (List.count_pos_iff.mp (hc ▸ Nat.zero_lt_one))⟩

private theorem topScale_pos {u : Times} (hu : ∀ i, 0 < u i) {v : List (Point 4)} {e : ℕ}
    (hne : (photonsOver v e).Nonempty) : 0 < topScale u v e := by
  obtain ⟨i, hi⟩ := hne
  exact (hu i).trans_le ((Finset.le_fold_max (s := photonsOver v e) (f := u) (b := 0) (u i)).mpr
    (Or.inr ⟨i, hi, le_rfl⟩))

/-- The largest scale over a line is at most the sum of all scales over it. -/
private theorem topScale_le_sum {u : Times} (hu : ∀ i, 0 < u i) (v : List (Point 4)) (e : ℕ) :
    topScale u v e / 16 ≤ ∑ i ∈ photonsOver v e, u i / 16 := by
  let a : ℝ := ∑ i ∈ photonsOver v e, u i / 16
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
  apply (Finset.fold_max_le (s := photonsOver v e) (f := u) (b := 0) (a * 16)).mpr
  refine ⟨mul_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (hu i).le (by norm_num))
    (by norm_num), ?_⟩
  intro i hi
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mp
    (Finset.single_le_sum (fun j _ => div_nonneg (hu j).le (by norm_num)) hi :
      u i / 16 ≤ a)

/-- Each photon over a line is integrated or belongs to the outer photons. -/
private theorem prod_aspect_photonsOver_le (x : MomentumSample D) (v : List (Point 4))
    {U : Finset Photon} (y : LoopSample D U) (e : ℕ) :
    (∏ i ∈ photonsOver v e, aspect (scaledMomentum 1 (insertSample x U y i))) ≤
      outerAspect x v U * innerAspect y := by
  have hsub : photonsOver v e ⊆ outerPhotons v U ∪ U := by
    intro i hi
    by_cases hui : i ∈ U
    · exact Finset.mem_union_right _ hui
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨photonsOver_subset_wordPhotons v e hi,
        hui⟩)
  have hd : Disjoint (outerPhotons v U) U := Finset.sdiff_disjoint
  refine (Finset.prod_le_prod_of_subset_of_one_le₀ hsub
    (fun i _ => zero_le_one.trans (one_le_photonAspect _))
    (fun i _ _ => one_le_photonAspect _)).trans_eq ?_
  rw [Finset.prod_union hd, outerAspect, innerAspect]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [insertSample, dite_eq_right (Finset.mem_sdiff.mp hi).2]
  · rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro i _
    simp only [insertSample, dite_eq_left i.property]

/-- The momentum of the line `e`: `K` and the momenta of the photons over the line. -/
private def lineMomentum (u : Times) (x : MomentumSample D) (v : List (Point 4)) {U : Finset Photon}
    (y : LoopSample D U) (K : Momentum D) (e : ℕ) : Momentum D :=
  K + ∑ i ∈ photonsOver v e, photonFlow u x U y i

/-- A line with a photon over it has a height of at least one sixteenth of the largest scale, and it
stays in the strip with room for all photons of the word. -/
private theorem lineMomentum_bounds (u : Times) (hu : ∀ i, 0 < u i)
    (hu₁ : ∀ i, u i ≤ 1) (x : MomentumSample D) (v : List (Point 4)) {U : Finset Photon}
    (y : LoopSample D U) (e : ℕ) (hne : (photonsOver v e).Nonempty)
    {h : ℝ} (hh : 0 ≤ h) {K : Momentum D} (hK : IsInStripOrZero h K) :
    IsInStrip (h + (wordPhotons v).card / 16) (lineMomentum u x v y K e) ∧
    topScale u v e / 16 ≤ height (lineMomentum u x v y K e) ∧
    aspect (lineMomentum u x v y K e) ≤
      aspect K * (outerAspect x v U * innerAspect y) := by
  obtain ⟨hs, hheight, ha⟩ := add_sum_scaledMomentum_bounds u hu (insertSample x U y)
      (photonsOver v e) hh hK
  have hlow : topScale u v e / 16 ≤ height (lineMomentum u x v y K e) := by
    change topScale u v e / 16 ≤ height (K + ∑ i ∈ photonsOver v e, scaledMomentum (u i)
      (insertSample x U y i))
    rw [hheight]
    exact (topScale_le_sum hu v e).trans (le_add_of_nonneg_left (height_nonneg hK))
  have hpos := (div_pos (topScale_pos hu hne) (by norm_num : (0 : ℝ) < 16)).trans_le hlow
  refine ⟨?_, hlow, ha.trans (mul_le_mul_of_nonneg_left (prod_aspect_photonsOver_le x v y e)
    (zero_le_one.trans (one_le_aspect (height_nonneg hK))))⟩
  have hs' : IsInStripOrZero (h + ∑ i ∈ photonsOver v e, u i / 16) (lineMomentum u x v y K e) := hs
  rcases hs' with hzero | hstrip
  · simp [hzero, height] at hpos
  have hsum : (∑ i ∈ photonsOver v e, u i / 16) ≤ (wordPhotons v).card / 16 := calc
    _ ≤ ∑ _ ∈ photonsOver v e, (1 : ℝ) / 16 :=
      Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (hu₁ i) (by norm_num)
    _ = (photonsOver v e).card / 16 := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (photonsOver_subset_wordPhotons v e)) (by norm_num)
  exact ⟨hpos, hstrip.2.1.trans (add_le_add_right hsum h), hstrip.2.2⟩

end Momentum

section Matrices

variable {𝔅 : Type} [NormedRing 𝔅]

private theorem norm_mul_le_mul {a b : 𝔅} {p q : ℝ} (ha : ‖a‖ ≤ p) (hb : ‖b‖ ≤ q) :
    ‖a * b‖ ≤ p * q :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- Two ordered products and their difference, by a telescoping sum. The factors do not need to
commute. -/
private theorem norm_listProd_bounds {ι : Type} (l : List ι) (f g : ι → 𝔅)
    (w δ : ι → ℝ) {B : ℝ} (hunit : ‖(1 : 𝔅)‖ ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ w i) (hg : ∀ i, ‖g i‖ ≤ w i)
    (hd : ∀ i, ‖f i - g i‖ ≤ w i * δ i) :
    ‖(l.map f).prod‖ ≤ B * (l.map w).prod ∧
    ‖(l.map g).prod‖ ≤ B * (l.map w).prod ∧
    ‖(l.map f).prod - (l.map g).prod‖ ≤ B * (l.map w).prod * (l.map δ).sum := by
  induction l with
  | nil => simp [hunit]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨?_, ?_, ?_⟩
    · exact (norm_mul_le_mul (hf i) ih.1).trans_eq (by ring)
    · exact (norm_mul_le_mul (hg i) ih.2.1).trans_eq (by ring)
    · have heq : f i * (l.map f).prod - g i * (l.map g).prod =
          (f i - g i) * (l.map f).prod + g i * ((l.map f).prod - (l.map g).prod) := by
        rw [sub_mul, mul_sub]
        abel
      rw [heq]
      exact ((norm_add_le _ _).trans
        (add_le_add (norm_mul_le_mul (hd i) ih.1) (norm_mul_le_mul (hg i) ih.2.2))).trans_eq
        (by ring)

/-- The norm of the matrix at an outer photon, and one at the other points. -/
private def pointWeight (U : Finset Photon) (V : Photon → 𝔅) : Point 4 → ℝ
  | .photon i => if i ∈ U then 1 else ‖V i‖
  | _ => 1

/-- Each outer photon gives its norm exactly once. -/
private theorem prod_pointWeight (v : List (Point 4)) (U : Finset Photon) (V : Photon → 𝔅)
    (ho : ∀ i ∈ outerPhotons v U, v.count (.photon i) = 1) :
    (∏ i : Fin v.length, pointWeight U V (v.get i)) =
      ∏ i ∈ outerPhotons v U, ‖V i‖ := by
  rw [← List.prod_ofFn]
  change (List.ofFn (fun i : Fin v.length => pointWeight U V v[i.val])).prod = _
  rw [List.ofFn_getElem_eq_map, Finset.prod_list_map_count]
  have hsub : (outerPhotons v U).image Point.photon ⊆ v.toFinset := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  calc
    _ = ∏ p ∈ (outerPhotons v U).image Point.photon, pointWeight U V p ^ v.count p := by
      symm
      apply Finset.prod_subset hsub
      intro p hp hpi
      cases p with
      | photon i =>
        have hi : i ∈ U := by
          by_contra hui
          exact hpi (Finset.mem_image.mpr
            ⟨i, Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, List.mem_toFinset.mp hp⟩, hui⟩, rfl⟩)
        simp [pointWeight, hi]
      | external | unit | transfer => simp [pointWeight]
    _ = _ := by
      rw [Finset.prod_image (fun i _ j _ hij => Point.photon.inj hij)]
      apply Finset.prod_congr rfl
      intro i hi
      simp [pointWeight, (Finset.mem_sdiff.mp hi).2, ho i hi]

private theorem filter_lt_lineCount (v : List (Point 4)) :
    (Finset.range v.length).filter (· < lineCount v) = Finset.range (lineCount v) := by
  have h : lineCount v ≤ v.length := Nat.sub_le _ _
  ext e
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- A product over the lines as a product over the points of the word. -/
private theorem prod_lines (v : List (Point 4)) (f : ℕ → ℝ) :
    (∏ i : Fin v.length, if i.val < lineCount v then f i.val else 1) =
      ∏ e ∈ Finset.range (lineCount v), f e := by
  rw [Fin.prod_univ_eq_prod_range (fun e => if e < lineCount v then f e else 1) v.length,
    ← Finset.prod_filter, filter_lt_lineCount]

/-- A sum over the lines as a sum over the points of the word. -/
private theorem sum_lines (v : List (Point 4)) (f : ℕ → ℝ) :
    (∑ i : Fin v.length, if i.val < lineCount v then f i.val else 0) =
      ∑ e ∈ Finset.range (lineCount v), f e := by
  rw [Fin.sum_univ_eq_sum_range (fun e => if e < lineCount v then f e else 0) v.length,
    ← Finset.sum_filter, filter_lt_lineCount]

variable {D : ℕ}

/-- The matrix of a point: a gamma matrix for an integrated photon, `V` for an outer photon. -/
private def vertexMatrix (T : LineAlgebra D 𝔅) (U : Finset Photon) (V : Photon → 𝔅)
    (r : U → Fin D) : Point 4 → 𝔅
  | .photon i => if hi : i ∈ U then T.gamma (r ⟨i, hi⟩) else V i
  | _ => 1

/-- A bound of the matrices, with room for the numerical factors of the line bounds. -/
private def matrixConstant (T : LineAlgebra D 𝔅) : ℝ :=
  256 + ‖(1 : 𝔅)‖ + ∑ μ, ‖T.gamma μ‖

private theorem le_matrixConstant (T : LineAlgebra D 𝔅) : 256 ≤ matrixConstant T := by
  unfold matrixConstant
  linarith [norm_nonneg (1 : 𝔅), Finset.sum_nonneg (s := Finset.univ) fun μ _ =>
    norm_nonneg (T.gamma μ)]

private theorem norm_one_le_matrixConstant (T : LineAlgebra D 𝔅) :
    ‖(1 : 𝔅)‖ ≤ matrixConstant T := by
  unfold matrixConstant
  linarith [Finset.sum_nonneg (s := Finset.univ) fun μ _ => norm_nonneg (T.gamma μ)]

/-- The matrix of a point is bounded by the weight of the point. -/
private theorem norm_vertexMatrix_le (T : LineAlgebra D 𝔅) (U : Finset Photon) (V : Photon → 𝔅)
    (r : U → Fin D) (p : Point 4) :
    ‖vertexMatrix T U V r p‖ ≤ matrixConstant T * pointWeight U V p := by
  have hunit := norm_one_le_matrixConstant T
  have hB : 1 ≤ matrixConstant T := (by norm_num : (1 : ℝ) ≤ 256).trans
    (le_matrixConstant T)
  cases p with
  | photon i =>
    by_cases hi : i ∈ U
    · simp [vertexMatrix, pointWeight, hi]
      have hg : ‖T.gamma (r ⟨i, hi⟩)‖ ≤ ∑ μ, ‖T.gamma μ‖ :=
        Finset.single_le_sum (fun μ _ => norm_nonneg (T.gamma μ)) (Finset.mem_univ _)
      unfold matrixConstant
      linarith [norm_nonneg (1 : 𝔅)]
    · simpa [vertexMatrix, pointWeight, hi] using
        (le_mul_of_one_le_left (norm_nonneg (V i)) hB)
  | external | unit | transfer => simpa [vertexMatrix, pointWeight] using hunit

/-- The matrix of a word, and the difference for two families of lines. Nine points give at most 18
factors of the matrix constant, and one more factor bounds the norm of the unit. -/
private theorem norm_wordMatrix_bounds (T : LineAlgebra D 𝔅) (v : List (Point 4))
    (U : Finset Photon) (V : Photon → 𝔅) (r : U → Fin D) (hv : v.length ≤ 9)
    (ho : ∀ i ∈ outerPhotons v U, v.count (.photon i) = 1) (S S' : ℕ → 𝔅) (d δ : ℕ → ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 ≤ a) (hd : ∀ e < lineCount v, 0 ≤ d e) (hδ : ∀ e < lineCount v, 0 ≤ δ e)
    (hS : ∀ e < lineCount v, ‖S e‖ ≤ matrixConstant T * a ^ N * d e)
    (hS' : ∀ e < lineCount v, ‖S' e‖ ≤ matrixConstant T * a ^ N * d e)
    (hSS' : ∀ e < lineCount v, ‖S e - S' e‖ ≤ matrixConstant T * a ^ N * d e * δ e) :
    let B := matrixConstant T
    let G := vertexMatrix T U V r
    let cap := B ^ 19 * a ^ (N * 9) * (∏ i ∈ outerPhotons v U, ‖V i‖) *
      ∏ e ∈ Finset.range (lineCount v), d e
    ‖wordMatrix v S G‖ ≤ cap ∧
      ‖wordMatrix v S G - wordMatrix v S' G‖ ≤ cap * ∑ e ∈ Finset.range (lineCount v), δ e := by
  let B := matrixConstant T
  let G := vertexMatrix T U V r
  let b := B ^ 2 * a ^ N
  let factor (F : ℕ → 𝔅) (i : Fin v.length) :=
    (if i.val < lineCount v then F i.val else 1) * G (v.get i)
  let w (i : Fin v.length) :=
    b * ((if i.val < lineCount v then d i.val else 1) * pointWeight U V (v.get i))
  let rate (i : Fin v.length) := if i.val < lineCount v then δ i.val else 0
  have hB : 1 ≤ B := (by norm_num : (1 : ℝ) ≤ 256).trans (le_matrixConstant T)
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ ha)
  have hfactor (F : ℕ → 𝔅) (hF : ∀ e < lineCount v, ‖F e‖ ≤ B * a ^ N * d e)
      (i : Fin v.length) : ‖factor F i‖ ≤ w i := by
    have hline : ‖(if i.val < lineCount v then F i.val else (1 : 𝔅))‖ ≤
        B * a ^ N * (if i.val < lineCount v then d i.val else 1) := by
      by_cases hi : i.val < lineCount v
      · simpa only [ite_eq_left hi] using hF i hi
      · simpa only [ite_eq_right hi, mul_one] using
          (norm_one_le_matrixConstant T).trans
            (le_mul_of_one_le_right (zero_le_one.trans hB) (one_le_pow₀ ha : 1 ≤ a ^ N))
    exact (norm_mul_le_mul hline (norm_vertexMatrix_le T U V r (v.get i))).trans_eq (by
      dsimp only [b, w, B]
      ring)
  have hdiff (i : Fin v.length) : ‖factor S i - factor S' i‖ ≤ w i * rate i := by
    by_cases hi : i.val < lineCount v
    · simp only [factor, w, rate, ite_eq_left hi, ← sub_mul]
      exact (norm_mul_le_mul (hSS' i hi) (norm_vertexMatrix_le T U V r (v.get i))).trans_eq (by
        dsimp only [b, B]
        ring)
    · simp [factor, rate, hi]
  have hprod : (∏ i : Fin v.length, w i) =
      b ^ v.length * (∏ i ∈ outerPhotons v U, ‖V i‖) * ∏ e ∈ Finset.range (lineCount v), d e := by
    simp only [w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [prod_lines v d, prod_pointWeight v U V ho]
    ring
  have hscale : B * b ^ v.length ≤ B ^ 19 * a ^ (N * 9) := calc
    _ ≤ B * b ^ 9 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hv) (zero_le_one.trans hB)
    _ = _ := by dsimp only [b]; rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have hprod_bound : B * (∏ i : Fin v.length, w i) ≤
      B ^ 19 * a ^ (N * 9) * (∏ i ∈ outerPhotons v U, ‖V i‖) *
        ∏ e ∈ Finset.range (lineCount v), d e := calc
    _ = (B * b ^ v.length) * (∏ i ∈ outerPhotons v U, ‖V i‖) *
        ∏ e ∈ Finset.range (lineCount v), d e := by rw [hprod]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hscale (Finset.prod_nonneg fun i _ => norm_nonneg (V i)))
      (Finset.prod_nonneg fun e he => hd e (Finset.mem_range.mp he))
  obtain ⟨hfirst, _, hchange⟩ := norm_listProd_bounds (List.finRange v.length).reverse
    (factor S) (factor S') w rate (norm_one_le_matrixConstant T)
    (hfactor S hS) (hfactor S' hS') hdiff
  simp only [List.map_reverse, ← List.ofFn_eq_map] at hfirst hchange
  rw [List.prod_reverse (List.ofFn w), List.prod_ofFn] at hfirst
  rw [List.prod_reverse (List.ofFn w), List.prod_ofFn, List.sum_reverse, List.sum_ofFn,
    sum_lines v δ] at hchange
  exact ⟨hfirst.trans hprod_bound, hchange.trans (mul_le_mul_of_nonneg_right hprod_bound
    (Finset.sum_nonneg fun e he => hδ e (Finset.mem_range.mp he)))⟩

end Matrices

section Estimates

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]

/-- The bound of one line: its coefficient over the largest scale. -/
private def lineCoeff (u : Times) (v : List (Point 4)) (c : ℕ → ℝ) (e : ℕ) : ℝ :=
  c e / topScale u v e

/-- The product of the bounds of the lines. -/
private def lineProduct (u : Times) (v : List (Point 4)) (c : ℕ → ℝ) : ℝ :=
  ∏ e ∈ Finset.range (lineCount v), lineCoeff u v c e

/-- The sum of the inverse largest scales. It is the cost of a difference in the momentum. -/
private def rateSum (u : Times) (v : List (Point 4)) : ℝ :=
  ∑ e ∈ Finset.range (lineCount v), 1 / topScale u v e

/-- The squares of the scales of the integrated photons and the norms of the outer matrices. -/
private def photonWeight (u : Times) (v : List (Point 4)) (U : Finset Photon) (V : Photon → 𝔅) :
    ℝ :=
  (∏ i ∈ U, u i ^ 2) * ∏ i ∈ outerPhotons v U, ‖V i‖

omit [NormedAlgebra ℂ 𝔅] in
private theorem photonWeight_nonneg (u : Times) (v : List (Point 4)) (U : Finset Photon)
    (V : Photon → 𝔅) : 0 ≤ photonWeight u v U V :=
  mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg (u i))
    (Finset.prod_nonneg fun i _ => norm_nonneg (V i))

/-- A bound of the sums over the indices and of the matrices. -/
private def prefactor (T : LineAlgebra D 𝔅) : ℝ :=
  (D : ℝ) ^ 4 * matrixConstant T ^ 19

omit [NormedAlgebra ℂ 𝔅] in
private theorem prefactor_pos (T : LineAlgebra D 𝔅) : 0 < prefactor T := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hB := (by norm_num : (0 : ℝ) < 256).trans_le (le_matrixConstant T)
  exact mul_pos (pow_pos hD _) (pow_pos hB _)

/-- Each photon has an admissible scale and time. -/
private theorem isAdmissible_of_mem {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (i : Photon) : (⟨u i, t i⟩ : ScaledPhoton).IsAdmissible :=
  ⟨mem_orth.mp hu.2 i, (hu.1 i).2, mem_orth.mp ht i⟩

omit [NormedAlgebra ℂ 𝔅] in
/-- One line is bounded by its coefficient over the largest scale. -/
private theorem norm_line_le {F : Momentum D → 𝔅} {p : Momentum D} {h c q a B : ℝ} {N : ℕ}
    (hF : IsLineBounded F h (q / 16) c N) (hp : IsInStrip h p) (hheight : q / 16 ≤ height p)
    (hc : 0 ≤ c) (hq : 0 < q) (ha : aspect p ≤ a) (hB : 256 ≤ B) :
    ‖F p‖ ≤ B * a ^ N * (c / q) := by
  have hq' : 0 < q / 16 := div_pos hq (by norm_num)
  have hb : ‖F p‖ * (q / 16) ≤ c * a ^ N := calc
    _ ≤ ‖F p‖ * height p := mul_le_mul_of_nonneg_left hheight (norm_nonneg _)
    _ ≤ c * aspect p ^ N := hF.2 p hp hheight
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_aspect hp.1.le)) ha _) hc
  calc
    _ ≤ (c * a ^ N) / (q / 16) := (le_div_iff₀ hq').mpr hb
    _ = 16 * a ^ N * (c / q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((by norm_num : (16 : ℝ) ≤ 256).trans hB)
        (pow_nonneg ((zero_le_one.trans (one_le_aspect hp.1.le)).trans ha) _))
      (div_nonneg hc hq.le)

omit [NormedAlgebra ℂ 𝔅] in
/-- The difference of one line for two momenta costs a second inverse scale. -/
private theorem norm_line_sub_le {F : Momentum D → 𝔅} {p p' : Momentum D} {h c q a B : ℝ} {N : ℕ}
    (hF : IsLineLipschitz F h c N) (hp : IsInStrip h p) (hp' : IsInStrip h p')
    (hheight : q / 16 ≤ height p) (hheight' : q / 16 ≤ height p') (hc : 0 ≤ c) (hq : 0 < q)
    (ha : aspect p * aspect p' ≤ a) (hB : 256 ≤ B) :
    ‖F p - F p'‖ ≤ B * a ^ N * (c / q) * (‖p - p'‖ * (1 / q)) := by
  have hq' : 0 < q / 16 := div_pos hq (by norm_num)
  have hprod : 0 ≤ aspect p * aspect p' := mul_nonneg
    (zero_le_one.trans (one_le_aspect hp.1.le)) (zero_le_one.trans (one_le_aspect hp'.1.le))
  have hb : ‖F p - F p'‖ * ((q / 16) * (q / 16)) ≤ c * a ^ N * ‖p - p'‖ := calc
    _ ≤ ‖F p - F p'‖ * (height p * height p') :=
      mul_le_mul_of_nonneg_left (mul_le_mul hheight hheight' hq'.le hp.1.le) (norm_nonneg _)
    _ ≤ c * (aspect p * aspect p') ^ N * ‖p - p'‖ := hF p p' hp hp'
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprod ha _) hc) (norm_nonneg _)
  calc
    _ ≤ (c * a ^ N * ‖p - p'‖) / ((q / 16) * (q / 16)) :=
      (le_div_iff₀ (mul_pos hq' hq')).mpr hb
    _ = 256 * a ^ N * (c / q) * (‖p - p'‖ * (1 / q)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (pow_nonneg (hprod.trans ha) _))
        (div_nonneg hc hq.le))
      (mul_nonneg (norm_nonneg _) (div_nonneg zero_le_one hq.le))

omit [NormedAlgebra ℂ 𝔅] in
/-- There are at most `D ^ 4` values of the indices. -/
private theorem norm_sum_indices_le (U : Finset Photon) (F : (U → Fin D) → 𝔅) (m : ℝ)
    (hF : ∀ r, ‖F r‖ ≤ m) : ‖∑ r, F r‖ ≤ (D : ℝ) ^ 4 * m := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (hF (fun _ => 0))
  have hs : U.card ≤ 4 := by simpa using (Finset.card_le_univ U)
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  calc
    _ ≤ ∑ r, ‖F r‖ := norm_sum_le _ _
    _ ≤ ∑ _ : U → Fin D, m := Finset.sum_le_sum fun r _ => hF r
    _ = (D : ℝ) ^ U.card * m := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hs) hm

/-- The matrix of a word, summed over the indices of the integrated photons. -/
private def contractedMatrix (T : LineAlgebra D 𝔅) (v : List (Point 4)) (U : Finset Photon)
    (V : Photon → 𝔅) (S : ℕ → 𝔅) : 𝔅 :=
  ∑ r : U → Fin D, wordMatrix v S (vertexMatrix T U V r)

/-- Each integrated photon gives the square of its scale. -/
private theorem norm_prod_photonDensity {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    {U : Finset Photon} (y : LoopSample D U) :
    ‖∏ i : U, photonDensity ⟨u i, t i⟩ (y i)‖ =
      (∏ i ∈ U, u i ^ 2) * ∏ i : U, ‖photonDensity ⟨1, t i⟩ (y i)‖ := by
  rw [norm_prod]
  calc
    _ = ∏ i : U, u i ^ 2 * ‖photonDensity ⟨1, t i⟩ (y i)‖ := Finset.prod_congr rfl fun i _ =>
      (integrable_photonDensity_mul_aspect_pow D ⟨u i, t i⟩ (isAdmissible_of_mem ht hu i)).2.1 (y i)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_coe_sort U (fun i : Photon => u i ^ 2)]

/-- The summed matrix with the Gaussian weights, and its difference for two families of lines. -/
private theorem norm_contractedMatrix_bounds (T : LineAlgebra D 𝔅) {t u : Times}
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (v : List (Point 4)) {U : Finset Photon}
    (V : Photon → 𝔅) (y : LoopSample D U) (hv : v.length ≤ 9)
    (ho : ∀ i ∈ outerPhotons v U, v.count (.photon i) = 1) (S S' : ℕ → 𝔅) (d δ : ℕ → ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 ≤ a) (hd : ∀ e < lineCount v, 0 ≤ d e) (hδ : ∀ e < lineCount v, 0 ≤ δ e)
    (hS : ∀ e < lineCount v, ‖S e‖ ≤ matrixConstant T * a ^ N * d e)
    (hS' : ∀ e < lineCount v, ‖S' e‖ ≤ matrixConstant T * a ^ N * d e)
    (hSS' : ∀ e < lineCount v, ‖S e - S' e‖ ≤ matrixConstant T * a ^ N * d e * δ e) :
    let F := fun W => (∏ i : U, photonDensity ⟨u i, t i⟩ (y i)) • contractedMatrix T v U V W
    let cap := prefactor T * a ^ (N * 9) * photonWeight u v U V *
      (∏ e ∈ Finset.range (lineCount v), d e) * ∏ i : U, ‖photonDensity ⟨1, t i⟩ (y i)‖
    ‖F S‖ ≤ cap ∧ ‖F S - F S'‖ ≤ cap * ∑ e ∈ Finset.range (lineCount v), δ e := by
  let cap := matrixConstant T ^ 19 * a ^ (N * 9) * (∏ i ∈ outerPhotons v U, ‖V i‖) *
    ∏ e ∈ Finset.range (lineCount v), d e
  have hmat := fun r => norm_wordMatrix_bounds T v U V r hv ho S S' d δ N ha hd hδ hS hS' hSS'
  have hsum : ‖contractedMatrix T v U V S‖ ≤ (D : ℝ) ^ 4 * cap :=
    norm_sum_indices_le U _ cap (fun r => (hmat r).1)
  have hsub : ‖contractedMatrix T v U V S - contractedMatrix T v U V S'‖ ≤
      (D : ℝ) ^ 4 * (cap * ∑ e ∈ Finset.range (lineCount v), δ e) := by
    simp only [contractedMatrix, ← Finset.sum_sub_distrib]
    exact norm_sum_indices_le U _ _ (fun r => (hmat r).2)
  dsimp only
  rw [← smul_sub]
  simp only [norm_smul]
  refine ⟨(mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq ?_,
    (mul_le_mul_of_nonneg_left hsub (norm_nonneg _)).trans_eq ?_⟩
  all_goals
    rw [norm_prod_photonDensity ht hu y]
    unfold prefactor photonWeight cap
    ring

/-- The Gaussian weight of a photon with the scale one, times a power of its aspect. -/
private def photonMoment (t : ℝ) (n : ℕ) (z : Fin D → ℝ) : ℝ :=
  ‖photonDensity ⟨1, t⟩ z‖ * aspect (scaledMomentum 1 z) ^ n

/-- The product of the moments of all integrated photons: the integrable majorant. -/
private def majorant (t : Times) (n : ℕ) {U : Finset Photon} (y : LoopSample D U) : ℝ :=
  ∏ i : U, photonMoment (t i) n (y i)

private theorem majorant_eq (t : Times) (n : ℕ) {U : Finset Photon} (y : LoopSample D U) :
    majorant t n y = (∏ i : U, ‖photonDensity ⟨1, t i⟩ (y i)‖) * innerAspect y ^ n := by
  simp only [majorant, photonMoment, innerAspect, Finset.prod_mul_distrib, Finset.prod_pow]

end Estimates

section Kernels

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]
variable {t u : Times} {x : MomentumSample D} {v : List (Point 4)} {U : Finset Photon} {h : ℝ}
    {N : ℕ}
variable {L : ℕ → Momentum D → 𝔅} {c : ℕ → ℝ} {V : Photon → 𝔅}

/-- The aspect of the momentum `K`, times the aspects of the outer photons. -/
private def totalAspect (x : MomentumSample D) (v : List (Point 4)) (U : Finset Photon)
    (K : Momentum D) : ℝ :=
  aspect K * outerAspect x v U

private theorem one_le_totalAspect (x : MomentumSample D) (v : List (Point 4)) (U : Finset Photon)
    {K : Momentum D} (hK : IsInStripOrZero h K) : 1 ≤ totalAspect x v U K :=
  one_le_mul_of_one_le_of_one_le (one_le_aspect (height_nonneg hK))
    (one_le_outerAspect x v U)

private theorem lineCoeff_nonneg (hu : u ∈ unitScales)
    (hne : ∀ e < lineCount v, (photonsOver v e).Nonempty) (hc : ∀ e < lineCount v, 0 ≤ c e) :
    ∀ e < lineCount v, 0 ≤ lineCoeff u v c e :=
  fun e he => div_nonneg (hc e he) (topScale_pos (mem_orth.mp hu.2) (hne e he)).le

private theorem lineProduct_nonneg (hu : u ∈ unitScales)
    (hne : ∀ e < lineCount v, (photonsOver v e).Nonempty) (hc : ∀ e < lineCount v, 0 ≤ c e) :
    0 ≤ lineProduct u v c :=
  Finset.prod_nonneg fun e he => lineCoeff_nonneg hu hne hc e (Finset.mem_range.mp he)

private theorem rate_nonneg (hu : u ∈ unitScales)
    (hne : ∀ e < lineCount v, (photonsOver v e).Nonempty) :
    ∀ e < lineCount v, 0 ≤ 1 / topScale u v e :=
  fun e he => div_nonneg zero_le_one (topScale_pos (mem_orth.mp hu.2) (hne e he)).le

private theorem rateSum_nonneg (hu : u ∈ unitScales)
    (hne : ∀ e < lineCount v, (photonsOver v e).Nonempty) : 0 ≤ rateSum u v :=
  Finset.sum_nonneg fun e he => rate_nonneg hu hne e (Finset.mem_range.mp he)

/-- The integrand is at most the majorant times the claimed size. `R` is any common bound of the
aspects, for example on a neighborhood. -/
private theorem norm_skeletonIntegrand_le (T : LineAlgebra D 𝔅) (ht : t ∈ orth Photon)
    (hu : u ∈ unitScales) (hv : v.length ≤ 9) (ho : ∀ i ∈ outerPhotons v U, v.count (.photon i) = 1)
    (hne : ∀ e < lineCount v, (photonsOver v e).Nonempty) (hh : 0 ≤ h)
    (hb : ∀ e < lineCount v, 0 ≤ c e ∧ IsLineBounded (L e) (h + (wordPhotons v).card / 16)
      (topScale u v e / 16) (c e) N)
    {K : Momentum D} (hK : IsInStripOrZero h K) (y : LoopSample D U) {R : ℝ} (hR : 1 ≤ R)
    (ha : ∀ e < lineCount v, aspect (lineMomentum u x v y K e) ≤ R * innerAspect y) :
    ‖skeletonIntegrand T t u x U K v L V y‖ ≤
      prefactor T * R ^ (N * 9) * photonWeight u v U V *
        lineProduct u v c * majorant t (2 * (N * 9)) y := by
  let S e := L e (lineMomentum u x v y K e)
  let a := R * innerAspect y
  let d := lineCoeff u v c
  have ha₁ : 1 ≤ a := one_le_mul_of_one_le_of_one_le hR (one_le_innerAspect y)
  have hd := lineCoeff_nonneg hu hne (fun e he => (hb e he).1)
  have hS (e : ℕ) (he : e < lineCount v) : ‖S e‖ ≤ matrixConstant T * a ^ N * d e := by
    obtain ⟨hs, hl, _⟩ := lineMomentum_bounds u (mem_orth.mp hu.2) (fun i => (hu.1 i).2) x v y e
        (hne e he) hh hK
    exact norm_line_le (hb e he).2 hs hl (hb e he).1
      (topScale_pos (mem_orth.mp hu.2) (hne e he)) (ha e he) (le_matrixConstant T)
  have hbound := (norm_contractedMatrix_bounds T ht hu v V y hv ho S S d (fun _ => 0) N ha₁
    hd (fun _ _ => le_rfl) hS hS (by simp)).1
  change ‖skeletonIntegrand T t u x U K v L V y‖ ≤ _ at hbound
  have hmajorant : (∏ i : U, ‖photonDensity ⟨1, t i⟩ (y i)‖) * innerAspect y ^ (N * 9) ≤
      majorant t (2 * (N * 9)) y := by
    rw [majorant_eq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_innerAspect y) (by omega))
      (Finset.prod_nonneg fun i _ => norm_nonneg _)
  have hcoeff : 0 ≤ prefactor T * R ^ (N * 9) * photonWeight u v U V *
      lineProduct u v c :=
    mul_nonneg (mul_nonneg
      (mul_nonneg (prefactor_pos T).le (pow_nonneg (zero_le_one.trans hR) _))
      (photonWeight_nonneg u v U V))
      (lineProduct_nonneg hu hne (fun e he => (hb e he).1))
  refine hbound.trans (?_ : _ ≤ _)
  calc
    _ = (prefactor T * R ^ (N * 9) * photonWeight u v U V * lineProduct u v c) *
        ((∏ i : U, ‖photonDensity ⟨1, t i⟩ (y i)‖) * innerAspect y ^ (N * 9)) := by
      dsimp only [a, d, lineProduct]
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmajorant hcoeff

/-- The same majorant bounds the difference of the integrands for two momenta. -/
private theorem norm_skeletonIntegrand_sub_le (T : LineAlgebra D 𝔅) (ht : t ∈ orth Photon)
    (hu : u ∈ unitScales) (hv : v.length ≤ 9) (ho : ∀ i ∈ outerPhotons v U, v.count (.photon i) = 1)
    (hne : ∀ e < lineCount v, (photonsOver v e).Nonempty) (hh : 0 ≤ h)
    (hb : ∀ e < lineCount v, 0 ≤ c e ∧ IsLineBounded (L e) (h + (wordPhotons v).card / 16)
      (topScale u v e / 16) (c e) N)
    (hlip : ∀ e < lineCount v, IsLineLipschitz (L e) (h + (wordPhotons v).card / 16) (c e) N)
    {K K' : Momentum D} (hK : IsInStripOrZero h K) (hK' : IsInStripOrZero h K')
    (y : LoopSample D U) :
    ‖skeletonIntegrand T t u x U K v L V y - skeletonIntegrand T t u x U K' v L V y‖ ≤
      prefactor T * totalAspect x v U K ^ (N * 9) *
        totalAspect x v U K' ^ (N * 9) * photonWeight u v U V * ‖K - K'‖ *
        lineProduct u v c * rateSum u v * majorant t (2 * (N * 9)) y := by
  let W := innerAspect y
  let p J := totalAspect x v U J * W
  let a := p K * p K'
  let S J e := L e (lineMomentum u x v y J e)
  let d := lineCoeff u v c
  let δ e := ‖K - K'‖ * (1 / topScale u v e)
  have hp {J : Momentum D} (hJ : IsInStripOrZero h J) : 1 ≤ p J :=
    one_le_mul_of_one_le_of_one_le (one_le_totalAspect x v U hJ)
      (one_le_innerAspect y)
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le (hp hK) (hp hK')
  have hgeom {J : Momentum D} (hJ : IsInStripOrZero h J) (e : ℕ) (he : e < lineCount v) :
      IsInStrip (h + (wordPhotons v).card / 16) (lineMomentum u x v y J e) ∧
      topScale u v e / 16 ≤ height (lineMomentum u x v y J e) ∧
      aspect (lineMomentum u x v y J e) ≤ p J := by
    simpa only [p, W, totalAspect, mul_assoc] using
      lineMomentum_bounds u (mem_orth.mp hu.2) (fun i => (hu.1 i).2) x v y e (hne e he) hh hJ
  have hS {J : Momentum D} (hJ : IsInStripOrZero h J) (hj : p J ≤ a) (e : ℕ)
      (he : e < lineCount v) :
      ‖S J e‖ ≤ matrixConstant T * a ^ N * d e := by
    obtain ⟨hs, hl, ha⟩ := hgeom hJ e he
    exact norm_line_le (hb e he).2 hs hl (hb e he).1
      (topScale_pos (mem_orth.mp hu.2) (hne e he)) (ha.trans hj) (le_matrixConstant T)
  have hdiff (e : ℕ) (he : e < lineCount v) :
      ‖S K e - S K' e‖ ≤ matrixConstant T * a ^ N * d e * δ e := by
    obtain ⟨hs, hl, has⟩ := hgeom hK e he
    obtain ⟨hs', hl', has'⟩ := hgeom hK' e he
    have hpa : aspect (lineMomentum u x v y K e) * aspect (lineMomentum u x v y K' e) ≤ a :=
      mul_le_mul has has' (zero_le_one.trans (one_le_aspect hs'.1.le)) (zero_le_one.trans (hp hK))
    have heq : lineMomentum u x v y K e - lineMomentum u x v y K' e = K - K' := by
      simp only [lineMomentum, add_sub_add_right_eq_sub]
    simpa only [S, δ, d, lineCoeff, heq] using
      norm_line_sub_le (hlip e he) hs hs' hl hl' (hb e he).1
        (topScale_pos (mem_orth.mp hu.2) (hne e he)) hpa (le_matrixConstant T)
  have hbound := (norm_contractedMatrix_bounds T ht hu v V y hv ho (S K) (S K') d δ N ha
    (lineCoeff_nonneg hu hne (fun e he => (hb e he).1))
    (fun e he => mul_nonneg (norm_nonneg _) (rate_nonneg hu hne e he))
    (hS hK (le_mul_of_one_le_right (zero_le_one.trans (hp hK)) (hp hK')))
    (hS hK' (le_mul_of_one_le_left (zero_le_one.trans (hp hK')) (hp hK))) hdiff).2
  change ‖skeletonIntegrand T t u x U K v L V y - skeletonIntegrand T t u x U K' v L V y‖ ≤
    _ at hbound
  refine hbound.trans_eq ?_
  have hδ : (∑ e ∈ Finset.range (lineCount v), δ e) =
      ‖K - K'‖ * rateSum u v := by simp only [δ, rateSum, Finset.mul_sum]
  rw [hδ, majorant_eq]
  dsimp only [a, p, W, d, lineProduct]
  simp only [mul_pow, two_mul, pow_add]
  ring

/-- On a bounded set the aspects of the lines have a common bound, also near the momentum zero. -/
private theorem aspect_lineMomentum_le (hu : u ∈ unitScales)
    (hne : ∀ e < lineCount v, (photonsOver v e).Nonempty) (hh : 0 ≤ h)
    {K : Momentum D} (hK : IsInStripOrZero h K) {R : ℝ} (hR : ‖K‖ ≤ R)
    (y : LoopSample D U) (e : ℕ) (he : e < lineCount v) :
    aspect (lineMomentum u x v y K e) ≤
      ((1 + 16 * R * rateSum u v) * outerAspect x v U) * innerAspect y := by
  let l := lineMomentum u x v y (0 : Momentum D) e
  let W := outerAspect x v U * innerAspect y
  have hzero : aspect (0 : Momentum D) = 1 := by simp [aspect]
  have hd : lineMomentum u x v y K e = K + l := by simp [l, lineMomentum]
  obtain ⟨hs, hheight, hw⟩ :=
    lineMomentum_bounds u (mem_orth.mp hu.2) (fun i => (hu.1 i).2) x v y e (hne e he) hh
      (Or.inl rfl : IsInStripOrZero h (0 : Momentum D))
  rw [hzero, one_mul] at hw
  have hl : 0 < height l := hs.1
  have hR₀ := (norm_nonneg K).trans hR
  have hratio : R / height l ≤ 16 * R * rateSum u v := calc
    _ ≤ R / (topScale u v e / 16) := div_le_div_of_nonneg_left hR₀
      (div_pos (topScale_pos (mem_orth.mp hu.2) (hne e he)) (by norm_num)) hheight
    _ = (16 * R) * (1 / topScale u v e) := by
      field_simp [ne_of_gt (topScale_pos (mem_orth.mp hu.2) (hne e he))]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum
        (fun i hi => rate_nonneg hu hne i (Finset.mem_range.mp hi)) (Finset.mem_range.mpr he))
      (mul_nonneg (by norm_num) hR₀)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_outerAspect x v U)
    (one_le_innerAspect y)
  have hL : height l ≤ height (K + l) := by
    rw [height_add]
    exact le_add_of_nonneg_left (height_nonneg hK)
  calc
    _ = aspect (K + l) := congrArg aspect hd
    _ ≤ 1 + (R + ‖l‖) / height l := by
      unfold aspect
      exact add_le_add_right ((div_le_div_of_nonneg_left (norm_nonneg (K + l)) hl hL).trans
        (div_le_div_of_nonneg_right ((norm_add_le K l).trans (add_le_add_left hR ‖l‖)) hl.le)) 1
    _ = aspect l + R / height l := by rw [aspect, add_div]; ring
    _ ≤ W + 16 * R * rateSum u v := add_le_add hw hratio
    _ ≤ (1 + 16 * R * rateSum u v) * W := by
      rw [add_mul, one_mul]
      exact add_le_add_right (le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (by norm_num) hR₀) (rateSum_nonneg hu hne)) hW) W
    _ = _ := (mul_assoc _ _ _).symm

end Kernels

section Integration

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]
variable {t u : Times} {x : MomentumSample D} {v : List (Point 4)} {U : Finset Photon} {h : ℝ}
    {N : ℕ}
variable {L : ℕ → Momentum D → 𝔅} {c : ℕ → ℝ} {V : Photon → 𝔅}

omit [NormedAlgebra ℂ 𝔅] in
private theorem continuousOn_listProd {X ι : Type*} [TopologicalSpace X] {Z : Set X}
    (l : List ι) (F : ι → X → 𝔅) (hF : ∀ i, ContinuousOn (F i) Z) :
    ContinuousOn (fun z => (l.map fun i => F i z).prod) Z := by
  induction l with
  | nil => exact continuousOn_const
  | cons i l ih => exact (hF i).mul ih

/-- The integrand is continuous along continuous families of momenta. -/
private theorem continuousOn_skeletonIntegrand (T : LineAlgebra D 𝔅) (ht : t ∈ orth Photon)
    (hu : u ∈ unitScales) (hne : ∀ e < lineCount v, (photonsOver v e).Nonempty) (hh : 0 ≤ h)
    (hb : ∀ e < lineCount v, 0 ≤ c e ∧ IsLineBounded (L e) (h + (wordPhotons v).card / 16)
      (topScale u v e / 16) (c e) N)
    {X : Type*} [TopologicalSpace X] (Z : Set X) (K : X → Momentum D) (y : X → LoopSample D U)
    (hK : ContinuousOn K Z) (hy : ContinuousOn y Z) (hs : ∀ p ∈ Z, IsInStripOrZero h (K p)) :
    ContinuousOn (fun p => skeletonIntegrand T t u x U (K p) v L V (y p)) Z := by
  have hl (e : ℕ) (he : e < lineCount v) :
      ContinuousOn (fun p => L e (lineMomentum u x v (y p) (K p) e)) Z := by
    refine (hb e he).2.1.comp (hK.add (continuousOn_finsetSum _ fun i _ =>
      (continuous_photonFlow u x U i).comp_continuousOn hy)) ?_
    intro p hp
    exact (lineMomentum_bounds u (mem_orth.mp hu.2) (fun i => (hu.1 i).2) x v (y p) e (hne e he) hh
      (hs p hp)).1
  change ContinuousOn (fun p => (∏ i : U, photonDensity ⟨u i, t i⟩ (y p i)) •
    contractedMatrix T v U V (fun e => L e (lineMomentum u x v (y p) (K p) e))) Z
  apply ContinuousOn.smul
  · exact continuousOn_finsetProd _ fun i _ =>
      (integrable_photonDensity_mul_aspect_pow D ⟨u i, t i⟩
        (isAdmissible_of_mem ht hu i)).1.comp_continuousOn
        ((continuous_apply i).comp_continuousOn hy)
  · apply continuousOn_finsetSum
    intro r _
    let F (i : Fin v.length) (p : X) :=
      (if i.val < lineCount v then L i.val (lineMomentum u x v (y p) (K p) i.val) else 1) *
        vertexMatrix T U V r (v.get i)
    have hF (i : Fin v.length) : ContinuousOn (F i) Z := by
      by_cases hi : i.val < lineCount v
      · simp only [F, ite_eq_left hi]
        exact (hl i hi).mul (continuousOn_const :
          ContinuousOn (fun _ : X => vertexMatrix T U V r (v.get i)) Z)
      · simpa only [F, ite_eq_right hi] using
          (continuousOn_const :
            ContinuousOn (fun _ : X => (1 : 𝔅) * vertexMatrix T U V r (v.get i)) Z)
    simpa only [List.map_reverse, ← List.ofFn_eq_map, F, wordMatrix] using
      continuousOn_listProd (List.finRange v.length).reverse F hF

private theorem photonMoment_nonneg (s : ℝ) (n : ℕ) (z : Fin D → ℝ) :
    0 ≤ photonMoment s n z :=
  mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_photonAspect z)) n)

/-- The majorant is integrable, because each photon has all moments. -/
private theorem integrable_majorant (ht : t ∈ orth Photon) (n : ℕ) :
    Integrable (majorant (D := D) t n (U := U)) :=
  Integrable.fintype_prod fun i : U =>
    (integrable_photonDensity_mul_aspect_pow D ⟨1, t i⟩ ⟨zero_lt_one, le_rfl, mem_orth.mp ht i⟩).2.2
      n

/-- One plus the sum of the integrals of the moments of the four photons. -/
private def momentConstant (D : ℕ) [NeZero D] (t : Times) (n : ℕ) : ℝ :=
  1 + ∑ i : Photon, ∫ z : Fin D → ℝ, photonMoment (t i) n z

private theorem one_le_momentConstant (t : Times) (n : ℕ) :
    1 ≤ momentConstant D t n := by
  unfold momentConstant
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun z => photonMoment_nonneg (t i) n z)

/-- The integral of the majorant has one bound for all sets of integrated photons. -/
private theorem integral_majorant_le (t : Times) (n : ℕ) (U : Finset Photon) :
    (∫ y : LoopSample D U, majorant t n y) ≤ momentConstant D t n ^ 4 := by
  let m (i : Photon) := ∫ z : Fin D → ℝ, photonMoment (t i) n z
  have hm (i : Photon) : 0 ≤ m i := integral_nonneg fun z => photonMoment_nonneg (t i) n z
  have hc (i : Photon) : m i ≤ momentConstant D t n :=
    (Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hcard : U.card ≤ 4 := by simpa using (Finset.card_le_univ U)
  unfold majorant
  rw [integral_fintype_prod_volume_eq_prod (fun i : U => photonMoment (D := D) (t i) n)]
  calc
    _ ≤ ∏ _ : U, momentConstant D t n :=
      Finset.prod_le_prod₀ (fun i _ => hm i) (fun i _ => hc i)
    _ = momentConstant D t n ^ U.card := by simp
    _ ≤ _ := pow_le_pow_right₀ (one_le_momentConstant t n) hcard

/-- The integral is continuous in the momentum: the largest scales over the lines are positive, and
so the integrands near a momentum have a common majorant. -/
private theorem continuousOn_skeletonIntegral (T : LineAlgebra D 𝔅) (ht : t ∈ orth Photon)
    (hu : u ∈ unitScales) (hv : v.length ≤ 9) (ho : ∀ i ∈ outerPhotons v U, v.count (.photon i) = 1)
    (hne : ∀ e < lineCount v, (photonsOver v e).Nonempty) (hh : 0 ≤ h)
    (hb : ∀ e < lineCount v, 0 ≤ c e ∧ IsLineBounded (L e) (h + (wordPhotons v).card / 16)
      (topScale u v e / 16) (c e) N)
    (hmeas : ∀ K, IsInStripOrZero h K → AEStronglyMeasurable
      (skeletonIntegrand T t u x U K v L V) volume) :
    ContinuousOn (fun K => skeletonIntegral T t u x U K v L V) {K | IsInStripOrZero h K} := by
  intro K hK
  let R := ‖K‖ + 1
  let R' := (1 + 16 * R * rateSum u v) * outerAspect x v U
  let w := prefactor T * R' ^ (N * 9) * photonWeight u v U V * lineProduct u v c
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) hR) (rateSum_nonneg hu hne)))
    (one_le_outerAspect x v U)
  have hnear : {J : Momentum D | ‖J‖ < R} ∈ 𝓝 K :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by
      change ‖K‖ < ‖K‖ + 1
      exact lt_add_of_pos_right _ zero_lt_one)
  have hmajorant : Integrable (majorant (D := D) t (2 * (N * 9)) (U := U)) :=
    integrable_majorant ht _
  refine continuousWithinAt_of_dominated ?_ ?_ (hmajorant.const_mul w) (ae_of_all _ ?_)
  · filter_upwards [self_mem_nhdsWithin] with J hJ
    exact hmeas J hJ
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with J hJ hJR
    exact ae_of_all _ fun y =>
      norm_skeletonIntegrand_le T ht hu hv ho hne hh hb hJ y hR'
        (fun e he => aspect_lineMomentum_le hu hne hh hJ hJR.le y e he)
  · intro y
    exact (continuousOn_skeletonIntegrand (x := x) (V := V) T ht hu hne hh hb
      {J | IsInStripOrZero h J} id (fun _ => y) continuousOn_id continuousOn_const
        (fun _ hJ => hJ)) K hK

/-- A bound by a constant times an integrable function passes to the integral. -/
private theorem norm_integral_le_mul {X : Type*} [MeasureSpace X]
    {F : X → 𝔅} {w : X → ℝ} {B M : ℝ} (hw : Integrable w)
    (hM : (∫ y, w y) ≤ M) (hB : 0 ≤ B) (hF : ∀ y, ‖F y‖ ≤ B * w y) :
    ‖∫ y, F y‖ ≤ B * M := calc
  _ ≤ ∫ y, B * w y := norm_integral_le_of_norm_le (hw.const_mul B) (ae_of_all _ hF)
  _ = B * ∫ y, w y := integral_const_mul _ _
  _ ≤ _ := mul_le_mul_of_nonneg_left hM hB

/-- **One skeleton integral**: each integrated photon gives the square of its scale, each gap the
inverse of its largest scale. The strips of the line functions leave room for the photons of the
word. -/
theorem LineAlgebra.norm_skeletonIntegral_le (T : LineAlgebra D 𝔅) (t : Times)
    (ht : t ∈ orth Photon) (N : ℕ) : ∃ (C : ℝ) (N' : ℕ), 0 < C ∧ ∀ u ∈ unitScales,
    ∀ (x : MomentumSample D) (v : List (Point 4)) (U : Finset Photon), v.length ≤ 9 →
    (∀ i ∈ outerPhotons v U, v.count (.photon i) = 1) →
    (∀ e < lineCount v, (photonsOver v e).Nonempty) →
    ∀ (h : ℝ) (L : ℕ → Momentum D → 𝔅) (c : ℕ → ℝ) (V : Photon → 𝔅), 0 ≤ h →
    let names := Finset.univ.filter fun i => Point.photon i ∈ v
    (∀ e < lineCount v, 0 ≤ c e ∧
      IsLineBounded (L e) (h + (names.card : ℝ) / 16) (topScale u v e / 16) (c e) N) →
    let P := fun K : Momentum D =>
      (aspect K * ∏ i ∈ outerPhotons v U, aspect (scaledMomentum 1 (x i))) ^ N'
    let M := (∏ i ∈ U, u i ^ 2) * ∏ i ∈ outerPhotons v U, ‖V i‖
    ContinuousOn (fun K => skeletonIntegral T t u x U K v L V) {K | IsInStripOrZero h K} ∧
    ∀ K, IsInStripOrZero h K → Integrable (skeletonIntegrand T t u x U K v L V) ∧
      ‖skeletonIntegral T t u x U K v L V‖ ≤
        C * P K * M * ∏ e ∈ Finset.range (lineCount v), c e / topScale u v e ∧
      ((∀ e < lineCount v, IsLineLipschitz (L e) (h + (names.card : ℝ) / 16) (c e) N) →
        ∀ K', IsInStripOrZero h K' →
        ‖skeletonIntegral T t u x U K v L V - skeletonIntegral T t u x U K' v L V‖ ≤
          C * P K * P K' * M * ‖K - K'‖ *
            (∏ e ∈ Finset.range (lineCount v), c e / topScale u v e) *
            ∑ e ∈ Finset.range (lineCount v), 1 / topScale u v e) := by
  let n := N * 9
  let M₀ := momentConstant D t (2 * n) ^ 4
  let C := prefactor T * M₀
  have hM₀ : 0 < M₀ := pow_pos (zero_lt_one.trans_le (one_le_momentConstant t _)) _
  refine ⟨C, n, mul_pos (prefactor_pos T) hM₀, ?_⟩
  intro u hu x v U hv ho hne h L c V hh names hb
  let cap (K : Momentum D) := prefactor T * totalAspect x v U K ^ n *
    photonWeight u v U V * lineProduct u v c
  have hmajorant : Integrable (majorant (D := D) t (2 * n) (U := U)) :=
    integrable_majorant ht _
  have hmoment : (∫ y : LoopSample D U, majorant t (2 * n) y) ≤ M₀ :=
    integral_majorant_le t _ U
  have hmeas (K : Momentum D) (hK : IsInStripOrZero h K) :
      AEStronglyMeasurable (skeletonIntegrand T t u x U K v L V) volume :=
    (continuousOn_univ.mp (continuousOn_skeletonIntegrand (x := x) (V := V)
      T ht hu hne hh hb univ (fun _ => K) id continuousOn_const continuousOn_id
        (fun _ _ => hK))).aestronglyMeasurable
  have hpoint (K : Momentum D) (hK : IsInStripOrZero h K) (y : LoopSample D U) :
      ‖skeletonIntegrand T t u x U K v L V y‖ ≤ cap K * majorant t (2 * n) y :=
    norm_skeletonIntegrand_le T ht hu hv ho hne hh hb hK y (one_le_totalAspect x v U hK)
      (fun e he => by
        simpa only [totalAspect, mul_assoc] using
          (lineMomentum_bounds u (mem_orth.mp hu.2) (fun i => (hu.1 i).2) x v y e
            (hne e he) hh hK).2.2)
  have hi (K : Momentum D) (hK : IsInStripOrZero h K) :
      Integrable (skeletonIntegrand T t u x U K v L V) :=
    (hmajorant.const_mul (cap K)).mono' (hmeas K hK) (ae_of_all _ (hpoint K hK))
  have hgap : 0 ≤ lineProduct u v c :=
    lineProduct_nonneg hu hne (fun e he => (hb e he).1)
  have hweight := photonWeight_nonneg u v U V
  have hp (K : Momentum D) (hK : IsInStripOrZero h K) : 0 ≤ totalAspect x v U K ^ n :=
    pow_nonneg (zero_le_one.trans (one_le_totalAspect x v U hK)) _
  refine ⟨continuousOn_skeletonIntegral T ht hu hv ho hne hh hb hmeas, ?_⟩
  intro K hK
  refine ⟨hi K hK, ?_, ?_⟩
  · have hcap : 0 ≤ cap K :=
      mul_nonneg (mul_nonneg (mul_nonneg (prefactor_pos T).le (hp K hK)) hweight) hgap
    have hs := norm_integral_le_mul hmajorant hmoment hcap (hpoint K hK)
    change ‖skeletonIntegral T t u x U K v L V‖ ≤ C * totalAspect x v U K ^ n *
      photonWeight u v U V * lineProduct u v c
    exact hs.trans_eq (by dsimp only [cap, C]; ring)
  · intro hlip K' hK'
    let B := prefactor T * totalAspect x v U K ^ n * totalAspect x v U K' ^ n *
      photonWeight u v U V * ‖K - K'‖ * lineProduct u v c * rateSum u v
    have hB : 0 ≤ B := by
      dsimp only [B]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg (prefactor_pos T).le (hp K hK)) (hp K' hK')) hweight)
          (norm_nonneg _)) hgap)
        (rateSum_nonneg hu hne)
    have hs := norm_integral_le_mul hmajorant hmoment hB
      (fun y => norm_skeletonIntegrand_sub_le T ht hu hv ho hne hh hb hlip hK hK' y)
    rw [integral_sub (hi K hK) (hi K' hK')] at hs
    change ‖skeletonIntegral T t u x U K v L V - skeletonIntegral T t u x U K' v L V‖ ≤
      C * totalAspect x v U K ^ n * totalAspect x v U K' ^ n *
        photonWeight u v U V * ‖K - K'‖ * lineProduct u v c * rateSum u v
    exact hs.trans_eq (by dsimp only [B, C]; ring)

end Integration

end

end QED.FourLoop.GroupV.SoftLimit
