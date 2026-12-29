/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Chart

/-!
# Photon and gap lengths in a chart

In a chart the logarithm of each photon parameter is a sum of the logarithms of the ratios whose
group contains it. The length of a gap is that of its shortest photon, so its logarithm is a sum
over the hard groups that meet the gap and the other groups that contain all its photons.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Set
open scoped Classical

namespace QED.FourLoop.ProperTime

noncomputable section

variable {L : Layout}

/-- The logarithm of a ratio, with the sign that makes it nonnegative. -/
def logRatio (r : Times) (i : Photon) : ℝ := -Real.log (r i)

/-- The ratios are positive. -/
theorem ratio_pos {r : Times} (hr : r ∈ positiveCube) (i : Photon) : 0 < r i :=
  hr.2 i (Set.mem_univ i)

/-- The logarithmic ratios are nonnegative. -/
theorem logRatio_nonneg {r : Times} (hr : r ∈ positiveCube) (i : Photon) :
    0 ≤ logRatio r i :=
  neg_nonneg.mpr (Real.log_nonpos (ratio_pos hr i).le (hr.1.2 i))

/-- The factor that the ratio `i` contributes to the length of the photon `j`. -/
private def chartFactor (C : Chart) (r : Times) (j i : Photon) : ℝ :=
  if j ∈ C.group i then if i ∈ C.hard then r i else (r i)⁻¹ else 1

/-- The factors of a chart are positive. -/
private theorem chartFactor_pos (C : Chart) {r : Times} (hr : r ∈ positiveCube) (j i : Photon) :
    0 < chartFactor C r j i := by
  unfold chartFactor
  split <;> try norm_num
  split
  · exact ratio_pos hr i
  · exact inv_pos.mpr (ratio_pos hr i)

/-- The parameters in a chart are positive. -/
theorem times_pos (C : Chart) {r : Times} (hr : r ∈ positiveCube) (j : Photon) :
    0 < C.times r j := by
  change 0 < (∏ i, chartFactor C r j i) ^ 2
  exact pow_pos (Finset.prod_pos fun i _ => chartFactor_pos C hr j i) _

/-- The hard ratios that scale the photon `j`. -/
def hardGroups (C : Chart) (j : Photon) : PhotonSet := C.hard.filter (j ∈ C.group ·)

/-- The other ratios that scale the photon `j`. -/
def softGroups (C : Chart) (j : Photon) : PhotonSet := C.hardᶜ.filter (j ∈ C.group ·)

/-- The sum of the logarithms of the hard ratios that scale a photon. -/
def axisHardLog (C : Chart) (r : Times) (j : Photon) : ℝ :=
  ∑ i ∈ hardGroups C j, logRatio r i

/-- The sum of the logarithms of the other ratios that scale a photon. -/
def axisSoftLog (C : Chart) (r : Times) (j : Photon) : ℝ :=
  ∑ i ∈ softGroups C j, logRatio r i

/-- The logarithm of a photon parameter in a chart. -/
theorem log_times (C : Chart) {r : Times} (hr : r ∈ positiveCube) (j : Photon) :
    Real.log (C.times r j) / 2 = axisSoftLog C r j - axisHardLog C r j := by
  change Real.log ((∏ i, chartFactor C r j i) ^ 2) / 2 = _
  rw [Real.log_pow, Real.log_prod fun i _ => (chartFactor_pos C hr j i).ne']
  push_cast
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have he (i : Photon) : Real.log (chartFactor C r j i) =
      (if i ∈ softGroups C j then logRatio r i else 0) -
      (if i ∈ hardGroups C j then logRatio r i else 0) := by
    by_cases h : i ∈ C.hard <;> by_cases hg : j ∈ C.group i <;>
      simp [chartFactor, hardGroups, softGroups, h, hg, logRatio, Real.log_inv]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp [axisHardLog, axisSoftLog]

/-- Opposite-side disjointness splits the positive and negative axis log lengths. -/
theorem chart_axis_logs (C : Chart) {r : Times} (hr : r ∈ positiveCube) (j : Photon) :
    Layout.photonHeight (C.times r) j = axisHardLog C r j ∧
    max 0 (Real.log (C.times r j) / 2) = axisSoftLog C r j := by
  have hs : 0 ≤ axisSoftLog C r j := Finset.sum_nonneg fun i _ => logRatio_nonneg hr i
  have hh : 0 ≤ axisHardLog C r j := Finset.sum_nonneg fun i _ => logRatio_nonneg hr i
  have hlog := log_times C hr j
  by_cases he : (hardGroups C j).Nonempty
  · obtain ⟨i, hi⟩ := he
    have hz : softGroups C j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hi' := Finset.mem_filter.mp hi
      have hk' := Finset.mem_filter.mp hk
      exact Finset.disjoint_left.mp (C.disjoint i hi'.1 k (Finset.mem_compl.mp hk'.1)) hi'.2 hk'.2
    have hs0 : axisSoftLog C r j = 0 := by simp [axisSoftLog, hz]
    rw [hs0, zero_sub] at hlog
    have hneg : -(Real.log (C.times r j)) / 2 = axisHardLog C r j := by linarith
    simp [Layout.photonHeight, hneg, hlog, hs0, max_eq_right hh, max_eq_left (neg_nonpos.mpr hh)]
  · have hz : hardGroups C j = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hh0 : axisHardLog C r j = 0 := by simp [axisHardLog, hz]
    rw [hh0, sub_zero] at hlog
    have hneg : -(Real.log (C.times r j)) / 2 = -axisSoftLog C r j := by linarith
    simp [Layout.photonHeight, hneg, hlog, hh0, max_eq_right hs, max_eq_left (neg_nonpos.mpr hs)]

/-- The length of a gap is positive. -/
theorem gapLength_pos {t : Times} (ht : ∀ i, 0 < t i) (j : Fin L.gapCount) :
    0 < L.gapLength t j := by
  obtain ⟨i, _, he, _⟩ := Layout.exists_gapLength_eq_sqrt t j
  rw [he]
  exact Real.sqrt_pos.mpr (ht i)

/-- The parameters of the gaps are positive. -/
theorem gapTimes_pos {t : Times} (ht : ∀ i, 0 < t i) (z : L.GapVars) (j : Fin L.gapCount) :
    0 < L.gapTimes t z j := by
  have hp := gapLength_pos ht j
  have hmin : 0 < min 1 (L.gapLength t j) := lt_min (by norm_num) hp
  have hmax : 0 < max 1 (L.gapLength t j) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact mul_pos (mul_pos (pow_pos hmin _) hmax) (Real.exp_pos _)

/-- A vector with positive entries lies in the positive orthant. -/
theorem mem_orth_pos {ι : Type*} {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    x ∈ orth ι := fun i _ => hx i

/-- The logarithm of `max 1 x`. -/
private theorem log_max_one {x : ℝ} (hx : 0 < x) :
    Real.log (max 1 x) = max 0 (Real.log x) := by
  by_cases h : 1 ≤ x
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
  · rw [max_eq_left (le_of_not_ge h), max_eq_left (Real.log_nonpos hx.le (le_of_not_ge h)),
        Real.log_one]

/-- The ratios, not hard, whose groups contain all photons over a gap. -/
def gapSoftGroups (L : Layout) (C : Chart) (j : Fin L.gapCount) : PhotonSet :=
  C.hardᶜ.filter fun i => L.active j ⊆ C.group i

/-- Nested soft groups have an active axis belonging precisely to those covering the gap. -/
theorem exists_softGroups_eq (C : Chart) (j : Fin L.gapCount) :
    ∃ k ∈ L.active j, softGroups C k = gapSoftGroups L C j := by
  let s := C.hardᶜ.filter fun i => ¬ L.active j ⊆ C.group i
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => (C.group i).card) hs
    have hi' := Finset.mem_filter.mp hi
    obtain ⟨k, hk, hki⟩ := Finset.not_subset.mp hi'.2
    refine ⟨k, hk, Finset.ext fun t => ?_⟩
    simp only [softGroups, gapSoftGroups, Finset.mem_filter, Finset.mem_compl]
    refine ⟨fun ⟨ht, hkt⟩ => ⟨ht, ?_⟩, fun ⟨ht, hsub⟩ => ⟨ht, hsub hk⟩⟩
    by_contra ht'
    have hts : t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ht, ht'⟩
    have hsub : C.group t ⊆ C.group i := by
      rcases C.nested t i (iff_of_false ht (Finset.mem_compl.mp hi'.1)) with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmax t hts)).ge
    exact hki (hsub hkt)
  · obtain ⟨k, hk⟩ := Layout.active_nonempty j
    refine ⟨k, hk, Finset.ext fun t => ?_⟩
    simp only [softGroups, gapSoftGroups, Finset.mem_filter]
    refine ⟨fun ⟨ht, _⟩ => ⟨ht, ?_⟩, fun ⟨ht, hsub⟩ => ⟨ht, hsub hk⟩⟩
    by_contra ht'
    exact hs ⟨t, Finset.mem_filter.mpr ⟨ht, ht'⟩⟩

/-- The positive log gap length has one term per soft group containing the active set. -/
theorem chart_gap_log (C : Chart) {r : Times} (hr : r ∈ positiveCube) (j : Fin L.gapCount) :
    Real.log (max 1 (L.gapLength (C.times r) j)) =
      ∑ i ∈ gapSoftGroups L C j, logRatio r i := by
  obtain ⟨k, hk, he, hm⟩ := Layout.exists_gapLength_eq_sqrt (C.times r) j
  obtain ⟨p, hp, hgroups⟩ := exists_softGroups_eq C j
  have hsub : gapSoftGroups L C j ⊆ softGroups C k := by
    intro i hi
    obtain ⟨hi, hmem⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, hmem hk⟩
  have hle : (∑ i ∈ gapSoftGroups L C j, logRatio r i) ≤ axisSoftLog C r k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => logRatio_nonneg hr i
  have hlog : max 0 (Real.log (C.times r k) / 2) ≤ max 0 (Real.log (C.times r p) / 2) := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr (times_pos C hr k)) (hm p hp)
    rw [Real.log_sqrt (times_pos C hr k).le, Real.log_sqrt (times_pos C hr p).le] at h
    exact max_le_max_left _ h
  rw [(chart_axis_logs C hr k).2, (chart_axis_logs C hr p).2] at hlog
  have hge : axisSoftLog C r k ≤ ∑ i ∈ gapSoftGroups L C j, logRatio r i := by
    simpa [axisSoftLog, hgroups] using hlog
  rw [log_max_one (gapLength_pos (times_pos C hr) j), he, Real.log_sqrt (times_pos C hr k).le,
    (chart_axis_logs C hr k).2]
  exact le_antisymm hge hle

/-- The hard ratios whose groups meet the photons over a gap. -/
def gapHardGroups (L : Layout) (C : Chart) (j : Fin L.gapCount) : PhotonSet :=
  C.hard.filter fun i => j ∈ L.coveredGaps (C.group i)

/-- A hard ratio that scales a photon over a gap belongs to the gap. -/
private theorem hardGroups_subset (C : Chart) {j : Fin L.gapCount} {k : Photon}
    (hk : k ∈ L.active j) : hardGroups C k ⊆ gapHardGroups L C j := by
  intro i hi
  obtain ⟨hh, hg⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hh, Layout.mem_coveredGaps_iff.mpr ⟨k, hk, hg⟩⟩

/-- An axis meeting the smallest hard group that covers the gap meets every such group. -/
theorem exists_hardGroups_eq (C : Chart) (j : Fin L.gapCount) :
    ∃ k ∈ L.active j, hardGroups C k = gapHardGroups L C j := by
  let s := gapHardGroups L C j
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun i => (C.group i).card) hs
    obtain ⟨hh, hg⟩ := Finset.mem_filter.mp hi
    obtain ⟨k, hk, hki⟩ := Layout.mem_coveredGaps_iff.mp hg
    refine ⟨k, hk, Finset.Subset.antisymm (hardGroups_subset C hk) ?_⟩
    intro t ht
    have hth := (Finset.mem_filter.mp ht).1
    have hsub : C.group i ⊆ C.group t := by
      rcases C.nested i t (iff_of_true hh hth) with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmin t ht)).ge
    exact Finset.mem_filter.mpr ⟨hth, hsub hki⟩
  · obtain ⟨k, hk⟩ := Layout.active_nonempty j
    exact ⟨k, hk, Finset.Subset.antisymm (hardGroups_subset C hk) (by
      change s ⊆ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact Finset.empty_subset _)⟩

/-- The negative log of the minimum photon length counts all hard groups meeting the gap. -/
theorem chart_gap_hard_log (C : Chart) {r : Times} (hr : r ∈ positiveCube) (j : Fin L.gapCount) :
    max 0 (-Real.log (L.gapLength (C.times r) j)) =
      ∑ i ∈ gapHardGroups L C j, logRatio r i := by
  obtain ⟨k, hk, he, hm⟩ := Layout.exists_gapLength_eq_sqrt (C.times r) j
  obtain ⟨p, hp, hgroups⟩ := exists_hardGroups_eq C j
  have hle : axisHardLog C r k ≤ ∑ i ∈ gapHardGroups L C j, logRatio r i :=
    Finset.sum_le_sum_of_subset_of_nonneg (hardGroups_subset C hk)
      fun i _ _ => logRatio_nonneg hr i
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr (times_pos C hr k)) (hm p hp)
  rw [Real.log_sqrt (times_pos C hr k).le, Real.log_sqrt (times_pos C hr p).le] at hlog
  have hge : Layout.photonHeight (C.times r) p ≤ Layout.photonHeight (C.times r) k := by
    simpa only [Layout.photonHeight, neg_div] using max_le_max_left 0 (neg_le_neg hlog)
  rw [(chart_axis_logs C hr p).1, (chart_axis_logs C hr k).1, axisHardLog, hgroups] at hge
  rw [he, Real.log_sqrt (times_pos C hr k).le, ← neg_div]
  change Layout.photonHeight (C.times r) k = _
  rw [(chart_axis_logs C hr k).1]
  exact le_antisymm hle hge

end

end QED.FourLoop.ProperTime

end
