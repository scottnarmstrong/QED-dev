/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RealDim.Faces
public import QED.FourLoop.GroupV.WordGaussianSum
public import QED.FourLoop.GroupV.ValueTable
import QED.FourLoop.ProperTime.UniformBound
import QED.FourLoop.ProperTime.Envelope
import QED.FourLoop.GroupV.DensityRegularity

/-!
# The bound of the density from the limits at the faces

If the renormalized moments of a set vanish when photons become hard or soft at the same rate, then
the density of the set has an integrable bound that is the same in all dimensions of the band
(`isDominated_of_vanishesAtFaces`). So the integral converges without regulators.
-/

@[expose] public section

open QED QED.DimReg MeasureTheory Filter Topology Set
open QED.FourLoop.ProperTime QED.DimReg.DilVal
open scoped Classical

namespace QED.FourLoop.GroupV

open Word RealDim

noncomputable section

/-- Updating one ratio changes only its factor in a product over the ratios. -/
private theorem prod_update_eq (f : Photon → ℝ → ℝ) (r : Times) (i : Photon) (x : ℝ) :
    (∏ j, f j (Function.update r i x j)) = f i x * ∏ j ∈ Finset.univ.erase i, f j (r j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (Function.update r i x j))
    (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Varying one ratio of a chart rescales the photons of its group. -/
private theorem times_update (C : Chart) (r : Times) (i : Photon) (x : ℝ) :
    C.times (Function.update r i x) =
      rescaledTimes (decide (i ∈ C.hard)) (C.group i) x (C.times (Function.update r i 1)) := by
  funext j
  let f (k : Photon) (y : ℝ) := if j ∈ C.group k then if k ∈ C.hard then y else y⁻¹ else 1
  simp only [rescaledTimes, decide_eq_true_eq]
  change (∏ k, f k (Function.update r i x k)) ^ (2 : ℕ) =
    (if j ∈ C.group i then
      if i ∈ C.hard then (∏ k, f k (Function.update r i 1 k)) ^ (2 : ℕ) * x ^ 2
      else (∏ k, f k (Function.update r i 1 k)) ^ (2 : ℕ) / x ^ 2
      else (∏ k, f k (Function.update r i 1 k)) ^ (2 : ℕ))
  rw [prod_update_eq f r i x, prod_update_eq f r i 1]
  by_cases hj : j ∈ C.group i
  · by_cases hi : i ∈ C.hard
    · simp [f, hj, hi, mul_pow, mul_comm]
    · simp [f, hj, hi, mul_pow, div_eq_mul_inv, mul_comm]
  · simp [f, hj]

/-- Positive ratios give positive photon parameters. -/
private theorem times_mem_orth (C : Chart) {r : Times} (hr : r ∈ orth Photon) :
    C.times r ∈ orth Photon := by
  apply mem_orth.mpr
  intro j
  apply pow_pos
  apply Finset.prod_pos
  intro k _
  split_ifs
  · exact mem_orth.mp hr k
  · exact inv_pos.mpr (mem_orth.mp hr k)
  · exact zero_lt_one

/-- Vanishing at the hard and soft faces is vanishing at the faces of every chart. -/
theorem chart_vanishesAtFaces {W : WordValues} {c : Sides} {d : ℝ}
    (h : ∀ hard, VanishesAtFaces W c hard d) (C : Chart) :
    C.VanishesAtFaces (C.cleared d fun t => renormalizedMoment W d t c Finset.univ) := by
  intro r hr i
  have h1 : Function.update r i 1 ∈ orth Photon := by
    refine mem_orth.mpr fun j => ?_
    by_cases hj : j = i
    · simp [hj]
    · simpa [Function.update_of_ne hj] using mem_orth.mp hr.2 j
  refine (tendsto_cleared_div_pow_iff (hard := decide (i ∈ C.hard))
    (t := C.times (Function.update r i 1)) zero_lt_one zero_lt_one hr rfl
    decide_eq_true_iff.symm (fun τ _ => ?_) d _).mpr
      (h _ _ (times_mem_orth C h1) (C.group i) (C.nonempty i))
  rw [one_mul]
  exact times_update C r i τ

/-- The factor of the density is at most one in the band. -/
private theorem norm_normFactor_le_one {d : ℝ} (hd : d ∈ dimBand) :
    ‖(normFactor d : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, normFactor, Real.norm_of_nonneg (by positivity)]
  have h : (4 * Real.pi) ^ (4 * (2 - d / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith [hd.1])
  linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 24 * 256)).mpr
    (h.trans (by norm_num : (1 : ℝ) ≤ 1 * (24 * 256)))]

/-- The dimensions `4 - 2 ε` approach four within the band. -/
private theorem tendsto_dimension :
    Tendsto (fun ε : ℂ => (4 - 2 * ε).re) irrNearNeg (𝓝[dimBand] 4) := by
  unfold irrNearNeg
  refine tendsto_map'_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have h : Continuous (fun e : ℝ => (4 - 2 * (e : ℂ)).re) := by fun_prop
    simpa [Function.comp_def] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · have hnear : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), -(1 / 32 : ℝ) < e := Ioi_mem_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with e he hnear
    change e < 0 ∧ Irrational (4 - 2 * e) at he
    have hre : (4 - 2 * (e : ℂ)).re = 4 - 2 * e := by simp [Complex.sub_re, Complex.mul_re]
    simp only [Function.comp_apply, hre]
    exact ⟨by linarith [he.1], by linarith⟩

/-- **The density of a set has an integrable bound** if the renormalized moments of the set vanish
at the hard and soft faces in all dimensions of the band. -/
theorem isDominated_of_vanishesAtFaces {s : SetIndex}
    (h : ∀ c, IsInSet s c → ∀ d ∈ dimBand, ∀ hard, VanishesAtFaces wickWords c hard d) :
    IsDominated wickWords s := by
  have hsum (c : Sides) := isGaussianSum_renormalizedMoment c
  have hside (c : Sides) : ∃ M > 0, ∀ d ∈ dimBand, ∀ t ∈ orth Photon,
      ‖(if IsInSet s c then renormalizedMoment wickWords d t c Finset.univ else 0) /
        ((∏ i, t i : ℝ) : ℂ)‖ ≤ M * logEnvelope (1 / 16) t := by
    by_cases hc : IsInSet s c
    · simpa only [ite_eq_left hc] using (hsum c).exists_norm_div_le fun d hd C =>
        chart_vanishesAtFaces (h c hc d hd) C
    · refine ⟨1, zero_lt_one, fun d _ t ht => ?_⟩
      rw [ite_eq_right hc, zero_div, norm_zero, one_mul]
      exact Finset.prod_nonneg fun i _ =>
        div_nonneg (Real.exp_pos _).le (mem_orth.mp ht i).le
  choose M hM hb using hside
  have horth : ∀ᵐ t ∂volume.restrict (orth Photon), t ∈ orth Photon :=
    ae_restrict_mem measurableSet_orth
  refine ⟨⟨fun t => (∑ c, M c) * logEnvelope (1 / 16) t,
    (integrableOn_logEnvelope (by norm_num)).const_mul _, horth.mono fun t ht d hd => ?_⟩,
    fun d hd => aestronglyMeasurable_density (fun c _ => hsum c) hd, horth.mono fun t ht => ?_⟩
  · change _ ≤ (∑ c, M c) * logEnvelope (1 / 16) t
    rw [density, logDensity, mul_div_assoc, norm_mul, Finset.sum_div, Finset.sum_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_normFactor_le_one hd)).trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hb c d hd t ht))
  · have h4 : (4 : ℝ) ∈ dimBand := by constructor <;> norm_num
    exact ((continuousOn_density (fun c _ => hsum c) ht) 4 h4).tendsto.comp tendsto_dimension

end

end QED.FourLoop.GroupV

end
