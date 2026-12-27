/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.OneTermWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Term 0 of the tables vanishes at `s = 0`

For fixed `d` between `4 - 1 / 6` and `4` the integral of one term of a table is at most a multiple
of `√s` (`alone_small`). So the sums of the loops with two photons, and with one photon and one
mass insertion, restricted to term 0, tend to `0` for `s → 0` (`photonTwo_small`,
`photonOne_small`).
-/

public section

open MeasureTheory Set Filter Topology QED.ThreeLoopE.ThmR
open QED.ChainProof.SetEThree (posT measurableSet_posT)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

/-- **The integral of one term is small for small `s`.** -/
theorem alone_small {N : ℕ} {S : Data} {R : ℕ → Ray} (h : Fan.SetsOK N 1 6 1 34 S R)
    (hA : Alone N S R) (k : ℕ) {d : ℝ} (h1 : 4 - 1 / 6 < d) (h2 : d < 4) :
    Tendsto (tableInt N (only S k) d) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK, H⟩ := alone_bound h hA k h1 h2
  have hδ : 0 < (4 - d) / 68 := by linarith
  have hM : IntegrableOn (Fan.major ((4 - d) / 68) : (Fin N → ℝ) → ℝ) (posT N) :=
    Fan.major_integrable hδ
  have key : ∀ s, 0 < s → ‖tableInt N (only S k) d s‖ ≤
      (∫ α in posT N, K * Fan.major ((4 - d) / 68) α * (1 / 4)) * √s := by
    intro s hs
    have h3 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) (Ioc 0 s) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have h4 : ∫ u in Ioc 0 s, u ^ (-(1 / 2) : ℝ) = 2 * √s := by
      rw [← intervalIntegral.integral_of_le hs.le, integral_rpow (.inl (by norm_num)),
        Real.sqrt_eq_rpow, Real.zero_rpow (by norm_num)]
      norm_num
      ring
    rw [tableInt, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hM.const_mul K).mul_const _ |>.mul_const _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_posT N)] with α hα
    have hα : ∀ i, 0 < α i := hα
    have h5 : ∀ u ∈ Ioc 0 s, ‖slabDens (only S k) d (α, u)‖ ≤
        K * Fan.major ((4 - d) / 68) α * u ^ (-(1 / 2) : ℝ) := by
      intro u hu
      have hy : 0 < √u := Real.sqrt_pos.mpr hu.1
      refine (Complex.abs_re_le_norm _).trans ((H _ (Fan.point_pos hα hy)).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      rw [Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
      exact Fan.pMaj_point hδ.le hα hy
    have h6 : IntegrableOn (fun u => slabDens (only S k) d (α, u)) (Ioc 0 s) := by
      refine Integrable.mono' (h3.const_mul (K * Fan.major ((4 - d) / 68) α))
        ((slabDens_measurable _ _).comp measurable_prodMk_left).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using h5 u hu
    rw [Real.norm_eq_abs, pieceAt_eq _ d hs]
    refine (weight_le hs le_rfl h6).trans ?_
    have h7 : ∫ u in Ioc 0 s, |slabDens (only S k) d (α, u)| ≤
        ∫ u in Ioc 0 s, K * Fan.major ((4 - d) / 68) α * u ^ (-(1 / 2) : ℝ) :=
      setIntegral_mono_on h6.abs (h3.const_mul _) measurableSet_Ioc h5
    rw [integral_const_mul, h4] at h7
    linarith
  refine squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with s hs using key s hs) ?_
  have h8 : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  simpa using h8.const_mul (∫ α in posT N, K * Fan.major ((4 - d) / 68) α * (1 / 4))

/-- **The loops with two photons, term 0.** -/
theorem photonTwo_small {d : ℝ} (hd : d ∈ Dims) :
    Tendsto (photonTwo (only · 0) d) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s => (1 / 48 * ∑ i, (classCount i : ℝ) *
      tableInt 8 (only (classTable i) 0) d s) / loopGamma d ^ 3) (𝓝[>] 0)
        (𝓝 ((1 / 48 * ∑ i, (classCount i : ℝ) * 0) / loopGamma d ^ 3)) := by
    refine ((tendsto_finsetSum _ fun i _ => ?_).const_mul _).div_const _
    obtain ⟨R, h, hA⟩ := classTable_alone i
    exact (alone_small h hA 0 hd.1 hd.2.1).const_mul _
  have e : (1 / 48 * ∑ i, (classCount i : ℝ) * 0) / loopGamma d ^ 3 = 0 := by simp
  rw [e] at h
  exact h

/-- **The loops with one photon and one mass insertion, term 0.** -/
theorem photonOne_small {d : ℝ} (hd : d ∈ Dims) :
    Tendsto (photonOne oneTableD (only · 0) d) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s => (1 / 12 * ∑ l ∈ loopWords 1 1,
      tableInt 6 (only (oneTableD l) 0) d s) / loopGamma d ^ 2) (𝓝[>] 0)
        (𝓝 ((1 / 12 * ∑ _l ∈ loopWords 1 1, (0 : ℝ)) / loopGamma d ^ 2)) := by
    refine ((tendsto_finsetSum _ fun l hl => ?_).const_mul _).div_const _
    obtain ⟨R, h, hA⟩ := oneTableD_alone l hl
    exact alone_small h hA 0 hd.1 hd.2.1
  have e : (1 / 12 * ∑ _l ∈ loopWords 1 1, (0 : ℝ)) / loopGamma d ^ 2 = 0 := by simp
  rw [e] at h
  exact h

end QED.FourLoop.QuenchedLoop.Num

end
