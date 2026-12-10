/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterLocalFactor
public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteTrilog
public import QED.Polylog.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Set (e), master I₄: endpoint polynomial of a factored dilogarithm

The order distinguishes regular and unbounded arguments. The analytic
part determines the value in the regular case and the sign in the
unbounded case.
-/

@[expose] public section

open Set Real Filter Topology Polynomial QED.Polylog

namespace QED.ThreeLoopE

/-- The logarithmic expansion polynomial of a factored argument. -/
noncomputable def i4OuterLogFactorPolynomial (c : ℝ) (u : List (ℤ × ℝ)) (e s : ℝ) :
    Polynomial ℝ :=
  C (log (i4OuterLocalUnit c u e s 0)) + C (i4OuterLocalOrder u e : ℝ) * X

/-- The dilogarithm expansion polynomial of the factored argument. -/
noncomputable def i4OuterDilogFactorPolynomial (c : ℝ) (u : List (ℤ × ℝ)) (e s : ℝ) :
    Polynomial ℝ :=
  let n := i4OuterLocalOrder u e
  let v := i4OuterLocalUnit c u e s 0
  if n < 0 then
    C (if 0 < v then π ^ 2 / 3 else -π ^ 2 / 6) -
      C (1 / 2) * i4OuterLogFactorPolynomial c u e s ^ 2
  else C (i4RealDilog (0 ^ n * v))

private theorem i4_outer_factor_regular_calc {n : ℤ} {u : ℝ → ℝ}
    (hn : 0 ≤ n) (hu : DifferentiableAt ℝ u 0) :
    DifferentiableAt ℝ (fun t => t ^ n * u t) 0 :=
  (differentiableAt_zpow.mpr (Or.inr hn)).mul hu

private theorem i4_outer_factor_reciprocal {n : ℤ} {u : ℝ → ℝ}
    (hn : n < 0) (h0 : u 0 ≠ 0) (hu : DifferentiableAt ℝ u 0) :
    DifferentiableAt ℝ (fun t => t ^ (-n) / u t) 0 ∧
    (0 : ℝ) ^ (-n) / u 0 = 0 := by
  refine ⟨(differentiableAt_zpow.mpr (Or.inr (neg_nonneg.mpr hn.le))).div hu h0, ?_⟩
  rw [zero_zpow _ (neg_ne_zero.mpr hn.ne), zero_div]

private theorem i4_outer_factor_inv_eventually {c e s : ℝ} (u : List (ℤ × ℝ)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (-(i4OuterLocalOrder u e)) / i4OuterLocalUnit c u e s t =
      1 / i4OuterFactor c u (e + s * t) := by
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [i4_outer_factor_local_eq ht.ne', zpow_neg, div_eq_mul_inv, one_div, mul_inv_rev, mul_comm]

theorem i4_outer_dilog_factor_expansion {c e s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (u : List (ℤ × ℝ)) {P : Polynomial ℝ}
    (hL : I4OuterLogExpansion (𝓝[>] 0)
      (fun t => log (1 - i4OuterFactor c u (e + s * t))) P) :
    I4OuterLogExpansion (𝓝[>] 0) (fun t => i4RealDilog (i4OuterFactor c u (e + s * t)))
      (i4OuterDilogFactorPolynomial c u e s) := by
  let n := i4OuterLocalOrder u e
  let U := i4OuterLocalUnit c u e s
  obtain ⟨h0, hd⟩ := i4_outer_local_unit_calculus (e := e) hc hs u
  change U 0 ≠ 0 at h0
  change DifferentiableAt ℝ U 0 at hd
  let f : ℝ → ℝ := fun t => i4OuterFactor c u (e + s * t)
  have he : f =ᶠ[𝓝[>] 0] fun t => t ^ n * U t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact i4_outer_factor_local_eq ht.ne' u
  have hlog : I4OuterLogExpansion (𝓝[>] 0) (fun t => log (f t))
      (i4OuterLogFactorPolynomial c u e s) := i4_outer_log_expansion_factor hc hs u
  change I4OuterLogExpansion (𝓝[>] 0) (fun t => i4RealDilog (f t)) _
  unfold i4OuterDilogFactorPolynomial
  dsimp only
  by_cases hn : n < 0
  · rw [ite_eq_left hn]
    let g : ℝ → ℝ := fun t => t ^ (-n) / U t
    obtain ⟨hg, hg0⟩ := i4_outer_factor_reciprocal hn h0 hd
    have hg' : DifferentiableAt ℝ g 0 := hg
    have hinv : ∀ᶠ t in 𝓝[>] 0, g t = 1 / f t := i4_outer_factor_inv_eventually u
    by_cases hpos : 0 < U 0
    · rw [ite_eq_left hpos]
      have hU : ∀ᶠ t in 𝓝[>] 0, 0 < U t :=
        (hd.continuousAt.eventually (Ioi_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
      have hvg : ∀ᶠ t in 𝓝[>] 0, g t < 1 := by
        exact (hg'.continuousAt.eventually
          (Iio_mem_nhds (show g 0 < 1 by rw [show g 0 = 0 from hg0]; norm_num))).filter_mono
          nhdsWithin_le_nhds
      apply i4_outer_dilog_expansion_large_pos hg hg0 _ hlog
      filter_upwards [self_mem_nhdsWithin, hU, hvg, hinv] with t (ht : 0 < t) htU htg hgf
      have hgp : 0 < g t := div_pos (zpow_pos ht _) htU
      refine ⟨?_, hgf⟩
      have htt := (one_lt_inv₀ hgp).2 htg
      rwa [hgf, one_div, inv_inv] at htt
    · rw [ite_eq_right hpos]
      have hUn : U 0 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
      have hU : ∀ᶠ t in 𝓝[>] 0, U t < 0 :=
        (hd.continuousAt.eventually (Iio_mem_nhds hUn)).filter_mono nhdsWithin_le_nhds
      apply i4_outer_dilog_expansion_large_neg hg hg0 _ hlog
      filter_upwards [self_mem_nhdsWithin, hU, he, hinv] with t (ht : 0 < t) htU htF hgf
      exact ⟨htF ▸ mul_neg_of_pos_of_neg (zpow_pos ht _) htU, hgf⟩
  · rw [ite_eq_right hn]
    let g : ℝ → ℝ := fun t => t ^ n * U t
    have hg : DifferentiableAt ℝ g 0 := i4_outer_factor_regular_calc (le_of_not_gt hn) hd
    have hfg : g =ᶠ[𝓝[>] 0] f := he.symm
    refine i4_outer_log_expansion_congr
      (F := fun t => i4RealDilog (g t)) ?_ (hfg.mono fun t ht => congrArg i4RealDilog ht)
    by_cases h1 : g 0 = 1
    · change I4OuterLogExpansion (𝓝[>] 0) (fun t => i4RealDilog (g t)) (C (i4RealDilog (g 0)))
      rw [h1, show i4RealDilog 1 = π ^ 2 / 6 by simp [i4RealDilog]]
      exact i4_outer_dilog_expansion_one hg h1
        (i4_outer_log_expansion_congr hL (he.mono fun t ht => congrArg (fun r => log (1-r)) ht))
    · exact i4_outer_dilog_expansion_regular hg h1

/-- The trilogarithm expansion polynomial on the branch of arguments below one. -/
noncomputable def i4OuterTrilogFactorPolynomial (c : ℝ) (u : List (ℤ × ℝ)) (e s : ℝ) :
    Polynomial ℝ :=
  let n := i4OuterLocalOrder u e
  let v := i4OuterLocalUnit c u e s 0
  let L := i4OuterLogFactorPolynomial c u e s
  if n < 0 then C (-π ^ 2 / 6) * L - C (1 / 6) * L ^ 3
  else if 0 ^ n * v = 1 then C zeta3 else C (i4Trilog (0 ^ n * v))

theorem i4_outer_trilog_factor_expansion {c e s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (u : List (ℤ × ℝ))
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), i4OuterFactor c u (e + s * t) < 1) :
    I4OuterLogExpansion (𝓝[>] 0) (fun t => i4Trilog (i4OuterFactor c u (e + s * t)))
      (i4OuterTrilogFactorPolynomial c u e s) := by
  let n := i4OuterLocalOrder u e
  let U := i4OuterLocalUnit c u e s
  obtain ⟨h0, hd⟩ := i4_outer_local_unit_calculus (e := e) hc hs u
  change U 0 ≠ 0 at h0
  change DifferentiableAt ℝ U 0 at hd
  let f : ℝ → ℝ := fun t => i4OuterFactor c u (e + s * t)
  have he : f =ᶠ[𝓝[>] 0] fun t => t ^ n * U t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact i4_outer_factor_local_eq ht.ne' u
  change I4OuterLogExpansion (𝓝[>] 0) (fun t => i4Trilog (f t)) _
  unfold i4OuterTrilogFactorPolynomial
  dsimp only
  by_cases hn : n < 0
  · rw [ite_eq_left hn]
    let g : ℝ → ℝ := fun t => t ^ (-n) / U t
    obtain ⟨hg, hg0⟩ := i4_outer_factor_reciprocal hn h0 hd
    have hg' : DifferentiableAt ℝ g 0 := hg
    have hinv : ∀ᶠ t in 𝓝[>] 0, g t = 1 / f t := i4_outer_factor_inv_eventually u
    have hUn : U 0 < 0 := by
      by_contra! hU0
      have hU1 := lt_of_le_of_ne hU0 (Ne.symm h0)
      have hU : ∀ᶠ t in 𝓝[>] 0, 0 < U t :=
        (hd.continuousAt.eventually (Ioi_mem_nhds hU1)).filter_mono nhdsWithin_le_nhds
      have hvg : ∀ᶠ t in 𝓝[>] 0, g t < 1 :=
        (hg'.continuousAt.eventually
          (Iio_mem_nhds (show g 0 < 1 by rw [show g 0 = 0 from hg0]; norm_num))).filter_mono
          nhdsWithin_le_nhds
      have htP : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, htU, htg, hgf, htf⟩ :=
        (htP.and (hU.and (hvg.and (hinv.and hf)))).exists
      have hgp : 0 < g t := div_pos (zpow_pos ht _) htU
      have htt := (one_lt_inv₀ hgp).2 htg
      rw [hgf, one_div, inv_inv] at htt
      exact (htt.trans htf).false
    have hU : ∀ᶠ t in 𝓝[>] 0, U t < 0 :=
      (hd.continuousAt.eventually (Iio_mem_nhds hUn)).filter_mono nhdsWithin_le_nhds
    apply i4_outer_trilog_expansion_large_neg hg hg0 _ (i4_outer_log_expansion_factor hc hs u)
    filter_upwards [self_mem_nhdsWithin, hU, he, hinv] with t (ht : 0 < t) htU htF hgf
    refine ⟨?_, hgf⟩
    change f t < 0
    rw [htF]
    exact mul_neg_of_pos_of_neg (zpow_pos ht _) htU
  · rw [ite_eq_right hn]
    let g : ℝ → ℝ := fun t => t ^ n * U t
    change I4OuterLogExpansion _ _ (if g 0 = 1 then C zeta3 else C (i4Trilog (g 0)))
    have hg : DifferentiableAt ℝ g 0 := i4_outer_factor_regular_calc (le_of_not_gt hn) hd
    have hfg : g =ᶠ[𝓝[>] 0] f := he.symm
    have hlt : ∀ᶠ t in 𝓝[>] 0, g t < 1 := by
      filter_upwards [he, hf] with t h₁ h₂
      change t ^ n * U t < 1
      rwa [← h₁]
    refine i4_outer_log_expansion_congr
      (F := fun t => i4Trilog (g t)) ?_ (hfg.mono fun t ht => congrArg i4Trilog ht)
    by_cases h1 : g 0 = 1
    · rw [ite_eq_left h1]
      exact i4_outer_trilog_expansion_one hg h1 hlt
    · rw [ite_eq_right h1]
      refine i4_outer_trilog_expansion_regular hg (lt_of_le_of_ne ?_ h1)
      by_contra! hgg
      have htg : ∀ᶠ t in 𝓝[>] 0, 1 < g t :=
        (hg.continuousAt.eventually (Ioi_mem_nhds hgg)).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, hgt, hlt⟩ := (htg.and hlt).exists
      exact (hgt.trans hlt).false

end QED.ThreeLoopE

end
