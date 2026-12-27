/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.Centre
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The order of a single-valued approximate solution at a singular point: the proof

Near `0` a meromorphic vector `D` that is not zero is `z ^ k • g z` with an integer `k` and an
analytic `g` with `g 0 ≠ 0`. Then `z D' - R D - z B D` is `z ^ k` times a function with the value
`(k - R) g 0` at `0`. If `k < m` this value is zero, so that `k = 0`, because `k - R` is invertible
for the other `k`. So either `k = 0`, and `D` has the limit `g 0 ≠ 0`, or `k ≥ m`.
-/

@[expose] public section

open Filter Topology Matrix Asymptotics

namespace QED.Quadrature

/-- A vector with meromorphic components is meromorphic. -/
theorem meromorphicAt_vec {n : ℕ} {D : ℂ → Fin n → ℂ} {x : ℂ}
    (h : ∀ i, MeromorphicAt (fun z => D z i) x) : MeromorphicAt D x := by
  choose k hk using h
  refine ⟨∑ i, k i, analyticAt_pi_iff.2 fun i => ?_⟩
  have h1 : AnalyticAt ℂ (fun z => (z - x) ^ (∑ j ∈ Finset.univ.erase i, k j)) x := by fun_prop
  refine (h1.mul (hk i)).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), pow_add, mul_assoc]
  rfl

/-- **`CentreStatement` is true.** -/
theorem centre : CentreStatement := by
  intro n R B D m hm hB hD hr hR
  have hM := meromorphicAt_vec hD
  have hid : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm0 : Tendsto (fun z : ℂ => z ^ m) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : m ≠ 0)] using hid.pow m
  have hzero : (D =O[𝓝[≠] 0] fun z => z ^ m) →
      ∃ y, R *ᵥ y = 0 ∧ Tendsto D (𝓝[≠] 0) (𝓝 y) ∧ (y = 0 → D =O[𝓝[≠] 0] fun z => z ^ m) :=
    fun h => ⟨0, mulVec_zero _, h.trans_tendsto hm0, fun _ => h⟩
  rcases h : meromorphicOrderAt D 0 with _ | k
  · refine hzero ?_
    have h1 := meromorphicOrderAt_eq_top_iff.1 h
    exact (isBigO_zero _ _).congr' (h1.mono fun z hz => hz.symm) EventuallyEq.rfl
  obtain ⟨g, hg, hg0, he⟩ := (meromorphicOrderAt_eq_int_iff hM).1 h
  simp only [sub_zero] at he
  have hgt : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 := eventually_mem_nhdsWithin
  by_cases hk : (m : ℤ) ≤ k
  · refine hzero ?_
    obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
    obtain rfl : k = m + l := by omega
    have h1 : (fun z => z ^ l • g z) =O[𝓝[≠] 0] fun _ => (1 : ℂ) :=
      ((hid.pow l).smul hgt).isBigO_one ℂ
    have h2 := (isBigO_refl (fun z : ℂ => z ^ m) (𝓝[≠] 0)).smul h1
    refine h2.congr' ?_ (Eventually.of_forall fun z => by simp)
    filter_upwards [he, hne] with z h3 h4
    rw [h3, smul_smul, zpow_add₀ h4, zpow_natCast, zpow_natCast]
  push Not at hk
  -- the value of the leading coefficient
  have key : (k : ℂ) • g 0 - R *ᵥ g 0 = 0 := by
    set f : ℂ → Fin n → ℂ := fun z => (k : ℂ) • g z + z • deriv g z -
      (R *ᵥ g z + z • B z *ᵥ g z) with hf
    have hBt : Tendsto (fun z => B z *ᵥ g z) (𝓝[≠] 0) (𝓝 (B 0 *ᵥ g 0)) := by
      have h2 : ContinuousAt (fun z => B z *ᵥ g z) 0 := by
        refine continuousAt_pi.2 fun i => ?_
        simp only [mulVec, dotProduct]
        exact tendsto_finsetSum _ fun j _ =>
          (hB i j).continuousAt.mul (continuousAt_pi.1 hg.continuousAt j)
      exact h2.tendsto.mono_left nhdsWithin_le_nhds
    have hRt : Tendsto (fun z => R *ᵥ g z) (𝓝[≠] 0) (𝓝 (R *ᵥ g 0)) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      simp only [mulVec, dotProduct]
      exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.1 hgt j).const_mul _
    have hdt : Tendsto (deriv g) (𝓝[≠] 0) (𝓝 (deriv g 0)) :=
      hg.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto f (𝓝[≠] 0) (𝓝 ((k : ℂ) • g 0 - R *ᵥ g 0)) := by
      have h2 := ((hgt.const_smul (k : ℂ)).add (hid.smul hdt)).sub (hRt.add (hid.smul hBt))
      simpa only [zero_smul, add_zero] using h2
    refine tendsto_nhds_unique h1 ?_
    have hd : ∀ᶠ z in 𝓝[≠] 0, z • deriv D z - (R *ᵥ D z + z • B z *ᵥ D z) = z ^ k • f z := by
      have h3 : D =ᶠ[𝓝[≠] 0] fun z => z ^ k • g z := he
      filter_upwards [h3, h3.nhdsNE_deriv, hne,
        hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z e1 e2 e3 e4
      have e5 : deriv (fun z => z ^ k • g z) z =
          z ^ k • deriv g z + ((k : ℂ) * z ^ (k - 1)) • g z :=
        ((hasDerivAt_zpow k z (Or.inl e3)).smul e4.differentiableAt.hasDerivAt).deriv
      rw [e2, e1, e5, mulVec_smul, mulVec_smul, hf]
      have e6 : z * z ^ (k - 1) = z ^ k := by
        rw [zpow_sub_one₀ e3]; field_simp
      simp only [smul_add, smul_sub, smul_smul]
      rw [show z * (k * z ^ (k - 1)) = z ^ k * k by rw [← e6]; ring, mul_comm z (z ^ k)]
      abel
    have h4 : f =O[𝓝[≠] 0] fun z => z ^ ((m : ℤ) - k) := by
      have h5 := (isBigO_refl (fun z : ℂ => (z ^ k)⁻¹) (𝓝[≠] 0)).smul hr
      refine h5.congr' ?_ ?_
      · filter_upwards [hd, hne] with z e1 e2
        rw [e1, inv_smul_smul₀ (zpow_ne_zero k e2)]
      · filter_upwards [hne] with z e2
        rw [zpow_sub₀ e2, zpow_natCast, smul_eq_mul, div_eq_inv_mul]
    obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (m : ℤ) - k)
    rw [hl] at h4
    refine h4.trans_tendsto ?_
    have h6 := hid.pow l
    rw [zero_pow (by omega)] at h6
    exact h6.congr fun z => (zpow_natCast z l).symm
  have hk0 : k = 0 := by
    by_contra h1
    have h2 := (isUnit_iff_isUnit_det _).2 (hR k h1 hk)
    refine hg0 (mulVec_injective_of_isUnit h2 ?_)
    rw [mulVec_zero, sub_mulVec, smul_mulVec, one_mulVec]
    exact key
  subst hk0
  refine ⟨g 0, ?_, hgt.congr' ?_, fun h1 => absurd h1 hg0⟩
  · simpa using key
  · filter_upwards [he] with z e1
    rw [e1, zpow_zero, one_smul]

end QED.Quadrature
end
