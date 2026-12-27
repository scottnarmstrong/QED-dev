/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The growth of a vector from a singular point

`norm_le_of_order`: a vector `D x` of complex numbers for `0 < x ≤ b` whose derivative times `x` is
at most `κ` times its weighted maximum norm plus `δ x ^ m`, and which is of the order `x ^ m` at `0`
with `κ < m`, is at most `δ x ^ m / (m - κ)`.
-/

public section

open Filter Set
open scoped Topology

namespace QED.Quadrature

/-- **The growth of a vector from a singular point.** -/
theorem norm_le_of_order {n : ℕ} {D D' : ℝ → Fin n → ℂ} {w : Fin n → ℝ} {b κ δ C : ℝ} {m : ℕ}
    (hw : ∀ i, 0 < w i) (hδ : 0 ≤ δ)
    (hD : ∀ x ∈ Ioc (0 : ℝ) b, ∀ i, HasDerivAt (fun x => D x i) (D' x i) x)
    (h : ∀ x ∈ Ioc (0 : ℝ) b, ∀ M, 0 ≤ M → (∀ j, ‖D x j‖ ≤ w j * M) →
      ∀ i, x * ‖D' x i‖ ≤ w i * (κ * M + δ * x ^ m)) (hκ : κ < m)
    (h0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i, ‖D x i‖ ≤ w i * (C * x ^ m))
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) b) (i : Fin n) : ‖D x i‖ ≤ w i * (δ * x ^ m / (m - κ)) := by
  have hmk : 0 < m - κ := sub_pos.2 hκ
  set y : ℝ → Fin n → ℂ := fun x j => ((w j)⁻¹ : ℝ) • D x j with hy
  have hn (x : ℝ) (j : Fin n) : ‖y x j‖ = ‖D x j‖ / w j := by
    simp only [hy, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hw j))]
    rw [inv_mul_eq_div]
  have hle (x : ℝ) (j : Fin n) : ‖D x j‖ ≤ w j * ‖y x‖ := by
    have h1 := norm_le_pi_norm (y x) j
    rwa [hn, div_le_iff₀ (hw j), mul_comm] at h1
  have hy' : ∀ x ∈ Ioc (0 : ℝ) b, HasDerivAt y (fun j => ((w j)⁻¹ : ℝ) • D' x j) x := fun x hx =>
    hasDerivAt_pi.2 fun j => (hD x hx j).const_smul ((w j)⁻¹ : ℝ)
  set γ : ℝ := (κ + m) / 2 with hγ
  have hγ1 : κ < γ := by rw [hγ]; linarith
  have hγ2 : 0 < m - γ := by rw [hγ]; linarith
  -- the bound with a small multiple of a lower power
  have key (ε : ℝ) (hε : 0 < ε) : ‖y x‖ ≤ δ * x ^ m / (m - κ) + ε * x ^ γ := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ^ (m - γ) ≤ ε := by
      have e1 : Tendsto (fun t : ℝ => C * t ^ (m - γ)) (𝓝[>] 0) (𝓝 (C * 0 ^ (m - γ))) :=
        (((Real.continuousAt_rpow_const 0 (m - γ) (Or.inr hγ2.le)).tendsto).mono_left
          nhdsWithin_le_nhds).const_mul C
      rw [Real.zero_rpow hγ2.ne', mul_zero] at e1
      exact e1.eventually_le_const hε
    obtain ⟨t, h1, h2, h3⟩ := (h1.and (h0.and (Ioc_mem_nhdsGT hx.1))).exists
    have hsub : ∀ u ∈ Icc t x, u ∈ Ioc (0 : ℝ) b := fun u hu =>
      ⟨h3.1.trans_le hu.1, hu.2.trans hx.2⟩
    have hB (u : ℝ) (hu : 0 < u) : HasDerivAt (fun u => δ * u ^ m / (m - κ) + ε * u ^ γ)
        ((m * (δ * u ^ m / (m - κ)) + γ * (ε * u ^ γ)) / u) u := by
      have e1 := (((hasDerivAt_pow m u).const_mul δ).div_const (m - κ)).add
        ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hu.ne')).const_mul ε)
      refine e1.congr_deriv ?_
      rw [Real.rpow_sub_one hu.ne']
      rcases m with _ | k
      · simp; field_simp
      · rw [Nat.add_sub_cancel, pow_succ]; field_simp
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := y)
      (f' := fun u j => ((w j)⁻¹ : ℝ) • D' u j)
      (B := fun u => δ * u ^ m / (m - κ) + ε * u ^ γ)
      (B' := fun u => (m * (δ * u ^ m / (m - κ)) + γ * (ε * u ^ γ)) / u)
      (fun u hu => (hy' u (hsub u hu)).continuousAt.continuousWithinAt)
      (fun u hu => (hy' u (hsub u (Ico_subset_Icc_self hu))).hasDerivWithinAt) ?_
      (fun u hu => (hB u (hsub u hu).1).continuousAt.continuousWithinAt)
      (fun u hu => (hB u (hsub u (Ico_subset_Icc_self hu)).1).hasDerivWithinAt)
      (fun u hu he => ?_) ⟨h3.2, le_rfl⟩
    · have ht := h3.1
      have e2 : C * t ^ m ≤ ε * t ^ γ := by
        have e3 : t ^ m = t ^ (m - γ) * t ^ γ := by
          rw [← Real.rpow_natCast t m, ← Real.rpow_add ht]; congr 1; ring
        rw [e3, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht.le _)
      have e4 : 0 ≤ δ * t ^ m / (m - κ) := by positivity
      have e5 : 0 ≤ ε * t ^ γ := by positivity
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [hn, div_le_iff₀ (hw j), mul_comm]
      exact (h2 j).trans (mul_le_mul_of_nonneg_left (by linarith) (hw j).le)
    · have hu' := hsub u (Ico_subset_Icc_self hu)
      have h4 := h u hu' ‖y u‖ (norm_nonneg _) (hle u)
      have h5 : ‖fun j => ((w j)⁻¹ : ℝ) • D' u j‖ ≤ (κ * ‖y u‖ + δ * u ^ m) / u := by
        rcases isEmpty_or_nonempty (Fin n) with hE | ⟨⟨j₀⟩⟩
        · have e1 : ‖y u‖ = 0 := by rw [Subsingleton.elim (y u) 0, norm_zero]
          rw [Subsingleton.elim (fun j => ((w j)⁻¹ : ℝ) • D' u j) 0, norm_zero, e1, mul_zero,
            zero_add]
          have := hu'.1
          positivity
        · have e1 : 0 ≤ κ * ‖y u‖ + δ * u ^ m :=
            nonneg_of_mul_nonneg_right ((mul_nonneg hu'.1.le (norm_nonneg _)).trans (h4 j₀)) (hw j₀)
          refine (pi_norm_le_iff_of_nonneg (div_nonneg e1 hu'.1.le)).2 fun j => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hw j)), inv_mul_le_iff₀ (hw j),
            mul_div_assoc', le_div_iff₀ hu'.1, mul_comm]
          exact h4 j
      refine h5.trans_lt ?_
      have h6 : 0 < ε * u ^ γ := mul_pos hε (Real.rpow_pos_of_pos hu'.1 _)
      rw [he]
      refine div_lt_div_of_pos_right ?_ hu'.1
      have h7 : κ * (δ * u ^ m / (m - κ)) + δ * u ^ m = m * (δ * u ^ m / (m - κ)) := by
        field_simp; ring
      have h8 := mul_lt_mul_of_pos_right hγ1 h6
      linarith
  have h1 : ‖y x‖ ≤ δ * x ^ m / (m - κ) := by
    refine ge_of_tendsto (f := fun ε : ℝ => δ * x ^ m / (m - κ) + ε * x ^ γ) (x := 𝓝[>] 0) ?_
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
    have : ContinuousAt (fun ε : ℝ => δ * x ^ m / (m - κ) + ε * x ^ γ) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact (hle x i).trans (mul_le_mul_of_nonneg_left h1 (hw i).le)

end QED.Quadrature
end
