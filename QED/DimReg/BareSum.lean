/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SchwingerDil
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Densities in the photon parameters

`Split.rho e n d a` is the integral of the Schwinger density over the electron parameters `E`, at
fixed photon parameters `a`. If `U` is bounded below and `Φ/U` grows linearly at fixed `a`, the
integral converges and `rho` has the same value (`Split.hasVal_rho`). Sums of such densities are
treated by `DilVal.sum_val_eq_integral`, products by `DilVal.HasVal.prod`.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.LineCont.FacetFamily.Split

variable {N : ℕ} {F : FacetFamily N} (S : F.Split) {P E : Type*} [Fintype P] [Fintype E]

/-- The density in the photon parameters. -/
noncomputable def rho (e : Fin N ≃ P ⊕ E) (n : Fin N → ℤ) (d : ℝ) (a : P → ℝ) : ℂ :=
  ∫ y in orth E, S.schw n d (Sum.elim a y ∘ e)

omit [Fintype P] [Fintype E] in
theorem elim_mem (e : Fin N ≃ P ⊕ E) {a : P → ℝ} (ha : a ∈ orth P) {y : E → ℝ}
    (hy : y ∈ orth E) : Sum.elim a y ∘ e ∈ orth (Fin N) := mem_orth.2 fun i => by
  rcases h : e i with j | j
  · simpa [h] using mem_orth.1 ha j
  · simpa [h] using mem_orth.1 hy j

/-- Convergence at fixed photon parameters. -/
theorem integrableOn_fixed (e : Fin N ≃ P ⊕ E) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℝ}
    (h0 : 0 < d) {a : P → ℝ} (ha : a ∈ orth P)
    (hU : ∃ m > 0, ∀ y ∈ orth E, m ≤ S.U.eval (Sum.elim a y ∘ e))
    (hΦ : ∃ c > 0, ∀ y ∈ orth E, ∑ j, y j ≤
      c * (S.Φ.eval (Sum.elim a y ∘ e) / S.U.eval (Sum.elim a y ∘ e) + ∑ i, a i)) :
    IntegrableOn (fun y => S.schw n d (Sum.elim a y ∘ e)) (orth E) := by
  obtain ⟨m, hm, hU⟩ := hU
  obtain ⟨c, hc, hΦ⟩ := hΦ
  have h1 : ∀ j : E, IntegrableOn (fun t : ℝ => t ^ (n (e.symm (.inr j)) - 1) *
      Real.exp (-(c⁻¹ * t))) (Ioi 0) := fun j => by
    have h2 : (0 : ℝ) < n (e.symm (.inr j)) := by exact_mod_cast hn _
    refine (integrable_wt h2 (inv_pos.2 hc)).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [← Real.rpow_intCast, Int.cast_sub, Int.cast_one]
  have h3 : IntegrableOn (fun y : E → ℝ => ∏ j, y j ^ (n (e.symm (.inr j)) - 1) *
      Real.exp (-(c⁻¹ * y j))) (orth E) := by
    rw [IntegrableOn, orth, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod h1
  refine Integrable.mono' (h3.const_mul ((∏ i, a i ^ (n (e.symm (.inl i)) - 1)) *
    m ^ (-(d / 2)) * Real.exp (∑ i, a i))) (ContinuousOn.aestronglyMeasurable ?_
      measurableSet_orth) ?_
  · simp only [schw_eq]
    refine (continuousOn_monFn n (S.continuousOn_psi d)).comp ?_ fun y hy => elim_mem e ha hy
    refine (continuous_pi fun i => ?_).continuousOn
    rcases h : e i with j | j
    · simpa [h] using continuous_const
    · simpa [h] using continuous_apply j
  · filter_upwards [ae_restrict_mem measurableSet_orth] with y hy
    have hz := elim_mem e ha hy
    have hprod : ∏ i, (Sum.elim a y ∘ e) i ^ (n i - 1) =
        (∏ i, a i ^ (n (e.symm (.inl i)) - 1)) * ∏ j, y j ^ (n (e.symm (.inr j)) - 1) := by
      rw [← e.symm.prod_comp, Fintype.prod_sum_type]
      simp
    have hA : 0 < ∏ i, a i ^ (n (e.symm (.inl i)) - 1) :=
      Finset.prod_pos fun i _ => zpow_pos (mem_orth.1 ha i) _
    have hB : 0 < ∏ j, y j ^ (n (e.symm (.inr j)) - 1) :=
      Finset.prod_pos fun j _ => zpow_pos (mem_orth.1 hy j) _
    have h4 := Real.rpow_le_rpow_of_nonpos hm (hU y hy) (by linarith : -(d / 2) ≤ 0)
    have h5 : Real.exp (-(S.Φ.eval (Sum.elim a y ∘ e) / S.U.eval (Sum.elim a y ∘ e))) ≤
        Real.exp (∑ i, a i) * ∏ j, Real.exp (-(c⁻¹ * y j)) := by
      rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
      have := (inv_mul_le_iff₀ hc).2 (hΦ y hy)
      linarith
    have hUp := Real.rpow_pos_of_pos (S.U_pos hz) (-(d / 2))
    rw [schw, Complex.norm_real, hprod, Real.norm_of_nonneg (by positivity),
      Finset.prod_mul_distrib]
    calc _ ≤ (∏ i, a i ^ (n (e.symm (.inl i)) - 1)) * (∏ j, y j ^ (n (e.symm (.inr j)) - 1)) *
          m ^ (-(d / 2)) * (Real.exp (∑ i, a i) * ∏ j, Real.exp (-(c⁻¹ * y j))) := by gcongr
      _ = _ := by ring

/-- **The value of a bare density in the photon parameters.** -/
theorem hasVal_rho (e : Fin N ≃ P ⊕ E) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℝ} (hd : Irr d)
    (h0 : 0 < d) (hs : 0 < S.s n d)
    (hU : ∀ a ∈ orth P, ∃ m > 0, ∀ y ∈ orth E, m ≤ S.U.eval (Sum.elim a y ∘ e))
    (hΦ : ∃ c > 0, ∀ a ∈ orth P, ∀ y ∈ orth E, ∑ j, y j ≤
      c * (S.Φ.eval (Sum.elim a y ∘ e) / S.U.eval (Sum.elim a y ∘ e) + ∑ i, a i)) :
    HasVal (S.rho e n d) (Real.Gamma (d / 2) / Real.Gamma (S.s n d) * F.Jline n d 0) := by
  obtain ⟨c, hc, hΦ⟩ := hΦ
  exact ((S.hasVal_schw hn hd h0 hs).comp_equiv e).proj fun a ha =>
    S.integrableOn_fixed e hn h0 ha (hU a ha) ⟨c, hc, hΦ a ha⟩

/-- If all slacks are positive, the density in the photon parameters is integrable. -/
theorem integrableOn_rho (e : Fin N ≃ P ⊕ E) {n : Fin N → ℤ} {d : ℝ} (h0 : 0 < d)
    (h : ∀ u ∈ F.U, 0 < slackR u n d) : IntegrableOn (S.rho e n d) (orth P) := by
  have h1 := S.integrableOn_schw h0
    (F.lpConvergent_of_slack fun u hu => by simpa [slack_eq_ofReal] using h u hu)
  rw [← schw_eq] at h1
  have hm := (volume_measurePreserving_piCongrLeft (fun _ : P ⊕ E => ℝ) e).symm
  have hs : (MeasurableEquiv.piCongrLeft (fun _ : P ⊕ E => ℝ) e).symm ⁻¹' orth (Fin N) =
      orth (P ⊕ E) := by
    ext y
    rw [mem_preimage, mem_orth, mem_orth]
    exact e.forall_congr_right (q := fun j => 0 < y j)
  have hm' := hm.restrict_preimage_emb (MeasurableEquiv.measurableEmbedding _) (orth (Fin N))
  rw [hs] at hm'
  exact (integrableOn_sum.1 ((hm'.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).2 h1)).integral_prod_left

end QED.DimReg.LineCont.FacetFamily.Split
