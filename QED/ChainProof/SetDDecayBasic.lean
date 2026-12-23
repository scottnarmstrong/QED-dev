/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Functions whose value and scaled derivative decay at large mass

The class is closed under finite linear combinations, so heavy-mass decay of a finite sum of
parametric words follows from decay of the individual words. For real functions it gives the
log-Lipschitz estimate with vanishing constant used in the removal of the regulator masses.
-/

public section

open Filter Topology

namespace QED.ChainProof.SetDDecay

/-- The function tends to zero and has, for large mass, a derivative whose product with the
mass tends to zero. -/
@[expose] def HeavyDecay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : ℝ → E) : Prop :=
  Tendsto W atTop (𝓝 0) ∧ ∃ W' : ℝ → E, (∀ᶠ M in atTop, HasDerivAt W (W' M) M) ∧
    Tendsto (fun M => M • W' M) atTop (𝓝 0)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem heavyDecay_zero : HeavyDecay (fun _ : ℝ => (0 : E)) :=
  ⟨tendsto_const_nhds, fun _ => 0, Eventually.of_forall fun _ => hasDerivAt_const _ _, by simp⟩

theorem HeavyDecay.congr {W V : ℝ → E} (h : HeavyDecay W) {R : ℝ}
    (he : ∀ M, R < M → V M = W M) : HeavyDecay V := by
  obtain ⟨h₀, W', hd, h₁⟩ := h
  have hev : ∀ᶠ M in atTop, V M = W M := (eventually_gt_atTop R).mono he
  refine ⟨h₀.congr' (hev.mono fun _ h => h.symm), W', ?_, h₁⟩
  filter_upwards [hd, eventually_gt_atTop R] with M hM hR
  exact hM.congr_of_eventuallyEq ((eventually_gt_nhds hR).mono he)

theorem HeavyDecay.add {W V : ℝ → E} (hW : HeavyDecay W) (hV : HeavyDecay V) :
    HeavyDecay (fun M => W M + V M) := by
  obtain ⟨h₀, W', hd, h₁⟩ := hW
  obtain ⟨k₀, V', kd, k₁⟩ := hV
  refine ⟨by simpa only [add_zero] using h₀.add k₀, fun M => W' M + V' M, ?_, ?_⟩
  · filter_upwards [hd, kd] with M hM kM
    exact hM.add kM
  · simpa only [smul_add, add_zero] using h₁.add k₁

theorem HeavyDecay.sum {ι : Type*} {s : Finset ι} {W : ι → ℝ → E}
    (h : ∀ i ∈ s, HeavyDecay (W i)) : HeavyDecay (fun M => ∑ i ∈ s, W i M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using heavyDecay_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem HeavyDecay.clm {W : ℝ → E} (h : HeavyDecay W) (L : E →L[ℝ] F) :
    HeavyDecay (fun M => L (W M)) := by
  obtain ⟨h₀, W', hd, h₁⟩ := h
  refine ⟨?_, fun M => L (W' M), ?_, ?_⟩
  · simpa only [map_zero, Function.comp_def] using (L.continuous.tendsto 0).comp h₀
  · exact hd.mono fun M hM => L.hasFDerivAt.comp_hasDerivAt M hM
  · simpa only [map_zero, map_smul, Function.comp_def] using (L.continuous.tendsto 0).comp h₁

theorem HeavyDecay.const_mul {W : ℝ → ℂ} (h : HeavyDecay W) (K : ℂ) :
    HeavyDecay (fun M => K * W M) :=
  h.clm ((ContinuousLinearMap.mul ℝ ℂ) K)

theorem HeavyDecay.mul_const {W : ℝ → ℂ} (h : HeavyDecay W) (K : ℂ) :
    HeavyDecay (fun M => W M * K) := by
  simpa only [mul_comm] using h.const_mul K

theorem HeavyDecay.re {W : ℝ → ℂ} (h : HeavyDecay W) : HeavyDecay (fun M => (W M).re) :=
  h.clm Complex.reCLM

theorem HeavyDecay.eventually_differentiableAt {W : ℝ → E} (h : HeavyDecay W) :
    ∀ᶠ M in atTop, DifferentiableAt ℝ W M := by
  obtain ⟨_, _, hd, _⟩ := h
  exact hd.mono fun _ hM => hM.differentiableAt

theorem HeavyDecay.tendsto_mul_deriv {W : ℝ → ℝ} (h : HeavyDecay W) :
    Tendsto (fun M => M * deriv W M) atTop (𝓝 0) := by
  obtain ⟨_, W', hd, h₁⟩ := h
  exact h₁.congr' (hd.mono fun M hM => by simp only [hM.deriv, smul_eq_mul])

/-- A decaying function is log-Lipschitz on a tail, with constant tending to zero. -/
theorem HeavyDecay.exists_logLipschitz {W : ℝ → ℝ} (h : HeavyDecay W) :
    ∃ (ω : ℝ → ℝ) (M₀ : ℝ), Tendsto ω atTop (𝓝 0) ∧ ∀ M₁ M₂, M₀ < M₁ → M₁ ≤ M₂ →
      |W M₂ - W M₁| ≤ ω M₁ * Real.log (M₂ / M₁) := by
  obtain ⟨_, W', hd, h₁⟩ := h
  let D (M : ℝ) := |M * W' M|
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [smul_eq_mul, abs_zero] using h₁.abs
  let ω (M : ℝ) := ⨆ t : Set.Ici M, D t
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hd.and (hD.eventually (gt_mem_nhds one_pos)))
  have hbdd {M : ℝ} (hM : R₁ ≤ M) : BddAbove (Set.range fun t : Set.Ici M => D t) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hR₁ t (hM.trans t.2)).2.le
  refine ⟨ω, max R₁ 0, ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hD.eventually (gt_mem_nhds (half_pos hε)))
    filter_upwards [eventually_ge_atTop R] with M hM
    have : Nonempty (Set.Ici M) := ⟨⟨M, le_rfl⟩⟩
    have hle : ω M ≤ ε / 2 := ciSup_le fun t => (hR t (hM.trans t.2)).le
    have hnn : 0 ≤ ω M := Real.iSup_nonneg fun t => abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · intro M₁ M₂ hM h12
    have hR : R₁ < M₁ := (le_max_left _ _).trans_lt hM
    have hp₁ : 0 < M₁ := (le_max_right _ _).trans_lt hM
    have hp₂ : 0 < M₂ := hp₁.trans_le h12
    have hge {x : ℝ} (hx : Real.log M₁ ≤ x) : M₁ ≤ Real.exp x := by
      rw [← Real.exp_log hp₁]
      exact Real.exp_le_exp.mpr hx
    have hderiv (x : ℝ) (hx : x ∈ Set.Icc (Real.log M₁) (Real.log M₂)) :
        HasDerivWithinAt (fun y => W (Real.exp y)) (Real.exp x * W' (Real.exp x))
          (Set.Icc (Real.log M₁) (Real.log M₂)) x := by
      simpa only [Function.comp_def, mul_comm] using
        ((hR₁ _ (hR.le.trans (hge hx.1))).1.comp x (Real.hasDerivAt_exp x)).hasDerivWithinAt
    have hbound (x : ℝ) (hx : x ∈ Set.Ico (Real.log M₁) (Real.log M₂)) :
        ‖Real.exp x * W' (Real.exp x)‖ ≤ ω M₁ :=
      le_ciSup (hbdd hR.le) (⟨Real.exp x, hge hx.1⟩ : Set.Ici M₁)
    simpa only [Real.norm_eq_abs, Real.exp_log hp₁, Real.exp_log hp₂,
      Real.log_div hp₂.ne' hp₁.ne'] using
      norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (Real.log M₂)
        ⟨Real.log_le_log hp₁ h12, le_rfl⟩

end QED.ChainProof.SetDDecay

end
