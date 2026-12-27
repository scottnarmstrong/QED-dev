/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerKernelBound
public import QED.FourLoop.SetFour.InnerBoxPlain
public import QED.FourLoop.SetFour.InnerBox
public import QED.FourLoop.SetFour.InnerPath

/-!
# Group IV(d): absolute convergence

* `integrable_a1EightSetIVd`: the mean of the integrand over the cyclic permutations of the axes is
  integrable. In the mean the leading part cancels at every point, and the rest is bounded by
  `majorant`;
* `kernelReg_sub_lead`, `kernel_sub_lead`: these bounds, with the proved bounds of the tensor;
* `valueReg_eq_mean`: at fixed regulators the mean over the axes does not change the value.
-/

@[expose] public section

open Complex MeasureTheory
open QED.TotalProof.Lbl (gammaE numE castE restE)

namespace QED.FourLoop.InnerLight

/-! ### The permutations of the axes -/

/-- A cyclic permutation of the axes as a measurable equivalence. -/
def turnEquiv (n : Fin 4) : (Fin 3 → Fin 4 → ℝ) ≃ᵐ (Fin 3 → Fin 4 → ℝ) where
  toFun := turn n
  invFun := turn (-n)
  left_inv a := by funext j μ; simp [turn]
  right_inv a := by funext j μ; simp [turn]
  measurable_toFun := by
    change Measurable (turn n)
    unfold turn; fun_prop
  measurable_invFun := by
    change Measurable (turn (-n))
    unfold turn; fun_prop

theorem measurePreserving_turn (n : Fin 4) : MeasurePreserving (turnEquiv n) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) (Equiv.addRight n)).symm
  exact volume_preserving_pi fun _ : Fin 3 => h

/-! ### Measurability -/

/-- The projected line as a function of the inverse denominators and of the momenta. -/
private noncomputable def lineFun (ν : Fin 4 → Fin 4) (p : (Fin 3 → ℂ) × (Fin 3 → Fin 4 → ℂ)) : ℂ :=
  let S := fun j => p.1 j • numE 1 (restE 1 - p.2 j)
  Matrix.trace (rest * lineOne S ν 0) * (-I / 4)
    - (1 / 12) * ∑ k : Fin 3, Matrix.trace (gammaE k.succ * lineOne S ν k.succ)
    - (1 / 12) * pairPart S ν

private theorem lineProj_eq_lineFun (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) :
    lineProj z ν = lineFun ν (fun j => (sqC (z j) + 2 * I * z j 0)⁻¹, z) := rfl

private theorem continuous_line (ν : Fin 4 → Fin 4) : Continuous (lineFun ν) := by
  have hS (j : Fin 3) : Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → Fin 4 → ℂ) =>
      p.1 j • numE 1 (restE 1 - p.2 j) := by
    unfold numE QED.TotalProof.Lbl.slashE
    fun_prop
  have hw {X Y Z : (Fin 3 → ℂ) × (Fin 3 → Fin 4 → ℂ) → Spin} (hX : Continuous X)
      (hY : Continuous Y) (hZ : Continuous Z) :
      Continuous fun p => lineWord ν ![X p, Y p, Z p] := by
    change Continuous fun p => gammaE (ν 0) * X p * gammaE (ν 1) * Y p * gammaE (ν 2) * Z p *
      gammaE (ν 3)
    fun_prop
  have hD (j : Fin 3) (μ : Fin 4) :=
    ((hS j).matrix_mul (continuous_const (y := gammaE μ))).matrix_mul (hS j)
  have hT (j : Fin 3) (μ κ : Fin 4) := ((hD j μ).matrix_mul
    (continuous_const (y := gammaE κ))).matrix_mul (hS j)
  have h1 (μ : Fin 4) : Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → Fin 4 → ℂ) =>
      lineOne (fun j => p.1 j • numE 1 (restE 1 - p.2 j)) ν μ := by
    simp only [lineOne_eq]
    exact ((hw (hD 0 μ) (hS 1) (hS 2)).add (hw (hS 0) (hD 1 μ) (hS 2))).add
      (hw (hS 0) (hS 1) (hD 2 μ))
  have h2 (μ κ : Fin 4) : Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → Fin 4 → ℂ) =>
      lineTwo (fun j => p.1 j • numE 1 (restE 1 - p.2 j)) ν μ κ := by
    simp only [lineTwo_eq]
    exact (((hw (hT 0 μ κ) (hS 1) (hS 2)).add (hw (hS 0) (hT 1 μ κ) (hS 2))).add
      (hw (hS 0) (hS 1) (hT 2 μ κ))).add (((hw (hD 0 μ) (hD 1 κ) (hS 2)).add
        (hw (hD 0 μ) (hS 1) (hD 2 κ))).add (hw (hS 0) (hD 1 μ) (hD 2 κ)))
  have ht {A : Spin} {X : (Fin 3 → ℂ) × (Fin 3 → Fin 4 → ℂ) → Spin} (hX : Continuous X) :
      Continuous fun p => Matrix.trace (A * X p) := (continuous_const.matrix_mul hX).matrix_trace
  refine (((ht (h1 0)).mul continuous_const).sub (continuous_const.mul
    (continuous_finsetSum _ fun k _ => ht (h1 _)))).sub (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ht (h2 _ _)

private theorem measurable_paths :
    Measurable fun a : Fin 3 → Fin 4 → ℝ => fun j => path (a j) :=
  measurable_pi_iff.2 fun j => measurable_path.comp (measurable_pi_apply j)

private theorem measurable_den (j : Fin 3) : Measurable fun a : Fin 3 → Fin 4 → ℝ =>
    (sqC (path (a j)) + 2 * I * path (a j) 0)⁻¹ := by
  have hq : Measurable fun z : Fin 4 → ℂ => (sqC z + 2 * I * z 0)⁻¹ := by
    unfold sqC
    fun_prop
  exact hq.comp (measurable_path.comp (measurable_pi_apply j))

private theorem measurable_line (ν : Fin 4 → Fin 4) :
    Measurable fun a : Fin 3 → Fin 4 → ℝ => lineProj (fun j => path (a j)) ν := by
  simp only [lineProj_eq_lineFun]
  exact (continuous_line ν).measurable.comp
    ((measurable_pi_iff.2 measurable_den).prodMk measurable_paths)

theorem measurable_density : Measurable density := by
  have hk (j : Fin 4) : Measurable fun a : Fin 3 → Fin 4 → ℝ =>
      (sqC (photon (fun j => path (a j)) j))⁻¹ := by
    have : Measurable fun a : Fin 3 → Fin 4 → ℝ => photon (fun j => path (a j)) j :=
      (measurable_pi_apply j).comp (measurable_photon.comp measurable_paths)
    unfold sqC
    fun_prop
  refine Complex.measurable_re.comp ?_
  exact (Finset.measurable_prod _ fun j _ => hk j).mul
    (Finset.measurable_sum _ fun ν _ => (measurable_line ν).mul (box_measurable ν))

/-! ### The integrals -/

/-- The integral converges absolutely if the tensor has the bounds `BoxBounds`. -/
theorem integrable_a1EightSetIVd_of {θ₁ θ₂ : ℝ} (hB : BoxBounds θ₁ θ₂) :
    Integrable fun a : Fin 3 → Fin 4 → ℝ => (1 / 4) * ∑ n, density (turn n a) := by
  obtain ⟨C, h, h0, hb⟩ := kernel_sub_lead_of hB
  have hi : Integrable fun a : Fin 3 → Fin 4 → ℝ => ∑ n, C * majorant (turn n a) :=
    integrable_finsetSum _ fun n _ =>
      ((measurePreserving_turn n).integrable_comp_emb (turnEquiv n).measurableEmbedding).2
        (integrable_majorant.const_mul C)
  have hm : Measurable fun a : Fin 3 → Fin 4 → ℝ => ∑ n, density (turn n a) :=
    Finset.measurable_sum _ fun n _ => measurable_density.comp (turnEquiv n).measurable
  refine Integrable.const_mul (hi.mono' hm.aestronglyMeasurable ?_) _
  have ha : ∀ᵐ a : Fin 3 → Fin 4 → ℝ, ∀ n : Fin 4,
      ‖kernel (fun j => path (turn n a j)) - h (turn n a)‖ ≤ C * majorant (turn n a) :=
    ae_all_iff.2 fun n => (measurePreserving_turn n).quasiMeasurePreserving.ae hb
  filter_upwards [ha] with a ha
  have e : ∑ n, density (turn n a) =
      ∑ n, (kernel (fun j => path (turn n a j)) - h (turn n a)).re := by
    simp only [sub_re, Finset.sum_sub_distrib]
    rw [← re_sum Finset.univ fun n => h (turn n a), h0, zero_re, sub_zero]
    rfl
  rw [e]
  exact norm_sum_le_of_le _ fun n _ => (Complex.abs_re_le_norm _).trans (ha n)

/-! ### With the bounds of the tensor -/

/-- The bounds of the light-by-light tensor with the exponent `1 / 2`. -/
theorem boxBounds : BoxBounds (1 / 2) (1 / 2) := .of_sqrt box_bound box_sub_real

/-- **The pointwise bound**, uniform in all regulators. -/
theorem kernelReg_sub_lead : ∃ C : ℝ, ∀ μ Λ M : ℝ, 0 ≤ μ → μ ≤ Λ → 1 ≤ M →
    ∀ a : Fin 3 → Fin 4 → ℝ, (∀ j, a j ≠ 0) → a 1 ≠ a 0 → a 2 ≠ a 1 →
      ‖kernelReg μ Λ M (fun j => path (a j)) - leadReg μ Λ M a‖ ≤ C * majorant a :=
  kernelReg_sub_lead_of boxBounds

/-- The same without photon regulators. -/
theorem kernel_sub_lead : ∃ (C : ℝ) (h : (Fin 3 → Fin 4 → ℝ) → ℂ),
    (∀ a, ∑ n, h (turn n a) = 0) ∧ ∀ᵐ a : Fin 3 → Fin 4 → ℝ,
      ‖kernel (fun j => path (a j)) - h a‖ ≤ C * majorant a :=
  kernel_sub_lead_of boxBounds

/-- **The integral converges absolutely.** -/
theorem integrable_a1EightSetIVd :
    Integrable fun a : Fin 3 → Fin 4 → ℝ => (1 / 4) * ∑ n, density (turn n a) :=
  integrable_a1EightSetIVd_of boxBounds

/-! ### Fixed regulators -/

/-- **At fixed regulators the mean over the axes changes nothing.** -/
theorem valueReg_eq_mean {μ Λ M : ℝ} (hμ : 0 < μ) (hΛ : μ ≤ Λ) (hM : 1 ≤ M) :
    valueReg μ Λ M = -(1 / (256 * Real.pi ^ 6)) * ∫ a : Fin 3 → Fin 4 → ℝ,
      (1 / 4) * ∑ n, (kernelReg μ Λ M fun j => path (turn n a j)).re := by
  have hr := (integrable_kernelReg hμ hΛ hM).re
  have h1 (n : Fin 4) : Integrable fun a : Fin 3 → Fin 4 → ℝ =>
      (kernelReg μ Λ M fun j => path (turn n a j)).re :=
    ((measurePreserving_turn n).integrable_comp_emb (turnEquiv n).measurableEmbedding).2 hr
  have h2 (n : Fin 4) : ∫ a : Fin 3 → Fin 4 → ℝ, (kernelReg μ Λ M fun j => path (turn n a j)).re =
      ∫ a : Fin 3 → Fin 4 → ℝ, (kernelReg μ Λ M fun j => path (a j)).re :=
    (measurePreserving_turn n).integral_comp (turnEquiv n).measurableEmbedding
      fun a : Fin 3 → Fin 4 → ℝ => (kernelReg μ Λ M fun j => path (a j)).re
  rw [valueReg, integral_const_mul, integral_finsetSum _ fun n _ => h1 n]
  simp only [h2]
  simp

end QED.FourLoop.InnerLight

end
