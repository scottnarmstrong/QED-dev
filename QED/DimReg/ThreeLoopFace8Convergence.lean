/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LPCont
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Necessity of the leaf convergence inequalities

The cofactor of a certified leaf is positive and bounded on the closed cube.
Its inverse complex power is bounded there too. Absolute convergence thus
forces integrability of the Mellin weight in each coordinate of the leaf.
-/

public section

open Complex MeasureTheory Set

namespace QED.DimReg

private theorem re_pos_of_integrable_cubeWeight {N : ℕ} (a : Fin N → ℂ)
    (h : IntegrableOn (cubeWeight a) (unitCube N)) (k : Fin N) : 0 < (a k).re := by
  cases N with
  | zero => exact k.elim0
  | succ N =>
    let μ : Fin (N + 1) → Measure ℝ := fun _ => volume.restrict (Ioc 0 1)
    have hprod : Integrable (fun y : Fin (N + 1) → ℝ =>
        ∏ j, y j ^ ((a j).re - 1)) (Measure.pi μ) := by
      have hh := h.norm.congr (ae_restrict_of_forall_mem (measurableSet_unitCube _) fun y hy =>
        norm_cubeWeight a hy)
      simpa only [IntegrableOn, unitCube, volume_pi, Measure.restrict_pi_pi] using hh
    have hc := (measurePreserving_piFinSuccAbove μ k).symm
    rw [← hc.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at hprod
    have hsplit : Integrable (fun x : ℝ × (Fin N → ℝ) =>
        x.1 ^ ((a k).re - 1) * ∏ j : Fin N, x.2 j ^ ((a (k.succAbove j)).re - 1))
        ((μ k).prod (Measure.pi (fun i => μ (k.succAbove i)))) := by
      simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succAbove _ k, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove] using hprod
    have hgood := hsplit.prod_left_ae
    have hmem : ∀ᵐ y ∂(Measure.pi (fun i : Fin N => μ (k.succAbove i))), y ∈ unitCube N := by
      rw [show (Measure.pi (fun i : Fin N => μ (k.succAbove i))) =
        (volume : Measure (Fin N → ℝ)).restrict (unitCube N) by
        rw [volume_pi, unitCube, Measure.restrict_pi_pi]]
      exact ae_restrict_mem (measurableSet_unitCube N)
    have : NeZero (Measure.pi (fun i : Fin N => μ (k.succAbove i))) := by
      constructor
      intro hz
      have hz' := congrArg (fun m : Measure (Fin N → ℝ) => m univ) hz
      simp only [Measure.pi_univ, Measure.restrict_apply_univ, μ, Real.volume_Ioc,
        sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, Measure.coe_zero, Pi.zero_apply] at hz'
      exact one_ne_zero hz'
    obtain ⟨y, hy, hyi⟩ := (hmem.and hgood).exists
    let A : ℝ := ∏ j : Fin N, y j ^ ((a (k.succAbove j)).re - 1)
    have hA : 0 < A := Finset.prod_pos fun i _ =>
      Real.rpow_pos_of_pos ((mem_unitCube.mp hy) i).1 _
    have hi : IntegrableOn (fun t : ℝ => t ^ ((a k).re - 1)) (Ioc 0 1) := by
      refine (hyi.mul_const A⁻¹).congr ?_
      exact Filter.Eventually.of_forall fun x => by
        change x ^ ((a k).re - 1) * A * A⁻¹ = _
        rw [mul_assoc, mul_inv_cancel₀ hA.ne', mul_one]
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hi
    linarith

private theorem integrable_cubeWeight_of_mul {N : ℕ} (a : Fin N → ℂ)
    {H : (Fin N → ℝ) → ℂ} (hH : ContinuousOn H (closedCube N))
    (hn : ∀ y ∈ closedCube N, H y ≠ 0)
    (hi : IntegrableOn (fun y => cubeWeight a y * H y) (unitCube N)) :
    IntegrableOn (cubeWeight a) (unitCube N) := by
  obtain ⟨C, hC⟩ := (isCompact_closedCube N).exists_bound_of_continuousOn (hH.inv₀ hn)
  have hm := (continuousOn_cubeWeight a).aestronglyMeasurable (μ := volume)
    (measurableSet_unitCube N)
  refine (hi.norm.mul_const C).mono' hm ?_
  refine ae_restrict_of_forall_mem (measurableSet_unitCube N) fun y hy => ?_
  have hny := hn y (unitCube_subset_closedCube hy)
  calc
    ‖cubeWeight a y‖ = ‖(cubeWeight a y * H y) * (H y)⁻¹‖ := by
      rw [mul_assoc, mul_inv_cancel₀ hny, mul_one]
    _ ≤ _ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC y (unitCube_subset_closedCube hy)) (norm_nonneg _)

namespace LPSectorData

open Sector

/-- Absolute convergence implies strictly positive real exponents on every certified leaf. -/
theorem reGt_of_lpConvergent {N : ℕ} (S : LPSectorData N) {ν : ℂ → Fin N → ℂ}
    {d : ℂ → ℂ} (hd : Differentiable ℂ d) {l : ℂ}
    (h : LPConvergent (fun x => S.G.eval x) (ν l) (d l)) : S.ReGt ν d 0 l := by
  intro T ps hps k
  have hb : IntegrableOn (S.boxIntegrand (ν l) (d l) T) (unitCube N) :=
    (integrableOn_posOrthant_iff_box _).1 h T
  have hi := (SplitTree.integral_eq_sum _ (S.valid T) hb).1 ps hps
  let H := powFamily (S.leafMv T ps) (fun l => d l / 2) [] l
  have hp (y : Fin N → ℝ) (hy : y ∈ closedCube N) :
      0 < MvPolynomial.eval y (S.leafMv T ps) := by
    rw [LPSectorData.leafMv, NPoly.eval_toMv]
    exact S.leafPoly_pos hps fun i => (mem_closedCube.mp hy i).1
  have hH : ContinuousOn H (closedCube N) :=
    continuousOn_powFamily_slice (hd.div_const 2) hp [] l
  have hn : ∀ y ∈ closedCube N, H y ≠ 0 := by
    intro y hy
    dsimp only [H]
    rw [powFamily_nil]
    exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (hp y hy).ne'))
  have hI : IntegrableOn (fun y => cubeWeight (S.leafS T ps ν d l) y * H y) (unitCube N) :=
    hi.congr_fun (fun _ hy => S.leafIntegrand_eq hps ν d l hy) (measurableSet_unitCube N)
  exact re_pos_of_integrable_cubeWeight _ (integrable_cubeWeight_of_mul _ hH hn hI) k

end LPSectorData

end QED.DimReg
