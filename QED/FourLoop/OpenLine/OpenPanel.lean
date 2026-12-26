/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetEThreeDiff, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenInterpolation

/-!
# Differentiability of the integral with only its square-completion denominator varying
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.GradedProof.X1D
open QED.TwoLoop.PauliZeroLimit (node lbasis node_injOn)

open MvPolynomial SetEThree
abbrev TablePoint (n L : ℕ) := (Fin n → ℝ) × (Fin L → Vec)
def domain (n L : ℕ) : Measure (TablePoint n L) :=
  (volume.restrict (simplexSet n)).prod volume

variable (a : Fin (n+1) → Fin L → ℝ) (M : Fin (n+1) → ℝ)
    (p q : Fin (n+1) → Vec) (R : PSpace L)

def component (q : Fin (n+1) → Vec) (R : PSpace L) (z : TablePoint n L) :=
  eval (fun j => wickArg z.2 j - (loopParamShift a q z.1 j.1 j.2 : ℂ)) R

def kernelFn (z : TablePoint n L) : ℂ :=
  component a q R z / (((euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2:ℂ) +
    (symanzikV a p M (simplexPoint z.1):ℂ))^(n+1))

def panel := ∫ z, kernelFn a M p q R z ∂(domain n L)

/-- The two offsets can be chosen independently. -/
theorem panel_diff {mom : PairArgs → Fin (n+1) → Vec} {y₀ : PairArgs}
    (hmom : ∀ i μ, IsLoopPoly 2 1 fun y => (mom y i μ : ℂ))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0) {c : ℝ} (hc : 0 < c)
    (hV : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      c ≤ symanzikV a (mom y₀) M (simplexPoint x))
    (hDom : Integrable (fun z : TablePoint n L =>
      euclNumeratorMajorantLoopParam a q R c z.1 z.2) (domain n L)) :
    (∀ᶠ y in 𝓝 y₀, Integrable (kernelFn a M (mom y) q R) (domain n L)) ∧
      DifferentiableAt ℝ (fun y => panel a M (mom y) q R) y₀ := by
  set ν := (volume.restrict (simplexSet n)).prod (volume : Measure (Fin L → Fin 4 → ℝ))
  let D (z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)) : ℝ :=
    euclQuad (symanzikMatrix a (simplexPoint z.1)) z.2
  let V (z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ)) (y) : ℝ := symanzikV a (mom y) M (simplexPoint z.1)
  have hae : ∀ᵐ z ∂ν, z.1 ∈ simplexSet n ∧ symanzikU a (simplexPoint z.1) ≠ 0 ∧ 0 ≤ D z :=
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_posDef_loopParam a hspan)).mono
      fun z hz => ⟨hz.1, hz.2.det_pos.ne', by
        simp only [D, sd_euclQuad_eq_weighted_lineSquares]
        exact Finset.sum_nonneg fun i _ => mul_nonneg ((simplexPoint_mem_stdSimplex hz.1).1 i)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  have hZ : Continuous (simplexPoint : (Fin n → ℝ) → Fin (n + 1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  have hDm : Measurable D := by
    have : Continuous D := by
      simp only [D, sd_euclQuad_eq_weighted_lineSquares]
      fun_prop
    exact this.measurable
  have hInv : ∀ s t, Measurable fun x => (symanzikMatrix a (simplexPoint x))⁻¹ s t := fun s t => by
    have hA : Continuous fun x => symanzikMatrix a (simplexPoint x) :=
      continuous_matrix fun s t => by simp only [symanzikMatrix, of_apply]; fun_prop
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hA.matrix_det.measurable.inv.mul (hA.matrix_adjugate.matrix_elem s t).measurable
  have hVm : ∀ y, Measurable fun z => V z y := fun y => by
    have h : Measurable fun x => symanzikV a (mom y) M (simplexPoint x) := by
      simp only [symanzikV, symanzikVector, Minkowski.dot_eq]
      exact .sub (by fun_prop) (Finset.measurable_sum _ fun s _ =>
        Finset.measurable_sum _ fun t _ => (hInv s t).mul (by fun_prop))
    exact h.comp measurable_fst
  have hN : Measurable fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      eval (fun j => wickArg z.2 j - (loopParamShift a q z.1 j.1 j.2 : ℂ)) R := by
    have hS := sd_measurable_loopParamShift a q
    refine R.continuous_eval.measurable.comp (measurable_pi_iff.2 fun j => ?_)
    refine .sub ?_ (by fun_prop)
    unfold wickArg
    split_ifs <;> fun_prop
  have h := differentiableAt_integral_poly_div_add (μ := ν) (N := n + 1) (y₀ := y₀)
    (A := fun z _ => eval (fun j => wickArg z.2 j - (loopParamShift a q z.1 j.1 j.2 : ℂ)) R)
    (D := fun z => (D z : ℂ)) (V := fun z y => (V z y : ℂ)) (fun _ => IsLoopPoly.const (n:=0) _)
    (fun z => isLoopPoly_symanzikV_loopParam a M hmom _) (by fun_prop) (fun y => by fun_prop)
    (fun y => ⟨_, hae.mono fun z hz => norm_symanzikV_le a M hz.1 hz.2.1 (mom y)⟩) hc
    (hae.mono fun z hz => ?_) fun _ => ?_
  · exact h
  · rw [← ofReal_add, norm_real]
    exact ((hV _ hz.1 hz.2.1).trans (le_add_of_nonneg_left hz.2.2)).trans (le_abs_self _)
  · refine hDom.mono' (hN.mul (by fun_prop)).aestronglyMeasurable
      (hae.mono fun z hz => ?_)
    have h1 := hV _ hz.1 hz.2.1
    rw [norm_mul, norm_inv, norm_pow, ← ofReal_add, norm_real]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (add_pos_of_nonneg_of_pos hz.2.2 hc) _)
      (pow_le_pow_left₀ (add_nonneg hz.2.2 hc.le) ?_ _)) (norm_nonneg _)
    exact (add_le_add_right h1 _).trans (le_abs_self _)

theorem same_panel (h : KernelInt a p M R) :
    pvL a p M R = (n.factorial:ℂ) * I^L * panel a M p p R := by
  have hi : Integrable (kernelFn a M p p R) (domain n L) := by
    unfold kernelFn
    simpa only [component,domain,KernelInt,euclNumeratorKernelLoopParam,ofReal_zero,
      zero_mul,sub_zero,div_eq_mul_inv] using h
  rw [pvL,panel,domain,integral_const_mul,mul_assoc,integral_prod _ hi]
  simp only [kernelFn,component,euclNumeratorKernelLoopParam,ofReal_zero,zero_mul,sub_zero,
    div_eq_mul_inv]

end Shell

end
end QED.OpenCatalogue.Routing
end
