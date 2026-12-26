/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetDWardParamEuclidean, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenDominated

/-!
# Continuity of the shifted kernel at an interior simplex point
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

open QFT.PowerSimplex QED.TwoLoop.LoopBound
variable {t : ℕ}


variable (S : ProjLines L (Fin (t+1))) (p : Fin (t+1) → Vec) (R : PSpace L)
variable {x : Point t}

theorem inner_inv (hu : symanzikU S.α (simplexPoint x) ≠ 0) (i j : Fin L) :
    ContinuousAt (fun y => (symanzikMatrix S.α (simplexPoint y))⁻¹ i j) x := by
  have hZ : Continuous (simplexPoint : Point t → Fin (t+1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  have hA : Continuous fun x => symanzikMatrix S.α (simplexPoint x) := by
    refine continuous_matrix fun s t => ?_
    simp only [symanzikMatrix, of_apply]
    fun_prop
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  exact (hA.matrix_det.continuousAt.inv₀ hu).mul
    (hA.matrix_adjugate.matrix_elem i j).continuousAt

private theorem sum_at {ι : Type} (s : Finset ι) {f : ι → Point t → ℝ}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finsetSum s h

theorem inner_shift (hu : symanzikU S.α (simplexPoint x) ≠ 0) (i : Fin L) (μ : Fin 4) :
    ContinuousAt (fun y => loopParamShift S.α S.q y i μ) x := by
  have hZ : Continuous (simplexPoint : Point t → Fin (t+1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  induction μ using Fin.cases <;>
    simp only [loopParamShift,loopMomenta,Fin.cons_zero,Fin.cons_succ,energyShift,spatialShift,
      mulVec,dotProduct,coefVec] <;>
    exact sum_at _ fun j _ => (inner_inv S hu i j).mul (by fun_prop)

theorem inner_value (hu : symanzikU S.α (simplexPoint x) ≠ 0) :
    ContinuousAt (fun y => symanzikV S.α p S.M (simplexPoint y)) x := by
  have hZ : Continuous (simplexPoint : Point t → Fin (t+1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  simp only [symanzikV,symanzikVector,Minkowski.dot_eq]
  exact .sub (by fun_prop) (sum_at _ fun i _ =>
    sum_at _ fun j _ => (inner_inv S hu i j).mul (by fun_prop))

def core (x : Point t) (ℓ : Euclidean L) := kernelFn S.α S.M p S.q R (x,ℓ)

theorem inner (hx : x ∈ inside t)
    (hu : symanzikU S.α (simplexPoint x) ≠ 0)
    (hv : 0 < symanzikV S.α p S.M (simplexPoint x)) :
    Continuous (core S p R x) ∧ ∀ ℓ, ContinuousAt (fun y => core S p R y ℓ) x := by
  have hZ : Continuous (simplexPoint : Point t → Fin (t+1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  have hne (ℓ : Euclidean L) :
      ((euclQuad (symanzikMatrix S.α (simplexPoint x)) ℓ:ℂ) +
        (symanzikV S.α p S.M (simplexPoint x):ℂ))^(t+1) ≠ 0 := by
    rw [← ofReal_add]
    exact pow_ne_zero _ (ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (raw_nn S hx ℓ) hv).ne')
  simp only [core,kernelFn,component]
  constructor
  · refine Continuous.div (R.continuous_eval.comp (continuous_pi fun j => ?_)) ?_ hne
    · change Continuous fun a : Euclidean L => wickArg a j - (loopParamShift S.α S.q x j.1 j.2 : ℂ)
      unfold wickArg; split_ifs <;> fun_prop
    · simp only [sd_euclQuad_eq_weighted_lineSquares]; fun_prop
  · intro ℓ
    refine ContinuousAt.div (R.continuous_eval.continuousAt.comp
      (continuousAt_pi.mpr fun j => continuousAt_const.sub
        (continuous_ofReal.continuousAt.comp (inner_shift S hu j.1 j.2)))) ?_ (hne ℓ)
    exact ((show ContinuousAt (fun y =>
      (euclQuad (symanzikMatrix S.α (simplexPoint y)) ℓ:ℂ)) x by
        simp only [sd_euclQuad_eq_weighted_lineSquares]; fun_prop).add
        (continuous_ofReal.continuousAt.comp (inner_value S p hu))).pow _

end Shell

end
end QED.OpenCatalogue.Routing
end
