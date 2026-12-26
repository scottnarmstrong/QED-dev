/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetDModelGaussian, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenPanel
public import QED.ChainProof.SetDModelGaussian

/-!
# Eliminate all Euclidean loop momenta by a finite Wick recursion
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
variable (a : Fin (n+1) → Fin L → ℝ) (M : Fin (n+1) → ℝ)
    (p q : Fin (n+1) → Vec) (R : PSpace L)

open SetDModel

def contracted (x : Fin n → ℝ) : ℂ :=
  sdModelWickClosed (symanzikMatrix a (simplexPoint x))
    (symanzikV a p M (simplexPoint x)) (n+1) (R.totalDegree+1)
    (sdModelTranslatePolynomial R (loopParamShift a q x))

theorem eval_move (s : Fin L → Vec) (z : Fin L × Fin 4 → ℂ) :
    eval z (sdModelTranslatePolynomial R s) = eval (fun j => z j - (s j.1 j.2 : ℂ)) R := by
  change eval z (eval₂ C (fun j => X j - C (s j.1 j.2 : ℂ)) R) = _
  rw [← eval_assoc]
  change eval (fun j => eval z (X j - C (s j.1 j.2 : ℂ))) R = _
  simp only [map_sub,eval_X,eval_C]

theorem contract_one (x : Fin n → ℝ) (hA : (symanzikMatrix a (simplexPoint x)).PosDef)
    (hV : 0 < symanzikV a p M (simplexPoint x))
    (hd : R.totalDegree + 4 * L < 2 * (n+1)) :
    (∫ ℓ, kernelFn a M p q R (x,ℓ)) = contracted a M p q R x := by
  have hg : (sdModelTranslatePolynomial R (loopParamShift a q x)).totalDegree ≤ R.totalDegree := by
    refine totalDegree_eval₂Hom_le_loopWick R _ fun j => ?_
    exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X j)
  rw [contracted,← sdModel_wickIntegral_eq_closed_of_pos hA hV _ (by omega) (by omega)]
  simp only [kernelFn,component,wickIntegral,eval_move,div_eq_mul_inv]

theorem contract_panel (hs : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hv : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      0 < symanzikV a p M (simplexPoint x)) (hd : R.totalDegree + 4 * L < 2 * (n+1))
    (hi : Integrable (kernelFn a M p q R) (domain n L)) :
    IntegrableOn (contracted a M p q R) (simplexSet n) ∧
    panel a M p q R = ∫ x in simplexSet n, contracted a M p q R x := by
  have he : ∀ᵐ x ∂volume.restrict (simplexSet n),
      (∫ ℓ, kernelFn a M p q R (x,ℓ)) = contracted a M p q R x := by
    filter_upwards [ae_posDef_loopParam a hs] with x hx
    exact contract_one a M p q R x hx.2 (hv x hx.1 hx.2.det_pos.ne') hd
  unfold domain at hi
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  rw [panel,domain,integral_prod _ hi]
  exact integral_congr_ae he

end Shell

end
end QED.OpenCatalogue.Routing
end
