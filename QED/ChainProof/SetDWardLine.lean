/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.OneLoop.ElectronPropagator
import QED.GradedProof.VP2FWardAlg

/-! # The fermion line Ward identity for set (d) -/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.TwoLoop.Bridge

/-- The product of two regulated fermion propagators with the momentum insertion between them. -/
theorem electronPropagator_ward (M ε : ℝ) (hε : 0 < ε) (k p : Fin 4 → ℝ) :
    QED.OneLoop.electronPropagator M ε (k + p) * Dirac.slash k *
        QED.OneLoop.electronPropagator M ε p =
      QED.OneLoop.electronPropagator M ε p - QED.OneLoop.electronPropagator M ε (k + p) +
        ((ε : ℂ) * I * ((((Minkowski.dot (k + p) (k + p) + M ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I) *
          (((Minkowski.dot p p + M ^ 2 : ℝ) : ℂ) - (ε : ℂ) * I))⁻¹) • Dirac.slash k := by
  change (propDenom M ε (k + p))⁻¹ • electronNumerator M (k + p) * Dirac.slash k *
      ((propDenom M ε p)⁻¹ • electronNumerator M p) =
    (propDenom M ε p)⁻¹ • electronNumerator M p -
      (propDenom M ε (k + p))⁻¹ • electronNumerator M (k + p) +
      ((ε : ℂ) * I * (propDenom M ε (k + p) * propDenom M ε p)⁻¹) • Dirac.slash k
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, QED.GradedProof.VP2.wardF_num]
  have ha := propDenom_ne_zero (M := M) hε.ne' (k + p)
  have hb := propDenom_ne_zero (M := M) hε.ne' p
  simp only [smul_add, smul_sub, smul_smul, mul_inv_rev]
  field_simp [ha, hb]

end QED.ChainProof.SetDNest

end
