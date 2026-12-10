/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilyDenominator
public import QED.ChainProof.SetDWordTraceRouting
public import QED.ChainProof.SetDPhotonLimGrouping
import QED.Integration.LoopWickSpatial
import QED.Integration.SpatialIntegralSix

/-!
# Canonical routing of the eight physical Schwinger parameters

The real routing change acts identically on the four Wick components.
Its determinant has absolute value one. The two orientations differ by a
permutation of the two outer closed-line labels.
-/

public section

open MeasureTheory Matrix
open QED.ChainProof.SetDWard QED.ChainProof.SetDWordTrace
open QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

/-- The soft family reverses the outer closed labels in the second orientation. -/
@[expose] def sdModelSoftToFamily (o : Bool) : Equiv.Perm (Fin 8) :=
  if o then Equiv.swap 5 7 else Equiv.refl _

/-- The label of each of the nine model lines agrees with its soft representative. -/
theorem sdModel_traceLine_eq_softToFamily (o : Bool) (g : Fin 3) (i : Fin 9) :
    sdWordTraceLine o g i = (sdModelSoftToFamily o (sdSoftClass g i)).castSucc := by
  revert o g i
  decide +kernel

/-- Applying the real routing to the centered Euclidean integration variables
preserves the loop integral. -/
theorem sdModel_integral_routeReal (o : Bool) (f : (Fin 3 → Fin 4 → ℝ) → ℂ) :
    (∫ ℓ, f (sdWordTraceRouteReal o ℓ)) = ∫ ℓ, f ℓ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := (sdWordTraceRouteMatrix o).map ((↑) : ℤ → ℝ)
  let B := blockDiagonal (fun _ : Fin 4 => A)
  let e := MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ
  have he : MeasurePreserving e volume volume := measurePreserving_loopWick_curry 3 4
  have hdet : B.det = 1 := by
    simp only [B, det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hA : A.det = ((sdWordTraceRouteMatrix o).det : ℝ) := by
      exact ((Int.castRingHom ℝ).map_det (sdWordTraceRouteMatrix o)).symm
    rw [hA, sdWordTrace_route_det]
    cases o <;> norm_num
  have hr (x : Fin 3 × Fin 4 → ℝ) : sdWordTraceRouteReal o (e x) = e (B *ᵥ x) := by
    funext s μ
    rw [sdWordTrace_route_apply]
    change (∑ t, (sdWordTraceRouteMatrix o s t : ℝ) * x (t, μ)) = (B *ᵥ x) (s, μ)
    rw [blockDiagonal_mulVec_apply_loopWick]
    rfl
  rw [← he.integral_comp e.measurableEmbedding (g := fun ℓ => f (sdWordTraceRouteReal o ℓ)),
    ← he.integral_comp e.measurableEmbedding (g := f)]
  simp only [hr]
  simpa only [hdet, abs_one, inv_one, one_smul, Function.comp_apply] using
    QED.Integration.Spatial.integral_comp_mulVec (N := B)
      (by rw [hdet]; exact one_ne_zero) (f ∘ e)

end QED.ChainProof.SetDModel
