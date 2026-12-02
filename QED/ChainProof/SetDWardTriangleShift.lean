/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardIntegrability
public import QED.ChainProof.SetDWardTriangleDeriv

/-! # The triangle primitive and tangent in the closed-loop direction -/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.WickModel
open QED.OneLoop (electronPropagator)

/-- Translate just the innermost momentum. -/
@[expose] def sdShiftInner (ℓ : Fin 3 → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![ℓ 0, ℓ 1, ℓ 2 + t • v]

theorem sd_triangleMomentum_shift (o : Bool) (q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (t : ℝ) (i : Fin 3) :
    sdTriangleMomentum o q (sdShiftInner ℓ v t) i = sdTriangleMomentum o q ℓ i + t • v := by
  cases o <;> fin_cases i <;> simp [sdTriangleMomentum, sdShiftInner] <;> abel

theorem sd_exterior_shift (P : Params) (m : ℝ) (p q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) (u : Fin 3 → Fin 4) (α β : Fin 4) :
    sdExterior P m p q (sdShiftInner ℓ v t) u α β = sdExterior P m p q ℓ u α β := rfl

/-- One oriented triangle term, including the exterior factor for its three Lorentz indices. -/
@[expose] noncomputable def sdTriangleTerm (P : Params) (m M : ℝ) (p q : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  let S i := electronPropagator M P.ε (sdTriangleMomentum o q ℓ i)
  sdExterior P m p q ℓ u α β *
    sdTriangleWord (Dirac.gamma (u (if o then 1 else 0)))
      (Dirac.gamma (u (if o then 0 else 1))) (Dirac.gamma (u 2)) (S 0) (S 1) (S 2)

/-- The derivative of the oriented triangle term under translation of its loop momentum. -/
@[expose] noncomputable def sdTriangleTermDeriv (P : Params) (m M : ℝ) (p q v : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  sdExterior P m p q ℓ u α β *
    sdTriangleTangent M P.ε (Dirac.gamma (u (if o then 1 else 0)))
      (Dirac.gamma (u (if o then 0 else 1))) (Dirac.gamma (u 2)) (sdTriangleMomentum o q ℓ) v

theorem sd_hasDerivAt_triangleTerm (P : Params) (hε : 0 < P.ε) (m M : ℝ) (p q v : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) :
    HasDerivAt (fun t => sdTriangleTerm P m M p q u α β o (sdShiftInner ℓ v t))
      (sdTriangleTermDeriv P m M p q v u α β o ℓ) 0 := by
  have h := sd_hasDerivAt_triangleTangent M P.ε hε (Dirac.gamma (u (if o then 1 else 0)))
    (Dirac.gamma (u (if o then 0 else 1))) (Dirac.gamma (u 2)) (sdTriangleMomentum o q ℓ) v 0
  simpa only [sdTriangleTerm, sdTriangleTermDeriv, sd_exterior_shift, sd_triangleMomentum_shift,
    zero_smul, add_zero] using h.const_mul (sdExterior P m p q ℓ u α β)

private theorem sd_triangleMom_agrees (o : Bool) (q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdTriangleMomentum o q ℓ =
      ![q + ℓ 2, q + ℓ 2 - ℓ (if o then 1 else 0), q + ℓ 2 - ℓ (if o then 1 else 0) -
        ℓ (if o then 0 else 1)] := by
  funext i
  cases o <;> fin_cases i <;> simp [sdTriangleMomentum] <;> abel

theorem sd_modelTriangle_sum (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (p q : Fin 4 → ℝ) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelTriangle P Φ p q α β ℓ =
      sdModelNorm P * ∑ u₁, ∑ u₀, ∑ u₂, ∑ f, (Φ.coeff f : ℂ) *
        (sdTriangleTerm P (Φ.mass Φ.openLine) (Φ.mass f) p q ![u₀, u₁, u₂] α β false ℓ +
          sdTriangleTerm P (Φ.mass Φ.openLine) (Φ.mass f) p q ![u₀, u₁, u₂] α β true ℓ) := by
  simp only [sdModelTriangle, sdModelPack, sdWardTriangle, sdOrientations, sdTriangleTerm,
    sd_triangleMom_agrees, sdAnchoredTriangle, Finset.mul_sum, Bool.false_eq_true, ite_false,
    ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem sd_modelTotalDerivative_sum (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (hε : 0 < P.ε) (p q v : Fin 4 → ℝ) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelTotalDerivative P Φ p q v α β ℓ =
      sdModelNorm P * ∑ u₁, ∑ u₀, ∑ u₂, ∑ f, (Φ.coeff f : ℂ) *
        (sdTriangleTermDeriv P (Φ.mass Φ.openLine) (Φ.mass f) p q v ![u₀, u₁, u₂] α β false ℓ +
          sdTriangleTermDeriv P (Φ.mass Φ.openLine) (Φ.mass f) p q v ![u₀, u₁, u₂] α β true ℓ) := by
  have he (t : ℝ) : q + t • v + ℓ 2 = q + ℓ 2 + t • v := by abel
  simp only [sdModelTotalDerivative, sdModelPack, sdWardTriangleDeriv, sdOrientations, he,
    sd_deriv_anchoredTriangle _ _ hε, sdTriangleTermDeriv, sd_triangleMom_agrees,
    Bool.false_eq_true, ite_false, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The model's total derivative differentiates the triangle against a closed-loop translation. -/
theorem sd_hasDerivAt_modelTriangle_shift (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (hε : 0 < P.ε) (p q v : Fin 4 → ℝ) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    HasDerivAt (fun t => sdModelTriangle P Φ p q α β (sdShiftInner ℓ v t))
      (sdModelTotalDerivative P Φ p q v α β ℓ) 0 := by
  simp only [sd_modelTriangle_sum, sd_modelTotalDerivative_sum P Φ hε]
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun u₁ _ =>
    HasDerivAt.fun_sum fun u₀ _ => HasDerivAt.fun_sum fun u₂ _ => HasDerivAt.fun_sum fun f _ => ?_)
  exact ((sd_hasDerivAt_triangleTerm P hε _ _ p q v ![u₀, u₁, u₂] α β false ℓ).fun_add
    (sd_hasDerivAt_triangleTerm P hε _ _ p q v ![u₀, u₁, u₂] α β true ℓ)).const_mul _

end QED.ChainProof.SetDNest

end
