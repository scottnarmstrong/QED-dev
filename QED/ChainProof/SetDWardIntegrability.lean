/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardRemainderIntegral
public import QED.ChainProof.SetDWardTriangleIntegral
public import QED.ChainProof.SetDWardValue

/-! # All pieces of the fixed-regulator Ward decomposition have joint integrals -/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.TwoLoop
open QED.TwoLoop.ClassIntegrable (jointEnergyFirstIntegrable_add)
open QED.TwoLoop.ClassLimit (jointEnergyFirstIntegrable_const_mul)
open QED.GradedProof.X0 (jointEnergyFirstIntegrable_sum')
open QED.ChainProof.SetALink (IntHypA)
open QED.OneLoop (electronPropagator)

/-- The weighted integrand for a differentiated box with its current held fixed. -/
@[expose] noncomputable def sdModelDerivative (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p q v : Fin 4 → ℝ) (α β : Fin 4) (G : SetDSpinMatrix)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  sdModelPack P Φ p q ℓ α β (fun M u => sdWardBoxesDeriv M P.ε q v ℓ u G)

/-- The weighted, undifferentiated endpoint triangles. -/
@[expose] noncomputable def sdModelTriangle (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p q : Fin 4 → ℝ) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  sdModelPack P Φ p q ℓ α β (fun M u => sdWardTriangle M P.ε q ℓ u)

/-- The total loop derivative of the endpoint triangles. -/
@[expose] noncomputable def sdModelTotalDerivative (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p q v : Fin 4 → ℝ) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  sdModelPack P Φ p q ℓ α β (fun M u => sdWardTriangleDeriv M P.ε q v ℓ u)

/-- The regulator remainder without the factor `iε`. -/
@[expose] noncomputable def sdModelRemainder (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p q v : Fin 4 → ℝ) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  sdModelPack P Φ p q ℓ α β (fun M u => sdWardRemainderDeriv M P.ε q v ℓ u)

private theorem sd_joint_pack {F : Type} [Fintype F] (P : Params) (Φ : Lepton.Flavors F)
    (p q : Fin 4 → ℝ) (α β : Fin 4)
    (g : ℝ → (Fin 3 → Fin 4 → ℝ) → (Fin 3 → Fin 4) → ℂ)
    (hg : ∀ u, jointEnergyFirstIntegrable 3 fun ℓ =>
      sdExterior P (Φ.mass Φ.openLine) p q ℓ u α β * ∑ f, (Φ.coeff f : ℂ) * g (Φ.mass f) ℓ u) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdModelPack P Φ p q ℓ α β (fun M u => g M ℓ u) := by
  unfold sdModelPack
  refine jointEnergyFirstIntegrable_const_mul _ ?_
  exact jointEnergyFirstIntegrable_sum' Finset.univ fun i _ =>
    jointEnergyFirstIntegrable_sum' Finset.univ fun j _ =>
      jointEnergyFirstIntegrable_sum' Finset.univ fun k _ => hg ![j, i, k]

private theorem sd_joint_weighted {F : Type} [Fintype F] (P : Params) (Φ : Lepton.Flavors F)
    (p q : Fin 4 → ℝ) (α β : Fin 4)
    (g : ℝ → (Fin 3 → Fin 4 → ℝ) → (Fin 3 → Fin 4) → ℂ)
    (hg : ∀ M u, jointEnergyFirstIntegrable 3 fun ℓ =>
      sdExterior P (Φ.mass Φ.openLine) p q ℓ u α β * g M ℓ u) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdModelPack P Φ p q ℓ α β (fun M u => g M ℓ u) := by
  refine sd_joint_pack P Φ p q α β g fun u => ?_
  simp only [Finset.mul_sum]
  refine jointEnergyFirstIntegrable_sum' Finset.univ fun f _ => ?_
  have h := jointEnergyFirstIntegrable_const_mul (Φ.coeff f : ℂ) (hg (Φ.mass f) u)
  simpa only [mul_left_comm] using h

private theorem sd_differentiableAt_gap (M ε : ℝ) (hε : 0 < ε) (A B C G : SetDSpinMatrix)
    (L a b q v : Fin 4 → ℝ) (j : Fin 3) :
    DifferentiableAt ℝ (fun t : ℝ => sdAnchoredBox M ε A B C G L a b (q + t • v) j) 0 := by
  simp only [sd_anchoredBox_eq_slotTrace]
  exact sd_differentiableAt_maskedWord M ε hε (sdSlotGammas A B C G j) (fun _ => false)
    j L a b q v

private theorem sd_joint_deriv_cyclic (P : Params) (hε : 0 < P.ε) (m M : ℝ) (p q v : Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool) (A B C G : SetDSpinMatrix) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdExterior P m p q ℓ u α β *
      deriv (fun t : ℝ => sdAnchoredBoxes M P.ε A B C G (ℓ 2)
        (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) (q + t • v)) 0 := by
  have he (ℓ : Fin 3 → Fin 4 → ℝ) :
      deriv (fun t : ℝ => sdAnchoredBoxes M P.ε A B C G (ℓ 2)
        (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) (q + t • v)) 0 =
      ∑ j : Fin 3, deriv (fun t : ℝ => sdAnchoredBox M P.ε A B C G (ℓ 2)
        (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) (q + t • v) j) 0 := by
    simp only [← sd_sum_anchoredBox]
    exact (HasDerivAt.fun_sum fun j _ => (sd_differentiableAt_gap M P.ε hε A B C G
      (ℓ 2) _ _ q v j).hasDerivAt).deriv
  simp only [he, Finset.mul_sum]
  exact jointEnergyFirstIntegrable_sum' Finset.univ fun j _ =>
    sd_joint_deriv_anchoredBox P hε m M p q v u α β o j A B C G

theorem sd_joint_modelDerivative (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (hε : 0 < P.ε) (p q v : Fin 4 → ℝ) (α β : Fin 4) (G : SetDSpinMatrix) :
    jointEnergyFirstIntegrable 3 (sdModelDerivative P Φ p q v α β G) := by
  refine sd_joint_weighted P Φ p q α β _ fun M u => ?_
  simp only [sdWardBoxesDeriv, sdOrientations, mul_add]
  exact jointEnergyFirstIntegrable_add
    (sd_joint_deriv_cyclic P hε _ M p q v u α β false _ _ _ G)
    (sd_joint_deriv_cyclic P hε _ M p q v u α β true _ _ _ G)

theorem sd_joint_modelRemainder (P : Params) {F : Type} [Fintype F] (Φ : Lepton.Flavors F)
    (hε : 0 < P.ε) (p q v : Fin 4 → ℝ) (α β : Fin 4) :
    jointEnergyFirstIntegrable 3 (sdModelRemainder P Φ p q v α β) := by
  refine sd_joint_weighted P Φ p q α β _ fun M u => ?_
  simp only [sdWardRemainderDeriv, sdOrientations, mul_add]
  exact jointEnergyFirstIntegrable_add
    (sd_joint_deriv_anchoredRemainder P hε _ M p q v u α β false _ _ _)
    (sd_joint_deriv_anchoredRemainder P hε _ M p q v u α β true _ _ _)

private theorem sd_triangleMom_rewrite (o : Bool) (q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    (fun i => sdTriangleMomentum o q ℓ i) =
      ![q + ℓ 2, q + ℓ 2 - ℓ (if o then 1 else 0), q + ℓ 2 - ℓ (if o then 1 else 0) -
        ℓ (if o then 0 else 1)] := by
  funext i
  cases o <;> fin_cases i <;> simp [sdTriangleMomentum] <;> abel

theorem sd_joint_modelTriangle (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F) (hH : IntHypA P Φ D rep)
    (p q : Fin 4 → ℝ) (α β : Fin 4) :
    jointEnergyFirstIntegrable 3 (sdModelTriangle P Φ p q α β) := by
  refine sd_joint_pack P Φ p q α β _ fun u => ?_
  simp only [sdWardTriangle, sdOrientations, mul_add, Finset.sum_add_distrib]
  have hi (o : Bool) :=
    sd_joint_PV_triangle P Φ D rep hH p q u α β o
      (u (if o then 1 else 0)) (u (if o then 0 else 1)) (u 2)
  have he₀ (ℓ : Fin 3 → Fin 4 → ℝ) := congrFun (sd_triangleMom_rewrite false q ℓ)
  have he₁ (ℓ : Fin 3 → Fin 4 → ℝ) := congrFun (sd_triangleMom_rewrite true q ℓ)
  have h₀ := hi false
  have h₁ := hi true
  simp only [he₀, he₁, Bool.false_eq_true, ite_false, ite_true, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h₀ h₁
  exact jointEnergyFirstIntegrable_add h₀ h₁

/-- The box sum is integrable under the model's regulator hypotheses. -/
theorem sd_joint_modelBoxes (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F) (hH : IntHypA P Φ D rep)
    (p' p : Fin 4 → ℝ) (α β ρ : Fin 4) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdModelPack P Φ p (p' - p) ℓ α β
      (fun M u => sdWardBoxes M P.ε (p' - p) ℓ u (Dirac.gamma ρ)) := by
  simp only [← sd_six_boxes_eq]
  have hs := jointEnergyFirstIntegrable_sum' Finset.univ
    (fun i _ => sd_joint_model_diagram P Φ D rep hH i p' p α β ρ)
  refine (congrArg _ (funext fun ℓ => ?_)).mp hs
  unfold sdModelPack
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_comm

/-- The total derivative has both integrable stages, by the pointwise Ward equation and the
integrability of the box and remainder terms. -/
theorem sd_joint_modelTotalDerivative (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F) (hH : IntHypA P Φ D rep)
    (p' p : Fin 4 → ℝ) (α β ρ : Fin 4) :
    jointEnergyFirstIntegrable 3
      (sdModelTotalDerivative P Φ p (p' - p) (sdRaisedDirection ρ) α β) := by
  let q := p' - p
  let v := sdRaisedDirection ρ
  have hV := sd_joint_modelBoxes P Φ D rep hH p' p α β ρ
  have hW := sd_joint_modelDerivative P Φ hH.hε p q v α β (Dirac.slash q)
  have hR := sd_joint_modelRemainder P Φ hH.hε p q v α β
  have h := jointEnergyFirstIntegrable_add
    (jointEnergyFirstIntegrable_add (jointEnergyFirstIntegrable_const_mul (-1) hV)
      (jointEnergyFirstIntegrable_const_mul (-1) hW))
    (jointEnergyFirstIntegrable_const_mul ((P.ε : ℂ) * I) hR)
  refine (congrArg _ (funext fun ℓ => ?_)).mp h
  have hw := sd_wardModelKernels P Φ hH.hε p q v ℓ α β
  rw [show Dirac.slash v = Dirac.gamma ρ from sd_slash_raisedDirection ρ] at hw
  change _ = sdModelPack P Φ p q ℓ α β (fun M u => sdWardTriangleDeriv M P.ε q v ℓ u)
  unfold sdModelDerivative sdModelRemainder
  linear_combination -hw

end QED.ChainProof.SetDNest

end
