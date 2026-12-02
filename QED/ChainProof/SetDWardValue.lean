/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardKernel
public import QED.ChainProof.SetALinkInt
import QED.ChainProof.SetDLinkIntB
import QED.GradedProof.SE2Decomp

/-! # The sum of model values in the anchored routing -/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.TwoLoop QED.ChainProof.SetDLink QED.ChainProof.SetANest
open QED.ChainProof.SetALink (IntHypA)
open QED.GradedProof.SE2 (jointEnergyFirstIntegral_sum)
open QED.GradedProof.X0 (jointEnergyFirstIntegrable_sum')

/-- The diagonal entry of the metric raises the differentiation index. -/
@[expose] def sdRaisedDirection (ρ : Fin 4) : Fin 4 → ℝ :=
  Pi.single ρ (Minkowski.metric ρ ρ)

theorem sd_slash_raisedDirection (ρ : Fin 4) :
    Dirac.slash (sdRaisedDirection ρ) = Dirac.gamma ρ := by
  have he : Minkowski.lower (sdRaisedDirection ρ) = Pi.single ρ 1 := by
    funext j
    rw [Minkowski.lower_eq]
    fin_cases ρ <;> fin_cases j <;> simp [sdRaisedDirection, Minkowski.metric]
  simp [Dirac.slash, he, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private theorem sd_modelPack_sum {ι : Type*} (s : Finset ι) (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (α β : Fin 4)
    (box : ι → ℝ → (Fin 3 → Fin 4) → ℂ) :
    ∑ i ∈ s, sdModelPack P Φ p q ℓ α β (box i) =
      sdModelPack P Φ p q ℓ α β (fun M u => ∑ i ∈ s, box i M u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sdModelPack]
  | insert i s hi ih => simp only [Finset.sum_insert hi, sd_modelPack_add, ih]

/-- The regulated integrand remains integrable when each box is reanchored independently. -/
theorem sd_joint_model_diagram (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (rep : F → F)
    (hH : IntHypA P Φ D rep) (i : Fin 6) (p' p : Fin 4 → ℝ) (α β μ : Fin 4) :
    jointEnergyFirstIntegrable 3 fun ℓ => sdModelPack P Φ p (p' - p) ℓ α β
      (fun M u => sdAnchoredDiagram M P.ε i (p' - p) ℓ u (Dirac.gamma μ)) := by
  have hp : (fun _ : Fin 1 => p') 0 = (fun _ : Fin 1 => p) 0 +
      (fun _ : Fin 1 => p' - p) 0 := by
    change p' = p + (p' - p)
    abel
  have h₀ := classIntA_repSD i P Φ D rep hH (fun _ => p') (fun _ => p) (fun _ => p' - p)
    hp (fun _ => α) (fun _ => β) (fun _ => μ)
  have h₁ := sd_jointIntegrable_of_frozen P Φ D i p' p α β μ h₀
  have h₂ := sd_joint_reanchor_integrable i (p' - p) _ h₁
  simpa only [sd_routedIntegrand_anchored] using h₂

/-- At fixed regulators, the sum of the six model values is the energy-first integral of the
two anchored cyclic expressions. The closed-loop flavour sum is inside the integral. -/
theorem sd_sum_contractionValue_anchored (P : Params)
    {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (rep : F → F) (hH : IntHypA P Φ D rep) (p' p : Fin 4 → ℝ) (α β μ : Fin 4) :
    (∑ i : Fin 6, Graded.contractionValue P Φ D (repSD i) 0 (fun _ => p') (fun _ => p)
        (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)) =
      jointEnergyFirstIntegral 3 fun ℓ =>
        sdModelPack P Φ p (p' - p) ℓ α β
          (fun M u => sdWardBoxes M P.ε (p' - p) ℓ u (Dirac.gamma μ)) := by
  simp only [contractionValue_repSD_anchored]
  let g (i : Fin 6) (ℓ : Fin 3 → Fin 4 → ℝ) :=
    sdModelPack P Φ p (p' - p) ℓ α β
      (fun M u => sdAnchoredDiagram M P.ε i (p' - p) ℓ u (Dirac.gamma μ))
  have h := jointEnergyFirstIntegral_sum Finset.univ (fun _ => 1) g
    (fun i _ => sd_joint_model_diagram P Φ D rep hH i p' p α β μ)
  simp only [one_mul] at h
  rw [← h]
  refine congrArg _ (funext fun ℓ => ?_)
  exact (sd_modelPack_sum Finset.univ P Φ p (p' - p) ℓ α β
    (fun i M u => sdAnchoredDiagram M P.ε i (p' - p) ℓ u (Dirac.gamma μ))).trans
      (congrArg _ (funext fun M => funext fun u => sd_six_boxes_eq M P.ε (p' - p) ℓ u _))

end QED.ChainProof.SetDNest

end
