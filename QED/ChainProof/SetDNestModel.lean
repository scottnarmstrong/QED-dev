/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDNestDiagonal
public import QED.ChainProof.SetDNestAnchor

/-! # The model expressed in the anchored cyclic words -/

public section

open Complex

namespace QED.ChainProof.SetDNest

open QED.WickModel QED.TwoLoop QED.ChainProof.SetDLink QED.ChainProof.SetANest

/-- The factor from the three-loop measure, seven vertices and nine lines. -/
@[expose] noncomputable def sdModelNorm (P : Params) : ℂ :=
  (((2 * Real.pi) ^ (4 * 3) : ℝ) : ℂ)⁻¹ * ((I * P.e) ^ 7 * (1 / I) ^ 9)

/-- Contract a loop expression with the open line and sum with the model's flavour weights. -/
@[expose] noncomputable def sdModelPack (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (α β : Fin 4)
    (box : ℝ → (Fin 3 → Fin 4) → ℂ) : ℂ :=
  sdModelNorm P * ∑ u₁, ∑ u₀, ∑ u₂,
    sdExterior P (Φ.mass Φ.openLine) p q ℓ ![u₀, u₁, u₂] α β *
      ∑ f, (Φ.coeff f : ℂ) * box (Φ.mass f) ![u₀, u₁, u₂]

private theorem sd_lor_partner (i : Fin 6) (u : Fin 3 → Fin 4) (μ : Fin 4) (j : Fin 3) :
    sdLor i u μ (partnersSD i j) = u j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The individual anchored loop expression with the open-line photon labels. -/
@[expose] noncomputable def sdAnchoredDiagram (M ε : ℝ) (i : Fin 6) (q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (G : SetDSpinMatrix) : ℂ :=
  let a := sdIndependentOrder i 0
  let b := sdIndependentOrder i 1
  sdAnchoredBox M ε (Dirac.gamma (u a)) (Dirac.gamma (u b)) (Dirac.gamma (u 2))
    G (ℓ 2) (sdAbsorbed q ℓ a) (sdAbsorbed q ℓ b) q (sdGap i)

private theorem sd_pack_reorder {F : Type*} [Fintype F]
    (c : F → ℂ) (J K : ℂ) (A : Fin 4 → Fin 4 → Fin 4 → ℂ)
    (B : F → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    J * (∑ f, c f * (K * ∑ u₁, ∑ u₀, ∑ u₂, A u₁ u₀ u₂ * B f u₁ u₀ u₂)) =
      (J * K) * ∑ u₁, ∑ u₀, ∑ u₂, A u₁ u₀ u₂ * ∑ f, c f * B f u₁ u₀ u₂ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-- The Wick factorization after reanchoring each box at the dependent photon. -/
theorem sd_routedIntegrand_anchored (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (i : Fin 6) (p q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (α β μ : Fin 4) :
    routedIntegrand P Φ D (repSD i) 0 3 (fun _ => p) (fun _ => q)
      (sdMom i p q ![ℓ 0, ℓ 1, ℓ 2 + sdAnchorShift i q (sdAbsorbed q ℓ)])
        (fun _ => α) (fun _ => β) (fun _ => μ) =
      sdModelPack P Φ p q ℓ α β fun M u => sdAnchoredDiagram M P.ε i q ℓ u (Dirac.gamma μ) := by
  have he (u : Fin 3 → Fin 4) :
      sdExterior P (Φ.mass Φ.openLine) p q ![ℓ 0, ℓ 1, ℓ 2 + sdAnchorShift i q (sdAbsorbed q ℓ)]
          u α β = sdExterior P (Φ.mass Φ.openLine) p q ℓ u α β := rfl
  have hμ (u : Fin 3 → Fin 4) : sdLor i u μ 3 = μ := rfl
  rw [routedIntegrand, sd_regulatedAmplitude_diagonal]
  simp only [sd_open_eq_exterior, he, sd_trace_anchored, sd_lor_partner, hμ]
  exact sd_pack_reorder (fun f => (Φ.coeff f : ℂ)) _ _ _ _

/-- The value of each model box on its dependent-photon routing. -/
theorem contractionValue_repSD_anchored (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (i : Fin 6) (p' p : Fin 4 → ℝ) (α β μ : Fin 4) :
    Graded.contractionValue P Φ D (repSD i) 0 (fun _ => p') (fun _ => p) (fun _ => p' - p)
        (fun _ => α) (fun _ => β) (fun _ => μ) =
      jointEnergyFirstIntegral 3 fun ℓ => sdModelPack P Φ p (p' - p) ℓ α β
        (fun M u => sdAnchoredDiagram M P.ε i (p' - p) ℓ u (Dirac.gamma μ)) := by
  rw [contractionValue_repSD, ← sd_joint_reanchor i (p' - p)]
  exact congrArg _ (funext fun ℓ => sd_routedIntegrand_anchored P Φ D i p (p' - p) ℓ α β μ)

/-- The three anchored gap terms in each of the two cyclic orientations. -/
theorem sd_sum_anchoredDiagram (M ε : ℝ) (q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (G : SetDSpinMatrix) :
    ∑ i : Fin 6, sdAnchoredDiagram M ε i q ℓ u G =
      sdAnchoredBoxes M ε (Dirac.gamma (u 0)) (Dirac.gamma (u 1)) (Dirac.gamma (u 2))
          G (ℓ 2) (ℓ 0) (ℓ 1) q +
        sdAnchoredBoxes M ε (Dirac.gamma (u 1)) (Dirac.gamma (u 0)) (Dirac.gamma (u 2))
          G (ℓ 2) (ℓ 1) (ℓ 0) q := by
  rw [← sd_sum_anchoredBox, ← sd_sum_anchoredBox, Fin.sum_univ_six,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp [sdAnchoredDiagram, sdGap, sdIndependentOrder, sdAbsorbed]
  ring

end QED.ChainProof.SetDNest

end
