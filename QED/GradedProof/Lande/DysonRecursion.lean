/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.PowerCounting.FlowPhysical
public import QED.FourLoop.PowerCounting.OriginProof
public import QED.GradedProof.Lande.DysonLow

/-!
# The Dyson recursions of the connected three-point function, at every order

For the electron theory with counterterms shared by the regulators through level `b`, and at every
order `K ≤ 2b + 1`, `ε > 0`:

* `peelIn_rec`: `G_K = H_K + ∑_{i+j=K} G_i X_j`, `X = S̃ Σ` the in-leg insertion;
* `peelOut_rec`: `H_K = J_K + ∑_{i+j=K} Y_j H_i`, `Y = Σ S̃` the out-leg insertion;
* `peelP_rec`: `J_K = V_K + ∑_{i+j=K} Q_j J_i`, `Q = Δ̃ Π` the photon-leg insertion.

`G` is the connected function, `V` the 1PI vertex. The peels of piece C of (X₁) hold at every order;
their integrability input is the engine's `PowerCounting.regularity`.
-/

@[expose] public section

namespace QED.GradedProof.Lande

open Finset Complex
open QED.WickModel (Params Contraction loopCount lineMomentum₂ VerticesConnected ExternalsAttached
  IsOnePI)
open QED.Graded QED.GradedProof.X1C
open QED.OrderNine (Ct flavors Regulated)
open QED.PowerCounting (External Uniform)

variable {P : Params} {D : Ct} {b : ℕ}

/-- **Integrability of every attached connected contraction** of graded order at most `2b + 1`. -/
theorem integrable_of_uniform (hp : Regulated P) (hu : Uniform (flavors P) D b) (hε : 0 < P.ε)
    {N nf nA : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf nA κ} (hc : External C)
    (g : Grading κ) (hg : gradedOrder κ g ≤ 2 * b + 1) (pOut pIn : Fin nf → Fin 4 → ℝ)
    (kIn : Fin nA → Fin 4 → ℝ) (αOut βIn : Fin nf → Fin 4) (μ : Fin nA → Fin 4) :
    QED.TwoLoop.jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      twoPiInv (loopCount C) * regulatedAmplitude P (flavors P) D C g pIn kIn
        (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ := by
  refine QED.TwoLoop.ClassLimit.jointEnergyFirstIntegrable_const_mul _
    (QED.PowerCounting.regularity P _ D g pIn kIn αOut βIn μ pOut hc ?_
      (QED.PowerCounting.moments hp.ha hp.hb) hε)
  intro φ _ f hf
  refine hu _ _ ?_
  have h := QED.PowerCounting.slot_bound g f.1 hf
  omega

/-- The contractions with the in-leg insertions peeled off. -/
def selH : CountSel 1 1 := fun C g => peelSelG C g ∧ ¬ peelRedIn C g

/-- The contractions with the fermion-leg insertions peeled off. -/
def selJ : CountSel 1 1 := fun C g => (peelSelG C g ∧ ¬ peelRedIn C g) ∧ ¬ peelRedOut C g

variable (hp : Regulated P) (hu : Uniform (flavors P) D b) (hε : 0 < P.ε) (r' r : Fin 4 → ℝ)
  {K : ℕ} (hK : K ≤ 2 * b + 1) (μ : Fin 4)

include hp hu hε hK

/-- **The in-leg recursion** at order `K ≤ 2b + 1`. -/
theorem peelIn_rec :
    countDysonSel P (flavors P) D peelSelG r' r K μ =
      countDysonSel P (flavors P) D selH r' r K μ +
      ∑ p ∈ antidiagonal K, countDysonSel P (flavors P) D peelSelG r' r p.1 μ *
        countDysonX P (flavors P) D r p.2 :=
  countDyson_matIn P (flavors P) D peelSelG selH r' r K
    (fun αOut βIn μ => selectedPart_peelIn P (flavors P) D peelSelG peelRedIn peel_hG K
      (fun _ g _ => peel_hmemIn g)
      (fun _ g _ => countGlueIn_injOn peelSelG g peelIn (peel_hpeelIn g))
      (fun _ g _ C hS hR => peel_hsurjIn g C hS hR) (add_sub_cancel r r').symm αOut βIn μ
      (fun _ g₁ _ h hg _ => integrable_of_uniform hp hu hε ⟨h.2.1, h.1, by norm_num⟩ g₁
        (hg.trans hK) _ _ _ _ _ _)
      (fun _ g₂ _ h hg _ => integrable_of_uniform hp hu hε (.of_one h (by norm_num)) g₂
        (hg.trans hK) _ _ _ _ _ _)) μ

/-- **The out-leg recursion** at order `K ≤ 2b + 1`. -/
theorem peelOut_rec :
    countDysonSel P (flavors P) D selH r' r K μ =
      countDysonSel P (flavors P) D selJ r' r K μ +
      ∑ p ∈ antidiagonal K, countDysonY P (flavors P) D r' p.2 *
        countDysonSel P (flavors P) D selH r' r p.1 μ :=
  countDyson_matOut P (flavors P) D selH selJ r' r K
    (fun αOut βIn μ => selectedPart_peelOut P (flavors P) D selH peelRedOut
      (fun C g h => peel_hG C g h.1) K (fun _ g _ => peelOut_hmem g)
      (fun _ g _ => countGlueOut_injOn peelOutSelH g peelOut (peelOut_hpeel g))
      (fun _ g _ C hS hR => peelOut_hsurj g C hS hR) (add_sub_cancel r r').symm αOut βIn μ
      (fun _ g₁ _ h hg _ => integrable_of_uniform hp hu hε ⟨h.1.2.1, h.1.1, by norm_num⟩ g₁
        (hg.trans hK) _ _ _ _ _ _)
      (fun _ g₂ _ h hg _ => integrable_of_uniform hp hu hε (.of_one h (by norm_num)) g₂
        (hg.trans hK) _ _ _ _ _ _)) μ

/-- **The photon-leg recursion** at order `K ≤ 2b + 1`. -/
theorem peelP_rec :
    countDysonSel P (flavors P) D selJ r' r K μ =
      countDysonSel P (flavors P) D (fun C _ => IsOnePI C) r' r K μ +
      ∑ p ∈ antidiagonal K, ∑ ν, countDysonQ P (flavors P) D (r' - r) p.2 ν μ •
        countDysonSel P (flavors P) D selJ r' r p.1 ν := by
  have hV : countDysonSel P (flavors P) D (fun C g => selJ C g ∧ ¬ peelRedP C g) r' r K μ =
      countDysonSel P (flavors P) D (fun C _ => IsOnePI C) r' r K μ := by
    ext α β
    exact countDyson_selectedPart_congr P (flavors P) D (fun C g => selJ C g ∧ ¬ peelRedP C g)
      (fun C _ => IsOnePI C) K (fun C g _ => peelV_iff_isOnePI C g) _ _ _ _ _ _
  rw [← hV]
  refine countDyson_matP P (flavors P) D selJ (fun C g => selJ C g ∧ ¬ peelRedP C g) r' r K
    (fun αOut βIn μ => selectedPart_peelP P (flavors P) D selJ peelRedP
      (fun C g h => peel_hG C g h.1.1) K ?_
      (fun _ g _ => countGlueP_injOn peelPSelJ g peelPSide (peelP_hpeel g))
      (fun _ g _ C hS hR => peelP_surj g C hS hR) (add_sub_cancel r r').symm αOut βIn μ
      (fun _ g₁ _ h hg _ => integrable_of_uniform hp hu hε ⟨h.1.1.2.1, h.1.1.1, by norm_num⟩ g₁
        (hg.trans hK) _ _ _ _ _ _)
      (fun _ g₂ _ h hg _ => integrable_of_uniform hp hu hε (.of_one h (by norm_num)) g₂
        (hg.trans hK) _ _ _ _ _ _)) μ
  rintro N κ g - ⟨p, e', C₁, C₂⟩ hx
  obtain ⟨-, he', h₁, hC₂⟩ := mem_countIdxSet.1 hx
  exact peelP_glue_mem C₁ C₂ he' g h₁ hC₂

end QED.GradedProof.Lande

end
