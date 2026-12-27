/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclid
public import QED.TotalProof.LblAvgLimit

/-!
# The light-by-light value with a separate function on each photon

Definitions. The three photons carry the Euclidean momenta `k₁`, `k₃ - k₁`, `-k₃`; a photon function
`G s₀ s₁ s₂` of their squares replaces the product of the three propagators.

* `lblMassValue m M γ`: the value of one closed loop of mass `M` with the photon masses `γ`;
* `poles γ`: the product of the three propagators with the masses `γ`;
* `euclidWith G m`: the Euclidean integrand with the photon function `G`;
* `lblWith G m`: the 12-term integral with the factor `Q₁² Q₂² Q₃² G(Q₁², Q₃², Q₂²)`; for massless
  photons this factor is `1`.
-/

@[expose] public section

open MeasureTheory
open QED.ChainProof.SetDPauli

namespace QED.TotalProof.Lbl

/-- The light-by-light value (charge `1`, external mass `m`, normalization of the sixth-order
coefficient) of one closed loop of mass `M`, where the three photons have the masses `γ`. -/
noncomputable def lblMassValue (m M : ℝ) (γ : Fin 3 → ℝ) : ℝ :=
  (64 * Real.pi ^ 6) * (covariantPauliValue 1 m (sdPhysicalSoftTensor 1 m M γ)).re

/-- The product of three propagators with the masses `γ`, as a function of the squares. -/
noncomputable def poles (γ : Fin 3 → ℝ) (s₀ s₁ s₂ : ℝ) : ℝ :=
  1 / ((s₀ + γ 0 ^ 2) * (s₁ + γ 1 ^ 2) * (s₂ + γ 2 ^ 2))

/-- The Euclidean integrand with the photon function `G`. -/
noncomputable def euclidWith (G : ℝ → ℝ → ℝ → ℝ) (m : ℝ) (k : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  G (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2) * (euclidContraction m k.1 k.2).re

/-- The factor of the 12-term integrand for the photon function `G`. -/
noncomputable def photonFactor (G : ℝ → ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  q.1 ^ 2 * q.2.1 ^ 2 * thirdSq q.1 q.2.1 q.2.2 *
    G (q.1 ^ 2) (thirdSq q.1 q.2.1 q.2.2) (q.2.1 ^ 2)

/-- The 12-term integral with the photon function `G`. -/
noncomputable def lblWith (G : ℝ → ℝ → ℝ → ℝ) (m : ℝ) : ℝ :=
  1 / (24 * Real.pi) * ∫ q in domain, photonFactor G q * integrand m q

/-- With the regulated propagators on all photons this is the integrand of `LblEuclidForm`. -/
theorem euclidWith_photonE (m μ Λ : ℝ) :
    euclidWith (fun s₀ s₁ s₂ => photonE μ Λ s₀ * photonE μ Λ s₁ * photonE μ Λ s₂) m =
      euclidIntegrand m μ Λ := rfl

end QED.TotalProof.Lbl

end
