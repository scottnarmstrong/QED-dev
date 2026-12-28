/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.PhotonMass
public import QED.GradedProof.RPi4Setup

/-!
# The photon-mass identity of order `e⁶` with muon and tau loops

The electron with any number of heavier leptons, each with its two regulators, is an admissible
family (`admissible_leptonFlavors`), and counterterms renormalized through order `e⁴` agree within
the block of each lepton. So `photon_mass_zero` applies to it (`photon_mass_zero_leptons`).
-/

@[expose] public section

open Filter Topology QED.WickModel QED.Graded QED.GradedProof.RPi4
open QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction

namespace QED.LeptonFamilies

variable {n : ℕ} {P : Params} {H : Fin n → Lepton.HeavyLepton}
  {D : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}

theorem admissible_leptonFlavors (hm : 0 < P.m) (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (hM₁ : P.m < P.M₁) (hM₂ : P.m < P.M₂) (hH : ∀ ℓ, P.m < (H ℓ).m)
    (hH₁ : ∀ ℓ, (H ℓ).m < (H ℓ).M₁) (hH₂ : ∀ ℓ, (H ℓ).m < (H ℓ).M₂)
    (h0 : 1 + P.c₁ + P.c₂ = 0) (h2 : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    (hH0 : ∀ ℓ, 1 + (H ℓ).c₁ + (H ℓ).c₂ = 0)
    (hH2 : ∀ ℓ, (H ℓ).m ^ 2 + (H ℓ).c₁ * (H ℓ).M₁ ^ 2 + (H ℓ).c₂ * (H ℓ).M₂ ^ 2 = 0) :
    Admissible P (Lepton.leptonFlavors P H) leptonRep where
  idem := leptonRep_idem
  charge := leptonFlavors_blockPV₁ P H h0 hH0
  mass := leptonFlavors_blockPV₂ P H h2 hH2
  electron_pos := hm
  photon_pos := hmγ
  cutoff_pos := hΛ
  lightest := le_leptonFlavors_mass P H hM₁ hM₂ hH hH₁ hH₂

/-- **The photon-mass identity of order `e⁶` for the electron and any number of heavier leptons**:
the 39 graphs of `photon_mass_zero` add up to zero at zero momentum. Counterterms renormalized
through order `e²` are enough. -/
theorem photon_mass_zero_leptons
    (hA : Admissible P (Lepton.leptonFlavors P H) leptonRep) {k : ℕ} (hk : 0 < k)
    (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep k) :
    Tendsto (fun ε => rowSum {P with ε} (Lepton.leptonFlavors P H) D (mainRows Pi.table))
      (𝓝[>] 0) (𝓝 0) :=
  photon_mass_zero hA fun f => hD.1 f 0 hk

end QED.LeptonFamilies

end
