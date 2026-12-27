/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkWord
public import QED.ChainProof.SetDWardSoftTensor
public import QED.ChainProof.SetDPauliDerivative

/-!
# The kernel of the light-by-light diagrams at rest

`tensorKer` is the integrand of the light-by-light tensor (`sdPhysicalSoftTensor`) without the three
photon denominators, at complex loop momenta and at the charge one. `softTensor` is its value on the
rotated path `softPoint`, without prescription and at vanishing momentum transfer, and `softKer` is
its Pauli projection. `softSq X j` is the square of the momentum of the photon `j` there.
-/

@[expose] public section

open Complex

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest QED.ChainProof.SetDPauli
open QED.TwoLoop.PauliZero (restMomentum)
open QED.WickModel (Params)

/-- The coefficient of a word: the metric of the three photons and the spin matrices. -/
noncomputable def wordCoeff (o : Bool) (g : Fin 3) (u : Fin 3 → Fin 4) (μ α β : Fin 4)
    (a : SdOpenSpin) (b : SdClosedSpin) : ℂ :=
  (∏ i, sdParamPhotonFactor u i false) *
    sdParamSpinCoeff (fun i => Dirac.gamma (u i)) (sdParamGammas o g u (Dirac.gamma μ)) α β a b

/-- The electron lines of the light-by-light tensor with a loop of mass `M`, at the charge one and
the prescription `ε`, for complex loop momenta. -/
noncomputable def tensorKer (m M ε : ℝ) (p q : Fin 4 → ℝ) (μ ρ α β : Fin 4) (w : CLoops) : ℂ :=
  sdSoftVertexNorm 1 * ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4, ∑ o : Bool, ∑ g : Fin 3,
    ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
      ∑ a : SdOpenSpin, ∑ b : SdClosedSpin, wordCoeff o g ![u₀, u₁, u₂] μ α β a b *
        (Word.mk o g false (some bump) j (sdParamSpinPairs a b)).part m M ε p q
          (sdRaisedDirection ρ) w

/-- The rotated path: the energies `i τ`, and the shift `X.mγ / 4` of the first one. -/
noncomputable def softPoint (X : Params) (ℓ : Fin 3 → Fin 4 → ℝ) : CLoops :=
  tl ![X.mγ / 4, 0, 0] 0 I (fun s => ℓ s 0) fun s => Fin.tail (ℓ s)

theorem path_eq (X : Params) (ω : Corner (topQ X)) (ℓ : Fin 3 → Fin 4 → ℝ) :
    (shellRoute X).path ω I (fun s => ℓ s 0) (fun s => Fin.tail (ℓ s)) = softPoint X ℓ := rfl

/-- The square of the momentum of the photon `j`, at vanishing momentum transfer. -/
noncomputable def softSq (X : Params) (j : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  dotC (photonC 0 j (softPoint X ℓ)) (photonC 0 j (softPoint X ℓ))

/-- The electron lines of the light-by-light tensor on the rotated path, at rest. The factor `i³` is
the Jacobian of the rotation. -/
noncomputable def softTensor (X : Params) (M : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (μ ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β => I ^ 3 * tensorKer X.m M 0 (restMomentum X.m) 0 μ ρ α β (softPoint X ℓ)

/-- **The kernel** of the light-by-light diagrams with a loop of mass `M`. -/
noncomputable def softKer (X : Params) (M : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  derivativePauliValue 1 X.m (softTensor X M ℓ)

end QED.FourLoop.Link

end
