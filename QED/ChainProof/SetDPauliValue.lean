/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliCov
public import QED.ChainProof.SetDWardSoftTensor
public import QED.ChainProof.RegDecouple

/-!
# Set (d): the fixed-regulator Pauli value

The per-flavour value is the axis-averaged projector (author ruling D-63, item 4) applied to the
per-flavour soft tensor at the rest momentum, in the normalization of the sixth-order coefficient
(`fixedLink_setD_of_tendsto` has limit `e⁶ a / (64 π⁶)`). The set (d) fixed-regulator value is the
Pauli–Villars combination `pvValue` of the per-flavour values (plan PLAN-MODELLINK-W2, section 1.3).
`Ainf M` is the massless-photon value at closed-loop mass `M` (charge `1`, photon masses `0`, the
physical photon assignment), the limit of `sdPauliFlavour` as `mγ → 0⁺`, `Λ → ∞`
(`tendsto_sdPauliFlavour`, packet D5b).
-/

@[expose] public section

open QED.TwoLoop.PauliZero

namespace QED.ChainProof.SetDPauli

/-- Per-flavour fixed-regulator Pauli value, real, in the (HD₆) normalization. -/
noncomputable def sdPauliFlavour (e m mγ Λ M : ℝ) : ℝ :=
  (64 * Real.pi ^ 6 / e ^ 6) *
    (covariantPauliValue e m
      (SetDWard.sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m))).re

/-- The set (d) fixed-regulator value: the Pauli–Villars combination of the per-flavour values. -/
noncomputable def sdPauliValue (e m : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  RegDecouple.pvValue m (fun mγ Λ M => sdPauliFlavour e m mγ Λ M)

open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)

/-- The single-flavour soft tensor with specified masses for the three photon lines and
the photon coefficient of the physical assignment. -/
noncomputable def sdPhysicalSoftTensor (e m M : ℝ) (γ : Fin 3 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ ρ => Matrix.of fun α β =>
    sdSoftVertexNorm e * ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4,
      ∑ o : Bool, ∑ g : Fin 3,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
          ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
            sdParamWordValue o g γ m M (restMomentum m) 0 (sdRaisedDirection ρ)
              false (some bump) j (sdParamSpinPairs a b)
              ((∏ i, sdParamPhotonFactor ![u₀, u₁, u₂] i false) *
                sdParamSpinCoeff (fun i => Dirac.gamma (![u₀, u₁, u₂] i))
                  (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.gamma μ)) α β a b)

/-- The massless-photon Pauli value at closed-loop mass `M` and external mass `m`.
The physical assignment uses zero masses in the explicit parametric integrals. -/
noncomputable def Ainf {m : ℝ} (M : ℝ) : ℝ :=
  (64 * Real.pi ^ 6) * (covariantPauliValue 1 m (sdPhysicalSoftTensor 1 m M 0)).re

end QED.ChainProof.SetDPauli
