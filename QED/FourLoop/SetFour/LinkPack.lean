/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkSum
public import QED.ChainProof.SetDWardIntegrability

/-!
# The derivative of the light-by-light diagrams in terms of words

The integrand of the derivative of the light-by-light diagrams with respect to the external momentum
is the tensor `tensorKer` times three regulated photon lines (`derivative_eq`), and the remainder in
the Ward identity is a finite sum of words of the same kind (`rotates_remainder`).
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)
open QED.Lepton (Flavors)

/-- The square of the momentum of the photon `i`. -/
noncomputable def photonSq (q : Fin 4 → ℝ) (i : Fin 3) (w : CLoops) : ℂ :=
  dotC (photonC q i w) (photonC q i w)

/-- The three regulated photon lines, without the metric. -/
noncomputable def photonLines (X : Params) (ε : ℝ) (q : Fin 4 → ℝ) (w : CLoops) : ℂ :=
  ∏ i, photC X ε (photonSq q i w)

theorem tilt_lines {X : Params} (h : Physical X) (o : Bool) :
    Tilt (shellRoute X) (sdWardRows o) photonExpo fun ω w =>
      photonLines X ω.1.1 (shellQ X.m ω.1.2) w :=
  Tilt.prod Finset.univ fun i _ => tilt_photC h o i

theorem photonFactor_sign (u : Fin 3 → Fin 4) (i : Fin 3) (s : Bool) :
    sdParamPhotonFactor u i s = sdParamPhotonFactor u i false * if s then -1 else 1 := by
  cases s <;> simp [sdParamPhotonFactor]

/-- **A gap word** is a sum over the spin indices of the electron lines times the photon lines. -/
theorem gapKernel_eq (X : Params) (o : Bool) (g : Fin 3) (m M ε : ℝ) (p q v : Fin 4 → ℝ)
    (masked : Bool) (mode : Option Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4)
    (H : Fin 4 → SetDSpinMatrix) (α β : Fin 4) :
    sdParamGapKernel o g X.mγ X.Λ m M ε p q v masked mode j ℓ u H α β 1 =
      ∑ a : SdOpenSpin, ∑ b : SdClosedSpin, ((∏ i, sdParamPhotonFactor u i false) *
        sdParamSpinCoeff (fun i => Dirac.gamma (u i)) H α β a b) *
        (Word.mk o g masked mode j (sdParamSpinPairs a b)).part m M ε p q v
          (fun s => cv (ℓ s)) * photonLines X ε q fun s => cv (ℓ s) := by
  have hp : photonLines X ε q (fun s => cv (ℓ s)) = ∑ s : Fin 3 → Bool,
      ∏ i, ((if s i then (-1 : ℂ) else 1) *
        (denC (sdParamPhotonMass X.mγ X.Λ s i) ε (photonC q i fun s => cv (ℓ s)))⁻¹) := by
    have h1 (i : Fin 3) : photC X ε (photonSq q i fun s => cv (ℓ s)) = ∑ b : Bool,
        (if b then (-1 : ℂ) else 1) *
          (denC (if b then X.Λ else X.mγ) ε (photonC q i fun s => cv (ℓ s)))⁻¹ := by
      rw [Fintype.sum_bool]
      simp only [photC, photonSq, denC, ↓reduceIte, Bool.false_eq_true]
      ring
    simp only [photonLines, h1]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  unfold sdParamGapKernel
  simp only [Word.kernel_eq ⟨o, g, masked, mode, j, _⟩]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [photonFactor_sign u _ (s _), Finset.prod_mul_distrib]
  ring

/-- The bound terms of the derivative of one loop flavour. -/
theorem derivGap_eq (X : Params) (o : Bool) (g : Fin 3) (m M ε : ℝ) (p q v : Fin 4 → ℝ)
    (masked : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (G : SetDSpinMatrix)
    (α β : Fin 4) :
    sdParamDerivGapKernel o g X.mγ X.Λ m M ε p q v masked ℓ u G α β 1 =
      ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
        ∑ a : SdOpenSpin, ∑ b : SdClosedSpin, ((∏ i, sdParamPhotonFactor u i false) *
          sdParamSpinCoeff (fun i => Dirac.gamma (u i)) (sdParamGammas o g u G) α β a b) *
          (Word.mk o g masked (some bump) j (sdParamSpinPairs a b)).part m M ε p q v
            (fun s => cv (ℓ s)) * photonLines X ε q fun s => cv (ℓ s) := by
  simp only [sdParamDerivGapKernel, gapKernel_eq]

theorem sum_flavour {F : Type} [Fintype F] (c : F → ℂ) (A : F → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ x, ∑ y, ∑ z, ∑ f, c f * A f x y z) = ∑ f, c f * ∑ x, ∑ y, ∑ z, A f x y z := by
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

section Model

variable {F : Type} [Fintype F] (Φ : Flavors F) (X : Params)

/-- **The derivative of the light-by-light diagrams** is the tensor times three photon lines. -/
theorem derivative_eq {ε : ℝ} (hε : 0 < ε) (p q : Fin 4 → ℝ) (μ ρ α β : Fin 4)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    -(1 / I) * sdModelDerivative { X with ε } Φ p q (sdRaisedDirection ρ) α β (Dirac.gamma μ) ℓ =
      (X.e : ℂ) ^ 7 * ∑ f, (Φ.coeff f : ℂ) *
        (tensorKer (Φ.mass Φ.openLine) (Φ.mass f) ε p q μ ρ α β (fun s => cv (ℓ s)) *
          photonLines X ε q fun s => cv (ℓ s)) := by
  have h (M : ℝ) (u : Fin 3 → Fin 4) := sd_exterior_wardBoxesDeriv_eq_param { X with ε } hε
    (Φ.mass Φ.openLine) M p q (sdRaisedDirection ρ) ℓ u (Dirac.gamma μ) α β 1
  simp only [one_mul, derivGap_eq] at h
  have hc (f : F) (u : Fin 3 → Fin 4) :
      sdExterior { X with ε } (Φ.mass Φ.openLine) p q ℓ u α β *
        ((Φ.coeff f : ℂ) * sdWardBoxesDeriv (Φ.mass f) ε q (sdRaisedDirection ρ) ℓ u
          (Dirac.gamma μ)) = (Φ.coeff f : ℂ) * (sdExterior { X with ε } (Φ.mass Φ.openLine) p q ℓ u
          α β * sdWardBoxesDeriv (Φ.mass f) ε q (sdRaisedDirection ρ) ℓ u (Dirac.gamma μ)) :=
    mul_left_comm _ _ _
  have hn : -(1 / I) * sdModelNorm { X with ε } = (X.e : ℂ) ^ 7 * sdSoftVertexNorm 1 := by
    unfold sdModelNorm sdSoftVertexNorm
    push_cast
    ring
  unfold sdModelDerivative sdModelPack
  rw [← mul_assoc, hn, mul_assoc]
  congr 1
  simp only [Finset.mul_sum (s := (Finset.univ : Finset F)), hc, h]
  rw [sum_flavour, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [tensorKer, mul_left_comm, mul_assoc (sdSoftVertexNorm 1)]
  simp only [Finset.sum_mul]
  rfl

end Model

/-! ### The remainder -/

/-- The coefficient of a word with the matrix `G` at the vertex of the external photon. -/
noncomputable def gapCoeff (o : Bool) (g : Fin 3) (u : Fin 3 → Fin 4) (G : SetDSpinMatrix)
    (α β : Fin 4) (a : SdOpenSpin) (b : SdClosedSpin) : ℂ :=
  (∏ i, sdParamPhotonFactor u i false) *
    sdParamSpinCoeff (fun i => Dirac.gamma (u i)) (sdParamGammas o g u G) α β a b

/-- The electron lines of the remainder of the Ward identity, without the factor of the
prescription, for complex loop momenta. -/
noncomputable def remainderKer (m M ε : ℝ) (p q v : Fin 4 → ℝ) (α β : Fin 4) (w : CLoops) : ℂ :=
  ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4, ∑ o : Bool, ∑ g : Fin 3,
    ((∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
      ∑ a : SdOpenSpin, ∑ b : SdClosedSpin, gapCoeff o g ![u₀, u₁, u₂] (Dirac.slash q) α β a b *
        (Word.mk o g true (some bump) j (sdParamSpinPairs a b)).part m M ε p q v w) +
      ∑ a : SdOpenSpin, ∑ b : SdClosedSpin, gapCoeff o g ![u₀, u₁, u₂] (Dirac.slash v) α β a b *
        (Word.mk o g true none 0 (sdParamSpinPairs a b)).part m M ε p q v w)

theorem remainder_eq {F : Type} [Fintype F] (Φ : Flavors F) (X : Params) {ε : ℝ} (hε : 0 < ε)
    (p q v : Fin 4 → ℝ) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelRemainder { X with ε } Φ p q v α β ℓ =
      sdModelNorm X * ∑ f, (Φ.coeff f : ℂ) *
        (remainderKer (Φ.mass Φ.openLine) (Φ.mass f) ε p q v α β (fun s => cv (ℓ s)) *
          photonLines X ε q fun s => cv (ℓ s)) := by
  have h (M : ℝ) (u : Fin 3 → Fin 4) := sd_exterior_wardRemainderDeriv_eq_param { X with ε } hε
    (Φ.mass Φ.openLine) M p q v ℓ u α β 1
  simp only [one_mul, derivGap_eq, gapKernel_eq] at h
  have hc (f : F) (u : Fin 3 → Fin 4) :
      sdExterior { X with ε } (Φ.mass Φ.openLine) p q ℓ u α β *
        ((Φ.coeff f : ℂ) * sdWardRemainderDeriv (Φ.mass f) ε q v ℓ u) =
      (Φ.coeff f : ℂ) * (sdExterior { X with ε } (Φ.mass Φ.openLine) p q ℓ u
          α β * sdWardRemainderDeriv (Φ.mass f) ε q v ℓ u) :=
    mul_left_comm _ _ _
  unfold sdModelRemainder sdModelPack
  rw [show sdModelNorm { X with ε } = sdModelNorm X from rfl]
  congr 1
  simp only [Finset.mul_sum (s := (Finset.univ : Finset F)), hc, h]
  rw [sum_flavour]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [remainderKer]
  simp only [Finset.sum_mul, add_mul]
  rfl

theorem continuous_slash : Continuous Dirac.slash := by
  unfold Dirac.slash Minkowski.lower
  fun_prop

theorem continuous_gapCoeff (o : Bool) (g : Fin 3) (u : Fin 3 → Fin 4) (α β : Fin 4)
    (a : SdOpenSpin) (b : SdClosedSpin) : Continuous fun G => gapCoeff o g u G α β a b := by
  obtain ⟨a₄, a₃, a₂, a₁⟩ := a
  obtain ⟨b₀, b₇, b₆, b₅, b₄, b₃, b₂, b₁⟩ := b
  unfold gapCoeff sdParamSpinCoeff sdParamGammas sdSlotGammas
  fin_cases g <;> dsimp <;> fun_prop

/-- **The remainder** of the Ward identity times a family with the decay of three propagators. -/
theorem rotates_remainder {X : Params} {M : ℝ} (h : Physical X) (hM : X.m ≤ M)
    (v : Fin 4 → ℝ) (α β : Fin 4) {G : Corner (topQ X) → CLoops → ℂ}
    (hG : ∀ o, Tilt (shellRoute X) (sdWardRows o) photonExpo G) :
    Rotates (shellRoute X) fun ω w => remainderKer X.m M ω.1.1 (restMomentum X.m)
      (shellQ X.m ω.1.2) v α β w * G ω w := by
  have hq : Continuous fun ω : Corner (topQ X) => shellQ X.m ω.1.2 :=
    (continuous_shellQ X.m).comp (continuous_snd.comp continuous_subtype_val)
  simp only [remainderKer, Finset.sum_mul, add_mul]
  refine Rotates.sum _ fun u₁ _ => Rotates.sum _ fun u₀ _ =>
    Rotates.sum _ fun u₂ _ => Rotates.sum _ fun o _ => Rotates.sum _ fun g _ =>
    Rotates.add (Rotates.sum _ fun j _ => Rotates.sum _ fun bump _ => Rotates.sum _ fun a _ =>
      Rotates.sum _ fun b _ => ?_) (Rotates.sum _ fun a _ => Rotates.sum _ fun b _ => ?_)
  · exact rotates_word h hM ⟨o, g, true, some bump, j, sdParamSpinPairs a b⟩ (by simp) _
      ((continuous_gapCoeff o g _ α β a b).comp (continuous_slash.comp hq)) (hG o)
  · exact rotates_word h hM ⟨o, g, true, none, 0, sdParamSpinPairs a b⟩ (by simp) _
      continuous_const (hG o)

end QED.FourLoop.Link

end
