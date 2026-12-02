/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimCharge
public import QED.ChainProof.SetDPhotonLimProjector

/-! # Finite-sum assembly of the set (d) photon limit -/

public section

open Complex Matrix Filter
open scoped Topology
open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDPauli

private theorem sd_tendsto_photonSum {S : Type*} [Fintype S] [DecidableEq S]
    {ι : Type*} {l : Filter ι} (s₀ : S) (f : S → ι → ℂ) (z : ℂ)
    (h : ∀ s, Tendsto (f s) l (𝓝 (if s = s₀ then z else 0))) :
    Tendsto (fun r => ∑ s, f s r) l (𝓝 z) := by
  have hh := tendsto_finsetSum Finset.univ fun s _ => h s
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hh

/-- The coefficient of an individual spin word in a photon assignment. -/
@[expose] noncomputable def sdPhotonSpinCoeff (o : Bool) (g : Fin 3)
    (u : Fin 3 → Fin 4) (s : Fin 3 → Bool) (μ α β : Fin 4)
    (a : SdOpenSpin) (b : SdClosedSpin) : ℂ :=
  (∏ i, sdParamPhotonFactor u i (s i)) *
    sdParamSpinCoeff (fun i => Dirac.gamma (u i))
      (sdParamGammas o g u (Dirac.gamma μ)) α β a b

/-- Assemble the per-word photon limits through the finite Pauli projection. -/
theorem sd_tendsto_sdPauliFlavour_of_wordLimits
    {e m M : ℝ} (he : e ≠ 0) (hm : m ≠ 0)
    (hword : ∀ (o : Bool) (g : Fin 3) (j : Fin 4), (sdSlots g j).2 = true →
      ∀ (bump : Bool) (s : Fin 3 → Bool) (ρ : Fin 4), ρ ≠ 0 →
      ∀ (u : Fin 3 → Fin 4) (μ α β : Fin 4) (a : SdOpenSpin) (b : SdClosedSpin),
        let K := sdPhotonSpinCoeff o g u s μ α β a b
        Tendsto (fun r : ℝ × ℝ =>
          sdParamWordValue o g (sdParamPhotonMass r.1 r.2 s) m M (restMomentum m) 0
            (sdRaisedDirection ρ) false (some bump) j (sdParamSpinPairs a b) K)
          (𝓝[>] 0 ×ˢ atTop)
          (𝓝 (if s = (fun _ => false) then
            sdParamWordValue o g 0 m M (restMomentum m) 0 (sdRaisedDirection ρ)
              false (some bump) j (sdParamSpinPairs a b) K else 0))) :
    Tendsto (fun r : ℝ × ℝ => sdPauliFlavour e m r.1 r.2 M)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Ainf (m := m) M)) := by
  rw [sd_Ainf_eq_normalized he]
  unfold sdPauliFlavour
  apply Tendsto.const_mul
  apply Complex.continuous_re.continuousAt.tendsto.comp
  apply sd_tendsto_covariantPauliValue_of_spatial _ _ hm
  intro μ ρ hρ α β
  simp only [sdSoftTensor, sdPhysicalSoftTensor, of_apply, sub_self]
  apply Tendsto.const_mul
  unfold sdParamFlavourDerivative
  refine tendsto_finsetSum _ fun u₁ _ => tendsto_finsetSum _ fun u₀ _ =>
    tendsto_finsetSum _ fun u₂ _ => tendsto_finsetSum _ fun o _ =>
      tendsto_finsetSum _ fun g _ => ?_
  unfold sdParamDerivGapValue
  refine tendsto_finsetSum _ fun j hj => tendsto_finsetSum _ fun bump _ => ?_
  unfold sdParamGapValue
  simp only [one_mul]
  let s₀ : Fin 3 → Bool := fun _ => false
  let K (s : Fin 3 → Bool) (a : SdOpenSpin) (b : SdClosedSpin) :=
    sdPhotonSpinCoeff o g ![u₀, u₁, u₂] s μ α β a b
  let Z (s : Fin 3 → Bool) := ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
    sdParamWordValue o g 0 m M (restMomentum m) 0
      (sdRaisedDirection ρ) false (some bump) j (sdParamSpinPairs a b) (K s a b)
  refine sd_tendsto_photonSum s₀ _ (Z s₀) fun s => ?_
  by_cases hs : s = s₀
  · subst s
    rw [ite_eq_left rfl]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
    have h := hword o g j (Finset.mem_filter.mp hj).2 bump s₀ ρ hρ
      ![u₀, u₁, u₂] μ α β a b
    simpa only [s₀, K, sdPhotonSpinCoeff, ite_true] using h
  · rw [ite_eq_right hs]
    have hterm (a : SdOpenSpin) (b : SdClosedSpin) :
        Tendsto (fun r : ℝ × ℝ =>
          sdParamWordValue o g (sdParamPhotonMass r.1 r.2 s) m M (restMomentum m) 0
            (sdRaisedDirection ρ) false (some bump) j (sdParamSpinPairs a b) (K s a b))
          (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
      have h := hword o g j (Finset.mem_filter.mp hj).2 bump s ρ hρ
        ![u₀, u₁, u₂] μ α β a b
      change s ≠ (fun _ => false) at hs
      simpa only [ite_eq_right hs] using h
    simpa only [K, sdPhotonSpinCoeff, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => hterm a b)

end QED.ChainProof.SetDPauli

end
