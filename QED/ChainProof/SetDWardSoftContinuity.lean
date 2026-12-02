/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardSoftTensor
public import QED.TwoLoop.PauliZero
import QED.ChainProof.SetDWardParamCanonical

/-! # Continuity of the per-flavour soft-derivative tensor -/

public section

open Complex Filter
open QED.ChainProof.SetDNest
open QED.TwoLoop.PauliZero

namespace QED.ChainProof.SetDWard

/-- At fixed positive photon regulators the per-flavour parametric tensor is continuous
through the soft point of the canonical pair. -/
theorem continuousAt_sdSoftTensor_canonical (e m mγ Λ M : ℝ)
    (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ) (hM : 0 < M) :
    ContinuousAt (fun Q : ℝ => sdSoftTensor e m mγ Λ M
      (boostMomentum m Q) (restMomentum m)) 0 := by
  let b := min (mγ ^ 2) (M ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbM : b ≤ M ^ 2 := min_le_right _ _
  have hbγ (s : Fin 3 → Bool) (i : Fin 3) : b ≤ sdParamPhotonMass mγ Λ s i ^ 2 := by
    unfold sdParamPhotonMass
    split
    · exact (min_le_left _ _).trans (pow_le_pow_left₀ hmγ.le hΛ _)
    · exact min_le_left _ _
  refine continuousAt_pi.mpr fun μ => continuousAt_pi.mpr fun ρ => ?_
  refine continuousAt_pi.mpr fun α => continuousAt_pi.mpr fun β => ?_
  simp only [sdSoftTensor, Matrix.of_apply, sdParamFlavourDerivative]
  refine continuousAt_const.mul (tendsto_finsetSum _ fun u₁ _ =>
    tendsto_finsetSum _ fun u₀ _ => tendsto_finsetSum _ fun u₂ _ =>
      tendsto_finsetSum _ fun o _ => tendsto_finsetSum _ fun g _ => ?_)
  simp only [sdParamDerivGapValue, sdParamGapValue]
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun bump _ =>
    tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun a _ =>
      tendsto_finsetSum _ fun c _ => ?_
  exact sd_continuousAt_canonical_word o g (sdParamPhotonMass mγ Λ s) m M b
    (sdRaisedDirection ρ) false bump j (sdParamSpinPairs a c) _ hm hb (hbγ s) hbM

end QED.ChainProof.SetDWard

end
