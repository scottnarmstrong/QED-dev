/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimProjection
import QED.ChainProof.SetDPhotonLimChoiceIntegral
import QED.ChainProof.SetDPhotonLimWord

/-! # Joint removal of the photon regulators at fixed closed-loop mass -/

public section

open Complex Filter MeasureTheory
open scoped Topology
open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop (mergeWeights)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDPauli

private theorem sd_zeroCoeff_wordValue (o : Bool) (g : Fin 3) (j : Fin 4)
    (γ : Fin 3 → ℝ) (m M : ℝ) (ρ : Fin 4) (bump : Bool) (rs : Fin 9 → Fin 4 × Fin 4) :
    sdParamWordValue o g γ m M (restMomentum m) 0 (sdRaisedDirection ρ)
      false (some bump) j rs 0 = 0 := by
  cases bump <;>
    simp [sdParamWordValue, sdProductPoly, pvL, euclNumeratorKernelLoopParam]

private theorem sd_integrable_soft_nine (w : SdSoftWord) (hb : w.bump = false)
    (hm : 0 < w.m) (hM : w.m ≤ w.M) (hρ : w.ρ ≠ 0) (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) (K : ℂ) :
    Integrable (fun z : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdEvenWickKernel (sdParamAlpha w.o w.g) (sdParamOffsets w.g (restMomentum w.m) 0)
        (sdParamMasses 0 w.m w.M)
        (sdProductPoly (sdParamAlpha w.o w.g) (sdParamOffsets w.g (restMomentum w.m) 0)
          (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some false) w.j w.rs) K)
        z.1 z.2) ((volume.restrict (simplexSet 8)).prod volume) := by
  let c := sdSoftClass w.g
  let terms := (Finset.univ : Finset (Fin 7)).powerset.filter (fun T => Even T.card)
  have hc : List.ofFn c = sdMomentDenom w.g w.j w.bump := by
    simpa only [hb] using sd_softClass_rows w.g w.j
  have hh (T : Finset (Fin 7)) (hT : T ∈ terms) :=
    sd_integrable_softChoiceKernel (by decide : 0 < 8) c (sd_softClass_surjective w.g)
      w hm hM hslot hc hFlip T (Finset.mem_filter.mp hT).2
  exact ((integrable_finsetSum terms hh).const_mul K).congr
    (Eventually.of_forall fun z => (sd_evenWickKernel_nine_expand w hb hρ K z.1 z.2).symm)

private theorem sd_integrable_soft_ten (w : SdSoftWord) (hb : w.bump = true)
    (hm : 0 < w.m) (hM : w.m ≤ w.M) (hρ : w.ρ ≠ 0) (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) (K : ℂ) :
    Integrable (fun z : (Fin 9 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdEvenWickKernel (sdParamRepeat (sdParamAlpha w.o w.g) w.j)
        (sdParamRepeat (sdParamOffsets w.g (restMomentum w.m) 0) w.j)
        (sdParamRepeat (sdParamMasses 0 w.m w.M) w.j)
        (sdProductPoly (sdParamRepeat (sdParamAlpha w.o w.g) w.j)
          (sdParamRepeat (sdParamOffsets w.g (restMomentum w.m) 0) w.j)
          (Fin.snoc (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g
            (some true) w.j w.rs) 1) K) z.1 z.2)
      ((volume.restrict (simplexSet 9)).prod volume) := by
  let c := sdSoftRepeatClass w.g w.j
  let terms := (Finset.univ : Finset (Fin 7)).powerset.filter (fun T => Even T.card)
  have hc : List.ofFn c = sdMomentDenom w.g w.j w.bump := by
    simpa only [hb] using sd_softRepeatClass_rows w.g w.j
  have hh (T : Finset (Fin 7)) (hT : T ∈ terms) :=
    sd_integrable_softChoiceKernel (by decide : 0 < 9) c (sd_softRepeatClass_surjective w.g w.j)
      w hm hM hslot hc hFlip T (Finset.mem_filter.mp hT).2
  exact ((integrable_finsetSum terms hh).const_mul K).congr
    (Eventually.of_forall fun z => (sd_evenWickKernel_ten_expand w hb hρ K z.1 z.2).symm)

private theorem sd_tendsto_resolvedWord {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (o : Bool) (g : Fin 3) (j : Fin 4) (hj : (sdSlots g j).2 = true)
    (bump : Bool) (s : Fin 3 → Bool) (ρ : Fin 4) (hρ : ρ ≠ 0)
    (u : Fin 3 → Fin 4) (μ α β : Fin 4) (a : SdOpenSpin) (b : SdClosedSpin) :
    let K := sdPhotonSpinCoeff o g u s μ α β a b
    Tendsto (fun r : ℝ × ℝ => sdParamWordValue o g (sdParamPhotonMass r.1 r.2 s) m M
      (restMomentum m) 0 (sdRaisedDirection ρ) false (some bump) j (sdParamSpinPairs a b) K)
      (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (if s = (fun _ => false) then sdParamWordValue o g 0 m M
        (restMomentum m) 0 (sdRaisedDirection ρ) false (some bump) j (sdParamSpinPairs a b) K
        else 0)) := by
  intro K
  by_cases hK : K = 0
  · simp only [hK, sd_zeroCoeff_wordValue, ite_self]
    exact tendsto_const_nhds
  have hCoeff : sdParamSpinCoeff (fun i => Dirac.gamma (u i))
      (sdParamGammas o g u (Dirac.gamma μ)) α β a b ≠ 0 := by
    intro hz
    exact hK (by simp only [K, sdPhotonSpinCoeff, hz, mul_zero])
  let w : SdSoftWord := ⟨o, g, j, bump, ρ, m, M, sdParamSpinPairs a b⟩
  have hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0 := by
    simpa only [w, SdSoftWord.flip, SdSoftWord.closedPair, bne_iff_ne] using
      sd_closed_spin_flip_even o g u μ α β a b hCoeff
  cases hb : bump
  · have hInt := sd_integrable_soft_nine w hb hm hM hρ hj hFlip K
    have hlim := sd_tendsto_paramWord_nine_photon o g j s m M (sdRaisedDirection ρ)
      (sdParamSpinPairs a b) K (hm.trans_le hM) hInt
    exact hlim
  · have hInt := sd_integrable_soft_ten w hb hm hM hρ hj hFlip K
    have hlim := sd_tendsto_paramWord_ten_photon o g j s m M (sdRaisedDirection ρ)
      (sdParamSpinPairs a b) K (hm.trans_le hM) hInt
    exact hlim

/-- In the joint limit at fixed closed-loop mass (`m ≤ M` and `0 < m`), the nonzero-charge
per-flavour Pauli value converges to the massless-photon parametric value. -/
theorem tendsto_sdPauliFlavour {e m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (he : e ≠ 0) :
    Tendsto (fun r : ℝ × ℝ => sdPauliFlavour e m r.1 r.2 M)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Ainf (m := m) M)) := by
  exact sd_tendsto_sdPauliFlavour_of_wordLimits he hm.ne' (sd_tendsto_resolvedWord hm hM)

end QED.ChainProof.SetDPauli

end
