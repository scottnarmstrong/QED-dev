/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonLink
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.ChainProof.SetDPauliValue
import QED.ChainProof.SetDDecay
import QED.ChainProof.SetDDom
import QED.ChainProof.SetDIdentAinf
import QED.TotalProof.LeptonDLink
import QED.TotalProof.LeptonDScaling

/-!
# Set (d) with `n` heavy leptons

The light-by-light diagrams have the coefficient `a1SixSetD + ∑ ℓ, Ainf (m := 1) (mH ℓ / m)`: the
electron loop gives the electron's set (d) coefficient, and every heavy lepton adds the
massless-photon value with its own loop mass, a function of the mass ratio only.

* `setDValue`: the value at fixed regulators, the electron's `sdPauliValue` plus one
  Pauli-Villars combination of `sdPauliFlavour` for every heavy lepton.
* `fixedLink_setD`, `regLimitPV_setDValue`: the two links of `LeptonLink`.
* `isOrderSevenPauliLimit_setD`: the headline; `isOrderSevenPauliLimit_setD_ratio` states it as a
  function of the ratios `m / m_ℓ`.
-/

@[expose] public section

open QED.WickModel (Params IsOnePI)
open QED.ChainProof QED.ChainProof.SetDPauli
open QED.ThreeLoop

namespace QED.TotalProof.LeptonD

variable {n : ℕ}

/-- The set (d) value at fixed regulators with `n` heavy leptons. -/
noncomputable def setDValue (e m : ℝ) (mH : Fin n → ℝ) (mγ Λ M₁ M₂ : ℝ)
    (MH₁ MH₂ : Fin n → ℝ) : ℝ :=
  sdPauliValue e m mγ Λ M₁ M₂ +
    ∑ ℓ, RegDecouple.pvValue (mH ℓ) (fun mγ Λ M => sdPauliFlavour e m mγ Λ M) mγ Λ
      (MH₁ ℓ) (MH₂ ℓ)

/-- The fixed-regulator link of set (d) with `n` heavy leptons. -/
theorem fixedLink_setD (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    LeptonLink.FixedLink (fun C _ => IsOnePI C ∧ IsSetD C) P₀ mH (setDValue P₀.e P₀.m mH) := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂ hHPV₁ hHPV₂ hmγ _ hmΛ _
    D hD η hη
  let P := GradedProof.RPi4.regP P₀ M₁ M₂ c₁ c₂ mγ Λ
  let H := GradedProof.RPi4.heavyH mH MH₁ MH₂ cH₁ cH₂
  let Φ := LeptonLink.regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂
  have hmass : ∀ f, P₀.m ≤ Φ.mass f :=
    GradedProof.RPi4.le_leptonFlavors_mass P H hM₁ hM₂ hmH hMH₁ hMH₂
  have hlink : LinkHyp P Φ D Graded.leptonRep :=
    { hm := hm
      hmγ := hmγ
      hΛ := hmΛ.le
      hmass := fun f => hm.trans_le (hmass f)
      hopen := rfl
      hint := fun ε hε =>
        ⟨hε, GradedProof.RPi4.leptonRep_idem,
          GradedProof.RPi4.leptonFlavors_blockPV₁ P H hPV₁ hHPV₁,
          GradedProof.RPi4.leptonFlavors_blockPV₂ P H hPV₂ hHPV₂,
          GradedProof.RPi4.hD_of_renormalized _ _ _ hD⟩ }
  -- the flavour sum is the electron's combination plus one combination per heavy lepton
  have hsum : ∑ f, Φ.coeff f * sdPauliFlavour P₀.e P₀.m mγ Λ (Φ.mass f) =
      setDValue P₀.e P₀.m mH mγ Λ M₁ M₂ MH₁ MH₂ := by
    have helectron := RegDecouple.flavourSum_eq_pvValue hm hM₁ hM₂ hPV₁ hPV₂
      (fun mγ Λ M => sdPauliFlavour P₀.e P₀.m mγ Λ M) mγ Λ
    have hheavy (ℓ : Fin n) := RegDecouple.flavourSum_eq_pvValue (hm.trans (hmH ℓ)) (hMH₁ ℓ)
      (hMH₂ ℓ) (hHPV₁ ℓ) (hHPV₂ ℓ) (fun mγ Λ M => sdPauliFlavour P₀.e P₀.m mγ Λ M) mγ Λ
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    unfold setDValue sdPauliValue
    rw [← helectron]
    simp only [← hheavy, Fin.sum_univ_three]
    change (1 : ℝ) * sdPauliFlavour P₀.e P₀.m mγ Λ P₀.m +
        c₁ * sdPauliFlavour P₀.e P₀.m mγ Λ M₁ + c₂ * sdPauliFlavour P₀.e P₀.m mγ Λ M₂ +
        ∑ ℓ, ((1 : ℝ) * sdPauliFlavour P₀.e P₀.m mγ Λ (mH ℓ) +
          cH₁ ℓ * sdPauliFlavour P₀.e P₀.m mγ Λ (MH₁ ℓ) +
          cH₂ ℓ * sdPauliFlavour P₀.e P₀.m mγ Λ (MH₂ ℓ)) = _
    simp only [one_mul]
  obtain ⟨q₀, hq₀, h⟩ := fixedLink hlink he η hη
  refine ⟨q₀, hq₀, fun p' p hp' hp hp'₀ hp₀ hpos hsmall => ?_⟩
  obtain ⟨hex, hall⟩ := h p' p hp' hp hp'₀ hp₀ hpos hsmall
  refine ⟨hex, fun V hV => ⟨(hall V hV).1, fun F hF => ?_⟩⟩
  rw [← hsum]
  exact (hall V hV).2 F hF

/-- The regulator limit: every block tends to the massless-photon value at its lepton mass. -/
theorem regLimitPV_setDValue {e m : ℝ} (he : e ≠ 0) (hm : 0 < m) {mH : Fin n → ℝ}
    (hmH : ∀ ℓ, m ≤ mH ℓ) :
    LeptonLink.RegLimitPV (Ainf (m := m) m + ∑ ℓ, Ainf (m := m) (mH ℓ)) (setDValue e m mH) :=
  (LeptonLink.RegLimitPV.of_electron (regLimitPV_sdPauliValue hm he)).add
    (LeptonLink.RegLimitPV.sum_heavy fun ℓ =>
      RegDecouple.regLimitPV_pvValue
        (fun _ hM => tendsto_sdPauliFlavour hm ((hmH ℓ).trans hM) he) rfl
        (tendsto_Ainf_atTop hm) (eventually_differentiableAt_Ainf hm)
        (tendsto_mul_deriv_Ainf_atTop hm))

/-- **Set (d) with `n` heavy leptons**: the light-by-light diagrams have the electron's
coefficient plus, for every heavy lepton, the value at its mass ratio. -/
theorem isOrderSevenPauliLimit_setD (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0)
    (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ IsSetD C)
      (a1SixSetD + ∑ ℓ, Ainf (m := 1) (mH ℓ / P₀.m)) := by
  have hreg := regLimitPV_setDValue (e := P₀.e) he hm fun ℓ => (hmH ℓ).le
  rw [SetDModel.ainf_eq_a1SixSetD SetDModel.sdMerged_dominated hm] at hreg
  simp only [Ainf_eq_ratio hm] at hreg
  exact LeptonLink.pauli_limit_of_links _ _ P₀ mH (fixedLink_setD P₀ mH he hm hmH) hreg he hm hmH

/-- `isOrderSevenPauliLimit_setD` with the heavy terms as a function of the ratios `m / m_ℓ`. -/
theorem isOrderSevenPauliLimit_setD_ratio (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0)
    (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ IsSetD C)
      (a1SixSetD + ∑ ℓ, (fun y : ℝ => Ainf (m := 1) (1 / y)) (P₀.m / mH ℓ)) := by
  simpa only [one_div_div] using isOrderSevenPauliLimit_setD P₀ mH he hm hmH

end QED.TotalProof.LeptonD

end
