/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndAE

import QED.ChainProof.SetCMainBKKPauli
import QED.ChainProof.SetCPauliMainCanon
import QED.ChainProof.SetCPauliMainDK
import QED.ChainProof.SetCRegBndReg
import QED.ChainProof.SetCRegDispCtLoBEq
import QED.ChainProof.SetCRegDispShellCovHS

/-!
# Set (c) with heavy leptons: the electron results at all regulator masses

The proof of (HS₆) contains two statements that hold for every pair of regulator masses above the
electron mass, not only for large ones. They are extracted here, since the vertex with `n` heavy
leptons is a combination of electron vertices whose regulator masses are the masses of the heavy
leptons and of an auxiliary fermion:

* `setCFixedLink_electron`: at fixed regulators the Pauli coefficient tends to
  `setCPauliValue P₀ (bC P₀)` as `q² → 0⁺`;
* `setCRegFixLim_electron`: `bC P₀ → e⁶ K_PV / (64 π⁶)` as `(m_γ, Λ) → (0⁺, ∞)` at fixed regulator
  fermions.
-/

@[expose] public section

open Filter Topology
open scoped Real
open QED.WickModel (Params)
open QED.ChainProof.SetCPauli QED.ChainProof.SetCMain QED.ChainProof.SetCRegDisp
  QED.ChainProof.SetCK QED.ChainProof.SetCMainB

namespace QED.TotalProof.LeptonC

/-- The fixed-regulator Pauli value of set (c) for the electron. -/
noncomputable abbrev bC (P₀ : Params) : ℝ → ℝ → ℝ → ℝ → ℝ :=
  setCPauliB P₀ (setCBetaM P₀ fun i => clsPauliLim mainFam P₀ (.inl i))

/-- **The electron's fixed link at every pair of regulator masses above `m`.** -/
theorem setCFixedLink_electron {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m) :
    SetCFixedLink P₀ (setCPauliValue P₀ (bC P₀)) := by
  have hK := mainBKKLinkP P₀
  have hM := setCClassLim_main_of_repB fun i => setCClassLim_inl (hK i)
  have hMc := setCClassCov_main_of_repB fun i => setCClassCov_inl (hK i)
  have hPM := setCClassPauli_main_of_repB fun i => setCClassPauli_inl (hK i)
  have hSM := setCClassSharp_main (fun i => setCClassSharp_inl (hK i)) (dkSharpLink P₀)
  exact QED.ChainProof.SetCMirror.setCFixedLink_of_pauliAt' he hm (setCLimitLink_of_main hM)
    (setCCovLink_of_main hM hMc)
    (setCPauliAt_of_classes hm hM (setCClassLim_ct
      (setCClassLim_CB_all fun k hk => setCClassLim_CB01 k hk)
      (setCClassLim_CD_all fun k t hk => setCClassLim_CD01 k hk t)) hPM (setCClassPauli_ct_all P₀)
      (setCPauliB_hsum_of_mainSharp he (clsCanon_main_all he hM hPM) hM hPM hSM))

/-- **The electron's limit `(m_γ, Λ) → (0⁺, ∞)` at fixed regulator fermions.** -/
theorem setCRegFixLim_electron {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m) :
    SetCRegFixLim P₀ (bC P₀) := by
  intro M₁ M₂ c₁ c₂ hM₁ hM₂ hc hc' η hη
  have hReg := isRegPieceAE_setCKerRe P₀ he hm
  set K : ℝ := P₀.e ^ 6 / (64 * π ^ 6) with hK
  have hlim := (tendsto_jDisp_of_AE hReg (one_le_sq_div hm hM₁) (one_le_sq_div hm hM₂) c₁
    c₂).const_mul K
  obtain ⟨δ, hδ, Λ₀, hΛ₀⟩ := exists_of_eventually_regRange (Metric.tendsto_nhds.1 hlim η hη)
  refine ⟨min δ (min 1 (2 * P₀.m)), lt_min hδ (lt_min one_pos (by linarith)), max Λ₀ 1,
    fun mγ Λ h0 h1 h2 => ?_⟩
  have hδ' : mγ < δ := h1.trans_le (min_le_left _ _)
  have h1' : mγ < 1 := h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2m : mγ < 2 * P₀.m := h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hΛ : Λ₀ < Λ := (le_max_left _ _).trans_lt h2
  have hmΛ : mγ < Λ := h1'.trans ((le_max_right _ _).trans_lt h2)
  have hd := hΛ₀ mγ Λ h0 hδ' hΛ
  rw [Real.dist_eq] at hd
  rw [bC, setCPauliB_eq_kerRe (βM := setCBetaM P₀ fun i => clsPauliLim mainFam P₀ (.inl i))
    (fun _ _ _ _ _ _ _ _ hA i => isDispPV_mainBD hA i) (isDispPV_CB_of_loB he (cbLoBEq P₀))
    (isDispPV_S_of_shell he (shellDisp_shellKer_C P₀)) he
    hM₁ hM₂ hc hc' h0 hmΛ h2m]
  have e : P₀.e ^ 6 * kDispPV P₀.m M₁ M₂ c₁ c₂ / (64 * π ^ 6) =
      K * (kDisp 1 + c₁ * kDisp (M₁ ^ 2 / P₀.m ^ 2) + c₂ * kDisp (M₂ ^ 2 / P₀.m ^ 2)) := by
    rw [hK, kDispPV]
    ring
  rw [e]
  exact hd

end QED.TotalProof.LeptonC

end
