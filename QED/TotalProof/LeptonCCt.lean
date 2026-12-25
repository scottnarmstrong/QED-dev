/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonCComb
public import QED.TotalProof.LeptonCWeights
public import QED.ChainProof.SetCPauliLink
public import QED.ChainProof.SetCRegDispCt01

import QED.ChainProof.SetCRegDispCtVP
import QED.GradedProof.LevelOneElectron
import QED.GradedProof.LevelOnePhoton
import QED.LeptonProof.HMPhoton
import QED.LeptonProof.HMAssemblyAux
import QED.WickModel.PhotonCounterterm

/-!
# The counterterms of the lepton data and of the electron blocks

The level-`0` counterterms of the electron line, fixed by the one-loop on-shell conditions, are the
same for the `n`-lepton data and for every electron block (`ct_zero_eq`), and the level-`0` photon
counterterm is the combination of those of the blocks (`d₃_zero_eq`). With the level-`1` shares
combined in the same way, the `n`-lepton data are a combination of the block data
(`combData_blocks`).
-/

@[expose] public section

open Finset
open scoped Real
open QED.WickModel (Params)
open QED.GradedProof.RPi4 (regP heavyH)
open QED.TotalProof.LeptonLink (regFlavors)
open QED.ChainProof.SetCPauli
open QED.ChainProof.SetCRegDisp (lzParams)

namespace QED.TotalProof.LeptonC

variable {n : ℕ} {P₀ : Params} {mH : Fin n → ℝ} {M₁ M₂ c₁ c₂ mγ Λ : ℝ}
  {MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ}

/-- `D` is renormalized through order `e⁴` for the `n`-lepton data. -/
abbrev Ren (P₀ : Params) (mH : Fin n → ℝ) (M₁ M₂ c₁ c₂ mγ Λ : ℝ) (MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ)
    (D : LeptonCt n) : Prop :=
  Graded.IsRenormalizedThrough (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Graded.leptonRep 2

section One

variable {D : LeptonCt n} (hD : Ren P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂ D)

include hD

theorem onShell_zero (hm : 0 < P₀.m) (hmγ : 0 < mγ) (hΛ : 0 < Λ) :
    P₀.e ^ 2 * D.d₂ (.inl 0) 0 = QED.WickModel.onShellδ₂ (lzParams P₀ mγ Λ) ∧
      P₀.e ^ 2 * D.dm (.inl 0) 0 = QED.WickModel.onShellδm (lzParams P₀ mγ Λ) := by
  obtain ⟨h1, -⟩ := hD.2 1 le_rfl (by norm_num)
  have hc' := (GradedProof.isOnShellAt_one_iff' (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D (.inl 0) hm hmγ hΛ).1 (h1 (.inl 0) rfl).1
  exact (QED.TwoLoop.Ward.isElectronOnShell_iff _ _ _ _).1 hc'

theorem d1_zero (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmγ : 0 < mγ) (hΛ : 0 < Λ) :
    1 + P₀.e ^ 2 * D.d₁ (.inl 0) 0 = QED.OneLoop.VertexLimit.chargeZ P₀.e P₀.m mγ Λ := by
  obtain ⟨h1, -⟩ := hD.2 1 le_rfl (by norm_num)
  have hc' := (GradedProof.isChargeNormalizedAt_one_iff' (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D (.inl 0) hm hmγ hΛ).1 (h1 (.inl 0) rfl).2
  exact QED.OneLoop.VertexLimit.eq_chargeZ_of_isChargeNormalized he hm hmγ hΛ hc'

/-- **The level-`0` photon counterterm** is the logarithmic moment of the loop measure. -/
theorem d3_zero (hB : BlockAdm P₀ mH M₁ M₂ c₁ c₂ MH₁ MH₂ cH₁ cH₂) :
    P₀.e ^ 2 * D.d₃ 0 = P₀.e ^ 2 / (12 * π ^ 2) *
      ∑ f, (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).coeff f *
        Real.log ((regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂).mass f ^ 2) := by
  obtain ⟨-, hph⟩ := hD.2 1 le_rfl (by norm_num)
  rw [GradedProof.isPhotonOnShellAt_one_iff'] at hph
  have hok := QED.Lepton.Proof.HM.auxOK_of (H := heavyH mH MH₁ MH₂ cH₁ cH₂) hB.hm hB.hmH hB.hMH₁
    hB.hMH₂ hB.hcH hB.hcH'
  have hgt := QED.Lepton.Proof.HM.auxGt_of (H := heavyH mH MH₁ MH₂ cH₁ cH₂) hB.hm hB.hmH hB.hMH₁
    hB.hMH₂
  have h := (QED.Lepton.Proof.HM.isPhotonOnShell_leptonFlavors_iff
    { regP P₀ M₁ M₂ c₁ c₂ mγ Λ with δ₃ := P₀.e ^ 2 * D.d₃ 0 } hB.hm hB.hM₁ hB.hM₂ hB.hc hB.hc'
    hok hgt).1 hph
  have hs := QED.Lepton.Proof.HM.sum_leptonFlavors (heavyH mH MH₁ MH₂ cH₁ cH₂)
    (regP P₀ M₁ M₂ c₁ c₂ mγ Λ) fun M => Real.log (M ^ 2)
  simp only [smul_eq_mul] at hs
  refine h.trans ?_
  rw [hs, mul_add, QED.WickModel.vacuumPolarizationLoop_zero]
  refine congrArg₂ (· + ·) rfl
    ((Finset.sum_congr rfl fun ℓ _ => ?_).trans (Finset.mul_sum _ _ _).symm)
  have ha := QED.Lepton.Proof.HM.sum_auxWeight_loop (regP P₀ M₁ M₂ c₁ c₂ mγ Λ) (hok.pv₁ ℓ)
    (hok.pv₂ ℓ) (hok.hXm ℓ) (hok.hX ℓ) fun M => Real.log (M ^ 2)
  simp only [smul_eq_mul] at ha
  rw [← ha, QED.Lepton.Proof.HM.heavyPi0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QED.WickModel.vacuumPolarizationLoop_zero]
  exact mul_left_comm _ _ _

end One

/-- The electron data of block `g`: a renormalized set of counterterms and its share. -/
abbrev BlockCt (P₀ : Params) (Φ : Lepton.Flavors (Fl n)) (mγ Λ : ℝ) (g : Fl n) (E : RegCt)
    (s : ℝ × ℝ × ℝ) : Prop :=
  SetCAdm P₀ (Φ.mass g) (auxX Φ) (bc₁ Φ P₀.m g) (bc₂ Φ P₀.m g) mγ Λ E s

/-- **The electron line has the same level-`0` counterterms in every block.** -/
theorem ct_zero_eq (he : P₀.e ≠ 0) {D : LeptonCt n}
    (hD : Ren P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂ D) {Φ : Lepton.Flavors (Fl n)} {g : Fl n}
    {E : RegCt} {s : ℝ × ℝ × ℝ} (hE : BlockCt P₀ Φ mγ Λ g E s) :
    E.d₁ (.inl 0) 0 = D.d₁ (.inl 0) 0 ∧ E.d₂ (.inl 0) 0 = D.d₂ (.inl 0) 0 ∧
      E.dm (.inl 0) 0 = D.dm (.inl 0) 0 := by
  obtain ⟨-, -, -, -, hmγ, hΛ, -, h2, -⟩ := id hE
  have hm : 0 < P₀.m := by linarith
  have he2 : P₀.e ^ 2 ≠ 0 := pow_ne_zero 2 he
  obtain ⟨a1, a2⟩ := onShell_zero hD hm hmγ hΛ
  obtain ⟨b1, b2⟩ := QED.ChainProof.SetCRegDisp.setCAdm_onShell_zero hE
  have a3 := d1_zero hD he hm hmγ hΛ
  have b3 := QED.ChainProof.SetCRegDisp.setCAdm_d1_zero he hE
  exact ⟨mul_left_cancel₀ he2 (by linarith), mul_left_cancel₀ he2 (b1.trans a1.symm),
    mul_left_cancel₀ he2 (b2.trans a2.symm)⟩

/-- **The level-`0` photon counterterm is the combination of those of the blocks.** -/
theorem d₃_zero_eq (he : P₀.e ≠ 0) (hB : BlockAdm P₀ mH M₁ M₂ c₁ c₂ MH₁ MH₂ cH₁ cH₂)
    {D : LeptonCt n} (hD : Ren P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂ D) {E : Fl n → RegCt}
    {s : Fl n → ℝ × ℝ × ℝ} (hE : ∀ g ∈ others n,
      BlockCt P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g (E g) (s g)) :
    D.d₃ 0 = ∑ g ∈ others n,
      wt (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g * (E g).d₃ 0 := by
  have he2 : P₀.e ^ 2 ≠ 0 := pow_ne_zero 2 he
  have hs := hB.sum_wt_smul mγ Λ fun M => Real.log (M ^ 2)
  simp only [smul_eq_mul] at hs
  refine mul_left_cancel₀ he2 ?_
  rw [d3_zero hD hB, ← hs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [mul_left_comm (P₀.e ^ 2), QED.ChainProof.SetCRegDisp.setCAdm_d3_zero (hE g hg),
    QED.WickModel.vacuumPolarizationLoop_zero, mul_left_comm]
  refine congrArg _ (congrArg _ ?_)
  rw [Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

/-- **The `n`-lepton data are the combination of the block data.** -/
theorem combData_blocks (he : P₀.e ≠ 0) (hB : BlockAdm P₀ mH M₁ M₂ c₁ c₂ MH₁ MH₂ cH₁ cH₂)
    {D : LeptonCt n} (hD : Ren P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂ D) {E : Fl n → RegCt}
    {s : Fl n → ℝ × ℝ × ℝ} (hE : ∀ g ∈ others n,
      BlockCt P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ g (E g) (s g)) :
    CombData (others n) (wt (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m)
      (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂)
      (D.withLevel 1 (fun _ => ∑ g ∈ others n,
        wt (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) P₀.m g • s g) (D.d₃ 1))
      (blockFlavors P₀ (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) mγ Λ)
      (fun g => shareCt (E g) (s g)) where
  mass _ _ := rfl
  loop H := by
    have h := hB.sum_wt_smul mγ Λ H
    simp only [Complex.real_smul] at h
    exact h.symm
  d₁ g hg := (ct_zero_eq he hD (hE g hg)).1
  d₂ g hg := (ct_zero_eq he hD (hE g hg)).2.1
  dm g hg := (ct_zero_eq he hD (hE g hg)).2.2
  d₃ := by
    have h := d₃_zero_eq he hB hD hE
    simpa [Graded.Counterterms.withLevel] using h
  d₁' := by simp [Graded.Counterterms.withLevel, Prod.fst_sum]
  d₂' := by simp [Graded.Counterterms.withLevel, Prod.fst_sum, Prod.snd_sum]
  dm' := by simp [Graded.Counterterms.withLevel, Prod.snd_sum]

end QED.TotalProof.LeptonC

end
