/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedMain
public import QED.WickModel.ElectronOnShell
import QED.ChainProof.SetCPauliCond
import QED.ChainProof.SetESplitMain
import QED.GradedProof.LevelOneElectron
import QED.GradedProof.RPi4Counterterm
import QED.GradedProof.WI2Final
import QED.TwoLoop.WardIdentity

/-!
# The open-line counterterms of set (e) at an admissible datum

For counterterms `D` renormalized through order `e⁴` at the regulators of `FamilyFixedLink`:

* `level_zero`: the level-`0` entries at the open line are the explicit on-shell values
  `onShellδ₂`, `onShellδm` at `m, m_γ, Λ`, and `d₁ = d₂`;
* `total_ward`: the total of the split `x` of the level-`1` counterterms has `d₁ = d₂`.
-/

public section

open QED.ThreeLoop
open QED.WickModel (Params onShellδ₂ onShellδm)

namespace QED.ChainProof.SetECtProj

open QED.ChainProof.RegLink (regParams regFlavors)
open QED.ChainProof.SetESplit (InnerSplit IsInnerSplit)

/-- The parameters `P₀` with the photon regulators `m_γ`, `Λ`. -/
@[expose] def photonParams (P₀ : Params) (mγ Λ : ℝ) : Params := { P₀ with mγ := mγ, Λ := Λ }

variable {P₀ : Params} (he : P₀.e ≠ 0) {M₁ M₂ c₁ c₂ mγ Λ : ℝ} (hM₁ : P₀.m < M₁) (hM₂ : P₀.m < M₂)
  (hPV₁ : 1 + c₁ + c₂ = 0) (hPV₂ : P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0) (hmγ : 0 < mγ)
  (hΛ : 0 < Λ) (hm2 : mγ < 2 * P₀.m)
  {D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)}
  (hD : Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2)

include he hM₁ hM₂ hmγ hΛ hm2 hD

omit he hM₁ hM₂ in
/-- The level-`0` electron counterterms are the explicit on-shell values. -/
private theorem level_zero_se : P₀.e ^ 2 * D.d₂ (.inl 0) 0 = onShellδ₂ (photonParams P₀ mγ Λ) ∧
    P₀.e ^ 2 * D.dm (.inl 0) 0 = onShellδm (photonParams P₀ mγ Λ) := by
  have hm : 0 < P₀.m := by linarith
  have h := (QED.GradedProof.isOnShellAt_one_iff' (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D (.inl 0) hm hmγ hΛ).1
    ((hD.2 1 le_rfl (by norm_num)).1 (.inl 0) rfl).1
  exact (QED.TwoLoop.Ward.isElectronOnShell_iff _ _ _ _).1 h

omit he hmγ hΛ hm2 hD in
private theorem mass_pos (g : Fin 3 ⊕ Fin 0 × Fin 3) :
    P₀.m ≤ (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ).mass g :=
  QED.GradedProof.RPi4.le_leptonFlavors_mass (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hM₁ hM₂ (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
    (fun ℓ => ℓ.elim0) g

/-- **The level-`0` counterterms of the open line** are the on-shell values at `m, m_γ, Λ`. -/
theorem level_zero :
    P₀.e ^ 2 * D.d₁ (.inl 0) 0 = onShellδ₂ (photonParams P₀ mγ Λ) ∧
      P₀.e ^ 2 * D.d₂ (.inl 0) 0 = onShellδ₂ (photonParams P₀ mγ Λ) ∧
        P₀.e ^ 2 * D.dm (.inl 0) 0 = onShellδm (photonParams P₀ mγ Λ) := by
  have hm : 0 < P₀.m := by linarith
  have h := level_zero_se hmγ hΛ hm2 hD
  have hw := QED.GradedProof.RPi4.d₁_eq_d₂_of_renormalized (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D one_le_two he
    (fun g => hm.trans_le (mass_pos hM₁ hM₂ g)) hmγ hΛ
    QED.GradedProof.RPi4.leptonRep_idem hD (.inl 0)
  exact ⟨hw ▸ h.1, h⟩

include hPV₁ hPV₂

/-- **The level-`1` Ward identity of the split**: the total of the vertex shares is the total of
the `δ₂` shares. -/
theorem total_ward {x : InnerSplit} (hx : IsInnerSplit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D x) : x.total.1 = x.total.2.1 := by
  have hm : 0 < P₀.m := by linarith
  set P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ with hP
  set Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ with hΦ
  have hb₁ := QED.GradedProof.RPi4.leptonFlavors_blockPV₁ P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hPV₁ (fun ℓ => ℓ.elim0)
  have hb₂ := QED.GradedProof.RPi4.leptonFlavors_blockPV₂ P
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) hPV₂ (fun ℓ => ℓ.elim0)
  have hr := QED.GradedProof.RPi4.leptonRep_idem (n := 0)
  have h₁ := QED.GradedProof.GEx2.sum_eq_zero_of_blocks Graded.leptonRep hr _ hb₁
  have h₂ := QED.GradedProof.GEx2.sum_eq_zero_of_blocks Graded.leptonRep hr _ hb₂
  have hmass : ∀ g, P₀.m ≤ Φ.mass g := mass_pos hM₁ hM₂
  obtain ⟨s, hs⟩ := SetCPauli.exists_isVPShareOnShell P₀ he hm hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hD
  obtain ⟨on1, ch1⟩ := (hD.2 1 le_rfl one_le_two).1 (.inl 0) rfl
  obtain ⟨on2, ch2⟩ := (hD.2 2 one_le_two le_rfl).1 (.inl 0) rfl
  have w1 := QED.GradedProof.WI2.d₁_eq_d₂_one' P Φ D (.inl 0) he (fun g => hm.trans_le (hmass g))
    hmγ hΛ h₁ h₂ on1 ch1 on2 ch2
  have w2 := SetCLink.isVPShareOnShell_d₁_eq_d₂_c P Φ D Graded.leptonRep P₀.m he hm hmass hmγ hΛ
    hr hb₁ hb₂ ⟨fun f k hk => hD.1 f k (by omega), fun j h1 h2 => hD.2 j h1 (by omega)⟩ s hs
  rw [SetESplit.total_eq_noLoopRemainder P Φ D he hm h₁ h₂ on2 ch2 hs hx]
  simp only [noLoopRemainder, Graded.Counterterms.withLevel, ↓reduceIte]
  exact congrArg₂ (· - ·) w1 w2

end QED.ChainProof.SetECtProj

end
