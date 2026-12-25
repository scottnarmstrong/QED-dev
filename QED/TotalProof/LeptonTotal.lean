/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonShape
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
public import QED.Frozen.ThreeLoop.NoLoopRemainder
public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.ThreeLoop.IsSetC
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.ThreeLoop.A1SixSetA
public import QED.Frozen.VPChain.A1SixSetB
public import QED.Frozen.ThreeLoop.A1SixSetC
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A1SixSetE
public import QED.Frozen.VPChain.IsVPChain

import QED.Frozen.ThreeLoop.A1SixSetSumEqA1SixLR
import QED.GradedProof.RPi4Setup
import QED.LeptonProof.HMAssemblyAux
import QED.TotalProof.Assembly
import QED.Algebra.FormFactorProjector

/-!
# Combining the five three-loop Pauli limits with heavy leptons

The counterpart of `QED/TotalProof/ShapeCombine.lean` and `QED/TotalProof/Assembly.lean` for `n`
heavy leptons (decision D-72).

* `targetTotal`: the limits of the five sets give the limit for all 1PI diagrams, with the sum of
  the five targets.
* `targetSum`: the sum of the five targets is the coefficient of (HM₆).
-/

public section

open Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.GradedProof.RPi4 (regP heavyH)
open QED.Lepton.Proof.HM (isFormFactorPair_add)

namespace QED.TotalProof

open QED.ThreeLoop

variable {n : ℕ}

private theorem lepton_familyVertexLimit_unique {P : Params}
    {Φ : Lepton.Flavors (Fin 3 ⊕ Fin n × Fin 3)} {D : LeptonCt n} {Sel : Selection}
    {p' p : Fin 4 → ℝ} {V W : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hV : Graded.IsFamilyVertexLimit P Φ D Sel 7 p' p V)
    (hW : Graded.IsFamilyVertexLimit P Φ D Sel 7 p' p W) : V = W := by
  funext μ
  exact Matrix.ext fun i j => tendsto_nhds_unique (hV μ i j) (hW μ i j)

private theorem lepton_norm_pauli_sum_sub_lt {k d zA zB zC zD zE : ℂ} {η aA aB aC aD aE : ℝ}
    (hA : ‖k * zA / d - (aA : ℂ)‖ < η / 5) (hB : ‖k * zB / d - (aB : ℂ)‖ < η / 5)
    (hC : ‖k * zC / d - (aC : ℂ)‖ < η / 5) (hD : ‖k * zD / d - (aD : ℂ)‖ < η / 5)
    (hE : ‖k * zE / d - (aE : ℂ)‖ < η / 5) :
    ‖k * (zA + zB + zC + zD + zE) / d - ((aA + aB + aC + aD + aE : ℝ) : ℂ)‖ < η := by
  have heq : k * (zA + zB + zC + zD + zE) / d - ((aA + aB + aC + aD + aE : ℝ) : ℂ) =
      (k * zA / d - (aA : ℂ)) + (k * zB / d - (aB : ℂ)) + (k * zC / d - (aC : ℂ)) +
        (k * zD / d - (aD : ℂ)) + (k * zE / d - (aE : ℂ)) := by
    simp only [mul_add, add_div, Complex.ofReal_add]
    ring
  rw [heq]
  refine lt_of_le_of_lt (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le _ _) le_rfl) le_rfl) le_rfl) ?_
  linarith

/-- **The layer**: the Pauli limits of the five sets give the limit for all 1PI diagrams. -/
theorem targetTotal (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (_hmH : ∀ ℓ, P₀.m < mH ℓ) (a b c d e : ℝ)
    (hA : IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ IsSetA C) a)
    (hB : IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) b)
    (hC : IsOrderSevenPauliShareLimit P₀ mH (fun C g => IsOnePI C ∧ IsSetC C g)
      (fun D s => D.withLevel 1 (fun _ => s) (D.d₃ 1)) c)
    (hD : IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ IsSetD C) d)
    (hE : IsOrderSevenPauliShareLimit P₀ mH (fun C _ => IsOnePI C ∧ IsOpenLineOnly C)
      (fun D s => noLoopRemainder D s) e) :
    IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C) (a + b + c + d + e) := by
  intro η hη
  have hτ : 0 < η / 5 := div_pos hη (by norm_num)
  obtain ⟨RMA, hMassA⟩ := hA (η / 5) hτ
  obtain ⟨RMB, hMassB⟩ := hB (η / 5) hτ
  obtain ⟨RMC, hMassC⟩ := hC (η / 5) hτ
  obtain ⟨RMD, hMassD⟩ := hD (η / 5) hτ
  obtain ⟨RME, hMassE⟩ := hE (η / 5) hτ
  refine ⟨max RMA (max RMB (max RMC (max RMD RME))), ?_⟩
  intro M₁ M₂ c₁ c₂ hm₁ hm₂ hRM₁ hRM₂ hpv₁ hpv₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂ hRH₁ hRH₂ hHPV₁
    hHPV₂
  simp only [max_lt_iff] at hRM₁ hRM₂ hRH₁ hRH₂
  obtain ⟨hMA₁, hMB₁, hMC₁, hMD₁, hME₁⟩ := hRM₁
  obtain ⟨hMA₂, hMB₂, hMC₂, hMD₂, hME₂⟩ := hRM₂
  obtain ⟨δA, hδA, RA, hRegA⟩ := hMassA M₁ M₂ c₁ c₂ hm₁ hm₂ hMA₁ hMA₂ hpv₁ hpv₂ MH₁ MH₂ cH₁ cH₂
    hMH₁ hMH₂ (fun ℓ => (hRH₁ ℓ).1) (fun ℓ => (hRH₂ ℓ).1) hHPV₁ hHPV₂
  obtain ⟨δB, hδB, RB, hRegB⟩ := hMassB M₁ M₂ c₁ c₂ hm₁ hm₂ hMB₁ hMB₂ hpv₁ hpv₂ MH₁ MH₂ cH₁ cH₂
    hMH₁ hMH₂ (fun ℓ => (hRH₁ ℓ).2.1) (fun ℓ => (hRH₂ ℓ).2.1) hHPV₁ hHPV₂
  obtain ⟨δC, hδC, RC, hRegC⟩ := hMassC M₁ M₂ c₁ c₂ hm₁ hm₂ hMC₁ hMC₂ hpv₁ hpv₂ MH₁ MH₂ cH₁ cH₂
    hMH₁ hMH₂ (fun ℓ => (hRH₁ ℓ).2.2.1) (fun ℓ => (hRH₂ ℓ).2.2.1) hHPV₁ hHPV₂
  obtain ⟨δD, hδD, RD, hRegD⟩ := hMassD M₁ M₂ c₁ c₂ hm₁ hm₂ hMD₁ hMD₂ hpv₁ hpv₂ MH₁ MH₂ cH₁ cH₂
    hMH₁ hMH₂ (fun ℓ => (hRH₁ ℓ).2.2.2.1) (fun ℓ => (hRH₂ ℓ).2.2.2.1) hHPV₁ hHPV₂
  obtain ⟨δE, hδE, RE, hRegE⟩ := hMassE M₁ M₂ c₁ c₂ hm₁ hm₂ hME₁ hME₂ hpv₁ hpv₂ MH₁ MH₂ cH₁ cH₂
    hMH₁ hMH₂ (fun ℓ => (hRH₁ ℓ).2.2.2.2) (fun ℓ => (hRH₂ ℓ).2.2.2.2) hHPV₁ hHPV₂
  refine ⟨min δA (min δB (min δC (min δD δE))), ?_,
    max RA (max RB (max RC (max RD RE))), ?_⟩
  · simpa only [lt_min_iff] using And.intro hδA ⟨hδB, hδC, hδD, hδE⟩
  intro mγ Λ hmγ hΛ hδ hR
  simp only [lt_min_iff] at hδ
  simp only [max_lt_iff] at hR
  obtain ⟨hmγA, hmγB, hmγC, hmγD, hmγE⟩ := hδ
  obtain ⟨hΛA, hΛB, hΛC, hΛD, hΛE⟩ := hR
  obtain ⟨hExistsD, hRenA⟩ := hRegA mγ Λ hmγ hΛ hmγA hΛA
  have hRenB := (hRegB mγ Λ hmγ hΛ hmγB hΛB).2
  have hRenC := (hRegC mγ Λ hmγ hΛ hmγC hΛC).2
  have hRenD := (hRegD mγ Λ hmγ hΛ hmγD hΛD).2
  have hRenE := (hRegE mγ Λ hmγ hΛ hmγE hΛE).2
  refine ⟨hExistsD, ?_⟩
  intro D hDren
  obtain ⟨qA, hqA, hMomA⟩ := hRenA D hDren
  obtain ⟨qB, hqB, hMomB⟩ := hRenB D hDren
  obtain ⟨⟨s, hs⟩, hShareC⟩ := hRenC D hDren
  obtain ⟨qC, hqC, hMomC⟩ := hShareC s hs
  obtain ⟨qD, hqD, hMomD⟩ := hRenD D hDren
  obtain ⟨qE, hqE, hMomE⟩ := (hRenE D hDren).2 s hs
  refine ⟨min qA (min qB (min qC (min qD qE))), ?_, ?_⟩
  · simpa only [lt_min_iff] using And.intro hqA ⟨hqB, hqC, hqD, hqE⟩
  intro p' p hp' hp hp'₀ hp₀ hq hq₀
  simp only [lt_min_iff] at hq₀
  obtain ⟨hqLtA, hqLtB, hqLtC, hqLtD, hqLtE⟩ := hq₀
  obtain ⟨⟨VA, hVA⟩, hPairA⟩ := hMomA p' p hp' hp hp'₀ hp₀ hq hqLtA
  obtain ⟨⟨VB, hVB⟩, hPairB⟩ := hMomB p' p hp' hp hp'₀ hp₀ hq hqLtB
  obtain ⟨⟨VC, hVC⟩, hPairC⟩ := hMomC p' p hp' hp hp'₀ hp₀ hq hqLtC
  obtain ⟨⟨VD, hVD⟩, hPairD⟩ := hMomD p' p hp' hp hp'₀ hp₀ hq hqLtD
  obtain ⟨⟨VE, hVE⟩, hPairE⟩ := hMomE p' p hp' hp hp'₀ hp₀ hq hqLtE
  -- the fixed-prescription split at these regulators
  let P := regP P₀ M₁ M₂ c₁ c₂ mγ Λ
  let H := heavyH mH MH₁ MH₂ cH₁ cH₂
  have hTotal : Graded.IsFamilyVertexLimit P (Lepton.leptonFlavors P H) D
      (fun C _ => IsOnePI C) 7 p' p (VA + VB + VC + VD + VE) := by
    intro μ i j
    have hsum := ((((hVA μ i j).add (hVB μ i j)).add (hVC μ i j)).add (hVD μ i j)).add
      (hVE μ i j)
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε
    exact (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j)
      (familyVertex_onePI_seven_split { P with ε := ε } hε (Lepton.leptonFlavors P H) D
        Graded.leptonRep GradedProof.RPi4.leptonRep_idem
        (GradedProof.RPi4.leptonFlavors_blockPV₁ P H hpv₁ hHPV₁)
        (GradedProof.RPi4.leptonFlavors_blockPV₂ P H hpv₂ hHPV₂)
        (fun f => hDren.1 f 0 (by decide)) s p' p μ)).symm
  refine ⟨⟨_, hTotal⟩, ?_⟩
  intro V hV
  obtain rfl := lepton_familyVertexLimit_unique hV hTotal
  obtain ⟨⟨FA, hFA⟩, hErrorA⟩ := hPairA VA hVA
  obtain ⟨⟨FB, hFB⟩, hErrorB⟩ := hPairB VB hVB
  obtain ⟨⟨FC, hFC⟩, hErrorC⟩ := hPairC VC hVC
  obtain ⟨⟨FD, hFD⟩, hErrorD⟩ := hPairD VD hVD
  obtain ⟨⟨FE, hFE⟩, hErrorE⟩ := hPairE VE hVE
  have hPair := isFormFactorPair_add
    (isFormFactorPair_add (isFormFactorPair_add (isFormFactorPair_add hFA hFB) hFC) hFD) hFE
  refine ⟨⟨_, hPair⟩, ?_⟩
  intro F hF
  have hEq := (OneLoop.eq_formFactorProj_of_isFormFactorPair he hm.ne' hp' hp hq hF).trans
    (OneLoop.eq_formFactorProj_of_isFormFactorPair he hm.ne' hp' hp hq hPair).symm
  rw [hEq]
  simp only [Prod.snd_add]
  exact lepton_norm_pauli_sum_sub_lt (hErrorA FA hFA) (hErrorB FB hFB) (hErrorC FC hFC)
    (hErrorD FD hFD) (hErrorE FE hFE)

/-- **The sum of the five targets** is the coefficient of (HM₆). The hypotheses are the splitting
of the vacuum-polarization coefficient into the terms of the sets (a), (b), (c) and the symmetry
of the chain of two heavy bubbles. -/
theorem targetSum (y : Fin n → ℝ) (L : ℝ → ℝ)
    (hv : ∀ ℓ, a2SixVac (y ℓ) =
      setAHeavy (y ℓ) + (setCHeavy (y ℓ) + 2 * setBPair 1 (y ℓ)) + setBPair (y ℓ) (y ℓ))
    (h3 : ∀ u v, a3Six u v = 2 * setBPair u v) (hsymm : ∀ u v, setBPair u v = setBPair v u) :
    (a1SixSetA + ∑ ℓ, setAHeavy (y ℓ)) +
        (VPChain.a1SixSetB + ∑ ℓ, 2 * setBPair 1 (y ℓ) + ∑ ℓ, ∑ ℓ', setBPair (y ℓ) (y ℓ')) +
        (a1SixSetC + ∑ ℓ, setCHeavy (y ℓ)) + (a1SixSetD + ∑ ℓ, L (y ℓ)) + a1SixSetE =
      a1SixLR + ∑ ℓ, (a2SixVac (y ℓ) + L (y ℓ)) +
        ∑ ℓ, ∑ ℓ' ∈ Finset.Ioi ℓ, a3Six (y ℓ) (y ℓ') := by
  have key : ∑ ℓ, ∑ ℓ', setBPair (y ℓ) (y ℓ') =
      ∑ ℓ, setBPair (y ℓ) (y ℓ) + ∑ ℓ, ∑ ℓ' ∈ Finset.Ioi ℓ, 2 * setBPair (y ℓ) (y ℓ') := by
    have hs : ∀ ℓ : Fin n, ∑ ℓ', setBPair (y ℓ) (y ℓ') = setBPair (y ℓ) (y ℓ) +
        ∑ ℓ' ∈ Finset.Ioi ℓ, setBPair (y ℓ) (y ℓ') +
        ∑ ℓ' ∈ Finset.Iio ℓ, setBPair (y ℓ) (y ℓ') := by
      intro ℓ
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ℓ)]
      have : Finset.univ.erase ℓ = Finset.Ioi ℓ ∪ Finset.Iio ℓ := by
        ext a
        simp [lt_or_lt_iff_ne, eq_comm]
      rw [this, Finset.sum_union]
      · ring
      · rw [Finset.disjoint_left]
        intro a h1 h2
        exact lt_asymm (Finset.mem_Ioi.1 h1) (Finset.mem_Iio.1 h2)
    simp_rw [hs, Finset.sum_add_distrib]
    have hswap : ∑ ℓ : Fin n, ∑ ℓ' ∈ Finset.Iio ℓ, setBPair (y ℓ) (y ℓ') =
        ∑ ℓ : Fin n, ∑ ℓ' ∈ Finset.Ioi ℓ, setBPair (y ℓ) (y ℓ') := by
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun ℓ' => Finset.Ioi ℓ') (by simp)]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsymm _ _
    rw [hswap]
    simp_rw [← Finset.mul_sum]
    ring
  rw [key, ← a1SixSet_sum_eq_a1SixLR]
  simp only [hv, h3, Finset.sum_add_distrib]
  ring

end QED.TotalProof

end
