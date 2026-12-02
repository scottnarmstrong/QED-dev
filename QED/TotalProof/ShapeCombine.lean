/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.ShapeStmt
import QED.Algebra.FormFactorProjector
import QED.LeptonProof.HMAssemblyAux

/-!
# Combining the five three-loop Pauli limits

The fixed-prescription split yields the total limit entrywise. At each admissible pair of
momenta, the projector identifies the sum of the five form-factor pairs with every total pair.
-/

public section

open Filter Topology
open QED.WickModel (Params)
open QED.ChainProof.SetAPauli (regParams regFlavors)
open QED.Lepton.Proof.HM (isFormFactorPair_add)

namespace QED.TotalProof

private theorem tendsto_sum_five_right
    {f fA fB fC fD fE : ℝ → ℂ} {vA vB vC vD vE : ℂ}
    (hA : Tendsto fA (𝓝[>] 0) (𝓝 vA)) (hB : Tendsto fB (𝓝[>] 0) (𝓝 vB))
    (hC : Tendsto fC (𝓝[>] 0) (𝓝 vC)) (hD : Tendsto fD (𝓝[>] 0) (𝓝 vD))
    (hE : Tendsto fE (𝓝[>] 0) (𝓝 vE))
    (hsplit : ∀ ε > 0, f ε = fA ε + fB ε + fC ε + fD ε + fE ε) :
    Tendsto f (𝓝[>] 0) (𝓝 (vA + vB + vC + vD + vE)) := by
  apply ((((hA.add hB).add hC).add hD).add hE).congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε
  exact (hsplit ε hε).symm

private theorem familyVertexLimit_unique {P : Params} {Φ : Lepton.Flavors (Fin 3 ⊕ Fin 0 × Fin 3)}
    {D : Ct} {Sel : Selection} {p' p : Fin 4 → ℝ}
    {V W : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hV : Graded.IsFamilyVertexLimit P Φ D Sel 7 p' p V)
    (hW : Graded.IsFamilyVertexLimit P Φ D Sel 7 p' p W) : V = W := by
  funext μ
  exact Matrix.ext fun i j => tendsto_nhds_unique (hV μ i j) (hW μ i j)

private theorem norm_pauli_sum_sub_lt {k d zA zB zC zD zE : ℂ} {η a aA aB aC aD aE : ℝ}
    (hsum : aA + aB + aC + aD + aE = a)
    (hA : ‖k * zA / d - (aA : ℂ)‖ < η / 5)
    (hB : ‖k * zB / d - (aB : ℂ)‖ < η / 5)
    (hC : ‖k * zC / d - (aC : ℂ)‖ < η / 5)
    (hD : ‖k * zD / d - (aD : ℂ)‖ < η / 5)
    (hE : ‖k * zE / d - (aE : ℂ)‖ < η / 5) :
    ‖k * (zA + zB + zC + zD + zE) / d - (a : ℂ)‖ < η := by
  let xA := k * zA / d - (aA : ℂ)
  let xB := k * zB / d - (aB : ℂ)
  let xC := k * zC / d - (aC : ℂ)
  let xD := k * zD / d - (aD : ℂ)
  let xE := k * zE / d - (aE : ℂ)
  have heq : k * (zA + zB + zC + zD + zE) / d - (a : ℂ) =
      xA + xB + xC + xD + xE := by
    rw [← hsum]
    simp only [xA, xB, xC, xD, xE, mul_add, add_div, Complex.ofReal_add]
    ring
  change ‖xA‖ < η / 5 at hA
  change ‖xB‖ < η / 5 at hB
  change ‖xC‖ < η / 5 at hC
  change ‖xD‖ < η / 5 at hD
  change ‖xE‖ < η / 5 at hE
  rw [heq]
  calc
    ‖xA + xB + xC + xD + xE‖ ≤ ‖xA‖ + ‖xB‖ + ‖xC‖ + ‖xD‖ + ‖xE‖ := by
      linarith only [norm_add_le xA xB, norm_add_le (xA + xB) xC,
        norm_add_le (xA + xB + xC) xD, norm_add_le (xA + xB + xC + xD) xE]
    _ < η := by linarith

/-- The five set limits and the fixed-prescription split imply the total Pauli limit. -/
theorem pauliLimitStmt_of_parts (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (Sel SelA SelB SelC SelD SelE : Selection) (datC datE : Ct → ℝ × ℝ × ℝ → Ct)
    (a aA aB aC aD aE : ℝ) (hsum : aA + aB + aC + aD + aE = a)
    (hA : ∀ η, 0 < η → PauliLimitStmt P₀ η SelA aA)
    (hB : ∀ η, 0 < η → PauliLimitStmt P₀ η SelB aB)
    (hC : ∀ η, 0 < η → PauliShareLimitStmt P₀ η SelC datC aC)
    (hD : ∀ η, 0 < η → PauliLimitStmt P₀ η SelD aD)
    (hE : ∀ η, 0 < η → PauliShareLimitStmt P₀ η SelE datE aE)
    (hsplit : SplitAt P₀ Sel SelA SelB SelC SelD SelE datC datE)
    (η : ℝ) (hη : 0 < η) : PauliLimitStmt P₀ η Sel a := by
  have hτ : 0 < η / 5 := div_pos hη (by norm_num)
  obtain ⟨RMA, hMassA⟩ := hA (η / 5) hτ
  obtain ⟨RMB, hMassB⟩ := hB (η / 5) hτ
  obtain ⟨RMC, hMassC⟩ := hC (η / 5) hτ
  obtain ⟨RMD, hMassD⟩ := hD (η / 5) hτ
  obtain ⟨RME, hMassE⟩ := hE (η / 5) hτ
  refine ⟨max RMA (max RMB (max RMC (max RMD RME))), ?_⟩
  intro M₁ M₂ c₁ c₂ hm₁ hm₂ hRM₁ hRM₂ hpv₁ hpv₂
  simp only [max_lt_iff] at hRM₁ hRM₂
  obtain ⟨hMA₁, hMB₁, hMC₁, hMD₁, hME₁⟩ := hRM₁
  obtain ⟨hMA₂, hMB₂, hMC₂, hMD₂, hME₂⟩ := hRM₂
  obtain ⟨δA, hδA, RA, hRegA⟩ := hMassA M₁ M₂ c₁ c₂ hm₁ hm₂ hMA₁ hMA₂ hpv₁ hpv₂
  obtain ⟨δB, hδB, RB, hRegB⟩ := hMassB M₁ M₂ c₁ c₂ hm₁ hm₂ hMB₁ hMB₂ hpv₁ hpv₂
  obtain ⟨δC, hδC, RC, hRegC⟩ := hMassC M₁ M₂ c₁ c₂ hm₁ hm₂ hMC₁ hMC₂ hpv₁ hpv₂
  obtain ⟨δD, hδD, RD, hRegD⟩ := hMassD M₁ M₂ c₁ c₂ hm₁ hm₂ hMD₁ hMD₂ hpv₁ hpv₂
  obtain ⟨δE, hδE, RE, hRegE⟩ := hMassE M₁ M₂ c₁ c₂ hm₁ hm₂ hME₁ hME₂ hpv₁ hpv₂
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
  have hTotal : Graded.IsFamilyVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Sel 7 p' p (VA + VB + VC + VD + VE) := by
    intro μ i j
    refine tendsto_sum_five_right (hVA μ i j) (hVB μ i j) (hVC μ i j) (hVD μ i j)
      (hVE μ i j) ?_
    intro ε hε
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j)
      (hsplit M₁ M₂ c₁ c₂ mγ Λ hm₁ hm₂ hpv₁ hpv₂ hmγ hΛ D hDren s ε hε p' p μ)
  refine ⟨⟨_, hTotal⟩, ?_⟩
  intro V hV
  have hVeq := familyVertexLimit_unique hV hTotal
  subst V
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
  exact norm_pauli_sum_sub_lt hsum (hErrorA FA hFA) (hErrorB FB hFB) (hErrorC FC hFC)
    (hErrorD FD hFD) (hErrorE FE hFE)

end QED.TotalProof
