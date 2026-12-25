/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonShape
public import QED.Frozen.ThreeLoop.A1SixSetE
public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.ThreeLoop.NoLoopRemainder
import QED.TotalProof.LeptonETransfer
import QED.ChainProof.SetANestedAtValUniq
import QED.ChainProof.SetCPauliCond
import QED.Frozen.ThreeLoop.ExistsUniqueIsVPShareOnShell
import QED.Frozen.ThreeLoop.VertexSetEPauliLimit

/-!
# The diagrams without a closed loop, with heavy leptons

`isOrderSevenPauliShareLimit_setE`: for `n` heavy leptons the family without a closed fermion loop,
at the counterterm data `noLoopRemainder D s`, still has the coefficient `a1SixSetE`. The proof is a
transfer from the sealed theorem for the electron alone
(`QED.ThreeLoop.isFormFactorPair_vertexSetE_pauli_limit`): the two remainders have the same
open-line entries (`LeptonE.noLoopRemainder_transfer`), and the graphs read nothing else.
-/

public section

open QED.Graded
open QED.WickModel (Params IsOnePI)
open QED.ThreeLoop (IsOpenLineOnly noLoopRemainder a1SixSetE)
open QED.GradedProof.RPi4 (regP heavyH)

namespace QED.TotalProof

/-- `D'` below level `2`, and the entries of the flavour `o` of `D` from level `2` on. -/
private def patchCt {F F' : Type} (D' : Counterterms F') (D : Counterterms F) (o : F) :
    Counterterms F' where
  d₁ f k := if k < 2 then D'.d₁ f k else D.d₁ o k
  d₂ f k := if k < 2 then D'.d₂ f k else D.d₂ o k
  dm f k := if k < 2 then D'.dm f k else D.dm o k
  d₃ := D'.d₃

/-- **The set without a closed loop, with `n` heavy leptons.** -/
theorem isOrderSevenPauliShareLimit_setE {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0)
    (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    IsOrderSevenPauliShareLimit P₀ mH (fun C _ => IsOnePI C ∧ IsOpenLineOnly C)
      (fun D s => noLoopRemainder D s) a1SixSetE := by
  intro η hη
  obtain ⟨RM, hRM⟩ := ThreeLoop.isFormFactorPair_vertexSetE_pauli_limit P₀ he hm η hη
  refine ⟨RM, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hR₁ hR₂ hc₁ hc₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂ _ _ hcH₁ hcH₂ =>
    ?_⟩
  obtain ⟨δ, hδ, R, hR⟩ := hRM M₁ M₂ c₁ c₂ hM₁ hM₂ hR₁ hR₂ hc₁ hc₂
  refine ⟨δ, hδ, R, fun mγ Λ hmγ hΛ hmγδ hRΛ => ?_⟩
  obtain ⟨⟨D₀, hD₀⟩, hE⟩ := hR mγ Λ hmγ hΛ hmγδ hRΛ
  let P := regP P₀ M₁ M₂ c₁ c₂ mγ Λ
  let H := heavyH mH MH₁ MH₂ cH₁ cH₂
  let H₀ : Fin 0 → Lepton.HeavyLepton := Fin.elim0
  have hmass := GradedProof.RPi4.le_leptonFlavors_mass P H hM₁ hM₂ hmH hMH₁ hMH₂
  refine ⟨GradedProof.RPi4.exists_renormalized P H he hm hmγ hΛ hM₁ hM₂ hmH hMH₁ hMH₂ hc₁ hc₂
    hcH₁ hcH₂, fun D hD => ⟨?_, fun s hs => ?_⟩⟩
  · exact (ThreeLoop.existsUnique_isVPShareOnShell P (Lepton.leptonFlavors P H) D leptonRep P₀.m
      he hm hmass hmγ hΛ GradedProof.RPi4.leptonRep_idem
      (GradedProof.RPi4.leptonFlavors_blockPV₁ P H hc₁ hcH₁)
      (GradedProof.RPi4.leptonFlavors_blockPV₂ P H hc₂ hcH₂)
      (ChainProof.SetCPauli.isRenormalizedThrough_one_of_two hD)).exists
  · let E := patchCt D₀ D (.inl 0)
    have hEr : IsRenormalizedThrough P (Lepton.leptonFlavors P H₀) E leptonRep 2 :=
      (ChainProof.SetANestedAt.isRenormalizedThrough_congr (D := E) (D' := D₀)
        ⟨fun f k hk => by simp only [E, patchCt, hk, ↓reduceIte, and_self],
          fun k _ => rfl⟩ P _ leptonRep).2 hD₀
    obtain ⟨⟨s', hs'⟩, hV⟩ := hE E hEr
    obtain ⟨q₀, hq₀, hlim⟩ := hV s' hs'
    have hlow := LeptonE.noLoopRemainder_transfer (Φ := Lepton.leptonFlavors P H)
      (Φ' := Lepton.leptonFlavors P H₀) P P₀.m rfl he hm hmass hmγ hΛ
      (GradedProof.RPi4.leptonFlavors_sum_coeff P H hc₁ hcH₁)
      (GradedProof.RPi4.leptonFlavors_sum_coeff_mass P H hc₂ hcH₂)
      (GradedProof.RPi4.leptonFlavors_sum_coeff P H₀ hc₁ fun ℓ => ℓ.elim0)
      (GradedProof.RPi4.leptonFlavors_sum_coeff_mass P H₀ hc₂ fun ℓ => ℓ.elim0)
      (fun j h1 h2 => (hD.2 j h1 h2).1 (.inl 0) rfl)
      (fun j h1 h2 => (hEr.2 j h1 h2).1 (.inl 0) rfl) hs hs'
    have hall : ∀ k, LeptonE.EntriesEq (Lepton.leptonFlavors P H) (Lepton.leptonFlavors P H₀)
        (noLoopRemainder D s) (noLoopRemainder E s') k := by
      intro k
      by_cases hk : k < 2
      · exact hlow k hk
      · have hk1 : k ≠ 1 := by omega
        simp only [LeptonE.EntriesEq, noLoopRemainder, Counterterms.withLevel, E, patchCt, hk, hk1,
          ↓reduceIte, Lepton.leptonFlavors, and_self]
    have hiff := fun p' p V => LeptonE.isFamilyVertexLimit_transfer (Φ := Lepton.leptonFlavors P H)
      (Φ' := Lepton.leptonFlavors P H₀) P rfl hall 7 p' p V
    refine ⟨q₀, hq₀, fun p' p hp' hp hp0' hp0 hq hq' => ?_⟩
    obtain ⟨⟨V, hV⟩, hF⟩ := hlim p' p hp' hp hp0' hp0 hq hq'
    exact ⟨⟨V, (hiff p' p V).2 hV⟩, fun V hV => hF V ((hiff p' p V).1 hV)⟩

end QED.TotalProof

end
