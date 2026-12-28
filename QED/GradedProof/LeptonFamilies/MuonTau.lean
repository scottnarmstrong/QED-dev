/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.ExistsOrderSevenPauliLimitLepton
public import QED.Frozen.ThreeLoop.ExistsOrderSevenPauliLimitMuonTau
public import QED.GradedProof.LeptonFamilies.LandeFactor
public import QED.GradedProof.LeptonFamilies.Unique

/-!
# The electron's magnetic moment through three loops, with the muon and the tau

* `isLSZResponseMomentThrough_iff_vertex_lepton`: the LSZ amplitude and the renormalized 1PI vertex
  of the electron have the same magnetic moment, with any number of other leptons and at every
  number of loops;
* `exists_landeFactor_lepton`: `g` through three loops, in terms of the mass ratios;
* `exists_landeFactor_muon_tau`: `g` through three loops with the muon and the tau.
-/

@[expose] public section

open QED.WickModel QED.Graded QED.GradedProof.RPi4

namespace QED.LeptonFamilies

/-- **The LSZ amplitude and the renormalized 1PI vertex of the electron have the same magnetic
moment**, with any number of other leptons, heavier or lighter, and at every number `L` of loops.
The mass `P.m` enters the model through the flavours only, so that the lightest mass can take its
place in `Admissible`. -/
theorem isLSZResponseMomentThrough_iff_vertex_lepton {n : ℕ} {P : Params}
    {H : Fin n → Lepton.HeavyLepton} (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (hpos : ∀ f, 0 < (Lepton.leptonFlavors P H).mass f)
    (h0 : 1 + P.c₁ + P.c₂ = 0) (h2 : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    (hH0 : ∀ ℓ, 1 + (H ℓ).c₁ + (H ℓ).c₂ = 0)
    (hH2 : ∀ ℓ, (H ℓ).m ^ 2 + (H ℓ).c₁ * (H ℓ).M₁ ^ 2 + (H ℓ).c₂ * (H ℓ).M₂ ^ 2 = 0)
    {L : ℕ} {D : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}
    (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep L) {μ : ℝ} :
    IsLSZResponseMomentThrough P (Lepton.leptonFlavors P H) D L μ ↔
      IsVertexResponseMomentThrough P (Lepton.leptonFlavors P H) D L μ := by
  obtain ⟨f₀, h₀⟩ := Finite.exists_min (Lepton.leptonFlavors P H).mass
  have hA : Admissible { P with m := (Lepton.leptonFlavors P H).mass f₀ }
      (Lepton.leptonFlavors P H) leptonRep :=
    { idem := leptonRep_idem
      charge := leptonFlavors_blockPV₁ P H h0 hH0
      mass := leptonFlavors_blockPV₂ P H h2 hH2
      electron_pos := hpos f₀
      photon_pos := hmγ
      cutoff_pos := hΛ
      lightest := h₀ }
  exact lsz_iff_vertex hA (D := D) (L := L) (μ := μ) hD rfl le_rfl

/-- **The electron's magnetic moment through three loops, with heavier leptons.** `L` is the
light-by-light term of one heavier lepton, a function of the mass ratio. -/
theorem exists_landeFactor_lepton :
    ∃ L : ℝ → ℝ, ∀ (n : ℕ) (P₀ : Params) (mH : Fin n → ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      (∀ ℓ, P₀.m < mH ℓ) →
      ThreeLoop.IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C)
          (ThreeLoop.a1SixSetD + ∑ ℓ, L (P₀.m / mH ℓ)) ∧
        IsLandeFactorThrough P₀ mH 3 (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
          P₀.e ^ 4 / (16 * Real.pi ^ 4) * (TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ)) +
          P₀.e ^ 6 / (64 * Real.pi ^ 6) * (ThreeLoop.a1SixLR +
            ∑ ℓ, (ThreeLoop.a2SixVac (P₀.m / mH ℓ) + L (P₀.m / mH ℓ)) +
            ∑ ℓ, ∑ ℓ' ∈ Finset.Ioi ℓ, ThreeLoop.a3Six (P₀.m / mH ℓ) (P₀.m / mH ℓ')))) := by
  obtain ⟨L, hL⟩ := ThreeLoop.exists_isOrderSevenPauliLimit_lepton
  exact ⟨L, fun n P₀ mH he hm hmH => ⟨(hL n P₀ mH he hm hmH).1,
    landeFactor_of_limit he hm hmH (hL n P₀ mH he hm hmH).2⟩⟩

/-- **The electron's magnetic moment through three loops, with the muon and the tau.** The number
`A` depends on the two mass ratios only. -/
theorem exists_landeFactor_muon_tau {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.181233 : ℝ) 1.181235, ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      P₀.m / mμ = yμ → P₀.m / mτ = yτ →
      ThreeLoop.IsOrderSevenPauliLimit P₀ ![mμ, mτ] (fun C _ => IsOnePI C) A ∧
        IsLandeFactorThrough P₀ ![mμ, mτ] 3
          (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) + P₀.e ^ 4 / (16 * Real.pi ^ 4) *
            (TwoLoop.a1Four + Lepton.a2Four yμ + Lepton.a2Four yτ) +
            P₀.e ^ 6 / (64 * Real.pi ^ 6) * A)) := by
  obtain ⟨L, hL⟩ := ThreeLoop.exists_isOrderSevenPauliLimit_lepton
  have heavier {m M : ℝ} (hm : 0 < m) (h0 : 0 < m / M) (h1 : m / M < 1) : m < M := by
    have hM : 0 < M := by
      by_contra h
      exact absurd h0 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos hm.le (not_lt.1 h)))
    exact (div_lt_one hM).1 h1
  have key (P₀ : Params) (mμ mτ : ℝ) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (h1 : P₀.m / mμ = yμ)
      (h2 : P₀.m / mτ = yτ) : (∀ ℓ, P₀.m < (![mμ, mτ] : Fin 2 → ℝ) ℓ) ∧
      ThreeLoop.IsOrderSevenPauliLimit P₀ ![mμ, mτ] (fun C _ => IsOnePI C)
        (ThreeLoop.a1SixLR + ((ThreeLoop.a2SixVac yμ + L yμ) + (ThreeLoop.a2SixVac yτ + L yτ)) +
          ThreeLoop.a3Six yμ yτ) := by
    have hmH : ∀ ℓ, P₀.m < (![mμ, mτ] : Fin 2 → ℝ) ℓ := by
      intro ℓ
      fin_cases ℓ
      · exact heavier (M := mμ) hm (by rw [h1]; linarith [hμ.1]) (by rw [h1]; linarith [hμ.2])
      · exact heavier (M := mτ) hm (by rw [h2]; linarith [hτ.1]) (by rw [h2]; linarith [hτ.2])
    have e0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have e1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    refine ⟨hmH, ?_⟩
    simpa [Fin.sum_univ_two, h1, h2, e0, e1] using (hL 2 P₀ _ he hm hmH).2
  let P₁ : Params := ⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  obtain ⟨A, hA, h⟩ := ThreeLoop.exists_isOrderSevenPauliLimit_muon_tau P₁ (1 / yμ) (1 / yτ)
    one_ne_zero one_pos (by simpa [P₁] using hμ) (by simpa [P₁] using hτ)
  obtain rfl := isOrderSevenPauliLimit_unique one_pos h
    (key P₁ (1 / yμ) (1 / yτ) one_ne_zero one_pos (by simp [P₁]) (by simp [P₁])).2
  refine ⟨_, hA, fun P₀ mμ mτ he hm h1 h2 => ?_⟩
  obtain ⟨hmH, h3⟩ := key P₀ mμ mτ he hm h1 h2
  refine ⟨h3, ?_⟩
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc, h1, h2]
    using landeFactor_of_limit he hm hmH h3

end QED.LeptonFamilies

end
