/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.ElectronFlavors
public import QED.Frozen.Graded.ExistsUniqueWithLevelOne
public import QED.Frozen.Graded.SelectedPartCongr
public import QED.GradedProof.Homogeneity
public import QED.GradedProof.Lande.LszVertex
public import QED.GradedProof.RPi4Setup

/-!
# The LSZ amplitude and the 1PI vertex have the same magnetic moment, through four loops

`isLSZResponseMomentThrough_iff_vertex_of_le_four`: the equivalence of `LszVertex.lean` for every
number `L ≤ 4` of loops and counterterms renormalized through order `e^(2L)`, without the premises
`2 ≤ L` and `e ≠ 0`.

* Both moments through `L` loops read only the counterterms of the levels `k < L`. For `L ≤ 1` the
  counterterms are completed to level `2`, which changes neither moment.
* At `e = 0` both amplitudes vanish.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params IsOnePI Contraction)
open QED.Graded

namespace QED.GradedProof.Lande

variable {F : Type} [Fintype F] [DecidableEq F]

/-- The LSZ moment through `L` loops reads only the counterterms of the levels `k < L`. -/
theorem isLSZResponseMomentThrough_congr {P : Params} {Φ : Lepton.Flavors F}
    {D D' : Counterterms F} {L : ℕ} {μ : ℝ}
    (h : ∀ f k, k < L → D.d₁ f k = D'.d₁ f k ∧ D.d₂ f k = D'.d₂ f k ∧ D.dm f k = D'.dm f k)
    (h₃ : ∀ k, k < L → D.d₃ k = D'.d₃ k) (H : IsLSZResponseMomentThrough P Φ D L μ) :
    IsLSZResponseMomentThrough P Φ D' L μ := by
  intro η hη
  obtain ⟨δ, hδ, H⟩ := H η hη
  refine ⟨δ, hδ, fun q p' p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => ?_⟩
  obtain ⟨M, hM, hb⟩ := H q p' p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine ⟨M, fun j hj s' s ν t ht => ?_, hb⟩
  obtain ⟨d, hd, K⟩ := hM j hj s' s ν t ht
  refine ⟨d, hd, fun r' r b1 b2 b3 b4 => ?_⟩
  have e (ε : ℝ) (α β : Fin 4) : connectedPart { P with ε := ε } Φ D' 1 1 (2 * j + 1) ![r'] ![r]
      ![r' - r] ![α] ![β] ![ν] = connectedPart { P with ε := ε } Φ D 1 1 (2 * j + 1) ![r'] ![r]
      ![r' - r] ![α] ![β] ![ν] :=
    (selectedPart_congr' _ Φ D D' 1 1 _ _ (fun f k hk => h f k (by omega))
      (fun k hk => h₃ k (by omega)) _ _ _ _ _ _).symm
  simp only [e]
  exact K r' r b1 b2 b3 b4

/-- The vertex moment through `L` loops reads only the counterterms of the levels `k < L`. -/
theorem isVertexResponseMomentThrough_congr {P : Params} {Φ : Lepton.Flavors F}
    {D D' : Counterterms F} {L : ℕ} {μ : ℝ}
    (h : ∀ f k, k < L → D.d₁ f k = D'.d₁ f k ∧ D.d₂ f k = D'.d₂ f k ∧ D.dm f k = D'.dm f k)
    (h₃ : ∀ k, k < L → D.d₃ k = D'.d₃ k) (H : IsVertexResponseMomentThrough P Φ D L μ) :
    IsVertexResponseMomentThrough P Φ D' L μ := by
  intro η hη
  obtain ⟨δ, hδ, H⟩ := H η hη
  refine ⟨δ, hδ, fun q p' p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => ?_⟩
  obtain ⟨V, hV, hb⟩ := H q p' p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  refine ⟨V, fun j hj ν a b => ?_, hb⟩
  have e (ε : ℝ) : familyVertex { P with ε := ε } Φ D' (fun C _ => IsOnePI C) (2 * j + 1) p' p ν a b
      = familyVertex { P with ε := ε } Φ D (fun C _ => IsOnePI C) (2 * j + 1) p' p ν a b := by
    simp only [familyVertex, Matrix.of_apply]
    rw [selectedPart_congr' _ Φ D D' 1 1 _ _ (fun f k hk => h f k (by omega))
      (fun k hk => h₃ k (by omega))]
  simp only [e]
  exact hV j hj ν a b

/-- At `e = 0` the two conditions are equivalent, for all flavours of nonzero open-line mass, all
counterterms and all `L`: both amplitudes vanish. -/
theorem isLSZResponseMomentThrough_iff_vertex_of_charge_eq_zero (P : Params)
    (Φ : Lepton.Flavors F) (D : Counterterms F) (he : P.e = 0)
    (hm : Φ.mass Φ.openLine ≠ 0) (L : ℕ) (μ : ℝ) :
    IsLSZResponseMomentThrough P Φ D L μ ↔ IsVertexResponseMomentThrough P Φ D L μ := by
  have hz (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
      (j : ℕ) (ε : ℝ) (a b : Fin 1 → Fin 4 → ℝ) (c : Fin 1 → Fin 4 → ℝ) (α β ν : Fin 1 → Fin 4) :
      selectedPart { P with ε := ε } Φ D 1 1 Sel (2 * j + 1) a b c α β ν = 0 := by
    rw [selectedPart_eq_pow_mul']
    simp [he]
  have hM (j : ℕ) (p' p : Fin 4 → ℝ) : IsLSZAmplitudePart P Φ D (2 * j + 1) p' p
      fun _ _ _ => 0 := by
    intro s' s ν t ht
    refine ⟨1, one_pos, fun r' r _ _ _ _ => ⟨0, ?_, by simpa using ht⟩⟩
    have e : (Matrix.of fun _ _ : Fin 4 => (0 : ℂ)) = 0 := rfl
    simp only [connectedPart, hz, e]
    simp
  have hV (j : ℕ) (p' p : Fin 4 → ℝ) : IsFamilyVertexLimit P Φ D (fun C _ => IsOnePI C)
      (2 * j + 1) p' p
      fun _ => 0 := by
    intro ν a b
    simp only [familyVertex, Matrix.of_apply, hz]
    simp
  constructor
  · intro h η hη
    obtain ⟨δ, hδ, H⟩ := h η hη
    refine ⟨δ, hδ, fun q p' p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
      ⟨fun _ _ => 0, fun j _ => hV j _ _, ?_⟩⟩
    obtain ⟨M, h1, h2⟩ := H q p' p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have : ∑ j ∈ Finset.range (L + 1), M j 0 0 2 = 0 := Finset.sum_eq_zero fun j hj => by
      rw [X1.eq_of_isLSZAmplitudePart hm a1 a2 (h1 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
        (hM j p' p)]
    rw [this] at h2
    simpa using h2
  · intro h η hη
    obtain ⟨δ, hδ, H⟩ := h η hη
    refine ⟨δ, hδ, fun q p' p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
      ⟨fun _ _ _ _ => 0, fun j _ => hM j _ _, ?_⟩⟩
    obtain ⟨V, h1, h2⟩ := H q p' p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    have : ∑ j ∈ Finset.range (L + 1), Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) p' 0) ⬝ᵥ
          (V j 2 *ᵥ Dirac.spinor (Φ.mass Φ.openLine) p 0) = 0 := Finset.sum_eq_zero fun j hj => by
      have : V j 2 = 0 := Matrix.ext fun a b => tendsto_nhds_unique
        (h1 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) 2 a b) (hV j p' p 2 a b)
      rw [this]; simp
    rw [this] at h2
    simpa using h2
/-- **The LSZ amplitude and the renormalized 1PI vertex have the same magnetic moment** through
`L ≤ 4` loops, for the electron theory renormalized through order `e^(2L)`. -/
theorem isLSZResponseMomentThrough_iff_vertex_of_le_four {P : Params} (hm : 0 < P.m)
    (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ) (hM₁ : P.m < P.M₁) (hM₂ : P.m < P.M₂)
    (h0 : 1 + P.c₁ + P.c₂ = 0) (h2 : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    {L : ℕ} (hL : L ≤ 4) {D : Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)}
    (hD : IsRenormalizedThrough P (FourLoop.electronFlavors P) D leptonRep L) {μ : ℝ} :
    IsLSZResponseMomentThrough P (FourLoop.electronFlavors P) D L μ ↔
      IsVertexResponseMomentThrough P (FourLoop.electronFlavors P) D L μ := by
  by_cases he : P.e = 0
  · exact isLSZResponseMomentThrough_iff_vertex_of_charge_eq_zero P _ D he hm.ne' L μ
  have hp : OrderNine.Regulated P := ⟨he, hm, hmγ, hΛ, hM₁, hM₂, h0, h2⟩
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  swap
  · exact isLSZResponseMomentThrough_iff_vertex hp hD hL2 hL le_rfl
  -- counterterms of level `2` with the same levels `k < L`
  obtain ⟨D', hD', c₁, c₂⟩ : ∃ D' : Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      IsRenormalizedThrough P (FourLoop.electronFlavors P) D' leptonRep 2 ∧
      (∀ f k, k < L → D.d₁ f k = D'.d₁ f k ∧ D.d₂ f k = D'.d₂ f k ∧ D.dm f k = D'.dm f k) ∧
      ∀ k, k < L → D.d₃ k = D'.d₃ k := by
    interval_cases L
    · obtain ⟨E, hE⟩ := PowerCounting.Origin.exists_through hp
      exact ⟨E, isRenormalizedThrough_mono (by norm_num) hE, fun f k hk => by omega,
        fun k hk => by omega⟩
    · obtain ⟨x, hx, -⟩ := existsUnique_withLevel_one P (FourLoop.electronFlavors P) D leptonRep P.m
        he hm (RPi4.le_leptonFlavors_mass P _ hM₁ hM₂ (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0)
          fun ℓ => ℓ.elim0) hmγ hΛ RPi4.leptonRep_idem
        (RPi4.leptonFlavors_blockPV₁ P _ h0 fun ℓ => ℓ.elim0)
        (RPi4.leptonFlavors_blockPV₂ P _ h2 fun ℓ => ℓ.elim0) hD
      refine ⟨_, hx, fun f k hk => ?_, fun k hk => ?_⟩ <;>
      · obtain rfl : k = 0 := by omega
        simp [Counterterms.withLevel]
  have H := isLSZResponseMomentThrough_iff_vertex (μ := μ) hp hD' le_rfl (by norm_num) hL2.le
  exact ⟨fun h => isVertexResponseMomentThrough_congr
      (fun f k hk => by simpa [eq_comm] using c₁ f k hk) (fun k hk => (c₂ k hk).symm)
      (H.1 (isLSZResponseMomentThrough_congr c₁ c₂ h)),
    fun h => isLSZResponseMomentThrough_congr
      (fun f k hk => by simpa [eq_comm] using c₁ f k hk) (fun k hk => (c₂ k hk).symm)
      (H.2 (isVertexResponseMomentThrough_congr c₁ c₂ h))⟩

end QED.GradedProof.Lande

end
