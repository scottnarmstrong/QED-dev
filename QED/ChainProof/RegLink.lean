/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.Frozen.OneLoop.IsFormFactorPair
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.ThreeLoop.A1SixSetD

import QED.GradedProof.RPi4Reduce

/-!
# Pauli limits from fixed-regulator and regulator-removal links

The set (d) specialization uses the conclusion of
`QED/Frozen/ThreeLoop/VertexSetDPauliLimit.lean`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real
open QED ThreeLoop

namespace QED.ChainProof.RegLink

open QED.WickModel (Params IsOnePI Contraction)

abbrev regParams (P₀ : Params) (M₁ M₂ c₁ c₂ mγ Λ : ℝ) : Params :=
  { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }

abbrev regFlavors (P₀ : Params) (M₁ M₂ c₁ c₂ mγ Λ : ℝ) :
    Lepton.Flavors (Fin 3 ⊕ Fin 0 × Fin 3) :=
  Lepton.leptonFlavors (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)

/-- The fixed link for a selection `S`. -/
def FixedLink (S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
    Contraction 1 1 κ → Graded.Grading κ → Prop)
    (P₀ : Params) (a : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
      Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 →
      ∀ η : ℝ, 0 < η → ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
        Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
        0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
        (∃ V, Graded.IsFamilyVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D S 7 p' p V) ∧
        ∀ V, Graded.IsFamilyVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D S 7 p' p V →
          (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
          ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
            ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 -
              ((a mγ Λ M₁ M₂ : ℝ) : ℂ)‖ < η

/-- The regulator limit over distinct regulator masses, to a target `A`. -/
def RegLimitPV (A : ℝ) (a : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ RM : ℝ, ∀ M₁ M₂ : ℝ, RM < M₁ → RM < M₂ → M₁ ≠ M₂ → ∃ δ > 0, ∃ Λ₀ : ℝ,
    ∀ mγ Λ : ℝ, 0 < mγ → mγ < δ → Λ₀ < Λ → |a mγ Λ M₁ M₂ - A| < η

theorem ne_of_pv {m M₁ M₂ c₁ c₂ : ℝ} (hm : 0 < m) (hM₁ : m < M₁) (hPV₁ : 1 + c₁ + c₂ = 0)
    (hPV₂ : m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0) : M₁ ≠ M₂ := by
  rintro rfl
  have e : m ^ 2 = M₁ ^ 2 := by linear_combination hPV₂ - M₁ ^ 2 * hPV₁
  nlinarith

/-- **The generic headline from the links.** -/
theorem pauli_limit_of_links (S : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
    Contraction 1 1 κ → Graded.Grading κ → Prop)
    (A : ℝ) {a : ℝ → ℝ → ℝ → ℝ → ℝ}
    (P₀ : Params) (hlink : FixedLink S P₀ a) (hreg : RegLimitPV A a)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (η : ℝ) (hη : 0 < η) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2 →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D S 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D S 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (A : ℂ)‖ < η := by
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨RM, hRM⟩ := hreg (η / 2) hη2
  refine ⟨RM, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hPV₁ hPV₂ => ?_⟩
  obtain ⟨δ', hδ', Λ₀, hΛ₀⟩ := hRM M₁ M₂ hRM₁ hRM₂ (ne_of_pv hm hM₁ hPV₁ hPV₂)
  have h2m : 0 < 2 * P₀.m := by positivity
  refine ⟨min δ' (2 * P₀.m), lt_min hδ' h2m, max Λ₀ (min δ' (2 * P₀.m)),
    fun mγ Λ hmγ hΛ hδ hR => ?_⟩
  have hmδ' : mγ < δ' := lt_of_lt_of_le hδ (min_le_left _ _)
  have hm2 : mγ < 2 * P₀.m := lt_of_lt_of_le hδ (min_le_right _ _)
  have hΛ₀' : Λ₀ < Λ := lt_of_le_of_lt (le_max_left _ _) hR
  have hmΛ : mγ < Λ := hδ.trans (lt_of_le_of_lt (le_max_right _ _) hR)
  refine ⟨QED.GradedProof.RPi4.exists_renormalized (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (Fin.elim0 : Fin 0 → Lepton.HeavyLepton) he hm hmγ hΛ hM₁ hM₂ (fun ℓ => ℓ.elim0)
    (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0) hPV₁ hPV₂ (fun ℓ => ℓ.elim0) (fun ℓ => ℓ.elim0),
    fun D hD => ?_⟩
  obtain ⟨q₀, hq₀, hfix⟩ := hlink M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD
    (η / 2) hη2
  refine ⟨q₀, hq₀, fun p' p hp' hp hp0' hp0 hq hqq => ?_⟩
  obtain ⟨hex, hall⟩ := hfix p' p hp' hp hp0' hp0 hq hqq
  refine ⟨hex, fun V hV => ⟨(hall V hV).1, fun F hF => ?_⟩⟩
  have hF2 := (hall V hV).2 F hF
  have hreg' : ‖((a mγ Λ M₁ M₂ : ℝ) : ℂ) - (A : ℂ)‖ < η / 2 := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact hΛ₀ mγ Λ hmγ hmδ' hΛ₀'
  calc ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (A : ℂ)‖
      ≤ ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - ((a mγ Λ M₁ M₂ : ℝ) : ℂ)‖ +
        ‖((a mγ Λ M₁ M₂ : ℝ) : ℂ) - (A : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < η / 2 + η / 2 := add_lt_add hF2 hreg'
    _ = η := add_halves η

/-- **(HD₆) from the links**: verbatim the frozen proposition. -/
theorem isFormFactorPair_vertexSetD_pauli_limit_of_links {a : ℝ → ℝ → ℝ → ℝ → ℝ}
    (P₀ : Params) (hlink : FixedLink (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) P₀ a)
    (hreg : RegLimitPV ThreeLoop.a1SixSetD a) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (η : ℝ)
    (hη : 0 < η) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2 →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D
              (fun C _ => IsOnePI C ∧ IsSetD C) 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D
              (fun C _ => IsOnePI C ∧ IsSetD C) 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (a1SixSetD : ℂ)‖ < η :=
  pauli_limit_of_links (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) ThreeLoop.a1SixSetD P₀
    hlink hreg he hm η hη

end QED.ChainProof.RegLink

end
