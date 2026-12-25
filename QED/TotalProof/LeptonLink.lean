/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.RegLink
public import QED.TotalProof.LeptonShape
public import QED.GradedProof.RPi4Reduce

import QED.ChainProof.SetCLinkFinal

/-!
# Pauli limits with heavy leptons from fixed-regulator and regulator-removal links

The versions for `n` heavy leptons of `QED.ChainProof.RegLink`: a fixed link identifies the Pauli
coefficient of a selected set of diagrams at fixed regulators with a value `a`, a regulator limit
takes `a` to its target, and together they give the three-loop predicate (Mu₆)
`QED.ThreeLoop.IsOrderSevenPauliLimit`. The value `a mγ Λ M₁ M₂ MH₁ MH₂` may depend on the photon
regulators, the two regulator masses of the electron and those of every heavy lepton.

* `FixedLink`, `RegLimitPV`, `pauli_limit_of_links`: the sets that need no splitting of the
  counterterms.
* `FixedLinkShare`, `pauliShare_limit_of_links`: the sets with the vacuum-polarization share of
  the level-one counterterms (`IsOrderSevenPauliShareLimit`). The share exists
  (`exists_isVPShareOnShell`).
* `RegLimitPV.add`, `.sum`, `.const_mul`, `.congr`: regulator limits add up.
* `RegLimitPV.of_electron`, `.of_heavy`, `.sum_heavy`, `.of_electron_heavy`,
  `.of_heavy_heavy`, `.of_tendsto`: limits that depend on one or two blocks of regulator masses,
  or on the photon regulators only.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real
open QED.WickModel (Params Contraction)
open QED.GradedProof.RPi4 (regP heavyH)

namespace QED.TotalProof.LeptonLink

variable {n : ℕ}

/-- The flavours of the electron, the heavy leptons of masses `mH` and their regulators. -/
abbrev regFlavors (P₀ : Params) (mH : Fin n → ℝ) (M₁ M₂ c₁ c₂ mγ Λ : ℝ)
    (MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ) : Lepton.Flavors (Fin 3 ⊕ Fin n × Fin 3) :=
  Lepton.leptonFlavors (regP P₀ M₁ M₂ c₁ c₂ mγ Λ) (heavyH mH MH₁ MH₂ cH₁ cH₂)

/-! ### The fixed links -/

/-- The fixed link for a selection `Sel`: at fixed admissible regulators, for every renormalized
`D`, near `q² = 0⁺` the Pauli coefficient of the selected diagrams is within `η` of
`a mγ Λ M₁ M₂ MH₁ MH₂`. -/
def FixedLink (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction 1 1 κ → Graded.Grading κ → Prop)
    (P₀ : Params) (mH : Fin n → ℝ)
    (a : ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
    ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
      (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
      (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
    0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : LeptonCt n,
      Graded.IsRenormalizedThrough (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Graded.leptonRep 2 →
      ∀ η : ℝ, 0 < η → ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
        Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
        0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
        (∃ V, Graded.IsFamilyVertexLimit (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Sel 7 p' p V) ∧
        ∀ V, Graded.IsFamilyVertexLimit (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Sel 7 p' p V →
          (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
          ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
            ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 -
              ((a mγ Λ M₁ M₂ MH₁ MH₂ : ℝ) : ℂ)‖ < η

/-- The fixed link with the vacuum-polarization share `s` of the level-one counterterms and the
counterterm data `dat D s`. -/
def FixedLinkShare (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction 1 1 κ → Graded.Grading κ → Prop)
    (dat : LeptonCt n → ℝ × ℝ × ℝ → LeptonCt n) (P₀ : Params) (mH : Fin n → ℝ)
    (a : ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
    P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
    ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
      (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
      (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
    0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
    ∀ D : LeptonCt n,
      Graded.IsRenormalizedThrough (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Graded.leptonRep 2 →
    ∀ s : ℝ × ℝ × ℝ, ThreeLoop.IsVPShareOnShell (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
        (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D s →
      ∀ η : ℝ, 0 < η → ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
        Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
        0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
        (∃ V, Graded.IsFamilyVertexLimit (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) (dat D s) Sel 7 p' p V) ∧
        ∀ V, Graded.IsFamilyVertexLimit (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) (dat D s) Sel 7 p' p V →
          (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
          ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
            ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 -
              ((a mγ Λ M₁ M₂ MH₁ MH₂ : ℝ) : ℂ)‖ < η

/-! ### The regulator limit -/

/-- The regulator limit over distinct regulator masses in every pair, to a target `A`: one
threshold `RM` for all regulator masses, then `δ` and `Λ₀` depending on them. -/
def RegLimitPV (A : ℝ) (a : ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ η > 0, ∃ RM : ℝ, ∀ M₁ M₂ : ℝ, RM < M₁ → RM < M₂ → M₁ ≠ M₂ →
    ∀ MH₁ MH₂ : Fin n → ℝ, (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, MH₁ ℓ ≠ MH₂ ℓ) →
    ∃ δ > 0, ∃ Λ₀ : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → mγ < δ → Λ₀ < Λ →
      |a mγ Λ M₁ M₂ MH₁ MH₂ - A| < η

namespace RegLimitPV

variable {A B : ℝ} {a b : ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}

theorem const (A : ℝ) :
    RegLimitPV A (fun _ _ _ _ (_ _ : Fin n → ℝ) => A) := fun η hη =>
  ⟨0, fun _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, 0, fun _ _ _ _ _ => by simpa using hη⟩⟩

theorem add (ha : RegLimitPV A a) (hb : RegLimitPV B b) :
    RegLimitPV (A + B) (fun mγ Λ M₁ M₂ MH₁ MH₂ =>
      a mγ Λ M₁ M₂ MH₁ MH₂ + b mγ Λ M₁ M₂ MH₁ MH₂) := by
  intro η hη
  obtain ⟨Ra, ha⟩ := ha (η / 2) (half_pos hη)
  obtain ⟨Rb, hb⟩ := hb (η / 2) (half_pos hη)
  refine ⟨max Ra Rb, fun M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne => ?_⟩
  obtain ⟨δa, hδa, La, ha⟩ := ha M₁ M₂ ((le_max_left _ _).trans_lt h₁)
    ((le_max_left _ _).trans_lt h₂) hne MH₁ MH₂ (fun ℓ => (le_max_left _ _).trans_lt (hH₁ ℓ))
    (fun ℓ => (le_max_left _ _).trans_lt (hH₂ ℓ)) hHne
  obtain ⟨δb, hδb, Lb, hb⟩ := hb M₁ M₂ ((le_max_right _ _).trans_lt h₁)
    ((le_max_right _ _).trans_lt h₂) hne MH₁ MH₂ (fun ℓ => (le_max_right _ _).trans_lt (hH₁ ℓ))
    (fun ℓ => (le_max_right _ _).trans_lt (hH₂ ℓ)) hHne
  refine ⟨min δa δb, lt_min hδa hδb, max La Lb, fun mγ Λ h0 hδ hΛ => ?_⟩
  have h1 := ha mγ Λ h0 (hδ.trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt hΛ)
  have h2 := hb mγ Λ h0 (hδ.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hΛ)
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves η))

theorem const_mul (k : ℝ) (ha : RegLimitPV A a) :
    RegLimitPV (k * A) (fun mγ Λ M₁ M₂ MH₁ MH₂ => k * a mγ Λ M₁ M₂ MH₁ MH₂) := by
  intro η hη
  have hk : 0 < |k| + 1 := by positivity
  obtain ⟨R, ha⟩ := ha (η / (|k| + 1)) (div_pos hη hk)
  refine ⟨R, fun M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne => ?_⟩
  obtain ⟨δ, hδ, L, ha⟩ := ha M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne
  refine ⟨δ, hδ, L, fun mγ Λ h0 hd hΛ => ?_⟩
  have h := (lt_div_iff₀ hk).1 (ha mγ Λ h0 hd hΛ)
  rw [← mul_sub, abs_mul]
  refine lt_of_le_of_lt ?_ h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)

theorem sum {ι : Type*} (s : Finset ι) {A : ι → ℝ}
    {a : ι → ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (h : ∀ i ∈ s, RegLimitPV (A i) (a i)) :
    RegLimitPV (∑ i ∈ s, A i) (fun mγ Λ M₁ M₂ MH₁ MH₂ =>
      ∑ i ∈ s, a i mγ Λ M₁ M₂ MH₁ MH₂) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (n := n) 0
  | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i t)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Two values that agree at every positive photon mass have the same limits. -/
theorem congr (ha : RegLimitPV A a)
    (h : ∀ mγ Λ M₁ M₂ MH₁ MH₂, 0 < mγ → a mγ Λ M₁ M₂ MH₁ MH₂ = b mγ Λ M₁ M₂ MH₁ MH₂) :
    RegLimitPV A b := by
  intro η hη
  obtain ⟨R, ha⟩ := ha η hη
  refine ⟨R, fun M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne => ?_⟩
  obtain ⟨δ, hδ, L, ha⟩ := ha M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne
  exact ⟨δ, hδ, L, fun mγ Λ h0 hd hΛ => h mγ Λ M₁ M₂ MH₁ MH₂ h0 ▸ ha mγ Λ h0 hd hΛ⟩

/-- A regulator limit of the electron block. -/
theorem of_electron {a : ℝ → ℝ → ℝ → ℝ → ℝ} (h : ChainProof.RegLink.RegLimitPV A a) :
    RegLimitPV A (fun mγ Λ M₁ M₂ (_ _ : Fin n → ℝ) => a mγ Λ M₁ M₂) := by
  intro η hη
  obtain ⟨R, h⟩ := h η hη
  exact ⟨R, fun M₁ M₂ h₁ h₂ hne _ _ _ _ _ => h M₁ M₂ h₁ h₂ hne⟩

/-- A one-block limit at the regulator pair of the heavy lepton `ℓ`. -/
theorem of_heavy (ℓ : Fin n) {a : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : ChainProof.RegLink.RegLimitPV A a) :
    RegLimitPV A (fun mγ Λ _ _ (MH₁ MH₂ : Fin n → ℝ) => a mγ Λ (MH₁ ℓ) (MH₂ ℓ)) := by
  intro η hη
  obtain ⟨R, h⟩ := h η hη
  exact ⟨R, fun _ _ _ _ _ MH₁ MH₂ hH₁ hH₂ hHne => h (MH₁ ℓ) (MH₂ ℓ) (hH₁ ℓ) (hH₂ ℓ) (hHne ℓ)⟩

/-- A sum over the heavy leptons of one-block limits, each at its own pair of regulator
masses. -/
theorem sum_heavy {A : Fin n → ℝ} {a : Fin n → ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ ℓ, ChainProof.RegLink.RegLimitPV (A ℓ) (a ℓ)) :
    RegLimitPV (∑ ℓ, A ℓ) (fun mγ Λ _ _ (MH₁ MH₂ : Fin n → ℝ) =>
      ∑ ℓ, a ℓ mγ Λ (MH₁ ℓ) (MH₂ ℓ)) :=
  sum _ fun ℓ _ => of_heavy ℓ (h ℓ)

/-- A value depending on the photon regulators only, with a joint limit. -/
theorem of_tendsto {a : ℝ → ℝ → ℝ}
    (h : Tendsto (fun r : ℝ × ℝ => a r.1 r.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 A)) :
    RegLimitPV A (fun mγ Λ _ _ (_ _ : Fin n → ℝ) => a mγ Λ) := by
  intro η hη
  obtain ⟨⟨δ, Λ₀⟩, ⟨hδ, _⟩, hrect⟩ :=
    ((nhdsGT_basis (0 : ℝ)).prod atTop_basis_Ioi).eventually_iff.1
      (Metric.tendsto_nhds.1 h η hη)
  refine ⟨0, fun _ _ _ _ _ _ _ _ _ _ => ⟨δ, hδ, Λ₀, fun mγ Λ h0 hd hΛ => ?_⟩⟩
  have hmem : (mγ, Λ) ∈ Set.Ioo 0 δ ×ˢ Set.Ioi Λ₀ := ⟨⟨h0, hd⟩, hΛ⟩
  simpa only [Real.dist_eq] using hrect hmem

end RegLimitPV

/-- The regulator limit of a value depending on two pairs of regulator masses, both distinct. -/
def RegLimitPVTwo (A : ℝ) (a : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ RM : ℝ, ∀ M₁ M₂ N₁ N₂ : ℝ, RM < M₁ → RM < M₂ → M₁ ≠ M₂ →
    RM < N₁ → RM < N₂ → N₁ ≠ N₂ → ∃ δ > 0, ∃ Λ₀ : ℝ,
    ∀ mγ Λ : ℝ, 0 < mγ → mγ < δ → Λ₀ < Λ → |a mγ Λ M₁ M₂ N₁ N₂ - A| < η

namespace RegLimitPV

variable {A : ℝ} {a : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}

/-- A two-block limit at the pairs of the electron and of the heavy lepton `ℓ`. -/
theorem of_electron_heavy (ℓ : Fin n) (h : RegLimitPVTwo A a) :
    RegLimitPV A (fun mγ Λ M₁ M₂ (MH₁ MH₂ : Fin n → ℝ) =>
      a mγ Λ M₁ M₂ (MH₁ ℓ) (MH₂ ℓ)) := by
  intro η hη
  obtain ⟨R, h⟩ := h η hη
  exact ⟨R, fun M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne =>
    h M₁ M₂ (MH₁ ℓ) (MH₂ ℓ) h₁ h₂ hne (hH₁ ℓ) (hH₂ ℓ) (hHne ℓ)⟩

/-- A two-block limit at the pairs of the heavy leptons `ℓ` and `ℓ'`, which may be equal. -/
theorem of_heavy_heavy (ℓ ℓ' : Fin n) (h : RegLimitPVTwo A a) :
    RegLimitPV A (fun mγ Λ _ _ (MH₁ MH₂ : Fin n → ℝ) =>
      a mγ Λ (MH₁ ℓ) (MH₂ ℓ) (MH₁ ℓ') (MH₂ ℓ')) := by
  intro η hη
  obtain ⟨R, h⟩ := h η hη
  exact ⟨R, fun _ _ _ _ _ MH₁ MH₂ hH₁ hH₂ hHne => h (MH₁ ℓ) (MH₂ ℓ) (MH₁ ℓ') (MH₂ ℓ')
    (hH₁ ℓ) (hH₂ ℓ) (hHne ℓ) (hH₁ ℓ') (hH₂ ℓ') (hHne ℓ')⟩

end RegLimitPV

/-! ### The headlines from the links -/

/-- **A VP share exists** for `n` heavy leptons, for every `D` renormalized through order
`e⁴`. -/
theorem exists_isVPShareOnShell (P₀ : Params) (mH : Fin n → ℝ) {M₁ M₂ c₁ c₂ mγ Λ : ℝ}
    {MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hmH : ∀ ℓ, P₀.m < mH ℓ) (hM₁ : P₀.m < M₁) (hM₂ : P₀.m < M₂) (hPV₁ : 1 + c₁ + c₂ = 0)
    (hPV₂ : P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0) (hMH₁ : ∀ ℓ, mH ℓ < MH₁ ℓ)
    (hMH₂ : ∀ ℓ, mH ℓ < MH₂ ℓ) (hHPV₁ : ∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0)
    (hHPV₂ : ∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0)
    (hmγ : 0 < mγ) (hΛ : 0 < Λ) {D : LeptonCt n}
    (hD : Graded.IsRenormalizedThrough (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Graded.leptonRep 2) :
    ∃ s : ℝ × ℝ × ℝ, ThreeLoop.IsVPShareOnShell (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D s := by
  have hD1 : Graded.IsRenormalizedThrough (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Graded.leptonRep 1 :=
    ⟨fun f k hk => hD.1 f k (by omega), fun j hj _ => hD.2 j hj (by omega)⟩
  exact (ChainProof.SetCLink.existsUnique_isVPShareOnShell_c (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Graded.leptonRep P₀.m he hm
    (GradedProof.RPi4.le_leptonFlavors_mass (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (heavyH mH MH₁ MH₂ cH₁ cH₂) hM₁ hM₂ hmH hMH₁ hMH₂)
    hmγ hΛ GradedProof.RPi4.leptonRep_idem
    (GradedProof.RPi4.leptonFlavors_blockPV₁ (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (heavyH mH MH₁ MH₂ cH₁ cH₂) hPV₁ hHPV₁)
    (GradedProof.RPi4.leptonFlavors_blockPV₂ (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (heavyH mH MH₁ MH₂ cH₁ cH₂) hPV₂ hHPV₂)
    hD1).exists

/-- **The three-loop predicate from the links.** -/
theorem pauli_limit_of_links (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction 1 1 κ → Graded.Grading κ → Prop)
    (A : ℝ) {a : ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (P₀ : Params) (mH : Fin n → ℝ) (hlink : FixedLink Sel P₀ mH a) (hreg : RegLimitPV A a)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    ThreeLoop.IsOrderSevenPauliLimit P₀ mH Sel A := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨RM, hRM⟩ := hreg (η / 2) hη2
  refine ⟨RM, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hPV₁ hPV₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂ hRH₁ hRH₂
    hHPV₁ hHPV₂ => ?_⟩
  obtain ⟨δ', hδ', Λ₀, hΛ₀⟩ := hRM M₁ M₂ hRM₁ hRM₂
    (ChainProof.RegLink.ne_of_pv hm hM₁ hPV₁ hPV₂) MH₁ MH₂ hRH₁ hRH₂
    fun ℓ => ChainProof.RegLink.ne_of_pv (hm.trans (hmH ℓ)) (hMH₁ ℓ) (hHPV₁ ℓ) (hHPV₂ ℓ)
  have h2m : 0 < 2 * P₀.m := by positivity
  refine ⟨min δ' (2 * P₀.m), lt_min hδ' h2m, max Λ₀ (min δ' (2 * P₀.m)),
    fun mγ Λ hmγ hΛ hδ hR => ?_⟩
  have hmδ' : mγ < δ' := lt_of_lt_of_le hδ (min_le_left _ _)
  have hm2 : mγ < 2 * P₀.m := lt_of_lt_of_le hδ (min_le_right _ _)
  have hΛ₀' : Λ₀ < Λ := lt_of_le_of_lt (le_max_left _ _) hR
  have hmΛ : mγ < Λ := hδ.trans (lt_of_le_of_lt (le_max_right _ _) hR)
  refine ⟨GradedProof.RPi4.exists_renormalized (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (heavyH mH MH₁ MH₂ cH₁ cH₂) he hm hmγ hΛ hM₁ hM₂ hmH hMH₁ hMH₂ hPV₁ hPV₂ hHPV₁ hHPV₂,
    fun D hD => ?_⟩
  obtain ⟨q₀, hq₀, hfix⟩ := hlink M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂
    hHPV₁ hHPV₂ hmγ hΛ hmΛ hm2 D hD (η / 2) hη2
  refine ⟨q₀, hq₀, fun p' p hp' hp hp0' hp0 hq hqq => ?_⟩
  obtain ⟨hex, hall⟩ := hfix p' p hp' hp hp0' hp0 hq hqq
  refine ⟨hex, fun V hV => ⟨(hall V hV).1, fun F hF => ?_⟩⟩
  have hF2 := (hall V hV).2 F hF
  have hreg' : ‖((a mγ Λ M₁ M₂ MH₁ MH₂ : ℝ) : ℂ) - (A : ℂ)‖ < η / 2 := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact hΛ₀ mγ Λ hmγ hmδ' hΛ₀'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hF2 hreg').trans_eq (add_halves η))

/-- **The predicate with the VP share from the links.** -/
theorem pauliShare_limit_of_links (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction 1 1 κ → Graded.Grading κ → Prop)
    (dat : LeptonCt n → ℝ × ℝ × ℝ → LeptonCt n)
    (A : ℝ) {a : ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (P₀ : Params) (mH : Fin n → ℝ) (hlink : FixedLinkShare Sel dat P₀ mH a)
    (hreg : RegLimitPV A a) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    IsOrderSevenPauliShareLimit P₀ mH Sel dat A := by
  intro η hη
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨RM, hRM⟩ := hreg (η / 2) hη2
  refine ⟨RM, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hPV₁ hPV₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂ hRH₁ hRH₂
    hHPV₁ hHPV₂ => ?_⟩
  obtain ⟨δ', hδ', Λ₀, hΛ₀⟩ := hRM M₁ M₂ hRM₁ hRM₂
    (ChainProof.RegLink.ne_of_pv hm hM₁ hPV₁ hPV₂) MH₁ MH₂ hRH₁ hRH₂
    fun ℓ => ChainProof.RegLink.ne_of_pv (hm.trans (hmH ℓ)) (hMH₁ ℓ) (hHPV₁ ℓ) (hHPV₂ ℓ)
  have h2m : 0 < 2 * P₀.m := by positivity
  refine ⟨min δ' (2 * P₀.m), lt_min hδ' h2m, max Λ₀ (min δ' (2 * P₀.m)),
    fun mγ Λ hmγ hΛ hδ hR => ?_⟩
  have hmδ' : mγ < δ' := lt_of_lt_of_le hδ (min_le_left _ _)
  have hm2 : mγ < 2 * P₀.m := lt_of_lt_of_le hδ (min_le_right _ _)
  have hΛ₀' : Λ₀ < Λ := lt_of_le_of_lt (le_max_left _ _) hR
  have hmΛ : mγ < Λ := hδ.trans (lt_of_le_of_lt (le_max_right _ _) hR)
  refine ⟨GradedProof.RPi4.exists_renormalized (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (heavyH mH MH₁ MH₂ cH₁ cH₂) he hm hmγ hΛ hM₁ hM₂ hmH hMH₁ hMH₂ hPV₁ hPV₂ hHPV₁ hHPV₂,
    fun D hD => ⟨exists_isVPShareOnShell P₀ mH he hm hmH hM₁ hM₂ hPV₁ hPV₂ hMH₁ hMH₂ hHPV₁
      hHPV₂ hmγ hΛ hD, fun s hs => ?_⟩⟩
  obtain ⟨q₀, hq₀, hfix⟩ := hlink M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂
    hHPV₁ hHPV₂ hmγ hΛ hmΛ hm2 D hD s hs (η / 2) hη2
  refine ⟨q₀, hq₀, fun p' p hp' hp hp0' hp0 hq hqq => ?_⟩
  obtain ⟨hex, hall⟩ := hfix p' p hp' hp hp0' hp0 hq hqq
  refine ⟨hex, fun V hV => ⟨(hall V hV).1, fun F hF => ?_⟩⟩
  have hF2 := (hall V hV).2 F hF
  have hreg' : ‖((a mγ Λ M₁ M₂ MH₁ MH₂ : ℝ) : ℂ) - (A : ℂ)‖ < η / 2 := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact hΛ₀ mγ Λ hmγ hmδ' hΛ₀'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hF2 hreg').trans_eq (add_halves η))

end QED.TotalProof.LeptonLink

end
