/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLandeFactorThrough
public import QED.Frozen.Lepton.ExistsHeavyLeptonRegulators
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.GradedProof.Lande.Moment

/-!
# The limits with regulators determine their values

* `isLandeFactorThrough_unique`: at most one number is the g-factor through `L` loops in the sense
  of `IsLandeFactorThrough`;
* `isOrderSevenPauliLimit_unique`: at most one number is the sixth-order coefficient of a selection
  of diagrams in the sense of `ThreeLoop.IsOrderSevenPauliLimit`.

Both hold because regulator fermions of arbitrarily large mass that satisfy the Pauli–Villars
conditions exist, so that two values are compared at common regulators.
-/

@[expose] public section

open Complex QED.WickModel QED.Graded
open QED.GradedProof.Lande

namespace QED.LeptonFamilies

/-- Two regulator fermions heavier than `m` and than `RM` that satisfy the Pauli–Villars
conditions. -/
theorem exists_regulators (m RM : ℝ) : ∃ M₁ M₂ c₁ c₂ : ℝ, m < M₁ ∧ m < M₂ ∧ RM < M₁ ∧ RM < M₂ ∧
    1 + c₁ + c₂ = 0 ∧ m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 := by
  obtain ⟨M₁, M₂, c₁, c₂, h⟩ := Lepton.exists_heavyLepton_regulators (fun _ : Fin 1 => m) RM
  exact ⟨M₁ 0, M₂ 0, c₁ 0, c₂ 0, h.1 0, h.2.1 0, h.2.2.1 0, h.2.2.2.1 0, h.2.2.2.2.1 0,
    h.2.2.2.2.2 0⟩

/-- Two numbers that are the g-factor through `L` loops are approximated by one magnetic moment. -/
theorem exists_common_moment {n : ℕ} {P₀ : Params} {mH : Fin n → ℝ} {L : ℕ} {g g' : ℝ}
    (h : IsLandeFactorThrough P₀ mH L g) (h' : IsLandeFactorThrough P₀ mH L g') {η : ℝ}
    (hη : 0 < η) : ∃ μ : ℝ, |4 * P₀.m * μ / P₀.e - g| < η ∧ |4 * P₀.m * μ / P₀.e - g'| < η := by
  obtain ⟨RM, H⟩ := h η hη
  obtain ⟨RM', H'⟩ := h' η hη
  obtain ⟨M₁, M₂, c₁, c₂, a1, a2, a3, a4, a5, a6⟩ := exists_regulators P₀.m (max RM RM')
  obtain ⟨MH₁, MH₂, cH₁, cH₂, b1, b2, b3, b4, b5, b6⟩ :=
    Lepton.exists_heavyLepton_regulators mH (max RM RM')
  have l := fun {x} (h : max RM RM' < x) => (le_max_left RM RM').trans_lt h
  have l' := fun {x} (h : max RM RM' < x) => (le_max_right RM RM').trans_lt h
  obtain ⟨δ, hδ, R, K⟩ := H M₁ M₂ c₁ c₂ a1 a2 (l a3) (l a4) a5 a6 MH₁ MH₂ cH₁ cH₂ b1 b2
    (fun ℓ => l (b3 ℓ)) (fun ℓ => l (b4 ℓ)) b5 b6
  obtain ⟨δ', hδ', R', K'⟩ := H' M₁ M₂ c₁ c₂ a1 a2 (l' a3) (l' a4) a5 a6 MH₁ MH₂ cH₁ cH₂ b1 b2
    (fun ℓ => l' (b3 ℓ)) (fun ℓ => l' (b4 ℓ)) b5 b6
  have hmin : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨Λ, hΛ⟩ := exists_gt (max (max R R') 0)
  have h0 := (le_max_right _ _).trans_lt hΛ
  have h1 := (le_max_left _ _).trans_lt hΛ
  obtain ⟨⟨D, hD⟩, KD⟩ := K (min δ δ' / 2) Λ (half_pos hmin) h0
    ((half_lt_self hmin).trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt h1)
  obtain ⟨_, KD'⟩ := K' (min δ δ' / 2) Λ (half_pos hmin) h0
    ((half_lt_self hmin).trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt h1)
  obtain ⟨⟨μ, hμ⟩, Kμ⟩ := KD D hD
  exact ⟨μ, Kμ μ hμ, (KD' D hD).2 μ hμ⟩

/-- **At most one number is the g-factor through `L` loops.** -/
theorem isLandeFactorThrough_unique {n : ℕ} {P₀ : Params} {mH : Fin n → ℝ} {L : ℕ} {g g' : ℝ}
    (h : IsLandeFactorThrough P₀ mH L g) (h' : IsLandeFactorThrough P₀ mH L g') : g = g' := by
  by_contra hne
  have hd : 0 < |g - g'| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hne); positivity
  obtain ⟨μ, h1, h2⟩ := exists_common_moment h h' hd
  have := abs_sub_le g (4 * P₀.m * μ / P₀.e) g'
  rw [abs_sub_comm g (4 * P₀.m * μ / P₀.e)] at this
  linarith

/-- **At most one number is the sixth-order coefficient of a selection of diagrams.** -/
theorem isOrderSevenPauliLimit_unique {n : ℕ} {P₀ : Params} {mH : Fin n → ℝ} (hm : 0 < P₀.m)
    {Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → Prop}
    {A A' : ℝ} (h : ThreeLoop.IsOrderSevenPauliLimit P₀ mH Sel A)
    (h' : ThreeLoop.IsOrderSevenPauliLimit P₀ mH Sel A') : A = A' := by
  by_contra hne
  have hd : 0 < |A - A'| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hne); positivity
  obtain ⟨RM, H⟩ := h _ hd
  obtain ⟨RM', H'⟩ := h' _ hd
  obtain ⟨M₁, M₂, c₁, c₂, a1, a2, a3, a4, a5, a6⟩ := exists_regulators P₀.m (max RM RM')
  obtain ⟨MH₁, MH₂, cH₁, cH₂, b1, b2, b3, b4, b5, b6⟩ :=
    Lepton.exists_heavyLepton_regulators mH (max RM RM')
  have l := fun {x} (h : max RM RM' < x) => (le_max_left RM RM').trans_lt h
  have l' := fun {x} (h : max RM RM' < x) => (le_max_right RM RM').trans_lt h
  obtain ⟨δ, hδ, R, K⟩ := H M₁ M₂ c₁ c₂ a1 a2 (l a3) (l a4) a5 a6 MH₁ MH₂ cH₁ cH₂ b1 b2
    (fun ℓ => l (b3 ℓ)) (fun ℓ => l (b4 ℓ)) b5 b6
  obtain ⟨δ', hδ', R', K'⟩ := H' M₁ M₂ c₁ c₂ a1 a2 (l' a3) (l' a4) a5 a6 MH₁ MH₂ cH₁ cH₂ b1 b2
    (fun ℓ => l' (b3 ℓ)) (fun ℓ => l' (b4 ℓ)) b5 b6
  have hmin : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨Λ, hΛ⟩ := exists_gt (max (max R R') 0)
  have h0 := (le_max_right _ _).trans_lt hΛ
  have h1 := (le_max_left _ _).trans_lt hΛ
  obtain ⟨⟨D, hD⟩, KD⟩ := K (min δ δ' / 2) Λ (half_pos hmin) h0
    ((half_lt_self hmin).trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt h1)
  obtain ⟨_, KD'⟩ := K' (min δ δ' / 2) Λ (half_pos hmin) h0
    ((half_lt_self hmin).trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt h1)
  obtain ⟨q₀, hq₀, J⟩ := KD D hD
  obtain ⟨q₁, hq₁, J'⟩ := KD' D hD
  set q : ℝ := Real.sqrt (min q₀ q₁ / 2) with hq
  have hqm : 0 < min q₀ q₁ := lt_min hq₀ hq₁
  have hq2 : q ^ 2 = min q₀ q₁ / 2 := Real.sq_sqrt (by positivity)
  have hs := dot_breit_sub (m := P₀.m) q
  have hs0 : 0 < Minkowski.dot (breitOut P₀.m q - breitIn P₀.m q)
      (breitOut P₀.m q - breitIn P₀.m q) := by rw [hs, hq2]; positivity
  have hs1 : Minkowski.dot (breitOut P₀.m q - breitIn P₀.m q)
      (breitOut P₀.m q - breitIn P₀.m q) < min q₀ q₁ := by rw [hs, hq2]; linarith
  obtain ⟨⟨V, hV⟩, W⟩ := J _ _ (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q)
    (breitIn_zero_pos hm q) hs0 (hs1.trans_le (min_le_left _ _))
  obtain ⟨-, W'⟩ := J' _ _ (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q)
    (breitIn_zero_pos hm q) hs0 (hs1.trans_le (min_le_right _ _))
  obtain ⟨⟨F, hF⟩, hFA⟩ := W V hV
  have e1 := hFA F hF
  have e2 := (W' V hV).2 F hF
  have h3 := norm_sub_le (64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (A' : ℂ))
    (64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (A : ℂ))
  rw [sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
  linarith

end QED.LeptonFamilies

end
