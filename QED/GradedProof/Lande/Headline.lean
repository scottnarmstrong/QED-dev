/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.FixedMoment
public import QED.GradedProof.Lande.Through
public import QED.OneLoop.MagneticMoment

/-!
# The electron's `g` through two loops, from the LSZ amplitude

`landeFactor_through_two_loops`: for the graded model renormalized through order `e⁴`, the magnetic
moment read off the LSZ amplitude through order `e⁵` gives
`g = 4 m μ / e → 2 (1 + e²/(8π²) + e⁴/(16π⁴) (A₁⁽⁴⁾ + ∑_ℓ A₂⁽⁴⁾(m/m_ℓ)))`.
-/

@[expose] public section

open Filter Topology
open QED.WickModel (Params)
open QED.Graded

namespace QED.GradedProof.Lande

open QED.OneLoop.VertexLimit

/-- **The electron's magnetic moment through two loops, from the LSZ amplitude** (response
definition). For every `η > 0` there is `R_M` such that for all regulator fermions of the electron
and of every heavy lepton that are heavier than their lepton and than `R_M` and satisfy the
Pauli–Villars conditions, there are `δ > 0` and `R` such that for `0 < m_γ < δ` and `Λ > R`:
counterterms renormalized through order `e⁴` exist, and for every choice of them the magnetic
moment `μ` through two loops exists and `g = 4 m μ / e` is within `η` of
`2 (1 + e²/(8π²) + e⁴/(16π⁴) (A₁⁽⁴⁾ + ∑_ℓ A₂⁽⁴⁾(m/m_ℓ)))`, that is, of
`2 (1 + α/(2π) + (α/π)² (A₁⁽⁴⁾ + ∑_ℓ A₂⁽⁴⁾(m/m_ℓ)))`. -/
theorem landeFactor_through_two_loops {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0)
    (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) (η : ℝ) (hη : 0 < η) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
        (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
        (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        let P : Params := { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
        let Φ := Lepton.leptonFlavors P fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩
        (∃ D, IsRenormalizedThrough P Φ D leptonRep 2) ∧
        ∀ D, IsRenormalizedThrough P Φ D leptonRep 2 →
          (∃ μ, IsLSZResponseMomentThrough P Φ D 2 μ) ∧
          ∀ μ, IsLSZResponseMomentThrough P Φ D 2 μ →
            |4 * P₀.m * μ / P₀.e - 2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
              P₀.e ^ 4 / (16 * Real.pi ^ 4) *
                (QED.TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ)))| < η := by
  have he2 : 0 < P₀.e ^ 2 := by positivity
  have he4 : 0 < P₀.e ^ 4 := by positivity
  obtain ⟨RM, hRM⟩ := X2.isSpinFormFactorPair_lszFive_lepton_pauli_limit' P₀ mH he hm hmH
    (16 * Real.pi ^ 4 / P₀.e ^ 4 * (η / 8)) (by positivity)
  obtain ⟨δI, hδI, RI, hI⟩ := exists_abs_integral_pauliIntegrand_zero_sub_one_lt hm
    (η := 8 * Real.pi ^ 2 / P₀.e ^ 2 * (η / 4)) (by positivity)
  refine ⟨RM, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hc₁ hc₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂ hRMH₁ hRMH₂
    hcH₁ hcH₂ => ?_⟩
  obtain ⟨δX, hδX, RX, hX⟩ := hRM M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hc₁ hc₂ MH₁ MH₂ cH₁ cH₂ hMH₁
    hMH₂ hRMH₁ hRMH₂ hcH₁ hcH₂
  refine ⟨min δX (min δI P₀.m), lt_min hδX (lt_min hδI hm), max RX (max RI P₀.m),
    fun mγ Λ hmγ hΛ hmγδ hΛR => ?_⟩
  obtain ⟨hγX, hγI, hγm⟩ := by simpa only [lt_min_iff] using hmγδ
  obtain ⟨hΛX, hΛI, hΛm⟩ := by simpa only [max_lt_iff] using hΛR
  intro P Φ
  obtain ⟨hex, hall⟩ := hX mγ Λ hmγ hΛ hγX hΛX
  refine ⟨hex, fun D hD => ?_⟩
  have hA : Admissible P fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩ :=
    ⟨he, hm, hmγ, hγm.trans hΛm, by show mγ < 2 * P₀.m; linarith, hM₁, hM₂, hc₁, hc₂, hmH, hMH₁,
      hMH₂, hcH₁, hcH₂⟩
  obtain ⟨a, ha⟩ := exists_pauli_five hA hD
  set b := pauliB0 P₀.e P₀.m mγ Λ with hb
  set A : ℝ := QED.TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ) with hAdef
  -- the moment
  have hμ : IsLSZResponseMomentThrough P Φ D 2 (P₀.e * (1 + b + a) / (2 * P₀.m)) := by
    have h := isLSZResponseMomentThrough_of_parts (P := P) (Φ := Φ) (D := D) (L := 2)
      (μ := fun j => P₀.e * (if j = 0 then 1 else if j = 1 then b else a) / (2 * P₀.m))
      fun j hj => by
        interval_cases j
        · simpa using moment_one hA hD
        · simpa using moment_three hA hD
        · simpa using moment_five hA hD ha
    convert h using 1
    simp [Finset.sum_range_succ]
    ring
  refine ⟨⟨_, hμ⟩, fun μ hμ' => ?_⟩
  obtain rfl := eq_of_isLSZResponseMomentThrough (Φ := Φ) hm hμ' hμ
  -- the one-loop term
  have h1 : |b - P₀.e ^ 2 / (8 * Real.pi ^ 2)| < η / 4 := by
    have h := hI mγ Λ hmγ hγI hΛI
    have hc : 0 < P₀.e ^ 2 / (8 * Real.pi ^ 2) := by positivity
    rw [hb, pauliB0, ← mul_sub_one, abs_mul, abs_of_pos hc]
    calc _ < P₀.e ^ 2 / (8 * Real.pi ^ 2) * (8 * Real.pi ^ 2 / P₀.e ^ 2 * (η / 4)) :=
          mul_lt_mul_of_pos_left h hc
      _ = η / 4 := by field_simp
  -- the two-loop term, at one small Breit pair
  have h2 : |a - P₀.e ^ 4 / (16 * Real.pi ^ 4) * A| < η / 4 := by
    obtain ⟨q₁, hq₁, H₁⟩ := hall D hD
    obtain ⟨q₂, hq₂, H₂⟩ := ha (η / 8) (by positivity)
    set q : ℝ := Real.sqrt (min q₁ q₂ / 2) with hq
    have hmin : 0 < min q₁ q₂ := lt_min hq₁ hq₂
    have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
    have hq2 : q ^ 2 = min q₁ q₂ / 2 := Real.sq_sqrt (by positivity)
    have hs := dot_breit_sub (m := P₀.m) q
    have hs0 : 0 < Minkowski.dot (breitOut P₀.m q - breitIn P₀.m q)
        (breitOut P₀.m q - breitIn P₀.m q) := by rw [hs]; positivity
    have hs1 : Minkowski.dot (breitOut P₀.m q - breitIn P₀.m q)
        (breitOut P₀.m q - breitIn P₀.m q) < min q₁ q₂ := by rw [hs, hq2]; linarith
    obtain ⟨⟨M, hM⟩, hMF⟩ := H₁ _ _ (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q)
      (breitIn_zero_pos hm q) hs0 (hs1.trans_le (min_le_left _ _))
    obtain ⟨F, hF, hFa⟩ := H₂ _ _ (dot_breitOut q) (dot_breitIn q) (breitOut_zero_pos hm q)
      (breitIn_zero_pos hm q) hs0 (hs1.trans_le (min_le_right _ _)) M hM
    have hFA := (hMF M hM).2 F hF
    have hc : 0 < P₀.e ^ 4 / (16 * Real.pi ^ 4) := by positivity
    have heC : (P₀.e : ℂ) ≠ 0 := by exact_mod_cast he
    have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hFA' : ‖F.2 - ((P₀.e ^ 4 / (16 * Real.pi ^ 4) * A : ℝ) : ℂ)‖ < η / 8 := by
      have e : F.2 - ((P₀.e ^ 4 / (16 * Real.pi ^ 4) * A : ℝ) : ℂ) =
          ((P₀.e ^ 4 / (16 * Real.pi ^ 4) : ℝ) : ℂ) *
            (16 * (Real.pi : ℂ) ^ 4 * F.2 / (P₀.e : ℂ) ^ 4 - (A : ℂ)) := by
        push_cast
        field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      calc _ < P₀.e ^ 4 / (16 * Real.pi ^ 4) * (16 * Real.pi ^ 4 / P₀.e ^ 4 * (η / 8)) :=
            mul_lt_mul_of_pos_left hFA hc
        _ = η / 8 := by field_simp
    have e : ((a - P₀.e ^ 4 / (16 * Real.pi ^ 4) * A : ℝ) : ℂ) =
        (F.2 - ((P₀.e ^ 4 / (16 * Real.pi ^ 4) * A : ℝ) : ℂ)) - (F.2 - a) := by
      push_cast
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    have := norm_sub_le (F.2 - ((P₀.e ^ 4 / (16 * Real.pi ^ 4) * A : ℝ) : ℂ)) (F.2 - a)
    linarith
  have e : 4 * P₀.m * (P₀.e * (1 + b + a) / (2 * P₀.m)) / P₀.e -
      2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) + P₀.e ^ 4 / (16 * Real.pi ^ 4) * A) =
      2 * ((b - P₀.e ^ 2 / (8 * Real.pi ^ 2)) + (a - P₀.e ^ 4 / (16 * Real.pi ^ 4) * A)) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := abs_add_le (b - P₀.e ^ 2 / (8 * Real.pi ^ 2)) (a - P₀.e ^ 4 / (16 * Real.pi ^ 4) * A)
  linarith

end QED.GradedProof.Lande

end
