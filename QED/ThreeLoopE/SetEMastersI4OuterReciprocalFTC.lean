/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterReciprocalEndpoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import QED.ThreeLoopE.SetEMastersI4P1OuterFTC
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Set (e), master I₄: integrating a weighted reciprocal primitive

If the differentiated primitive is interval-integrable, both
ordinary endpoint limits exist. Multiplication by a coefficient
differentiable at the endpoint preserves the log expansion and
multiplies its finite part by the endpoint coefficient.
-/

@[expose] public section

open Set Real Filter Topology Polynomial MeasureTheory

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

/-- A sum of reciprocal words with coefficients depending on the integration variable. -/
noncomputable def i4ReciprocalWeightedValue (r : α → ℝ) (a b : α)
    (u : List ((ℝ → ℝ) × List α)) (x : ℝ) : ℝ :=
  (u.map fun q => q.1 x * i4ReciprocalWord r a b q.2 x).sum

/-- Finite part of a weighted reciprocal primitive at its initial endpoint. -/
noncomputable def i4ReciprocalWeightedLeft (u : List ((ℝ → ℝ) × List α)) : ℝ :=
  (u.map fun q => if q.2 = [] then q.1 0 else 0).sum

/-- Finite part of a weighted reciprocal primitive at its final endpoint. -/
noncomputable def i4ReciprocalWeightedRight (r : α → ℝ) (a b : α)
    (u : List ((ℝ → ℝ) × List α)) : ℝ :=
  (u.map fun q => q.1 1 * i4ReciprocalEndpointWord r a b q.2).sum

private theorem i4_reciprocal_right_argument_tendsto :
    Tendsto (fun u : ℝ => 1 - u) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have H : ContinuousAt (fun u : ℝ => 1 - u) 0 :=
      continuousAt_const.sub continuousAt_id
    simpa only [sub_zero] using H.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact sub_lt_self 1 hx

variable {r : α → ℝ} {a b : α}

theorem i4_reciprocal_weighted_left_expansion (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (u : List ((ℝ → ℝ) × List α)) (hu : ∀ q ∈ u, DifferentiableAt ℝ q.1 0) :
    ∃ P : Polynomial ℝ, P.coeff 0 = i4ReciprocalWeightedLeft u ∧
      I4OuterLogExpansion (𝓝[>] 0) (i4ReciprocalWeightedValue r a b u) P := by
  induction u with
  | nil =>
    refine ⟨0, rfl, ?_⟩
    change I4OuterLogExpansion (𝓝[>] 0) (fun _ => 0) 0
    simpa only [map_zero] using i4_outer_log_expansion_const (𝓝[>] 0) 0
  | cons q u ih =>
    obtain ⟨Q, hQ, h⟩ := ih (fun q' hq' => hu q' (List.mem_cons_of_mem _ hq'))
    have h₁ := i4_outer_log_expansion_of_differentiable (hu q List.mem_cons_self)
    let L : Polynomial ℝ := if I4OuterWordZeros a q.2 then
      C ((q.2.length.factorial : ℝ)⁻¹) * X ^ q.2.length else 0
    have h₂ : I4OuterLogExpansion (𝓝[>] 0) (i4ReciprocalWord r a b q.2) L :=
      i4_reciprocal_word_expansion hinj hab hno q.2
    refine ⟨C (q.1 0) * L + Q, ?_, ?_⟩
    · change _ = (if q.2 = [] then q.1 0 else 0) + i4ReciprocalWeightedLeft u
      rw [coeff_add, hQ, mul_coeff_zero, coeff_C_zero]
      by_cases hw : q.2 = []
      · simp [L, hw]
      · have hn : q.2.length ≠ 0 := fun h' => hw (List.length_eq_zero_iff.mp h')
        simp only [L, ite_eq_right hw]
        split <;> simp [mul_coeff_zero, coeff_X_pow, Ne.symm hn]
    · exact i4_outer_log_expansion_congr
        (i4_outer_log_expansion_add (i4_outer_log_expansion_mul h₁ h₂) h)
        (Eventually.of_forall fun _ => rfl)

theorem i4_reciprocal_weighted_right_expansion (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (u : List ((ℝ → ℝ) × List α)) (hu : ∀ q ∈ u, DifferentiableAt ℝ q.1 1) :
    ∃ P : Polynomial ℝ, P.coeff 0 = i4ReciprocalWeightedRight r a b u ∧
      I4OuterLogExpansion (𝓝[>] 0) (fun t => i4ReciprocalWeightedValue r a b u (1 - t)) P := by
  induction u with
  | nil =>
    refine ⟨0, rfl, ?_⟩
    change I4OuterLogExpansion (𝓝[>] 0) (fun _ => 0) 0
    simpa only [map_zero] using i4_outer_log_expansion_const (𝓝[>] 0) 0
  | cons q u ih =>
    obtain ⟨Q, hQ, h⟩ := ih (fun q' hq' => hu q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨L, hL, h₂⟩ := i4_reciprocal_word_right_expansion hinj hab hno q.2
    have hd : DifferentiableAt ℝ (fun t => q.1 (1 - t)) 0 := by
      have h' : DifferentiableAt ℝ q.1 (1 - (0 : ℝ)) := by simpa using hu q List.mem_cons_self
      exact h'.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_sub 1).differentiableAt
    have h₁ := i4_outer_log_expansion_of_differentiable hd
    rw [sub_zero] at h₁
    refine ⟨C (q.1 1) * L + Q, ?_, ?_⟩
    · change _ = q.1 1 * i4ReciprocalEndpointWord r a b q.2 + i4ReciprocalWeightedRight r a b u
      rw [coeff_add, hQ, mul_coeff_zero, coeff_C_zero, hL]
    · exact i4_outer_log_expansion_congr
        (i4_outer_log_expansion_add (i4_outer_log_expansion_mul h₁ h₂) h)
        (Eventually.of_forall fun _ => rfl)

theorem i4_reciprocal_weighted_integral (hinj : Function.Injective r) (hab : a ≠ b)
    (hno : ∀ e, i4ReciprocalCoordinate r a b e ∉ Ioo 0 1)
    (u : List ((ℝ → ℝ) × List α))
    (h0 : ∀ q ∈ u, DifferentiableAt ℝ q.1 0)
    (h1 : ∀ q ∈ u, DifferentiableAt ℝ q.1 1)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    (hD : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (i4ReciprocalWeightedValue r a b u) (f t) t) :
    (∫ t in (0 : ℝ)..1, f t) =
      i4ReciprocalWeightedRight r a b u - i4ReciprocalWeightedLeft u := by
  obtain ⟨l, h, hL, hR, hI⟩ := i4_outer_finite_limits zero_lt_one hi hD
  obtain ⟨P, hP, hP'⟩ := i4_reciprocal_weighted_left_expansion hinj hab hno u h0
  obtain ⟨Q, hQ, hQ'⟩ := i4_reciprocal_weighted_right_expansion hinj hab hno u h1
  have hl := i4_outer_finite_part_eq tendsto_log_nhdsGT_zero hL hP'
  have hr := i4_outer_finite_part_eq tendsto_log_nhdsGT_zero
    (hR.comp i4_reciprocal_right_argument_tendsto) hQ'
  rw [hI, hl, hr, hP, hQ]

end QED.ThreeLoopE

end
