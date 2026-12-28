/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLSZResponseMomentThrough
public import QED.GradedProof.Lande.Moment

/-!
# The response magnetic moment through `L` loops

For the frozen definition `QED.Graded.IsLSZResponseMomentThrough`:
`eq_of_isLSZResponseMomentThrough`: uniqueness;
`isLSZResponseMomentThrough_of_parts`: the sum of the moments of the orders `e, e³, …, e^(2L+1)`.
-/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params)
open QED.Graded

namespace QED.GradedProof.Lande

variable {F : Type} [Fintype F] [DecidableEq F] {P : Params} {Φ : Lepton.Flavors F}
  {D : Counterterms F} {L : ℕ}

/-- **The moment through `L` loops is unique.** -/
theorem eq_of_isLSZResponseMomentThrough (hm : 0 < Φ.mass Φ.openLine) {μ₁ μ₂ : ℝ}
    (h₁ : IsLSZResponseMomentThrough P Φ D L μ₁) (h₂ : IsLSZResponseMomentThrough P Φ D L μ₂) :
    μ₁ = μ₂ := by
  set m := Φ.mass Φ.openLine with hmdef
  by_contra hne
  have hd : 0 < |μ₁ - μ₂| := abs_pos.2 (sub_ne_zero.2 hne)
  have hη : 0 < m * |μ₁ - μ₂| / 2 := by positivity
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ _ hη
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ _ hη
  have hmin : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨q, hq0, hqlt⟩ := exists_between hmin
  obtain ⟨M₁, hM₁, b₁⟩ := H₁ q (breitOut m q) (breitIn m q) (dot_breitOut q) (dot_breitIn q)
    (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq0 (hqlt.trans_le (min_le_left _ _)) rfl rfl
    rfl rfl rfl rfl
  obtain ⟨M₂, hM₂, b₂⟩ := H₂ q (breitOut m q) (breitIn m q) (dot_breitOut q) (dot_breitIn q)
    (breitOut_zero_pos hm q) (breitIn_zero_pos hm q) hq0 (hqlt.trans_le (min_le_right _ _)) rfl rfl
    rfl rfl rfl rfl
  have hS : ∑ j ∈ Finset.range (L + 1), M₁ j 0 0 2 = ∑ j ∈ Finset.range (L + 1), M₂ j 0 0 2 :=
    Finset.sum_congr rfl fun j hj => by
      have hj' : j ≤ L := by simpa [Nat.lt_succ_iff] using hj
      rw [X1.eq_of_isLSZAmplitudePart hm.ne' (dot_breitOut q) (dot_breitIn q) (hM₁ j hj')
        (hM₂ j hj')]
  rw [← hS] at b₂
  set T := ∑ j ∈ Finset.range (L + 1), M₁ j 0 0 2
  have h := (norm_sub_le (T - 2 * I * m * μ₂ * q) (T - 2 * I * m * μ₁ * q)).trans
    (add_le_add b₂ b₁)
  have e : T - 2 * I * m * μ₂ * q - (T - 2 * I * m * μ₁ * q) =
      I * ((2 * m * (μ₁ - μ₂) * q : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_mul, abs_of_pos hm, abs_of_pos hq0, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have : 0 < m * |μ₁ - μ₂| * q := by positivity
  nlinarith

/-- **The moment through `L` loops is the sum of the moments of its orders.** -/
theorem isLSZResponseMomentThrough_of_parts {μ : ℕ → ℝ}
    (h : ∀ j ≤ L, IsLSZResponseMomentPart P Φ D (2 * j + 1) (μ j)) :
    IsLSZResponseMomentThrough P Φ D L (∑ j ∈ Finset.range (L + 1), μ j) := by
  classical
  intro η hη
  have hL : (0 : ℝ) < L + 1 := by positivity
  have h' : ∀ j : Fin (L + 1), IsLSZResponseMomentPart P Φ D (2 * (j : ℕ) + 1) (μ j) :=
    fun j => h j (Nat.lt_succ_iff.1 j.2)
  have h'' := fun j => h' j (η / (L + 1)) (by positivity)
  choose δ hδ H using h''
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun j _ => hδ j,
    fun q p' p hp' hp hp0' hp0 hq hqδ h1' h1 h2' h2 h3' h3 => ?_⟩
  have hM := fun j => H j q p' p hp' hp hp0' hp0 hq
    (hqδ.trans_le (Finset.inf'_le δ (Finset.mem_univ j))) h1' h1 h2' h2 h3' h3
  choose M hM hb using hM
  refine ⟨fun j => if hj : j < L + 1 then M ⟨j, hj⟩ else 0, fun j hj => ?_, ?_⟩
  · have hj' : j < L + 1 := Nat.lt_succ_iff.2 hj
    simp only [dite_eq_left hj']
    exact hM ⟨j, hj'⟩
  · rw [Finset.sum_range, Finset.sum_range]
    have e : (∑ j : Fin (L + 1), (if hj : (j : ℕ) < L + 1 then M ⟨j, hj⟩ else 0) 0 0 2) -
        2 * I * Φ.mass Φ.openLine * ((∑ j : Fin (L + 1), μ j : ℝ) : ℂ) * q =
        ∑ j : Fin (L + 1), (M j 0 0 2 - 2 * I * Φ.mass Φ.openLine * μ j * q) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.2]
      · push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    push_cast
    field_simp

end QED.GradedProof.Lande

end
