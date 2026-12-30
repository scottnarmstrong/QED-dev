/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.PathRowBounds

/-! # Endpoint sizes for a polynomial change matrix -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Polynomial Finset Filter Topology
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- Evaluate one row of a polynomial matrix on the underlying functions. -/
noncomputable def matrixValue {N n : ℕ} (A : Fin N → Fin n → ℚ[X])
    (G : ℝ → Fin n → ℝ) (x : ℝ) (j : Fin N) : ℝ :=
  ∑ i, aeval x (A j i) * G x i

variable {N n : ℕ} {A : Fin N → Fin n → ℚ[X]} {G : ℝ → Fin n → ℝ}

/-- **The size of a function of the row at `t = 0`**. The function `i`
of the path is `if c i then F i 0 else 0` up to `t ^ (p i / 16)`. -/
theorem matrixSize_atZero {c : Fin n → Bool} {p : Fin n → ℤ}
    (hF : ∀ i, ∃ K, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |G t i - if c i then G 0 i else 0| ≤ K * t ^ ((p i : ℝ) / 16))
    {R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q) {j : Fin N} {con : Bool} {P : ℤ} {g : Fin n → ℕ}
    {S' : Fin n → ℚ[X]} (hS : ∀ i, A j i = X ^ g i * S' i)
    (h1 : ∀ i, A j i ≠ 0 → P ≤ p i + 16 * g i) (h2 : P ≤ 16)
    (h3 : ∀ i, (A j i).coeff 0 ≠ 0 → c i = con) :
    (Size.bd P 16).Holds (fun z => matrixValue A G ((((0 : ℕ) : ℝ) + R * z) / Q) j -
      if con then ∑ i, ((A j i).coeff 0 : ℝ) * G 0 i else 0) 0 := by
  have key (i : Fin n) : ∃ K, ∀ᶠ t in 𝓝[>] (0 : ℝ), |aeval t (A j i) * G t i -
      if con then ((A j i).coeff 0 : ℝ) * G 0 i else 0| ≤ K * t ^ ((P : ℝ) / 16) := by
    by_cases h0 : A j i = 0
    · exact ⟨0, .of_forall fun t => by simp [h0]⟩
    obtain ⟨K, hK⟩ := hF i
    obtain ⟨K₁, hK₁, h4⟩ := exists_abs_aeval_le_rpow (hS i)
    obtain ⟨K₂, hK₂, h5⟩ := exists_abs_aeval_le_rpow (p := A j i - C ((A j i).coeff 0)) (g := 1)
      (s := (A j i).divX) (by
        rw [pow_one]
        nth_rewrite 1 [← X_mul_divX_add (A j i)]
        ring)
    refine ⟨K₁ * |K| + K₂ * |if c i then G 0 i else 0|, ?_⟩
    have h6 : (P : ℝ) / 16 ≤ (p i : ℝ) / 16 + g i := by
      have : (P : ℝ) ≤ p i + 16 * g i := by exact_mod_cast h1 i h0
      linarith
    have h7 : (P : ℝ) / 16 ≤ ((1 : ℕ) : ℝ) := by
      have : (P : ℝ) ≤ 16 := by exact_mod_cast h2
      push_cast; linarith
    filter_upwards [hK, h4, h5, eventually_rpow_le_rpow h6, eventually_rpow_le_rpow h7,
        self_mem_nhdsWithin] with t
      a1 a2 a3 a4 a5 a6
    have a6 : 0 < t := a6
    have e1 : aeval t (A j i) * G t i - (if con then ((A j i).coeff 0 : ℝ) * G 0 i else 0) =
        aeval t (A j i) * (G t i - if c i then G 0 i else 0) +
          aeval t (A j i - C ((A j i).coeff 0)) * if c i then G 0 i else 0 := by
      have e2 : ((A j i).coeff 0 : ℝ) * (if c i then G 0 i else 0) =
          if con then ((A j i).coeff 0 : ℝ) * G 0 i else 0 := by
        by_cases h8 : (A j i).coeff 0 = 0
        · simp [h8]
        · rw [h3 i h8]; split_ifs <;> simp
      rw [← e2, map_sub, aeval_C]
      change _ = _ + (_ - (((A j i).coeff 0 : ℚ) : ℝ)) * _
      ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    refine add_le_add ?_ ?_
    · calc |aeval t (A j i)| * |G t i - if c i then G 0 i else 0|
          ≤ (K₁ * t ^ (g i : ℝ)) * (|K| * t ^ ((p i : ℝ) / 16)) :=
            mul_le_mul a2 (a1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
              (abs_nonneg _) (by positivity)
        _ = K₁ * |K| * t ^ ((p i : ℝ) / 16 + g i) := by rw [Real.rpow_add a6]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a4 (by positivity)
    · calc |aeval t (A j i - C ((A j i).coeff 0))| * |if c i then G 0 i else 0|
          ≤ (K₂ * t ^ (((1 : ℕ) : ℝ))) * |if c i then G 0 i else 0| :=
            mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
        _ ≤ (K₂ * t ^ ((P : ℝ) / 16)) * |if c i then G 0 i else 0| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a5 hK₂) (abs_nonneg _)
        _ = _ := by ring
  choose K hK using key
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |matrixValue A G t j -
      if con then ∑ i, ((A j i).coeff 0 : ℝ) * G 0 i else 0| ≤
        (∑ i, K i) * t ^ ((P : ℝ) / 16) := by
    filter_upwards [eventually_all.2 hK] with t ht
    have e1 : matrixValue A G t j - (if con then ∑ i, ((A j i).coeff 0 : ℝ) * G 0 i else 0) =
        ∑ i, (aeval t (A j i) * G t i -
          if con then ((A j i).coeff 0 : ℝ) * G 0 i else 0) := by
      rw [sum_sub_distrib]
      congr 1
      split_ifs <;> simp
    rw [e1, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ht i)
  exact Size.holds_fin (C := 0) (g := fun t => matrixValue A G t j -
    if con then ∑ i, ((A j i).coeff 0 : ℝ) * G 0 i else 0) (by norm_num) hR hQ
    ⟨∑ i, K i, by simpa using h4⟩ 0

/-- **The size of a function of the row at infinity**, for entries of
`S` that are numbers. The function `i` of the path is `v i` up to `t ^ (-q i / 16)`. -/
theorem matrixSize_atInfinity {v : Fin n → ℝ} {q : Fin n → ℤ}
    (hF : ∀ i, ∃ K, ∀ᶠ t in atTop, |G t i - v i| ≤ K * t ^ (-((q i : ℝ) / 16)))
    {R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q) {j : Fin N} {con : Bool} {P : ℤ} {c : Fin n → ℚ}
    (hS : ∀ i, A j i = C (c i)) (h1 : ∀ i, c i ≠ 0 → P ≤ q i)
    (h3 : con = false → ∀ i, c i ≠ 0 → v i = 0) :
    (Size.bd P 16).Holds (fun z => matrixValue A G (Q / (R * z)) j -
      if con then ∑ i, (c i : ℝ) * v i else 0) 0 := by
  choose K hK using hF
  refine Size.holds_far
    (g := fun t => matrixValue A G t j - if con then ∑ i, (c i : ℝ) * v i else 0)
    (by norm_num) hR hQ ⟨∑ i, |(c i : ℝ)| * |K i|, ?_⟩ 0
  filter_upwards [eventually_all.2 hK, eventually_ge_atTop 1] with t ht h4
  have e0 : (if con then ∑ i, (c i : ℝ) * v i else 0) = ∑ i, (c i : ℝ) * v i := by
    cases con with
    | true => simp
    | false =>
      refine (sum_eq_zero fun i _ => ?_).symm
      by_cases h5 : c i = 0
      · simp [h5]
      · simp [h3 rfl i h5]
  have e1 : matrixValue A G t j - (if con then ∑ i, (c i : ℝ) * v i else 0) =
      ∑ i, (c i : ℝ) * (G t i - v i) := by
    have e2 : matrixValue A G t j = ∑ i, aeval t (A j i) * G t i := rfl
    rw [e0, e2, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hS, aeval_C]
    change ((c i : ℚ) : ℝ) * _ - _ = _
    ring
  rw [e1, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_assoc]
  by_cases h5 : c i = 0
  · simp [h5]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h6 : -((q i : ℝ) / 16) ≤ -((P : ℝ) / 16) := by
    have : (P : ℝ) ≤ q i := by exact_mod_cast h1 i h5
    linarith
  calc |G t i - v i| ≤ K i * t ^ (-((q i : ℝ) / 16)) := ht i
    _ ≤ |K i| * t ^ (-((q i : ℝ) / 16)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h4 h6) (abs_nonneg _)

end QED.FourLoop.GroupV.LegsGraded.Feed478
