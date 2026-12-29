/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.PathRows

/-!
# Bounds and sizes of the functions of a row

They follow from bounds and sizes of the functions of the path.
-/

open Finset Polynomial Filter Topology
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.Passage

/-- The bound of a polynomial on `[a, b]` from its coefficients at `a`. -/
noncomputable def taylorBound (p : ℚ[X]) (a b : ℚ) : ℚ :=
  ∑ k ∈ range (p.natDegree + 1), |(taylor a p).coeff k| * (b - a) ^ k

/-- A polynomial is bounded on `[a, b]` by `taylorBound p a b`. -/
theorem abs_aeval_le_taylorBound (p : ℚ[X]) {a b : ℚ} {t : ℝ} (h1 : (a : ℝ) ≤ t) (h2 : t ≤ b) :
    |aeval t p| ≤ taylorBound p a b := by
  have h3 : aeval t p = ∑ k ∈ range (p.natDegree + 1), ((taylor a p).coeff k : ℝ) * (t - a) ^ k :=
      by
    have h4 : aeval t p = aeval (t - a) (taylor a p) := by
      rw [taylor_apply, aeval_comp]; simp
    rw [h4, aeval_eq_sum_range, natDegree_taylor]
    exact sum_congr rfl fun k _ => by rw [Algebra.smul_def]; rfl
  rw [h3, taylorBound, Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have h5 : 0 ≤ t - a := sub_nonneg.2 h1
  rw [abs_mul, abs_pow, abs_of_nonneg h5]
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 (by linarith) k) (abs_nonneg _)

variable {n : ℕ} {G : ℝ → Fin n → ℝ}

/-- **One leg between two points.** `β i` is a bound of `t ^ g i` times the function `i` of the
path; `g i = 1` for a function without a value at `t = 0`, whose entries in `S` have the factor
`t`. -/
theorem RowFunctions.abs_valueAt_le (r : RowFunctions (n := n)) {a b : ℚ} (ha : 0 ≤ a)
    {g : Fin n → ℕ} {β : Fin n → ℚ}
    {S' : Fin r.N → Fin n → ℚ[X]} (hS : ∀ j i, r.S j i = X ^ g i * S' j i)
    (hF : ∀ t : ℝ, a < t → t < b → ∀ i, t ^ g i * |G t i| ≤ β i) {B : Fin r.N → ℝ}
    (hB : ∀ j, ((∑ i, taylorBound (S' j i) a b * β i : ℚ) : ℝ) ≤ B j) {t : ℝ} (h1 : a < t)
        (h2 : t < b)
    (j : Fin r.N) : |r.valueAt G t j| ≤ B j := by
  refine le_trans ?_ (hB j)
  have h0 : (0 : ℝ) ≤ t := le_trans (by exact_mod_cast ha) h1.le
  have h6 : r.valueAt G t j = ∑ i, aeval t (r.S j i) * G t i := rfl
  rw [Rat.cast_sum, h6]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  change |aeval t (r.S j i) * G t i| ≤ _
  rw [hS, map_mul, map_pow, aeval_X, abs_mul, abs_mul, abs_pow, abs_of_nonneg h0]
  have h3 := abs_aeval_le_taylorBound (S' j i) h1.le h2.le
  push_cast
  calc t ^ g i * |aeval t (S' j i)| * |G t i| = |aeval t (S' j i)| * (t ^ g i * |G t i|) := by ring
    _ ≤ _ := mul_le_mul h3 (hF t h1 h2 i) (by positivity) ((abs_nonneg _).trans h3)

/-- **The last leg.** The entries of `S` are numbers, the function `i` grows at most like `t ^ g
i`. -/
theorem RowFunctions.abs_valueAt_le_far (r : RowFunctions (n := n)) {a : ℚ} (ha : 1 ≤ a)
    {g : Fin n → ℕ} {β : Fin n → ℚ}
    {c : Fin r.N → Fin n → ℚ} (hS : ∀ j i, r.S j i = C (c j i))
    (hF : ∀ t : ℝ, a < t → ∀ i, |G t i| ≤ β i * t ^ g i) {A : Fin r.N → ℤ}
    (hA : ∀ j i, c j i ≠ 0 → (g i : ℤ) ≤ A j) {B : Fin r.N → ℝ}
    (hB : ∀ j, ((∑ i, |c j i| * β i : ℚ) : ℝ) ≤ B j) {t : ℝ} (h1 : a < t) (j : Fin r.N) :
    |r.valueAt G t j| ≤ B j * t ^ A j := by
  have h0 : (1 : ℝ) ≤ t := le_trans (by exact_mod_cast ha) h1.le
  have h2 : (0 : ℝ) < t := one_pos.trans_le h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB j) (zpow_nonneg h2.le _))
  have h6 : r.valueAt G t j = ∑ i, aeval t (r.S j i) * G t i := rfl
  rw [Rat.cast_sum, sum_mul, h6]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  change |aeval t (r.S j i) * G t i| ≤ _
  rw [hS, aeval_C, abs_mul]
  push_cast
  change |((c j i : ℚ) : ℝ)| * _ ≤ _
  by_cases h3 : c j i = 0
  · simp [h3]
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (hF t h1 i).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ h0 (hA j i h3)
    · by_contra h4
      have h5 : β i * t ^ g i < 0 := mul_neg_of_neg_of_pos (not_le.1 h4) (pow_pos h2 _)
      exact absurd ((abs_nonneg _).trans (hF t h1 i)) (not_le.2 h5)

/-- The bounds of the functions of the path on one leg of a row, and the test for the row. -/
structure LegBound (r : RowFunctions (n := n)) (G : ℝ → Fin n → ℝ) (k : ℕ) where
  g : Fin n → ℕ
  β : Fin n → ℚ
  S' : Fin r.N → Fin n → ℚ[X]
  hS : ∀ j i, r.S j i = X ^ g i * S' j i
  hF : ∀ t : ℝ, r.D.x k < t → t < r.D.x (k + 1) → ∀ i, t ^ g i * |G t i| ≤ β i
  hB : ∀ j : Fin r.N, ∑ i, taylorBound (S' j i) (r.D.x k) (r.D.x (k + 1)) * β i ≤ r.D.b k j

/-- The functions of the row satisfy the stored bounds of the leg. -/
theorem LegBound.bound {r : RowFunctions (n := n)} {k : ℕ} (h : LegBound r G k) (hk : k < r.D.K)
    (t : ℝ)
    (ht : t ∈ (r.D.row r.N).leg k) (s) : |r.ordValueAt G t s| ≤ (r.D.row r.N).B k s := by
  rw [RowData.leg, ite_eq_left (show k < (r.D.row r.N).K from hk)] at ht
  exact r.abs_valueAt_le (by rw [Stored.x]; positivity) h.hS h.hF (fun j =>
      (Rat.cast_le (K := ℝ)).2 (h.hB j)) ht.1
    ht.2 s.1

/-- The same for the last leg. -/
structure FarBound (r : RowFunctions (n := n)) (G : ℝ → Fin n → ℝ) where
  g : Fin n → ℕ
  β : Fin n → ℚ
  c : Fin r.N → Fin n → ℚ
  one : 1 ≤ r.D.x r.D.K
  hS : ∀ j i, r.S j i = C (c j i)
  hF : ∀ t : ℝ, r.D.x r.D.K < t → ∀ i, |G t i| ≤ β i * t ^ g i
  hA : ∀ j i, c j i ≠ 0 → (g i : ℤ) ≤ r.D.as.getD j 0
  hB : ∀ j : Fin r.N, ∑ i, |c j i| * β i ≤ r.D.b r.D.K j

/-- The functions of a row satisfy the bounds of all legs. -/
theorem bounded_of_legBounds {r : RowFunctions (n := n)} (h : ∀ k < r.D.K, LegBound r G k)
    (h' : FarBound r G) :
    (r.D.row r.N).Bounded (r.ordValueAt G) := by
  intro k hk t ht s
  rcases (show k ≤ r.D.K from hk).lt_or_eq with h1 | rfl
  · rw [RowData.bound, ite_eq_left (show k < (r.D.row r.N).K from h1), mul_one]
    exact (h k h1).bound h1 t ht s
  · rw [RowData.leg, ite_eq_right (show ¬ r.D.K < (r.D.row r.N).K from lt_irrefl _)] at ht
    rw [RowData.bound, ite_eq_right (show ¬ r.D.K < (r.D.row r.N).K from lt_irrefl _)]
    exact r.abs_valueAt_le_far h'.one h'.hS h'.hF h'.hA (fun j =>
        (Rat.cast_le (K := ℝ)).2 (h'.hB j)) ht s.1

/-! ### The sizes at the two ends -/

/-- A bound with a smaller power of `t` near `0`. -/
theorem eventually_rpow_le_rpow {p q : ℝ} (h : p ≤ q) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ q ≤ t ^ p := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le h

/-- A polynomial with the factor `X ^ g` near `0`. -/
theorem exists_abs_aeval_le_rpow {p s : ℚ[X]} {g : ℕ} (h : p = X ^ g * s) : ∃ K, 0 ≤ K ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |aeval t p| ≤ K * t ^ (g : ℝ) := by
  refine ⟨|aeval (0 : ℝ) s| + 1, by positivity, ?_⟩
  have h1 : Tendsto (fun t : ℝ => |aeval t s|) (𝓝[>] 0) (𝓝 |aeval (0 : ℝ) s|) :=
    ((s.continuous_aeval.tendsto 0).abs).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually_le_const (lt_add_one _), self_mem_nhdsWithin] with t h2 h3
  have h3 : 0 < t := h3
  rw [h, map_mul, map_pow, aeval_X, abs_mul, abs_of_pos (pow_pos h3 g), Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (pow_pos h3 g).le

/-- **The size of a function of the row at `t = 0`**. The function `i`
of the path is `if c i then F i 0 else 0` up to `t ^ (p i / 16)`. -/
theorem RowFunctions.size_atZero (r : RowFunctions (n := n)) {c : Fin n → Bool} {p : Fin n → ℤ}
    (hF : ∀ i, ∃ K, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |G t i - if c i then G 0 i else 0| ≤ K * t ^ ((p i : ℝ) / 16))
    {R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q) {j : Fin r.N} {con : Bool} {P : ℤ} {g : Fin n → ℕ}
    {S' : Fin n → ℚ[X]} (hS : ∀ i, r.S j i = X ^ g i * S' i)
    (h1 : ∀ i, r.S j i ≠ 0 → P ≤ p i + 16 * g i) (h2 : P ≤ 16)
    (h3 : ∀ i, (r.S j i).coeff 0 ≠ 0 → c i = con) :
    (Size.bd P 16).Holds (fun z => r.valueAt G ((((0 : ℕ) : ℝ) + R * z) / Q) j -
      if con then ∑ i, ((r.S j i).coeff 0 : ℝ) * G 0 i else 0) 0 := by
  have key (i : Fin n) : ∃ K, ∀ᶠ t in 𝓝[>] (0 : ℝ), |aeval t (r.S j i) * G t i -
      if con then ((r.S j i).coeff 0 : ℝ) * G 0 i else 0| ≤ K * t ^ ((P : ℝ) / 16) := by
    by_cases h0 : r.S j i = 0
    · exact ⟨0, .of_forall fun t => by simp [h0]⟩
    obtain ⟨K, hK⟩ := hF i
    obtain ⟨K₁, hK₁, h4⟩ := exists_abs_aeval_le_rpow (hS i)
    obtain ⟨K₂, hK₂, h5⟩ := exists_abs_aeval_le_rpow (p := r.S j i - C ((r.S j i).coeff 0)) (g := 1)
      (s := (r.S j i).divX) (by
        rw [pow_one]
        nth_rewrite 1 [← X_mul_divX_add (r.S j i)]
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
    have e1 : aeval t (r.S j i) * G t i - (if con then ((r.S j i).coeff 0 : ℝ) * G 0 i else 0) =
        aeval t (r.S j i) * (G t i - if c i then G 0 i else 0) +
          aeval t (r.S j i - C ((r.S j i).coeff 0)) * if c i then G 0 i else 0 := by
      have e2 : ((r.S j i).coeff 0 : ℝ) * (if c i then G 0 i else 0) =
          if con then ((r.S j i).coeff 0 : ℝ) * G 0 i else 0 := by
        by_cases h8 : (r.S j i).coeff 0 = 0
        · simp [h8]
        · rw [h3 i h8]; split_ifs <;> simp
      rw [← e2, map_sub, aeval_C]
      change _ = _ + (_ - (((r.S j i).coeff 0 : ℚ) : ℝ)) * _
      ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    refine add_le_add ?_ ?_
    · calc |aeval t (r.S j i)| * |G t i - if c i then G 0 i else 0|
          ≤ (K₁ * t ^ (g i : ℝ)) * (|K| * t ^ ((p i : ℝ) / 16)) :=
            mul_le_mul a2 (a1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
              (abs_nonneg _) (by positivity)
        _ = K₁ * |K| * t ^ ((p i : ℝ) / 16 + g i) := by rw [Real.rpow_add a6]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a4 (by positivity)
    · calc |aeval t (r.S j i - C ((r.S j i).coeff 0))| * |if c i then G 0 i else 0|
          ≤ (K₂ * t ^ (((1 : ℕ) : ℝ))) * |if c i then G 0 i else 0| :=
            mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
        _ ≤ (K₂ * t ^ ((P : ℝ) / 16)) * |if c i then G 0 i else 0| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a5 hK₂) (abs_nonneg _)
        _ = _ := by ring
  choose K hK using key
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |r.valueAt G t j -
      if con then ∑ i, ((r.S j i).coeff 0 : ℝ) * G 0 i else 0| ≤
        (∑ i, K i) * t ^ ((P : ℝ) / 16) := by
    filter_upwards [eventually_all.2 hK] with t ht
    have e1 : r.valueAt G t j - (if con then ∑ i, ((r.S j i).coeff 0 : ℝ) * G 0 i else 0) =
        ∑ i, (aeval t (r.S j i) * G t i -
          if con then ((r.S j i).coeff 0 : ℝ) * G 0 i else 0) := by
      rw [sum_sub_distrib]
      congr 1
      split_ifs <;> simp
    rw [e1, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ht i)
  exact Size.holds_fin (C := 0) (g := fun t => r.valueAt G t j -
    if con then ∑ i, ((r.S j i).coeff 0 : ℝ) * G 0 i else 0) (by norm_num) hR hQ
    ⟨∑ i, K i, by simpa using h4⟩ 0

/-- **The size of a function of the row at infinity**, for entries of
`S` that are numbers. The function `i` of the path is `v i` up to `t ^ (-q i / 16)`. -/
theorem RowFunctions.size_atInfinity (r : RowFunctions (n := n)) {v : Fin n → ℝ} {q : Fin n → ℤ}
    (hF : ∀ i, ∃ K, ∀ᶠ t in atTop, |G t i - v i| ≤ K * t ^ (-((q i : ℝ) / 16)))
    {R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q) {j : Fin r.N} {con : Bool} {P : ℤ} {c : Fin n → ℚ}
    (hS : ∀ i, r.S j i = C (c i)) (h1 : ∀ i, c i ≠ 0 → P ≤ q i)
    (h3 : con = false → ∀ i, c i ≠ 0 → v i = 0) :
    (Size.bd P 16).Holds (fun z => r.valueAt G (Q / (R * z)) j -
      if con then ∑ i, (c i : ℝ) * v i else 0) 0 := by
  choose K hK using hF
  refine Size.holds_far (g := fun t => r.valueAt G t j - if con then ∑ i, (c i : ℝ) * v i else 0)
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
  have e1 : r.valueAt G t j - (if con then ∑ i, (c i : ℝ) * v i else 0) =
      ∑ i, (c i : ℝ) * (G t i - v i) := by
    have e2 : r.valueAt G t j = ∑ i, aeval t (r.S j i) * G t i := rfl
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

end QED.FourLoop.Passage
