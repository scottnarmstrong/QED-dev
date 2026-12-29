/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.TablesFromRows

/-!
# The limits of the products as a matrix

The rows of the tables along the path are multiplied by a change of columns `V`. It is enough that
the products converge for `d → 4` and that the limit for the first `N` rows, a matrix of rational
functions of `z`, is invertible. The system of equations follows from identities between the limits,
which are polynomials in `z`.

* `HasMatrixLimits`: the limits, and the identities.
* `HasMatrixLimits.hasProducts`: these are the limits of the products in `PathTables`, whose limit
  for the first `N` rows is the identity, for another change of columns: `V` times the inverse of
  the limit. This one is not computed.
* `det_ne_zero_of_mod`: a matrix of polynomials has a determinant that is not zero, if at one
  integer it has an inverse modulo a number.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open Filter Topology Polynomial
open QED.Algebra.RowCert (Side)

/-- **The limits of the products of the rows `B` with the change of columns `V`.** The rows have the
numbers of `functionOrSlope`. The limit for the row `i` and the column `k` is `P i k / U i`. The
combination of the first `N` rows of `P` with the coefficients `M i j` is `c i` times the row of the
slope `i`, and `M i j` is the coefficient of the system of equations, up to denominators. -/
structure HasMatrixLimits (l : Filter ℝ) {n N : ℕ} (hn : n ≤ N) (F : Fin N → Side) (den : Fin n → ℕ)
    (e : Fin n → ℤ[X]) (m : Fin n → Fin n → ℤ[X]) (B : ℕ → Fin N → ℝ → ℝ → ℂ)
    (V : Fin N → Fin N → ℝ → ℝ → ℂ) (P : ℕ → Fin N → ℤ[X]) (U : ℕ → ℤ[X]) (c : Fin n → ℤ[X])
    (M : Fin n → Fin N → ℤ[X]) : Prop where
  /-- The limits of the products. -/
  prod : ∀ i < N + n, ∀ k, GenZ fun z => Tendsto (fun d => ∑ j, B i j d z * V j k d z) l
    (𝓝 ((P i k).aeval (z : ℂ) / (U i).aeval (z : ℂ)))
  /-- The denominators are not zero. -/
  denominator_ne : ∀ i < N + n, U i ≠ 0
  /-- The limit for the functions and the relations is invertible. -/
  det_ne : (Matrix.of fun i k : Fin N => P i k).det ≠ 0
  /-- The factors of the slopes are not zero. -/
  factor_ne : ∀ i, c i ≠ 0
  /-- A slope is a combination of the functions and the relations. -/
  system : ∀ i : Fin n, ∀ k, c i * P (N + i) k = ∑ j : Fin N, M i j * P j k
  /-- The coefficients of the functions are those of the system of equations. -/
  coefficient : ∀ i j : Fin n, M i (Fin.castLE hn j) * ((e i).comp (1 - X) * (den j : ℤ[X]) * U j) =
    -2 * X * (den i : ℤ[X]) * (m i j).comp (1 - X) * (c i * U (N + i))
  /-- The other functions do not occur, the relations can occur. -/
  relation : ∀ i, ∀ j : Fin N, n ≤ j → F j = [] ∨ M i j = 0

/-- The limits of the products, as matrices of numbers. -/
noncomputable def limitMatrix {N : ℕ} (P : ℕ → Fin N → ℤ[X]) (U : ℕ → ℤ[X]) (z : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i k => (P i k).aeval (z : ℂ) / (U i).aeval (z : ℂ)

/-- The limit matrix is invertible outside a finite set. -/
private theorem genZ_det_limitMatrix {N : ℕ} {P : ℕ → Fin N → ℤ[X]} {U : ℕ → ℤ[X]}
    (hU : ∀ i < N, U i ≠ 0) (h : (Matrix.of fun i k : Fin N => P i k).det ≠ 0) :
    GenZ fun z => (limitMatrix P U z).det ≠ 0 := by
  refine ((genZ_all fun i : Fin N => genZ_ne (hU i i.2)).and (genZ_ne h)).mono
    fun z _ _ ⟨h1, h2⟩ => ?_
  have h3 : limitMatrix P U z = Matrix.diagonal (fun i : Fin N => ((U i).aeval (z : ℂ))⁻¹) *
      (Matrix.of fun i k : Fin N => P i k).map (aeval (z : ℂ)) := by
    ext i k
    simp [limitMatrix, Matrix.diagonal_mul, div_eq_inv_mul]
  rw [h3, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (h1 i)) ?_
  rwa [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]

/-- **The products in `PathTables` from the limits as a matrix.** -/
theorem HasMatrixLimits.hasProducts {l : Filter ℝ} {n N : ℕ} {hn : n ≤ N} {F : Fin N → Side}
    {den : Fin n → ℕ} {e : Fin n → ℤ[X]} {m : Fin n → Fin n → ℤ[X]} {B : ℕ → Fin N → ℝ → ℝ → ℂ}
    {V : Fin N → Fin N → ℝ → ℝ → ℂ} {P : ℕ → Fin N → ℤ[X]} {U : ℕ → ℤ[X]} {c : Fin n → ℤ[X]}
    {M : Fin n → Fin N → ℤ[X]} (h : HasMatrixLimits l hn F den e m B V P U c M) :
    HasProducts l hn F den e m B
      (fun j k d z => ∑ k', V j k' d z * (limitMatrix P U z)⁻¹ k' k) fun _ => 1 := by
  -- the limit of a product with the new columns
  have h1 (i) (hi : i < N + n) (k : Fin N) : GenZ fun z =>
      Tendsto (fun d => ∑ j, B i j d z * ∑ k', V j k' d z * (limitMatrix P U z)⁻¹ k' k) l
        (𝓝 (∑ k', (P i k').aeval (z : ℂ) / (U i).aeval (z : ℂ) * (limitMatrix P U z)⁻¹ k' k)) :=
    (genZ_all fun k' => h.prod i hi k').mono fun z _ _ h2 => by
      refine (tendsto_finsetSum _ fun k' _ => (h2 k').mul_const _).congr fun d => ?_
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
  have h2 := genZ_det_limitMatrix (fun i hi => h.denominator_ne i (by omega)) h.det_ne
  -- the limit for a slope
  have h3 (i : Fin n) (k : Fin N) : GenZ fun z => (c i).aeval (z : ℂ) ≠ 0 ∧
      (U (N + i)).aeval (z : ℂ) ≠ 0 ∧ (∑ k', (P (N + i) k').aeval (z : ℂ) /
        (U (N + i)).aeval (z : ℂ) * (limitMatrix P U z)⁻¹ k' k) *
          ((c i).aeval (z : ℂ) * (U (N + i)).aeval (z : ℂ)) =
            (M i k).aeval (z : ℂ) * (U k).aeval (z : ℂ) := by
    refine ((h2.and (genZ_ne (h.factor_ne i))).and
      ((genZ_ne (h.denominator_ne (N + i) (by omega))).and
        (genZ_all fun j : Fin N => genZ_ne (h.denominator_ne j (by omega))))).mono
          fun z _ _ ⟨⟨h3, h4⟩, h5, h6⟩ => ⟨h4, h5, ?_⟩
    have h7 (k' : Fin N) : (c i).aeval (z : ℂ) * (P (N + i) k').aeval (z : ℂ) =
        ∑ j : Fin N, (M i j).aeval (z : ℂ) * (U j).aeval (z : ℂ) * limitMatrix P U z j k' := by
      rw [← map_mul, h.system, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, limitMatrix, Matrix.of_apply, mul_assoc, mul_div_cancel₀ _ (h6 j)]
    have h8 : ∑ k', (∑ j : Fin N, (M i j).aeval (z : ℂ) * (U j).aeval (z : ℂ) *
        limitMatrix P U z j k') * (limitMatrix P U z)⁻¹ k' k =
          (M i k).aeval (z : ℂ) * (U k).aeval (z : ℂ) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have h9 (j : Fin N) : ∑ k', (M i j).aeval (z : ℂ) * (U j).aeval (z : ℂ) *
          limitMatrix P U z j k' * (limitMatrix P U z)⁻¹ k' k =
            (M i j).aeval (z : ℂ) * (U j).aeval (z : ℂ) * if j = k then 1 else 0 := by
        rw [← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h3),
          Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ => mul_assoc _ _ _
      simp [h9]
    rw [← h8, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [← h7]
    field_simp
  refine ⟨fun _ => one_ne_zero, fun i k => ?_, fun i k => ?_, fun i k hk => ?_⟩
  · refine ((h1 i (by omega) k).and h2).mono fun z _ _ ⟨h4, h5⟩ => ?_
    convert h4 using 2
    rw [map_one, ← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h5),
      Matrix.mul_apply]
    rfl
  · refine ((h1 (N + i) (by omega) (Fin.castLE hn k)).and (h3 i (Fin.castLE hn k))).mono
      fun z _ _ ⟨h4, h5, h6, h7⟩ => ?_
    convert h4.const_mul ((den k : ℂ) * (e i).aeval (1 - z : ℂ)) using 2
    refine mul_right_cancel₀ (mul_ne_zero h5 h6) ?_
    have h8 := congrArg (aeval (z : ℂ)) (h.coefficient i k)
    simp only [map_mul, map_neg, map_natCast, map_ofNat, aeval_X, aeval_flip] at h8
    rw [Fin.val_castLE] at h7
    rw [map_one, mul_one]
    linear_combination -h8 - (den k : ℂ) * (e i).aeval (1 - z : ℂ) * h7
  · refine ((h1 (N + i) (by omega) k).and (h3 i k)).mono fun z _ _ ⟨h4, h5, h6, h7⟩ =>
      ⟨_, (h.relation i k hk).imp id fun h8 => ?_, h4⟩
    rw [h8, map_zero, zero_mul] at h7
    exact (mul_eq_zero.1 h7).resolve_right (mul_ne_zero h5 h6)

/-- **A determinant that is not zero.** At the integer `z₀` the matrix `P` has the inverse `X`
modulo `q`. -/
theorem det_ne_zero_of_mod {N : ℕ} {P : Matrix (Fin N) (Fin N) ℤ[X]} {z₀ : ℤ} {q : ℕ} (hq : q ≠ 1)
    {X : Matrix (Fin N) (Fin N) ℤ}
    (h : ∀ i k, ((∑ j, (P i j).eval z₀ * X j k : ℤ) : ZMod q) = if i = k then 1 else 0) :
    P.det ≠ 0 := by
  intro h1
  have := ZMod.nontrivial_iff.2 hq
  set φ : ℤ[X] →+* ZMod q := (Int.castRingHom (ZMod q)).comp (evalRingHom z₀)
  have h2 : φ.mapMatrix P * (Int.castRingHom (ZMod q)).mapMatrix X = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply, ← h i k]
    simp [φ]
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, ← RingHom.map_det, h1, map_zero, zero_mul, Matrix.det_one] at h3
  exact zero_ne_one h3

end QED.FourLoop.GroupV.Path

end
