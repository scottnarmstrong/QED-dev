/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ObservablePoly
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The independence of the derivatives of one component, by a check modulo a small number

A linear system `F' = A F` with `N` functions and a rational matrix `A = M / E` near an integer
`r`, where `M` and `E` are polynomials with integer coefficients in `x = s - r`. The derivative
number `k` of the component `i₀` is the row `rowP k / E ^ k` applied to `F`. If the values of the
first `N` rows at `s = r` form a matrix which has an inverse modulo `p`, the rows are independent
over the real numbers.

* `Rows`: the finite checks. All are equalities of numbers modulo `p`, for `decide +kernel`.
* `Rows.det_valAt`: so the determinant of the rows is not zero at `r`.
* `exists_rows`: near each point where the determinant is not zero, the rows are continuous and
  satisfy the equations of the derivatives, and they are independent at the point.
* `Rows.exists_mem`: the determinant is a polynomial, so it is not zero at some point of each open
  set. One check at one point `r` is enough for all intervals between the singular points.
-/

@[expose] public section

open Polynomial Filter Topology
open QED.FourLoop.QuenchedLoop.Num.Red.Indep (cp cp_succ cp_zero cp_one)
namespace QED.Quadrature.ObservableMod
noncomputable section

variable {N : ℕ}

/-- The reduction of an integer polynomial modulo `p`. -/
def redZ (p : ℕ) : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom (ZMod p))

/-- The value at `s` of a polynomial in `x = s - r`. -/
def valAt (r : ℤ) (s : ℝ) : ℤ[X] →+* ℝ := (aeval (s - r) : ℤ[X] →ₐ[ℤ] ℝ).toRingHom

theorem valAt_X (r : ℤ) (s : ℝ) : valAt r s X = s - r := aeval_X _

theorem valAt_C (r : ℤ) (s : ℝ) (c : ℤ) : valAt r s (C c) = c := by simp [valAt]

theorem valAt_self (r : ℤ) (P : ℤ[X]) : valAt r r P = (P.coeff 0 : ℤ) := by
  change aeval ((r : ℝ) - r) P = _
  rw [sub_self, ← coeff_zero_eq_aeval_zero']
  simp

/-- **The rows of the derivatives** of the component `i₀`, times powers of `E`. -/
def rowP (E : ℤ[X]) (M : Fin N → Fin N → ℤ[X]) (i₀ : Fin N) : ℕ → Fin N → ℤ[X]
  | 0 => Pi.single i₀ 1
  | k + 1 => fun j => E * derivative (rowP E M i₀ k j) - k * derivative E * rowP E M i₀ k j +
      ∑ i, rowP E M i₀ k i * M i j

theorem hasDerivAt_valAt (r : ℤ) (P : ℤ[X]) (s : ℝ) :
    HasDerivAt (fun s => valAt r s P) (valAt r s (derivative P)) s := by
  have h := (P.hasDerivAt_aeval (s - r)).comp s ((hasDerivAt_id s).sub_const (r : ℝ))
  rw [mul_one] at h
  exact h

theorem hasDerivAt_quot (r : ℤ) (P E : ℤ[X]) (k : ℕ) {s : ℝ} (h₀ : valAt r s E ≠ 0) :
    HasDerivAt (fun s => valAt r s P / valAt r s E ^ k)
      (valAt r s (E * derivative P - k * derivative E * P) / valAt r s E ^ (k + 1)) s := by
  have h := (hasDerivAt_valAt r P s).fun_div ((hasDerivAt_valAt r E s).fun_pow k)
    (pow_ne_zero k h₀)
  refine h.congr_deriv ?_
  simp only [map_sub, map_mul, map_natCast]
  rcases k with _ | k
  · simp; field_simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

/-- **The finite checks**: `eN` and the columns `tab` are the polynomials `E` and `M` modulo `p`,
with one coefficient in each byte; `rows` are the rows of the derivatives, the row `k` with
`N - k` coefficients; `inv` has the columns of the inverse of the matrix of their values. `B` is the
base of the products. -/
structure Rows (N p : ℕ) (E : ℤ[X]) (M : Fin N → Fin N → ℤ[X]) (i₀ : Fin N) (B q eN : ℕ)
    (tab rows inv : List (List ℕ)) : Prop where
  one_lt : 1 < p
  den : redZ p E = red p (cp (q + 1) eN)
  mat : ∀ i j, redZ p (M i j) = red p (cp (q + 1) ((tab.getD j []).getD i 0))
  first : ∀ j : Fin N, (rows.getD 0 []).getD j 0 = if j = i₀ then 1 else 0
  step : ∀ k, k + 1 < N →
    stepTest N p B q (N - 1 - k) k eN tab (rows.getD k []) (rows.getD (k + 1) []) = true
  inverse : ∀ k l : Fin N, (∑ j : Fin N, (rows.getD k []).getD j 0 % 256 *
    (inv.getD l []).getD j 0) % p = if k = l then 1 else 0

variable {p : ℕ} {E : ℤ[X]} {M : Fin N → Fin N → ℤ[X]} {i₀ : Fin N} {B q eN : ℕ}
  {tab rows inv : List (List ℕ)}

theorem Rows.rep (H : Rows N p E M i₀ B q eN tab rows inv) : ∀ k < N, ∀ j : Fin N,
    Rep p (N - k) ((rows.getD k []).getD j 0) (redZ p (rowP E M i₀ k j)) := by
  intro k
  induction k with
  | zero =>
    intro hN j
    have : redZ p (rowP E M i₀ 0 j) - red p (cp N ((rows.getD 0 []).getD j 0)) = 0 := by
      rw [H.first]
      change redZ p ((Pi.single i₀ 1 : Fin N → ℤ[X]) j) - _ = 0
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rcases eq_or_ne j i₀ with rfl | h
      · rw [ite_eq_left rfl, cp_one]; simp
      · rw [ite_eq_right h, cp_zero]; simp [h]
    rw [Rep, Nat.sub_zero, this]
    exact dvd_zero _
  | succ k ih =>
    intro hk j
    have e : N - k = N - 1 - k + 1 := by omega
    have := step_sound (H.step k hk) H.den H.mat (P := fun j => redZ p (rowP E M i₀ k j))
      (fun j => by rw [← e]; exact ih (by omega) j) j
    rw [show N - (k + 1) = N - 1 - k by omega, rowP]
    simp only [map_add, map_sub, map_mul, map_sum, map_natCast]
    have d (P : ℤ[X]) : redZ p (derivative P) = derivative (redZ p P) := (derivative_map _ _).symm
    rw [d, d]
    exact this

/-- The matrix of the values at the point is invertible. -/
theorem Rows.det_ne (H : Rows N p E M i₀ B q eN tab rows inv) :
    (Matrix.of fun (k j : Fin N) => (rowP E M i₀ k j).coeff 0).det ≠ 0 := by
  have : Fact (1 < p) := ⟨H.one_lt⟩
  intro h
  set V : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun k j => (rowP E M i₀ k j).coeff 0 with hV
  have hv (k j : Fin N) :
      (V k j : ZMod p) = (((rows.getD k []).getD j 0 % 256 : ℕ) : ZMod p) := by
    have h := X_pow_dvd_iff.mp (H.rep k k.2 j) 0 (by omega)
    rw [coeff_sub, sub_eq_zero] at h
    have e : N - (k : ℕ) = N - 1 - k + 1 := by omega
    rw [e, cp_succ] at h
    simpa [redZ, red, hV] using h
  set W : Matrix (Fin N) (Fin N) (ZMod p) :=
    Matrix.of fun j l => (((inv.getD l []).getD j 0 : ℕ) : ZMod p) with hW
  have e : V.map (Int.castRingHom (ZMod p)) * W = 1 := by
    ext k l
    have h₂ := congrArg (Nat.cast (R := ZMod p)) (H.inverse k l)
    rw [ZMod.natCast_mod] at h₂
    push_cast at h₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.map_apply, eq_intCast, hv, hW, Matrix.of_apply]
    exact h₂
  have h₁ := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero,
    zero_mul] at h₁
  exact zero_ne_one h₁

/-- The polynomials of the first `N` rows. -/
def rowMat (E : ℤ[X]) (M : Fin N → Fin N → ℤ[X]) (i₀ : Fin N) : Matrix (Fin N) (Fin N) ℤ[X] :=
  Matrix.of fun k j => rowP E M i₀ k j

/-- **The checks give the independence at the point `r`.** -/
theorem Rows.det_valAt (H : Rows N p E M i₀ B q eN tab rows inv) (r : ℤ) :
    valAt r r (rowMat E M i₀).det ≠ 0 := by
  rw [valAt_self]
  have h := H.det_ne
  have e : (Matrix.of fun (k j : Fin N) => (rowP E M i₀ k j).coeff 0) =
      constantCoeff.mapMatrix (rowMat E M i₀) := rfl
  rw [e, ← RingHom.map_det] at h
  exact_mod_cast h

/-- The points where a polynomial is zero are finitely many. So the independence at one point `r`
gives points of independence in each open set of the line. -/
theorem exists_valAt_ne (r : ℤ) {P : ℤ[X]} (hP : P ≠ 0) {U : Set ℝ} (hU : IsOpen U)
    (h : U.Nonempty) : ∃ s ∈ U, valAt r s P ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  have hP' : P.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℝ))).2 hP
  have hf : {s : ℝ | valAt r s P = 0}.Finite := by
    have h1 : ((P.map (Int.castRingHom ℝ)).roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    refine (h1.image fun y : ℝ => y + r).subset fun s hs => ⟨s - r, ?_, sub_add_cancel _ _⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP', IsRoot, eval_map]
    exact hs
  have h1 : (U \ {s : ℝ | valAt r s P = 0}).Infinite :=
    (infinite_of_mem_nhds x (hU.mem_nhds hx)).sdiff hf
  obtain ⟨s, hs⟩ := h1.nonempty
  exact ⟨s, hs.1, hs.2⟩

/-- **The rows of the derivatives** near a point `s₀` where the matrix is `M / E` and the
determinant of the first `N` rows is not zero. -/
theorem exists_rows {r : ℤ} {s₀ : ℝ} {A : ℝ → Fin N → Fin N → ℝ} (h₀ : valAt r s₀ E ≠ 0)
    (hdet : valAt r s₀ (rowMat E M i₀).det ≠ 0)
    (hA : ∀ᶠ s : ℝ in 𝓝 s₀, ∀ i j, valAt r s E * A s i j = valAt r s (M i j)) :
    ∃ c : ℕ → ℝ → Fin N → ℝ, (∀ s, c 0 s = Pi.single i₀ 1) ∧
      (∀ k, ∀ᶠ s in 𝓝 s₀,
        HasDerivAt (c k) (fun j => c (k + 1) s j - ∑ i, c k s i * A s i j) s) ∧
      (∀ k, ∀ᶠ s in 𝓝 s₀, ContinuousAt (c k) s) ∧
      LinearIndependent ℝ (fun k : Fin N => c k s₀) := by
  have hne : ∀ᶠ s : ℝ in 𝓝 s₀, valAt r s E ≠ 0 :=
    (hasDerivAt_valAt r E s₀).continuousAt.eventually_ne h₀
  have hd (k : ℕ) : ∀ᶠ s in 𝓝 s₀,
      HasDerivAt (fun s (j : Fin N) => valAt r s (rowP E M i₀ k j) / valAt r s E ^ k)
        (fun j => valAt r s (rowP E M i₀ (k + 1) j) / valAt r s E ^ (k + 1) -
          ∑ i, valAt r s (rowP E M i₀ k i) / valAt r s E ^ k * A s i j) s := by
    filter_upwards [hne, hA] with s h1 h2
    refine hasDerivAt_pi.mpr fun j => (hasDerivAt_quot r _ E k h1).congr_deriv ?_
    rw [rowP, map_add, add_div, map_sum, Finset.sum_div, add_sub_assoc, left_eq_add, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← h2, pow_succ]
    field_simp
  refine ⟨_, fun s => ?_, hd, fun k => (hd k).mono fun s h => h.continuousAt, ?_⟩
  · funext j
    change valAt r s ((Pi.single i₀ 1 : Fin N → ℤ[X]) j) / _ = _
    rcases eq_or_ne j i₀ with rfl | h
    · simp
    · simp [h]
  · have e (k : Fin N) :
        (fun j => valAt r s₀ (rowP E M i₀ k j) / valAt r s₀ E ^ (k : ℕ)) =
        (Units.mk0 (valAt r s₀ E ^ (k : ℕ)) (pow_ne_zero _ h₀))⁻¹ •
          ((rowMat E M i₀).map (valAt r s₀)) k := by
      funext j
      rw [Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul,
        div_eq_inv_mul]
      rfl
    rw [show (fun k : Fin N => (fun s (j : Fin N) =>
      valAt r s (rowP E M i₀ k j) / valAt r s E ^ (k : ℕ)) s₀) = _ from funext e]
    refine LinearIndependent.units_smul ?_ _
    refine Matrix.linearIndependent_rows_of_det_ne_zero ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdet

/-- **Independent rows near each point.** If the checks hold at the integer `r`, each open set `U`
that is not empty contains a point where the rows are independent, as soon as the matrix is
`M / E` on `U`. -/
theorem Rows.exists_mem (H : Rows N p E M i₀ B q eN tab rows inv) (r : ℤ) (hE : E ≠ 0)
    {A : ℝ → Fin N → Fin N → ℝ} {U : Set ℝ} (hU : IsOpen U) (h : U.Nonempty)
    (hA : ∀ s ∈ U, ∀ i j, valAt r s E * A s i j = valAt r s (M i j)) :
    ∃ s₀ ∈ U, valAt r s₀ E ≠ 0 ∧ valAt r s₀ (rowMat E M i₀).det ≠ 0 ∧
      ∀ᶠ s : ℝ in 𝓝 s₀, ∀ i j, valAt r s E * A s i j = valAt r s (M i j) := by
  have h1 : (rowMat E M i₀).det ≠ 0 := fun h => H.det_valAt r (by rw [h, map_zero])
  obtain ⟨s, hs, h2⟩ := exists_valAt_ne r (mul_ne_zero hE h1) hU h
  rw [map_mul] at h2
  exact ⟨s, hs, left_ne_zero_of_mul h2, right_ne_zero_of_mul h2,
    (hU.mem_nhds hs) |> Filter.mem_of_superset <| fun s hs => hA s hs⟩

end
end QED.Quadrature.ObservableMod
end
