/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.CentreProof
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-!
# Meromorphic solutions near a singular point as combinations of approximate solutions

The system is `z Y' = H z Y` near `z = 0` with a matrix `H` that is analytic at `0`, and `H 0` has
no eigenvalue at an integer different from zero.

* `centre_order`: the theorem `centre` in this form.
* `centre_analytic`: a meromorphic solution agrees near `0` with a function `Y` that is analytic at
  `0`, and `H 0 (Y 0) = 0`.
* `centre_span`: let `P₀` and `P c` be approximate solutions with errors of the order `m`, and let
  the vectors `P c 0` span the kernel of `H 0`. A meromorphic solution is `P₀` plus a combination
  of the `P c`, up to the order `m`. The solutions with exponents that are no integers do not
  occur, because the solution is meromorphic.
* `isUnit_of_factors`: the condition for `H 0` from an identity `R ^ a (2 R + s) ^ b = 0` with an
  odd number `s`.
-/

@[expose] public section

open Filter Topology Matrix Asymptotics

namespace QED.Quadrature

variable {n : ℕ} {H : ℂ → Matrix (Fin n) (Fin n) ℂ} {m : ℕ}

/-- The error of `D` in the equation `z D' = H z D`. -/
noncomputable def centreRes (H : ℂ → Matrix (Fin n) (Fin n) ℂ) (D : ℂ → Fin n → ℂ) (z : ℂ) :
    Fin n → ℂ := z • deriv D z - H z *ᵥ D z

theorem centreRes_sub {D E : ℂ → Fin n → ℂ} {z : ℂ} (hD : DifferentiableAt ℂ D z)
    (hE : DifferentiableAt ℂ E z) :
    centreRes H (fun z => D z - E z) z = centreRes H D z - centreRes H E z := by
  rw [centreRes, centreRes, centreRes, deriv_fun_sub hD hE, mulVec_sub, smul_sub]
  abel

theorem centreRes_sum {q : ℕ} (a : Fin q → ℂ) {P : Fin q → ℂ → Fin n → ℂ} {z : ℂ}
    (hP : ∀ c, DifferentiableAt ℂ (P c) z) :
    centreRes H (fun z => ∑ c, a c • P c z) z = ∑ c, a c • centreRes H (P c) z := by
  have h1 : deriv (fun z => ∑ c, a c • P c z) z = ∑ c, a c • deriv (P c) z :=
    (HasDerivAt.fun_sum fun c _ => (hP c).hasDerivAt.const_smul (a c)).deriv
  rw [centreRes, h1, mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [centreRes, mulVec_smul, smul_sub, smul_comm]

/-- **The order of a meromorphic approximate solution.** -/
theorem centre_order (hm : 1 ≤ m) (hH : ∀ i j, AnalyticAt ℂ (fun z => H z i j) 0)
    {D : ℂ → Fin n → ℂ} (hD : ∀ i, MeromorphicAt (fun z => D z i) 0)
    (hr : centreRes H D =O[𝓝[≠] 0] fun z => z ^ m)
    (hR : ∀ j : ℤ, j ≠ 0 → j < m → IsUnit ((j : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H 0).det) :
    ∃ y, H 0 *ᵥ y = 0 ∧ Tendsto D (𝓝[≠] 0) (𝓝 y) ∧ (y = 0 → D =O[𝓝[≠] 0] fun z => z ^ m) := by
  let B : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => .of fun i j => dslope (fun z => H z i j) 0 z
  have hB (i j) : AnalyticAt ℂ (fun z => B z i j) 0 := by
    obtain ⟨p, hp⟩ := hH i j
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  refine centre hm hB hD (hr.congr_left fun z => ?_) hR
  have h1 : H z = H 0 + z • B z := by
    ext i j
    have h2 := sub_smul_dslope (fun z => H z i j) 0 z
    rw [sub_zero] at h2
    simp only [Matrix.add_apply, Matrix.smul_apply, B, Matrix.of_apply]
    rw [h2]; ring
  rw [centreRes, h1, add_mulVec, smul_mulVec]

/-- **A meromorphic solution is analytic** at the singular point after a change of its value
there. -/
theorem centre_analytic (hH : ∀ i j, AnalyticAt ℂ (fun z => H z i j) 0)
    {D : ℂ → Fin n → ℂ} (hD : ∀ i, MeromorphicAt (fun z => D z i) 0)
    (hr : ∀ᶠ z in 𝓝[≠] 0, centreRes H D z = 0)
    (hR : ∀ j : ℤ, j ≠ 0 → IsUnit ((j : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H 0).det) :
    ∃ Y : ℂ → Fin n → ℂ, AnalyticAt ℂ Y 0 ∧ (∀ᶠ z in 𝓝[≠] 0, Y z = D z) ∧ H 0 *ᵥ Y 0 = 0 := by
  obtain ⟨y, h1, h2, -⟩ := centre_order (m := 1) le_rfl hH hD
    ((isBigO_zero _ _).congr' (hr.mono fun z hz => hz.symm) EventuallyEq.rfl) fun j hj _ => hR j hj
  have hM := meromorphicAt_vec hD
  have h3 := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hM).1 ⟨y, h2⟩
  have key : ∃ Y : ℂ → Fin n → ℂ, AnalyticAt ℂ Y 0 ∧ ∀ᶠ z in 𝓝[≠] 0, Y z = D z := by
    rcases h : meromorphicOrderAt D 0 with _ | k
    · exact ⟨fun _ => 0, analyticAt_const,
        (meromorphicOrderAt_eq_top_iff.1 h).mono fun z hz => hz.symm⟩
    · obtain ⟨g, hg, -, he⟩ := (meromorphicOrderAt_eq_int_iff hM).1 h
      rw [h] at h3
      obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le (WithTop.coe_nonneg.1 h3)
      refine ⟨fun z => z ^ l • g z, (analyticAt_id.pow l).smul hg, he.mono fun z hz => ?_⟩
      rw [hz, sub_zero, zpow_natCast]
  obtain ⟨Y, hY, he⟩ := key
  refine ⟨Y, hY, he, ?_⟩
  rw [tendsto_nhds_unique (hY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h2.congr' (he.mono fun z hz => hz.symm)), h1]

/-- **A meromorphic solution as a combination of approximate solutions.** The coefficients are
given by the limit `y` of the solution. -/
theorem centre_span {q : ℕ} (hm : 1 ≤ m) (hH : ∀ i j, AnalyticAt ℂ (fun z => H z i j) 0)
    (hR : ∀ j : ℤ, j ≠ 0 → j < m → IsUnit ((j : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H 0).det)
    {D P₀ : ℂ → Fin n → ℂ} {P : Fin q → ℂ → Fin n → ℂ}
    (hD : ∀ i, MeromorphicAt (fun z => D z i) 0) (hr : centreRes H D =O[𝓝[≠] 0] fun z => z ^ m)
    (h₀ : AnalyticAt ℂ P₀ 0) (hr₀ : centreRes H P₀ =O[𝓝[≠] 0] fun z => z ^ m)
    (hP : ∀ c, AnalyticAt ℂ (P c) 0) (hrP : ∀ c, centreRes H (P c) =O[𝓝[≠] 0] fun z => z ^ m)
    {U : Matrix (Fin q) (Fin n) ℂ}
    (hU : ∀ v, H 0 *ᵥ v = 0 → v = ∑ c, (U *ᵥ v) c • P c 0) :
    ∃ y, Tendsto D (𝓝[≠] 0) (𝓝 y) ∧
      (fun z => D z - P₀ z - ∑ c, (U *ᵥ (y - P₀ 0)) c • P c z) =O[𝓝[≠] 0] fun z => z ^ m := by
  obtain ⟨y, h1, h2, -⟩ := centre_order hm hH hD hr hR
  have hl {f : ℂ → Fin n → ℂ} (h : AnalyticAt ℂ f 0) : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) :=
    h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmer {f : ℂ → Fin n → ℂ} (h : AnalyticAt ℂ f 0) (i) : MeromorphicAt (fun z => f z i) 0 :=
    ((analyticAt_pi_iff.1 h) i).meromorphicAt
  have h3 : H 0 *ᵥ P₀ 0 = 0 := by
    obtain ⟨y', h4, h5, -⟩ := centre_order hm hH (hmer h₀) hr₀ hR
    rwa [tendsto_nhds_unique (hl h₀) h5]
  set a := U *ᵥ (y - P₀ 0) with ha
  have hSa : AnalyticAt ℂ (fun z => ∑ c, a c • P c z) 0 :=
    Finset.analyticAt_fun_sum _ fun c _ => (hP c).fun_const_smul
  have hd {f : ℂ → Fin n → ℂ} (h : AnalyticAt ℂ f 0) : ∀ᶠ z in 𝓝[≠] 0, DifferentiableAt ℂ f z :=
    (h.eventually_analyticAt.mono fun z hz => hz.differentiableAt).filter_mono nhdsWithin_le_nhds
  have hres : centreRes H (fun z => D z - P₀ z - ∑ c, a c • P c z) =O[𝓝[≠] 0] fun z => z ^ m := by
    have h5 : (fun z => centreRes H D z - centreRes H P₀ z - ∑ c, a c • centreRes H (P c) z)
        =O[𝓝[≠] 0] fun z => z ^ m :=
      (hr.sub hr₀).sub (IsBigO.fun_sum fun c _ => (hrP c).const_smul_left (a c))
    refine h5.congr' ?_ EventuallyEq.rfl
    filter_upwards [(meromorphicAt_vec hD).eventually_analyticAt, hd h₀, hd hSa,
      (eventually_all (ι := Fin q)).2 fun c => hd (hP c)] with z e1 e2 e3 e4
    rw [centreRes_sub (e1.differentiableAt.fun_sub e2) e3, centreRes_sub e1.differentiableAt e2,
      centreRes_sum a e4]
  obtain ⟨y', -, h6, h7⟩ := centre_order hm hH
    (fun i => ((hD i).sub (hmer h₀ i)).sub (hmer hSa i)) hres hR
  refine ⟨y, h2, h7 ?_⟩
  have h8 : Tendsto (fun z => D z - P₀ z - ∑ c, a c • P c z) (𝓝[≠] 0)
      (𝓝 (y - P₀ 0 - ∑ c, a c • P c 0)) := (h2.sub (hl h₀)).sub (hl hSa)
  refine (tendsto_nhds_unique h6 h8).trans ?_
  rw [ha, ← hU (y - P₀ 0) (by rw [mulVec_sub, h1, h3, sub_zero]), sub_self]

/-! ### One function -/

/-- **The order of a meromorphic approximate solution of one equation** `z D' = h z D`. -/
theorem centre_scalar (hm : 1 ≤ m) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) {D : ℂ → ℂ}
    (hD : MeromorphicAt D 0) (hr : (fun z => z * deriv D z - h z * D z) =O[𝓝[≠] 0] fun z => z ^ m)
    (hR : ∀ j : ℤ, j ≠ 0 → j < m → (j : ℂ) ≠ h 0) :
    ∃ y, h 0 * y = 0 ∧ Tendsto D (𝓝[≠] 0) (𝓝 y) ∧ (y = 0 → D =O[𝓝[≠] 0] fun z => z ^ m) := by
  have h1 : centreRes (n := 1) (fun z => .of fun _ _ => h z) (fun z _ => D z) =O[𝓝[≠] 0]
      fun z => z ^ m := by
    refine isBigO_pi.2 fun _ => ?_
    refine hr.congr' ?_ EventuallyEq.rfl
    filter_upwards [hD.eventually_analyticAt] with z hz
    have h2 : deriv (fun z (_ : Fin 1) => D z) z = fun _ => deriv D z :=
      (hasDerivAt_pi.2 fun _ => hz.differentiableAt.hasDerivAt).deriv
    rw [centreRes, h2]
    simp [mulVec, dotProduct]
  obtain ⟨y, h2, h3, h4⟩ := centre_order (n := 1) hm (fun _ _ => hh) (fun _ => hD) h1
    fun j hj hjm => by
      rw [det_unique]
      change IsUnit ((j : ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ) default default - h 0)
      rw [one_apply_eq, mul_one]
      exact (sub_ne_zero.2 (hR j hj hjm)).isUnit
  refine ⟨y 0, by simpa [mulVec, dotProduct] using congrFun h2 0, (tendsto_pi_nhds.1 h3) 0,
    fun h5 => ?_⟩
  exact isBigO_pi.1 (h4 (funext fun i => by rw [Subsingleton.elim i 0, h5]; rfl)) 0

/-! ### The eigenvalues of the residue -/

/-- **The condition for the residue**: if `R ^ a (2 R + s) ^ b = 0` with an odd number `s`, the
matrix `j - R` is invertible for each integer `j ≠ 0`. -/
theorem isUnit_of_factors {R : Matrix (Fin n) (Fin n) ℂ} {a b : ℕ} {s : ℤ} (hs : Odd s)
    (h : (2 * R + (s : Matrix (Fin n) (Fin n) ℂ)) ^ b * R ^ a = 0) {j : ℤ} (hj : j ≠ 0) :
    IsUnit ((j : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - R).det := by
  open Polynomial in
  let p : ℂ[X] := (C 2 * X + C (s : ℂ)) ^ b * X ^ a
  have h1 : aeval R p = 0 := by
    simp only [p, map_mul, map_pow, map_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
    rw [← h]
    congr 3
    · rw [smul_mul_assoc, one_mul, two_smul, two_mul]
    · ext i k; simp [Matrix.one_apply, Matrix.intCast_apply]
  have h2 : p.eval (j : ℂ) ≠ 0 := by
    simp only [p, eval_mul, eval_pow, eval_add, eval_C, eval_X]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (Int.cast_ne_zero.2 hj))
    have h3 : 2 * j + s ≠ 0 := by obtain ⟨t, rfl⟩ := hs; omega
    exact_mod_cast h3
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (a := (j : ℂ)) (p := p)
  have h3 := congrArg (aeval R) hu
  rw [map_sub, h1, map_mul, map_sub, aeval_X, aeval_C, aeval_C, zero_sub,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h3
  have h4 : ((j : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - R) *
      ((p.eval (j : ℂ))⁻¹ • aeval R u) = 1 := by
    rw [mul_smul_comm, ← neg_sub R, neg_mul, ← h3, neg_neg, smul_smul, inv_mul_cancel₀ h2, one_smul]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ h4)

end QED.Quadrature
end
