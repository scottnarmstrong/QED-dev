/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndRowSound
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One row at a singular point where the solution is analytic

The system is `x U' = A(x) U`, with the matrix `A` of a `Cert`. The row is `x ^ (-h / 2) * q(x)`
with polynomials `q` with integer coefficients, divided by an integer, and a natural number `h`.
The test `Cert.singleTest` compares the coefficients of `2 x q' - h q + 2 q A`.

`Cert.Passed.single`: if the solution `U` agrees near `0` with functions that are analytic at `0`,
the row vanishes at `x = 1` up to an explicit error. The number `h` is odd, or `h = 0` and the row
vanishes at `x = 0`.
-/

@[expose] public section

open Polynomial Finset Filter Topology
open QED.Quadrature.ListPoly (ev)
open QED.Quadrature.Residual (test test_sound aeval_le)
open QED.Quadrature.ComplexPanel (Stair spoly slen width sval sslope sval_eq sslope_eq
  coeff_spoly_le coeff_sslope_le test_split stairVal stairVal_eq atR_apply)

namespace QED.Quadrature.EndRow

/-- The data of one row: the functions `q i / Δ`, where the coefficients of `q i` have the width
`a` and their number is at most `L`. The residual for the function `i` vanishes below the order
`μ` and has at most `num` other coefficients, which are at most `2 ^ e i`. -/
structure Single where
  /-- Twice the exponent of the row. -/
  h : ℕ
  a : ℕ
  L : ℕ
  /-- The width for the products. -/
  wd : ℕ
  Δ : ℕ
  μ : ℕ
  num : ℕ
  e : List ℕ
  q : List Stair

namespace Cert
variable (C : Cert) (R : Single)

/-- The value of the residual for the function `l`. -/
def singleVal (l : ℕ) (Ex : ℤ) (V : List ℤ) (cv : List (ℕ × ℤ)) : ℤ :=
  Int.add (Int.mul Ex (Int.sub (Int.mul 2 (sslope R.wd (R.q.getD l [])))
    (Int.mul (Int.ofNat R.h) (V.getD l 0)))) (Int.mul 2 (colSum V cv))

/-- The test of the residual for the function `l`. -/
def singleRes (l : ℕ) (Ex : ℤ) (V : List ℤ) : Bool :=
  let v := singleVal R l Ex V (C.colVal (Int.ofNat (Nat.pow 2 R.wd)) (C.col.getD l []))
  let e := R.e.getD l 0
  and (Nat.ble (Nat.add (Nat.mul (Nat.add (Nat.mul (norm1 C.E) (Nat.add (Nat.mul 2 R.L) R.h))
      (Nat.mul 2 (C.colSize (C.col.getD l [])))) (Nat.pow 2 R.a)) (Nat.pow 2 (Nat.add e 1)))
        (Nat.pow 2 R.wd))
    (test R.wd R.μ R.num e v.toNat (Int.neg v).toNat)

/-- **The test of one row**, with the error `2 ^ (-β)`. -/
def singleTest (β : ℕ) : Bool :=
  and (and (and (Nat.blt 0 R.Δ)
      (Nat.ble (Nat.add (Nat.add (Nat.mul 2 C.κ) R.h) 1) (Nat.mul 2 R.μ)))
    (and (Nat.beq R.e.length C.n)
      (Nat.ble (Nat.mul (Nat.mul R.num (errSum R.e C.wt)) (Nat.pow 2 β))
        (Nat.mul (Nat.mul R.Δ C.v) (Nat.pow 2 C.σ)))))
    (and (List.rec true (fun s _ ih => and (and (width R.a s) (Nat.ble (slen s) R.L)) ih) R.q)
      ((fun Ex V => allB C.n fun l => C.singleRes R l Ex V)
        (lval (Int.ofNat (Nat.pow 2 R.wd)) C.E) (R.q.map (sval R.wd))))

/-- The residual as a polynomial, times the common denominators. -/
noncomputable def singleP (l : ℕ) : ℤ[X] :=
  lpoly C.E * (Polynomial.C 2 * (X * derivative (spoly (R.q.getD l []))) -
    Polynomial.C (R.h : ℤ) * spoly (R.q.getD l [])) +
      Polynomial.C 2 * C.colP R.q (C.col.getD l [])

/-- The functions of the row. -/
noncomputable def sq (x : ℝ) (i : Fin C.n) : ℝ := aeval x (spoly (R.q.getD i [])) / R.Δ

/-- Their derivatives. -/
noncomputable def sq' (x : ℝ) (i : Fin C.n) : ℝ :=
  aeval x (derivative (spoly (R.q.getD i []))) / R.Δ

variable {C R} {s β : ℕ}

theorem singleInfo (h : C.singleTest R β = true) :
    0 < R.Δ ∧ 2 * C.κ + R.h + 1 ≤ 2 * R.μ ∧ R.e.length = C.n ∧
      R.num * errSum R.e C.wt * 2 ^ β ≤ R.Δ * C.v * 2 ^ C.σ ∧
      (∀ i, width R.a (R.q.getD i []) = true ∧ slen (R.q.getD i []) ≤ R.L) ∧
      ∀ l < C.n, C.singleRes R l (lval (2 ^ R.wd) C.E) (R.q.map (sval R.wd)) = true := by
  simp only [singleTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
  have hX : Int.ofNat (Nat.pow 2 R.wd) = 2 ^ R.wd := by
    rw [Int.ofNat_eq_natCast, Nat.pow_eq]; push_cast; rfl
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.eq_of_beq_eq_true h3,
    Nat.le_of_ble_eq_true h4, fun i => ?_, fun l hl => ?_⟩
  · rcases lt_or_ge i R.q.length with hi | hi
    · have h7 := all_getD (f := fun s : Stair => and (width R.a s) (Nat.ble (slen s) R.L))
        [] h5 i hi
      rw [Bool.and_eq_true] at h7
      exact ⟨h7.1, Nat.le_of_ble_eq_true h7.2⟩
    · rw [List.getD_eq_default _ _ hi]
      exact ⟨rfl, Nat.zero_le _⟩
  · have h7 := allB_get h6 l hl
    rwa [hX] at h7

/-- The coefficients of the residual. -/
theorem coeff_singleP (h : C.singleTest R β = true) {l : ℕ} (hl : l < C.n) (k : ℕ) :
    |(C.singleP R l).coeff k| ≤ 2 ^ R.e.getD l 0 ∧
      (k < R.μ ∨ R.μ + R.num ≤ k → (C.singleP R l).coeff k = 0) := by
  obtain ⟨-, -, -, -, h4, h5⟩ := singleInfo h
  have h6 := h5 l hl
  simp only [singleRes, Bool.and_eq_true] at h6
  have h7 : (norm1 C.E * (2 * R.L + R.h) + 2 * C.colSize (C.col.getD l [])) * 2 ^ R.a +
      2 ^ (R.e.getD l 0 + 1) ≤ 2 ^ R.wd := Nat.le_of_ble_eq_true h6.1
  have hw : 0 < R.wd := by
    rcases Nat.eq_zero_or_pos R.wd with h0 | h0
    · rw [h0, pow_zero, pow_succ] at h7
      have : 0 < 2 ^ R.e.getD l 0 := by positivity
      omega
    · exact h0
  have hX : Int.ofNat (Nat.pow 2 R.wd) = 2 ^ R.wd := by
    rw [Int.ofNat_eq_natCast, Nat.pow_eq]; push_cast; rfl
  refine test_split hw (m := (norm1 C.E * (2 * R.L + R.h) + 2 * C.colSize (C.col.getD l [])) *
    2 ^ R.a) ?_ (fun k => ?_) h7 h6.2 k
  · have e1 : singleVal R l (lval (2 ^ R.wd) C.E) (R.q.map (sval R.wd))
        (C.colVal (Int.ofNat (Nat.pow 2 R.wd)) (C.col.getD l [])) =
        lval (2 ^ R.wd) C.E * (2 * sslope R.wd (R.q.getD l []) - (R.h : ℤ) *
          (R.q.map (sval R.wd)).getD l 0) + 2 * colSum (R.q.map (sval R.wd))
            (C.colVal (Int.ofNat (Nat.pow 2 R.wd)) (C.col.getD l [])) := rfl
    rw [e1, hX, colSum_eq hw, getD_map_sval, sslope_eq hw, sval_eq hw, lval_eq, singleP]
    simp only [eval_add, eval_sub, eval_mul, eval_C]
  · have hp : (0 : ℤ) ≤ 2 ^ R.a := by positivity
    have h8 := coeff_colP_le (C := C) (Q := R.q) (fun i => (h4 i).1) (C.col.getD l []) k
    have h9 : ∀ k, |(Polynomial.C 2 * (X * derivative (spoly (R.q.getD l []))) -
        Polynomial.C (R.h : ℤ) * spoly (R.q.getD l [])).coeff k| ≤
          (2 * R.L + R.h : ℤ) * 2 ^ R.a := by
      intro k
      rw [coeff_sub, coeff_C_mul, coeff_C_mul]
      have k1 := coeff_sslope_le (h4 l).1 k
      have k2 := (coeff_spoly_le (h4 l).1 k).1
      have k4 : (slen (R.q.getD l []) : ℤ) * 2 ^ R.a ≤ R.L * 2 ^ R.a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (h4 l).2) hp
      have k5 : |(R.h : ℤ) * (spoly (R.q.getD l [])).coeff k| ≤ R.h * 2 ^ R.a := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left k2 (by positivity)
      have k6 : |(2 : ℤ) * (X * derivative (spoly (R.q.getD l []))).coeff k| ≤
          2 * ((R.L : ℤ) * 2 ^ R.a) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (k1.trans k4) (by norm_num)
      exact (abs_sub _ _).trans ((add_le_add k6 k5).trans_eq (by ring))
    have h10 := coeff_lpoly_mul_le h9 C.E k
    rw [singleP, coeff_add, coeff_C_mul]
    refine (abs_add_le _ _).trans ((add_le_add h10 ?_).trans_eq
      (b := (norm1 C.E : ℤ) * ((2 * R.L + R.h : ℤ) * 2 ^ R.a) +
        2 * ((C.colSize (C.col.getD l []) : ℕ) * 2 ^ R.a)) ?_)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left h8 (by norm_num)
    · push_cast
      ring

/-- The residual of the adjoint equation. -/
theorem Passed.single_residual (H : C.Passed s) (h : C.singleTest R β = true) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≤ 1) (i : Fin C.n) :
    |x * C.sq' R x i - R.h / 2 * C.sq R x i + ∑ l, C.sq R x l * C.A x l i| ≤
      R.num * 2 ^ R.e.getD i 0 / (2 * R.Δ * C.v) * x ^ R.μ := by
  obtain ⟨-, -, hE, hv, -, -, -, hinc⟩ := H.cols
  obtain ⟨h2, -, -, -, -, -⟩ := singleInfo h
  have hΔ : (0 : ℝ) < R.Δ := by exact_mod_cast h2
  have hv : (0 : ℝ) < C.v := by exact_mod_cast hv
  have hE0 := hE x hx.le hx1
  have hE1 : 0 < ev C.E x := hv.trans_le hE0
  have h4 := aeval_le (coeff_singleP h i.2) (x := x) (by rwa [abs_of_pos hx])
  rw [abs_of_pos hx] at h4
  have e1 : aeval x (C.colP R.q (C.col.getD i [])) =
      ev C.E x * R.Δ * ∑ l, C.sq R x l * C.A x l i := by
    have e2 := (sum_look (R := ℝ) (g := fun l N => ev (C.cof.getD l []) x * ev N x *
      aeval x (spoly (R.q.getD l []))) (fun l => by simp [ListPoly.ev_nil])
        (C.col.getD i []) 0 (hinc i i.2)).2
    have e3 : aeval x (C.colP R.q (C.col.getD i [])) =
        ((C.col.getD i []).map fun e => ev (C.cof.getD e.1 []) x * ev e.2 x *
          aeval x (spoly (R.q.getD e.1 []))).sum := by
      rw [colP, map_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
      simp only [Function.comp_apply, map_mul, aeval_lpoly]
    rw [e3, e2, sum_range, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    obtain ⟨-, g2, g3, -⟩ := H.growth hx.le hx1 l
    rw [← g3, sq, A, ent]
    field_simp
  set T := x * C.sq' R x i - R.h / 2 * C.sq R x i + ∑ l, C.sq R x l * C.A x l i with hT
  have e2 : aeval x (C.singleP R i) = 2 * (ev C.E x * R.Δ) * T := by
    rw [hT, singleP, map_add, map_mul, map_mul, e1, aeval_lpoly]
    simp only [map_sub, map_mul, aeval_X, aeval_C, sq, sq']
    simp only [algebraMap_int_eq, Int.coe_castRingHom]
    push_cast
    field_simp
  rw [e2, abs_mul, abs_of_pos (by positivity)] at h4
  have h6 : 2 * ((C.v : ℝ) * R.Δ) * |T| ≤ R.num * 2 ^ R.e.getD i 0 * x ^ R.μ :=
    le_trans (by gcongr) h4
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **One row at a point where the solution is analytic.** The functions `U` solve the system and
agree near `0` with the functions `G`, which are analytic at `0`. The row at `x = 1` vanishes up to
the error `M / 2 ^ β`, where `M` is the size of `U` at `x = 1` relative to the weights. -/
theorem Passed.single (H : C.Passed s) (h : C.singleTest R β = true)
    {U G : ℝ → Fin C.n → ℝ} {M : ℝ}
    (hU : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      HasDerivAt (fun x => U x i) (x⁻¹ * ∑ l, C.A x i l * U x l) x)
    (h1 : ∀ i, |U 1 i| ≤ C.w i * M) (hM : 0 ≤ M)
    (hG : ∀ i, AnalyticAt ℝ (fun x => G x i) 0) (hUG : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i, U x i = G x i)
    (h0 : Odd R.h ∨ R.h = 0 ∧ ∑ i : Fin C.n, (stairVal 0 (R.q.getD i []) : ℝ) * G 0 i = 0) :
    |∑ i : Fin C.n, (stairVal 1 (R.q.getD i []) : ℝ) / R.Δ * U 1 i| ≤ M / 2 ^ β := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := singleInfo h
  obtain ⟨-, g2, -, hv, -, -, -, -⟩ := H.cols
  have hΔ : (0 : ℝ) < R.Δ := by exact_mod_cast i1
  have hv : (0 : ℝ) < C.v := by exact_mod_cast hv
  set α : ℝ := R.h / 2 with hα
  have hα0 : 0 ≤ α := by positivity
  set t : ℝ := R.μ - α - C.κ with ht
  have ht0 : 1 / 2 ≤ t := by
    have : ((2 * C.κ + R.h + 1 : ℕ) : ℝ) ≤ (2 * R.μ : ℕ) := by exact_mod_cast i2
    push_cast at this
    rw [ht, hα]
    linarith
  set δ : Fin C.n → ℝ := fun i => R.num * 2 ^ R.e.getD i 0 / (2 * R.Δ * C.v) with hδ
  set lam : Fin C.n → ℝ := fun i => ssum (R.q.getD i []) / R.Δ with hlam
  have hq (i : Fin C.n) (x : ℝ) : HasDerivAt (fun x => C.sq R x i) (C.sq' R x i) x :=
    (Polynomial.hasDerivAt_aeval (spoly (R.q.getD i [])) x).div_const _
  have D : EndTerms (fun x i l => x⁻¹ * C.A x i l) (fun x i => x ^ (-α) * C.sq R x i)
      (fun (_ : Unit) x i => x ^ (-α) * C.sq R x i)
      (fun _ x i => x ^ (-α - 1) * (x * C.sq' R x i - α * C.sq R x i))
      (fun _ => 0) (fun _ => 0) C.w (fun _ => 0) C.κ (fun _ => t) 1 (fun _ => δ) 0 := by
    refine ⟨fun i => (H.growth le_rfl zero_le_one i).1, Nat.cast_nonneg _,
      fun _ => by linarith, one_pos, fun x hx i => ?_, fun _ x hx i => ?_, fun _ x hx i => ?_,
      fun x _ i => by simp, fun _ _ _ => rfl, fun _ => by simpa using by linarith⟩
    · refine le_trans (le_of_eq ?_) (H.growth hx.1.le hx.2 i).2.2.2
      rw [Nat.cast_zero, zero_mul, zero_add]
      refine sum_congr rfl fun l _ => ?_
      have hx0 := hx.1.ne'
      rw [abs_mul, abs_inv, abs_of_pos hx.1]
      simp only [Nat.cast_zero, sub_self, zpow_zero, mul_one]
      field_simp
    · refine ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.1.ne')).mul (hq i x)).congr_deriv ?_
      have e : x ^ (-α) = x ^ (-α - 1) * x := by
        rw [← Real.rpow_add_one hx.1.ne']; ring_nf
      rw [e]
      ring
    · have hx0 := hx.1.ne'
      have e : x ^ (-α) = x ^ (-α - 1) * x := by
        rw [← Real.rpow_add_one hx.1.ne']; ring_nf
      have e1 : x ^ (-α - 1) * (x * C.sq' R x i - α * C.sq R x i) +
          ∑ l, x ^ (-α) * C.sq R x l * (x⁻¹ * C.A x l i) = x ^ (-α - 1) *
            (x * C.sq' R x i - R.h / 2 * C.sq R x i + ∑ l, C.sq R x l * C.A x l i) := by
        rw [mul_add, mul_sum]
        congr 1
        refine sum_congr rfl fun l _ => ?_
        rw [e]
        field_simp
      have hp : 0 ≤ x ^ (-α - 1) := Real.rpow_nonneg hx.1.le _
      rw [e1, abs_mul, abs_of_nonneg hp]
      refine (mul_le_mul_of_nonneg_left (H.single_residual h hx.1 hx.2 i) hp).trans_eq ?_
      have e2 : x ^ ((C.κ : ℝ) + ((0 : ℕ) : ℝ) + t - 1) = x ^ (-α - 1) * x ^ R.μ := by
        rw [← Real.rpow_natCast x R.μ, ← Real.rpow_add hx.1, ht]
        push_cast
        ring_nf
      rw [e2, hδ]
      ring
  have hl (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) (i : Fin C.n) :
      |x ^ (-α) * C.sq R x i| ≤ lam i * x ^ (((0 : ℕ) : ℝ) + t - (t + α)) := by
    have hp : 0 ≤ x ^ (-α) := Real.rpow_nonneg hx.1.le _
    have e : x ^ (((0 : ℕ) : ℝ) + t - (t + α)) = x ^ (-α) := by push_cast; ring_nf
    rw [e, abs_mul, abs_of_nonneg hp, mul_comm, sq, hlam, abs_div, abs_of_pos hΔ]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (abs_spoly_le (by rw [abs_of_pos hx.1]; exact hx.2) _) hΔ.le) hp
  have hU' (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) (i : Fin C.n) :
      HasDerivAt (fun x => U x i) (∑ l, x⁻¹ * C.A x i l * U x l + 0) x := by
    refine (hU x hx i).congr_deriv ?_
    rw [add_zero, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hκ : (0 : ℝ) ≤ C.κ := Nat.cast_nonneg _
  obtain ⟨Λ, hΛ⟩ := D.exists_limit (Y := U) (r := fun _ _ => 0) (ρ := 0) (M := M) (τ := t + α)
    (lam := fun _ => lam) (by linarith) (fun _ => hl) hU' (fun x _ i => by simp) h1 ()
  rw [abs_of_pos (by linarith)] at hΛ
  -- the limit is zero
  have h2 : Tendsto (fun x => ∑ i, x ^ (-α) * C.sq R x i * U x i) (𝓝[>] 0) (𝓝 Λ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 := ((tendsto_rpow_mul_log_pow (r := t) (by linarith) 0).const_mul ((∑ i, δ i * C.w i) *
      (M + 0 / (C.κ + (t + α))) + (∑ i, lam i * C.w i) * 0)).div_const t
    simp only [pow_zero, mul_one, mul_zero, zero_div] at h3
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx
    have := hΛ x hx
    simpa using this
  have hqa (i : Fin C.n) : AnalyticAt ℝ (fun x => C.sq R x i) 0 := by
    have : AnalyticAt ℝ (fun x : ℝ => aeval x (spoly (R.q.getD i []))) 0 :=
      AnalyticAt.aeval_polynomial analyticAt_id _
    exact this.div_const
  have h3 : AnalyticAt ℝ (fun x => ∑ i, C.sq R x i * G x i) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => (hqa i).mul (hG i)
  have h4 : Tendsto (fun x => x ^ (-α) * ∑ i, C.sq R x i * G x i) (𝓝[>] 0) (𝓝 Λ) := by
    refine h2.congr' ?_
    filter_upwards [hUG] with x hx
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [hx i]; ring
  have h5 : Λ = 0 := by
    rcases h0 with h0 | ⟨h0, h6⟩
    · refine limit_eq_zero_of_meromorphicAt h3.meromorphicAt (fun n hn => ?_) h4
      obtain ⟨k, hk⟩ := h0
      rw [hα, hk] at hn
      have : (2 * k + 1 : ℤ) = 2 * n := by
        have : ((2 * k + 1 : ℤ) : ℝ) = (2 * n : ℤ) := by push_cast at hn ⊢; linarith
        exact_mod_cast this
      omega
    · have hα1 : -α = 0 := by rw [hα, h0]; simp
      simp only [hα1, Real.rpow_zero, one_mul] at h4
      have h7 := tendsto_nhds_unique h4
        (h3.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [h7]
      have h8 : ∀ i, C.sq R 0 i = (stairVal 0 (R.q.getD i []) : ℝ) / R.Δ := by
        intro i
        rw [sq, stairVal_eq, atR_apply, Int.cast_zero]
      simp only [h8, div_mul_eq_mul_div, ← sum_div, h6, zero_div]
  have h6 := hΛ 1 (by simp)
  have h7 : ∀ i, C.sq R 1 i = (stairVal 1 (R.q.getD i []) : ℝ) / R.Δ := by
    intro i
    rw [sq, stairVal_eq, atR_apply, Int.cast_one]
  simp only [h5, sub_zero, Real.one_rpow, one_mul, mul_one, zero_div, add_zero, mul_zero, h7] at h6
  refine h6.trans ?_
  have e3 : ∑ i, δ i * C.w i =
      (R.num * errSum R.e C.wt : ℝ) / (2 * (R.Δ * C.v * 2 ^ C.σ)) := by
    rw [errSum_eq _ _ (i3.trans g2.symm), g2]
    push_cast
    rw [sum_range, mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [hδ, w]
    field_simp
  have e4 : ∑ i, δ i * C.w i ≤ 1 / 2 * (1 / 2 ^ β) := by
    have i4' : ((R.num * errSum R.e C.wt * 2 ^ β : ℕ) : ℝ) ≤ (R.Δ * C.v * 2 ^ C.σ : ℕ) :=
      Nat.cast_le.2 i4
    push_cast at i4'
    rw [e3, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [div_le_iff₀ (by linarith)]
  have hp : (0 : ℝ) ≤ M / 2 ^ β := by positivity
  calc _ ≤ 1 / 2 * (1 / 2 ^ β) * M := mul_le_mul_of_nonneg_right e4 hM
    _ = M / 2 ^ β * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht0 hp

end Cert

end QED.Quadrature.EndRow
end
