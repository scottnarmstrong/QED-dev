/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndSolCheck
public import QED.Quadrature.EndRowLink
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite test for an approximate solution at a singular end is correct

`Sol.fn` is the function `V_i(x) = (1 / Δ) ∑ j, (log x) ^ j ∑ m, v_ijm x ^ m`. If the tests hold,
then

* `Sol.Passed.hasDerivAt_fn`: `V' = x⁻¹ A(x) V + r` on `(0, 1]`;
* `Sol.Passed.abs_res_le`: `|r_i| ≤ w_i 2 ^ (-β) x ^ (τ - 1)` with `τ = h + kk + 3 / 2`;
* `Sol.Passed.tendsto_fn`: `x ^ (-h) ∑ i, f_i V_i` tends to `z / Δ`;
* `Sol.fn_one`: the values at `x = 1` are the integers `Sol.ones`, divided by `Δ`.

These are the hypotheses for `V` in `Cert.Passed.conditions_sub`. The versions with the ending
`_mul` are the same statements for `t V` with a real number `t`.
-/

@[expose] public section

open Polynomial Finset
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.Quadrature.Residual (test aeval_le)
open QED.Quadrature.ComplexPanel (Stair spoly slen width sval sslope sval_eq sslope_eq
  coeff_spoly_le coeff_sslope_le test_split stairVal stairVal_eq atR_apply)

namespace QED.Quadrature.EndRow.Sol

/-! ### Rows of polynomials -/

/-- The sum over a row of the matrix, as a polynomial. -/
noncomputable def rowP : List (List ℤ) → List Stair → ℤ[X]
  | [], _ => 0
  | _ :: _, [] => 0
  | N :: Ns, q :: Q => lpoly N * spoly q + rowP Ns Q

theorem rowDot_eq {w : ℕ} (hw : 0 < w) : ∀ (N : List (List ℤ)) (Q : List Stair),
    rowDot (2 ^ w) N (Q.map (sval w)) = (rowP N Q).eval (2 ^ w)
  | [], _ => by simp [rowP, rowDot]
  | [] :: _, [] => by simp [rowP, rowDot]
  | (_ :: _) :: _, [] => by simp [rowP, rowDot]
  | [] :: Ns, q :: Q => by
    have h : rowDot (2 ^ w) ([] :: Ns) ((q :: Q).map (sval w)) =
      rowDot (2 ^ w) Ns (Q.map (sval w)) := rfl
    rw [h, rowDot_eq hw Ns Q, rowP]
    simp [lpoly]
  | (c :: N) :: Ns, q :: Q => by
    have h : rowDot (2 ^ w) ((c :: N) :: Ns) ((q :: Q).map (sval w)) =
      lval (2 ^ w) (c :: N) * sval w q + rowDot (2 ^ w) Ns (Q.map (sval w)) := rfl
    rw [h, rowDot_eq hw Ns Q, rowP, eval_add, eval_mul, lval_eq, sval_eq hw]

theorem aeval_rowP (x : ℝ) : ∀ (N : List (List ℤ)) (Q : List Stair), aeval x (rowP N Q) =
    ∑ l ∈ range N.length, ev (N.getD l []) x * aeval x (spoly (Q.getD l []))
  | [], _ => by simp [rowP]
  | N :: Ns, [] => by simp [rowP, spoly]
  | N :: Ns, q :: Q => by
    rw [rowP, map_add, map_mul, aeval_lpoly, aeval_rowP x Ns Q, List.length_cons, sum_range_succ',
      add_comm]
    simp

theorem coeff_rowP_le {a : ℕ} : ∀ (N : List (List ℤ)) (Q : List Stair),
    (∀ i, width a (Q.getD i []) = true) → ∀ k, |(rowP N Q).coeff k| ≤ (rowSize N : ℕ) * 2 ^ a
  | [], _, _, k => by simp [rowP, rowSize]
  | N :: Ns, [], _, k => by simp only [rowP, coeff_zero, abs_zero]; positivity
  | N :: Ns, q :: Q, h, k => by
    have h1 : rowSize (N :: Ns) = norm1 N + rowSize Ns := rfl
    rw [h1, rowP, coeff_add]
    have h2 := coeff_lpoly_mul_le (fun k => (coeff_spoly_le (h 0) k).1) N k
    have h3 := coeff_rowP_le Ns Q (fun i => by simpa using h (i + 1)) k
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans_eq ?_)
    push_cast
    ring

/-! ### The functions -/

variable (S : Sol) (C : Cert)

/-- The polynomial for the power `j` of the logarithm. -/
noncomputable def g (j : ℕ) (x : ℝ) (i : ℕ) : ℝ := aeval x (spoly (S.vs j i)) / S.Δ

/-- Its derivative. -/
noncomputable def g' (j : ℕ) (x : ℝ) (i : ℕ) : ℝ := aeval x (derivative (spoly (S.vs j i))) / S.Δ

/-- **The approximate solution.** -/
noncomputable def fn (x : ℝ) (i : Fin C.n) : ℝ := ∑ j ∈ range S.J, Real.log x ^ j * S.g j x i

/-- The residual for the power `j` of the logarithm. -/
noncomputable def R (j : ℕ) (x : ℝ) (i : Fin C.n) : ℝ :=
  x * S.g' j x i + (j + 1) * S.g (j + 1) x i - ∑ l, C.A x i l * S.g j x l

/-- **The inhomogeneity.** -/
noncomputable def res (x : ℝ) (i : Fin C.n) : ℝ :=
  x⁻¹ * ∑ j ∈ range S.J, Real.log x ^ j * S.R C j x i

/-- The residual as a polynomial, times the common denominators. -/
noncomputable def resP (j i : ℕ) : ℤ[X] :=
  lpoly C.E * (X * derivative (spoly (S.vs j i)) +
    Polynomial.C ((j + 1 : ℕ) : ℤ) * spoly (S.vs (j + 1) i)) -
      lpoly (C.cof.getD i []) * rowP (C.rowOf i) (S.V.getD j [])

variable {S C} {s β i₀ : ℕ} {z : ℤ}

theorem widthInfo (h : S.widthTest = true) : S.V.length ≤ S.J ∧ 0 < S.Δ ∧
    ∀ j i, width S.a (S.vs j i) = true ∧ slen (S.vs j i) ≤ S.L := by
  simp only [widthTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, -⟩, h2⟩, h4⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, fun j i => ?_⟩
  rw [vs]
  rcases lt_or_ge j S.V.length with hm | hm
  · have h6 := all_getD (f := fun Q : List Stair => (List.rec true (fun s _ ih =>
      and (and (width S.a s) (Nat.ble (slen s) S.L)) ih) Q : Bool)) [] h4 j hm
    rcases lt_or_ge i (S.V.getD j []).length with hi | hi
    · have h7 := all_getD (f := fun s : Stair => and (width S.a s) (Nat.ble (slen s) S.L)) [] h6
        i hi
      rw [Bool.and_eq_true] at h7
      exact ⟨h7.1, Nat.le_of_ble_eq_true h7.2⟩
    · rw [List.getD_eq_default _ _ hi]
      exact ⟨rfl, Nat.zero_le _⟩
  · rw [List.getD_eq_default _ _ hm]
    exact ⟨rfl, Nat.zero_le _⟩

theorem g_eq_zero (h : S.widthTest = true) {j : ℕ} (hj : S.J ≤ j) (x : ℝ) (i : ℕ) :
    S.g j x i = 0 ∧ S.g' j x i = 0 := by
  have h1 : S.vs j i = [] := by
    rw [vs, List.getD_eq_default _ _ ((widthInfo h).1.trans hj)]; rfl
  simp [g, g', h1, spoly]

theorem hasDerivAt_g (j : ℕ) (x : ℝ) (i : ℕ) : HasDerivAt (fun x => S.g j x i) (S.g' j x i) x :=
  (Polynomial.hasDerivAt_aeval (spoly (S.vs j i)) x).div_const _

/-- **The equations.** -/
theorem hasDerivAt_fn (h : S.widthTest = true) {x : ℝ} (hx : 0 < x) (i : Fin C.n) :
    HasDerivAt (fun x => S.fn C x i) (x⁻¹ * ∑ l, C.A x i l * S.fn C x l + S.res C x i) x := by
  have h1 : HasDerivAt (fun x => S.fn C x i) (∑ j ∈ range S.J,
      (((j : ℕ) * Real.log x ^ (j - 1) * x⁻¹) * S.g j x i + Real.log x ^ j * S.g' j x i)) x := by
    unfold fn
    exact HasDerivAt.fun_sum fun j _ =>
      ((Real.hasDerivAt_log hx.ne').pow j).mul (hasDerivAt_g j x i)
  refine h1.congr_deriv ?_
  have e1 : ∑ j ∈ range S.J, ((j : ℕ) * Real.log x ^ (j - 1) * S.g j x i : ℝ) =
      ∑ j ∈ range S.J, ((j : ℝ) + 1) * Real.log x ^ j * S.g (j + 1) x i := by
    have k1 := sum_range_succ (fun j : ℕ => ((j : ℕ) * Real.log x ^ (j - 1) * S.g j x i : ℝ)) S.J
    rw [sum_range_succ', (g_eq_zero h le_rfl x i).1] at k1
    simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one] at k1
    exact k1.symm
  have e2 : ∑ l, C.A x i l * S.fn C x l =
      ∑ j ∈ range S.J, Real.log x ^ j * ∑ l, C.A x i l * S.g j x l := by
    simp only [fn, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e3 : ∑ j ∈ range S.J, (((j : ℕ) * Real.log x ^ (j - 1) * x⁻¹) * S.g j x i +
      Real.log x ^ j * S.g' j x i) = x⁻¹ * ∑ j ∈ range S.J,
        ((j : ℕ) * Real.log x ^ (j - 1) * S.g j x i : ℝ) +
          x⁻¹ * ∑ j ∈ range S.J, Real.log x ^ j * (x * S.g' j x i) := by
    rw [← mul_add, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    field_simp
  rw [e3, e1, e2, res, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [R]
  ring

/-! ### The size of the inhomogeneity -/

/-- The coefficients of the residual. -/
theorem coeff_resP (h : S.widthTest = true) {j : ℕ} (hj : j < S.J) (ht : S.solTest C j = true)
    {i : ℕ} (hi : i < C.n) (k : ℕ) : |(S.resP C j i).coeff k| ≤ 2 ^ S.e.getD i 0 ∧
      (k < S.μ ∨ S.μ + S.num ≤ k → (S.resP C j i).coeff k = 0) := by
  obtain ⟨-, -, h4⟩ := widthInfo h
  have h5 := allB_get ht i hi
  have hX : Int.ofNat (Nat.pow 2 S.wd) = 2 ^ S.wd := by
    rw [Int.ofNat_eq_natCast, Nat.pow_eq]; push_cast; rfl
  rw [hX] at h5
  simp only [resTest, Bool.and_eq_true] at h5
  have h7 : (norm1 C.E * (S.L + S.J) + norm1 (C.cof.getD i []) * rowSize (C.rowOf i)) * 2 ^ S.a +
      2 ^ (S.e.getD i 0 + 1) ≤ 2 ^ S.wd := Nat.le_of_ble_eq_true h5.1
  have hw : 0 < S.wd := by
    rcases Nat.eq_zero_or_pos S.wd with h0 | h0
    · rw [h0, pow_zero, pow_succ] at h7
      have : 0 < 2 ^ S.e.getD i 0 := by positivity
      omega
    · exact h0
  refine test_split hw (m := (norm1 C.E * (S.L + S.J) + norm1 (C.cof.getD i []) *
    rowSize (C.rowOf i)) * 2 ^ S.a) ?_ (fun k => ?_) h7 h5.2 k
  · have e1 : S.resVal C j i (2 ^ S.wd) (lval (2 ^ S.wd) C.E) ((S.V.getD j []).map (sval S.wd))
        ((S.V.getD (Nat.add j 1) []).map (sval S.wd)) =
        lval (2 ^ S.wd) C.E * (sslope S.wd (S.vs j i) + ((j + 1 : ℕ) : ℤ) *
          ((S.V.getD (j + 1) []).map (sval S.wd)).getD i 0) -
          lval (2 ^ S.wd) (C.cof.getD i []) *
            rowDot (2 ^ S.wd) (C.rowOf i) ((S.V.getD j []).map (sval S.wd)) := rfl
    rw [e1, rowDot_eq hw, Cert.getD_map_sval, sslope_eq hw, sval_eq hw, lval_eq, lval_eq, resP, vs,
      vs]
    simp only [eval_add, eval_sub, eval_mul, eval_C]
  · have h8 := coeff_lpoly_mul_le (coeff_rowP_le (C.rowOf i) (S.V.getD j []) fun i => (h4 j i).1)
      (C.cof.getD i []) k
    have h9 : ∀ k, |(X * derivative (spoly (S.vs j i)) + Polynomial.C ((j + 1 : ℕ) : ℤ) *
        spoly (S.vs (j + 1) i)).coeff k| ≤ (S.L + S.J : ℤ) * 2 ^ S.a := by
      intro k
      rw [coeff_add, coeff_C_mul]
      have k1 := coeff_sslope_le (h4 j i).1 k
      have k3 := (coeff_spoly_le (h4 (j + 1) i).1 k).1
      have hp : (0 : ℤ) ≤ 2 ^ S.a := by positivity
      have k4 : (slen (S.vs j i) : ℤ) * 2 ^ S.a ≤ S.L * 2 ^ S.a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (h4 j i).2) hp
      have k6 : |((j + 1 : ℕ) : ℤ) * (spoly (S.vs (j + 1) i)).coeff k| ≤ S.J * 2 ^ S.a := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast hj) k3 (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans ((add_le_add (k1.trans k4) k6).trans_eq (by ring))
    have h10 := coeff_lpoly_mul_le h9 C.E k
    rw [resP, coeff_sub]
    refine (abs_sub _ _).trans ((add_le_add h10 h8).trans_eq ?_)
    push_cast
    ring

theorem abs_R_le (H : C.Passed s) (h : S.widthTest = true) (ht : ∀ j < S.J, S.solTest C j = true)
    (j : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (i : Fin C.n) :
    |S.R C j x i| ≤ S.num * 2 ^ S.e.getD i 0 / (S.Δ * C.v) * x ^ S.μ := by
  obtain ⟨g1, -, hE, hv, -, -, -, -⟩ := H.cols
  obtain ⟨h1, h2, -⟩ := widthInfo h
  have hΔ : (0 : ℝ) < S.Δ := by exact_mod_cast h2
  have hv : (0 : ℝ) < C.v := by exact_mod_cast hv
  have hE0 := hE x hx.le hx1
  by_cases hj : j < S.J
  swap
  · have e1 : S.R C j x i = 0 := by
      simp [R, (g_eq_zero h (not_lt.1 hj) x _).1, (g_eq_zero h (not_lt.1 hj) x _).2,
        (g_eq_zero h ((not_lt.1 hj).trans (Nat.le_succ j)) x _).1]
    rw [e1, abs_zero]
    positivity
  have h4 := aeval_le (coeff_resP h hj (ht j hj) i.2) (x := x) (by rwa [abs_of_pos hx])
  rw [abs_of_pos hx] at h4
  obtain ⟨-, g2, g3, -⟩ := H.growth hx.le hx1 i
  have e1 : aeval x (rowP (C.rowOf i) (S.V.getD j [])) =
      ev (C.den.getD i []) x * S.Δ * ∑ l, C.A x i l * S.g j x l := by
    rw [aeval_rowP, Cert.rowOf, List.length_map, g1, sum_range, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have e0 : (C.col.map (look i)).getD l [] = C.ent i l := Cert.getD_rowOf (i : ℕ) l
    rw [e0, Cert.A, g, vs]
    field_simp
  have e2 : aeval x (S.resP C j i) = ev C.E x * S.Δ * S.R C j x i := by
    rw [resP, map_sub, map_mul, map_mul, aeval_lpoly, aeval_lpoly, e1, ← g3, R]
    simp only [map_add, map_mul, aeval_X, aeval_C, g, g']
    simp only [algebraMap_int_eq, Int.coe_castRingHom]
    push_cast
    field_simp
  rw [e2, abs_mul, abs_of_pos (by have := hv.trans_le hE0; positivity)] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ h4
  calc _ = (C.v : ℝ) * S.Δ * |S.R C j x i| := by ring
    _ ≤ _ := by gcongr

/-- **The size of the inhomogeneity.** -/
theorem Passed.abs_res_le (P : S.Passed C β i₀ z) (H : C.Passed s) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (i : Fin C.n) :
    |S.res C x i| ≤ C.w i * (1 / 2 ^ β * x ^ ((C.h + C.kk + 3 / 2 : ℝ) - 1)) := by
  obtain ⟨h1, h2, -⟩ := widthInfo P.width
  obtain ⟨-, -, -, hv, -, -, -, -⟩ := H.cols
  have hΔ : (0 : ℝ) < S.Δ := by exact_mod_cast h2
  have hv : (0 : ℝ) < C.v := by exact_mod_cast hv
  have hx0 := hx.1
  have k1 := sum_log_le (J := S.J) hx 0 (R := fun j => S.R C j x i)
    (fun j => abs_R_le H P.width P.sol j hx.1 hx.2 i) fun j hj => by
      simp [R, (g_eq_zero P.width hj x _).1, (g_eq_zero P.width hj x _).2,
        (g_eq_zero P.width (hj.trans (Nat.le_succ j)) x _).1]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero] at k1
  have k2 := allB_get P.size i i.2
  have k2 : (2 ^ S.J * (S.J - 1).factorial * S.num * 2 ^ (C.σ + β)) * 2 ^ S.e.getD i 0 ≤
    C.v * S.Δ * C.wt.getD i 0 := Nat.le_of_ble_eq_true k2
  have k3 : (2 ^ S.J * (S.J - 1).factorial * S.num * 2 ^ (C.σ + β) : ℝ) * 2 ^ S.e.getD i 0 ≤
    C.v * S.Δ * C.wt.getD i 0 := by exact_mod_cast k2
  have k4 : logFactor S.J * (S.num * 2 ^ S.e.getD i 0 / (S.Δ * C.v)) ≤ C.w i * (1 / 2 ^ β) := by
    rw [logFactor, Cert.w, ← mul_div_assoc, div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity), ← pow_add]
    linarith
  have k5 : x ^ S.μ * x ^ (-(1 / 2) : ℝ) ≤ x * x ^ ((C.h + C.kk + 3 / 2 : ℝ) - 1) := by
    have e1 : x * x ^ ((C.h + C.kk + 3 / 2 : ℝ) - 1) = x ^ (C.h + C.kk + 3 / 2 : ℝ) := by
      rw [Real.rpow_sub_one hx0.ne']
      field_simp
    rw [e1, ← Real.rpow_natCast, ← Real.rpow_add hx0]
    refine Real.rpow_le_rpow_of_exponent_ge hx0 hx.2 ?_
    have : ((C.h + C.kk + 2 : ℕ) : ℝ) ≤ S.μ := by exact_mod_cast P.order
    push_cast at this
    linarith
  rw [res, abs_mul, abs_of_pos (inv_pos.2 hx0), inv_mul_le_iff₀ hx0]
  calc _ ≤ _ := k1
    _ = logFactor S.J * (S.num * 2 ^ S.e.getD i 0 / (S.Δ * C.v)) *
          (x ^ S.μ * x ^ (-(1 / 2) : ℝ)) := by ring
    _ ≤ C.w i * (1 / 2 ^ β) * (x * x ^ ((C.h + C.kk + 3 / 2 : ℝ) - 1)) := by
        refine mul_le_mul k4 k5 (by positivity) ?_
        have := (H.growth hx.1.le hx.2 i).1
        positivity
    _ = _ := by ring

/-! ### The limit -/

theorem Passed.sum_f (P : S.Passed C β i₀ z) (x : ℝ) :
    ∑ i : Fin C.n, (C.f.getD i 0 : ℝ) * S.fn C x i =
      ∑ j ∈ range S.J, Real.log x ^ j * S.g j x i₀ := by
  have h := P.limit
  simp only [limitTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h
  have h1 : i₀ < C.n := Nat.le_of_ble_eq_true h1
  have h3 := allB_get h2
  rw [sum_eq_single (⟨i₀, h1⟩ : Fin C.n) (fun i _ hi => ?_) (fun h => absurd (mem_univ _) h)]
  · have h4 := h3 i₀ h1
    rw [Nat.beq_refl, Bool.cond_true] at h4
    have h5 : (Int.sub (C.f.getD i₀ 0) 1).natAbs = 0 := Nat.eq_of_beq_eq_true h4
    have h6 : C.f.getD i₀ 0 - 1 = 0 := Int.natAbs_eq_zero.1 h5
    have h7 : C.f.getD i₀ 0 = 1 := by omega
    simp only [h7, Int.cast_one, one_mul, fn]
  · have h4 := h3 i i.2
    have h5 : Nat.beq (i : ℕ) i₀ = false :=
      Bool.eq_false_iff.2 fun h => hi (Fin.ext (Nat.eq_of_beq_eq_true h))
    rw [h5, Bool.cond_false] at h4
    have h6 : C.f.getD i 0 = 0 := Int.natAbs_eq_zero.1 (Nat.eq_of_beq_eq_true h4)
    rw [h6, Int.cast_zero, zero_mul]

/-- The function `i₀` up to the order `h`. -/
theorem Passed.abs_g_sub_le (P : S.Passed C β i₀ z) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (j : ℕ) :
    |S.g j x i₀ - (if j = 0 then z * x ^ C.h / S.Δ else 0)| ≤
      S.L * 2 ^ S.a / S.Δ * x ^ (C.h + 1) := by
  obtain ⟨-, h2, h4⟩ := widthInfo P.width
  have hΔ : (0 : ℝ) < S.Δ := by exact_mod_cast h2
  have h := P.limit
  simp only [limitTest, Bool.and_eq_true] at h
  obtain ⟨⟨-, h5⟩, h6⟩ := h
  have h5 : 2 ^ S.a + z.natAbs + 2 ^ (S.a + 1) ≤ 2 ^ S.wd := Nat.le_of_ble_eq_true h5
  have hw : 0 < S.wd := by
    rcases Nat.eq_zero_or_pos S.wd with h0 | h0
    · rw [h0, pow_zero, pow_succ] at h5
      have : 0 < 2 ^ S.a := by positivity
      omega
    · exact h0
  by_cases hj : j < S.J
  swap
  · have hJ : 0 < S.J := by
      have h := P.width
      simp only [widthTest, Bool.and_eq_true] at h
      exact Nat.le_of_ble_eq_true h.1.1.2
    rw [(g_eq_zero P.width (not_lt.1 hj) x _).1, ite_eq_right (by omega), sub_zero, abs_zero]
    positivity
  have h7 := allB_get h6 j hj
  have key := test_split hw (r := spoly (S.vs j i₀) - (if j = 0 then Polynomial.C z * X ^ C.h
    else 0)) (m := 2 ^ S.a + z.natAbs) ?_ (fun k => ?_) h5 h7
  · have h8 := aeval_le key (x := x) (by rwa [abs_of_pos hx])
    rw [abs_of_pos hx] at h8
    have e1 : aeval x (spoly (S.vs j i₀) - (if j = 0 then Polynomial.C z * X ^ C.h else 0)) =
        S.Δ * (S.g j x i₀ - (if j = 0 then z * x ^ C.h / S.Δ else 0)) := by
      rw [map_sub, g]
      split_ifs
      · simp only [map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq, Int.coe_castRingHom]
        field_simp
      · rw [map_zero, sub_zero, sub_zero]
        field_simp
    rw [e1, abs_mul, abs_of_pos hΔ] at h8
    rw [div_mul_eq_mul_div, le_div_iff₀ hΔ, mul_comm]
    exact h8
  · have hX : Int.ofNat (Nat.pow 2 (Nat.mul S.wd C.h)) = (2 ^ S.wd) ^ C.h := by
      rw [Int.ofNat_eq_natCast, Nat.pow_eq, Nat.mul_eq]
      push_cast
      rw [pow_mul]
    rw [hX, eval_sub, ← sval_eq hw]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true, eval_mul, eval_C, eval_pow, eval_X]
      rfl
    · have h8 : Nat.beq j 0 = false :=
        Bool.eq_false_iff.2 fun h => hj0 (Nat.eq_of_beq_eq_true h)
      rw [h8, ite_eq_right hj0, eval_zero]
      rfl
  · rw [coeff_sub]
    have h8 := (coeff_spoly_le (h4 j i₀).1 k).1
    refine (abs_sub _ _).trans ?_
    push_cast
    refine add_le_add h8 ?_
    split_ifs
    · rw [coeff_C_mul, coeff_X_pow, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      split_ifs <;> simp
    · simp

/-- **The limit.** -/
theorem Passed.tendsto_fn (P : S.Passed C β i₀ z) :
    Filter.Tendsto (fun x => x ^ (-(C.h : ℤ)) * ∑ i : Fin C.n, (C.f.getD i 0 : ℝ) * S.fn C x i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (z / S.Δ : ℝ)) := by
  obtain ⟨-, h2, -⟩ := widthInfo P.width
  have hΔ : (0 : ℝ) < S.Δ := by exact_mod_cast h2
  have hJ : 0 < S.J := by
    have h := P.width
    simp only [widthTest, Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1.1.2
  set B : ℝ := logFactor S.J * (S.L * 2 ^ S.a / S.Δ) with hB
  have h3 : Filter.Tendsto (fun x : ℝ => B * x ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have h := (Real.continuous_rpow_const (q := (1 / 2 : ℝ)) (by norm_num)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at h
    simpa using (h.mono_left nhdsWithin_le_nhds).const_mul B
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
  have hx0 : 0 < x := hx.1
  have k1 := sum_log_le (J := S.J) hx 0
    (R := fun j => S.g j x i₀ - (if j = 0 then z * x ^ C.h / S.Δ else 0))
    (fun j => P.abs_g_sub_le hx.1 hx.2 j) fun j hj => by
      simp only [(g_eq_zero P.width hj x i₀).1]
      rw [ite_eq_right (by omega), sub_zero]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero] at k1
  have e1 : ∑ j ∈ range S.J, Real.log x ^ j *
      (S.g j x i₀ - (if j = 0 then z * x ^ C.h / S.Δ else 0)) =
        ∑ j ∈ range S.J, Real.log x ^ j * S.g j x i₀ - z * x ^ C.h / S.Δ := by
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    rw [sum_eq_single 0 (fun j _ hj => by rw [ite_eq_right hj, mul_zero])
      (fun h => absurd (mem_range.2 hJ) h)]
    simp
  have hp : 0 < x ^ C.h := pow_pos hx0 _
  have e2 : x ^ (-(C.h : ℤ)) * ∑ j ∈ range S.J, Real.log x ^ j * S.g j x i₀ - z / S.Δ =
      (x ^ C.h)⁻¹ * (∑ j ∈ range S.J, Real.log x ^ j * S.g j x i₀ - z * x ^ C.h / S.Δ) := by
    rw [zpow_neg, zpow_natCast]
    field_simp
  rw [P.sum_f, e2, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp, ← e1]
  refine k1.trans_eq ?_
  have e3 : x * x ^ (-(1 / 2) : ℝ) = x ^ (1 / 2 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    norm_num
  rw [← e3, hB, pow_succ]
  ring

/-! ### The values at `x = 1` -/

theorem fn_one (h : S.widthTest = true) (i : Fin C.n) :
    S.fn C 1 i = (S.ones.getD i 0 : ℝ) / S.Δ := by
  have hJ : 0 < S.J := by
    simp only [widthTest, Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1.1.2
  rw [fn, sum_eq_single 0 (fun j _ hj => by rw [Real.log_one, zero_pow hj, zero_mul])
    (fun h => absurd (mem_range.2 hJ) h), pow_zero, one_mul, g, ones]
  have e : ((S.V.getD 0 []).map (stairVal 1)).getD i 0 = stairVal 1 (S.vs 0 i) := by
    rw [vs]
    generalize S.V.getD 0 [] = Q
    rcases lt_or_ge (i : ℕ) Q.length with h | h
    · simp [h]
    · simp [h, stairVal]
  rw [e, stairVal_eq, atR_apply, Int.cast_one]

/-! ### The same statements with a factor -/

theorem hasDerivAt_fn_mul (h : S.widthTest = true) (t : ℝ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (i : Fin C.n) : HasDerivAt (fun x => t * S.fn C x i)
      (x⁻¹ * ∑ l, C.A x i l * (t * S.fn C x l) + t * S.res C x i) x := by
  refine ((hasDerivAt_fn h hx.1 i).const_mul t).congr_deriv ?_
  rw [mul_add, mul_left_comm, mul_sum]
  congr 2
  exact sum_congr rfl fun _ _ => by ring

theorem Passed.abs_res_mul_le (P : S.Passed C β i₀ z) (H : C.Passed s) (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (i : Fin C.n) : |t * S.res C x i| ≤
      C.w i * (|t| / 2 ^ β * x ^ ((C.h + C.kk + 3 / 2 : ℝ) - 1)) := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (P.abs_res_le H hx i) (abs_nonneg t)).trans_eq (by ring)

theorem Passed.tendsto_fn_mul (P : S.Passed C β i₀ z) (t : ℝ) :
    Filter.Tendsto (fun x => x ^ (-(C.h : ℤ)) *
      ∑ i : Fin C.n, (C.f.getD i 0 : ℝ) * (t * S.fn C x i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (t * (z / S.Δ) : ℝ)) := by
  refine (P.tendsto_fn.const_mul t).congr fun x => ?_
  rw [mul_left_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- **The conditions at a singular end for the distance to `t V`.** `U` solves the system on
`(0, 1]`, and `x ^ (-h) ∑ i, f_i U_i` tends to `ζ`. The rows give conditions for the distance of
`U` from `t V` at `x = 1`, where `V` has the values `Sol.ones / Δ`. -/
theorem Passed.conditions (P : S.Passed C β i₀ z) (H : C.Passed s) (t : ℝ)
    {U : ℝ → Fin C.n → ℝ} {M ζ : ℝ}
    (hU : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ i,
      HasDerivAt (fun x => U x i) (x⁻¹ * ∑ l, C.A x i l * U x l) x)
    (hf : Filter.Tendsto (fun x => x ^ (-(C.h : ℤ)) * ∑ i : Fin C.n, (C.f.getD i 0 : ℝ) * U x i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ζ)) (hM : 0 ≤ M)
    (h1 : ∀ i : Fin C.n, |U 1 i - t * ((S.ones.getD i 0 : ℝ) / S.Δ)| ≤ C.w i * M)
    (c : Fin C.chains.length) (hc : (C.ch c).k ≤ C.kk) {β' γ : ℕ} (he : C.errorTest β' γ c = true)
    {j : ℕ} (hj : j < C.J) :
    |∑ i : Fin C.n, (stairVal 1 (C.qs c j i) : ℝ) / (C.ch c).Δ *
        (U 1 i - t * ((S.ones.getD i 0 : ℝ) / S.Δ)) -
      if (C.ch c).k = C.kk ∧ j = 0 then ζ - t * (z / S.Δ) else 0| ≤
        (M + |t| / 2 ^ β) / 2 ^ β' + 2 ^ γ * (|t| / 2 ^ β) := by
  have key := H.conditions_sub (V := fun x i => t * S.fn C x i) (r := fun x i => t * S.res C x i)
    (ρ := |t| / 2 ^ β) (τ := C.h + C.kk + 3 / 2) hU
    (fun x hx i => hasDerivAt_fn_mul P.width t hx i) (fun x hx i => P.abs_res_mul_le H t hx i)
    (fun i => by rw [fn_one P.width]; exact h1 i) hM (by positivity) hf (P.tendsto_fn_mul t)
    (by linarith) c hc he hj
  simpa only [fn_one P.width] using key

end QED.Quadrature.EndRow.Sol
end
