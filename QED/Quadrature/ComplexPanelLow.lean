/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ComplexDisc
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The low orders of the residual of an approximate solution

The approximate functions of a panel are polynomials in `z`. If the start of a solution is exact,
the low coefficients of the residual are zero. `lowRow` tests this for the first `μ` coefficients
of one row, by one division of the integer that `rowTest` computes. Then the residual in the disc is
at most a constant times `‖z‖ ^ μ` (`norm_resP_le`).
-/

@[expose] public section

open Polynomial

namespace QED.Quadrature.ComplexPanel

open P2

/-- The value of the residual of the row `r`, times the variable, at `2 ^ w`. -/
def rowVal (P : Panel) (w i : ℕ) (r : RowD) : P2 ℤ :=
  let τ : P2 ℤ := ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
    Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩
  kadd (kmul (kmul ⟨Int.ofNat P.m, 0⟩ (kprod τ P.m r.den)) (kslope w (P.sol.getD i ([], []))))
    (kmul (kmul ⟨Int.ofNat (Nat.pow 2 w), 0⟩ ⟨Int.neg P.η.re, Int.neg P.η.im⟩)
      (ksum τ P.m (deg r.den) (P.sol.map (kval w)) r.ent))

/-- **The test of the low orders**: the first `μ` coefficients of the residual of the row
are zero. -/
def lowRow (P : Panel) (w μ i : ℕ) (r : RowD) : Bool :=
  let v := rowVal P w i r
  let q := Nat.pow 2 (Nat.mul w (Nat.add μ 1))
  and (Nat.beq (Nat.mod v.re.natAbs q) 0) (Nat.beq (Nat.mod v.im.natAbs q) 0)

theorem rowVal_eq {P : Panel} {w : ℕ} (hw : 0 < w) (i : ℕ) (r : RowD) :
    rowVal P w i r = ((P2.real X).mul (resP P (P.sol.getD i ([], [])) r)).map (atZ (2 ^ w)) := by
  set s := P.sol.getD i ([], []) with hs
  have hτ : (lin P.α P.η).map (atZ (2 ^ w)) =
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ := by
    have e : (Int.ofNat (Nat.pow 2 w)) = (2 : ℤ) ^ w := by
      rw [Int.ofNat_eq_natCast, Nat.pow_eq]; push_cast; rfl
    rw [e]
    simp [P2.map, lin, atZ]
  have e1 : (P2.real X).mul (resP P s r) =
      (((P2.real (C (P.m : ℤ))).mul (P2.prod (lin P.α P.η) (C (P.m : ℤ)) r.den)).mul
        ⟨X * derivative (spoly s.1), X * derivative (spoly s.2)⟩).add
          (((P2.real X).mul ⟨C (-P.η.re), C (-P.η.im)⟩).mul
            (sumP (lin P.α P.η) P.m (deg r.den) P.sol r.ent)) := by
    rw [resP, derP]
    simp only [P2.mul, P2.add, P2.real]; ext1 <;> ring
  rw [e1, rowVal, ← hτ, ksum_eq hw, kprod_eq]
  simp only [kadd_eq, kmul_eq, pmap_add, pmap_mul, pmap_real, pmap_prod]
  have e2 : (⟨X * derivative (spoly s.1), X * derivative (spoly s.2)⟩ : P2 ℤ[X]).map
      (atZ (2 ^ w)) = kslope w s := by
    simp only [P2.map, kslope, sslope_eq hw, atZ, coe_evalRingHom]
  have e3 : (⟨C (-P.η.re), C (-P.η.im)⟩ : P2 ℤ[X]).map (atZ (2 ^ w)) =
      ⟨Int.neg P.η.re, Int.neg P.η.im⟩ := by
    simp [P2.map, atZ]; exact ⟨rfl, rfl⟩
  have e4 : P2.real (atZ (2 ^ w) X) = ⟨Int.ofNat (Nat.pow 2 w), 0⟩ := by
    simp [atZ, P2.real]
  have e5 : atZ (2 ^ w) (C (P.m : ℤ)) = P.m := by simp [atZ]
  rw [e2, e3, e4, e5]; rfl

/-- A polynomial with small coefficients whose value at `B` is divisible by `B ^ n` has no terms of
an order below `n`. -/
theorem coeff_eq_zero_of_dvd {B : ℤ} : ∀ (n : ℕ) (r : ℤ[X]), (∀ k, |r.coeff k| < B) →
    B ^ n ∣ r.eval B → ∀ k < n, r.coeff k = 0
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, r, h, hd, k, hk => by
    have e1 : r.eval B = r.divX.eval B * B + r.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add r]
      simp
    have hB : 0 < B := (abs_nonneg _).trans_lt (h 0)
    have e2 : B ∣ r.coeff 0 := by
      have h1 : B ∣ r.eval B := (dvd_pow_self B n.succ_ne_zero).trans hd
      rw [e1] at h1
      exact (Int.dvd_add_right (Dvd.intro_left _ rfl)).1 h1
    have e3 : r.coeff 0 = 0 := Int.eq_zero_of_abs_lt_dvd e2 (h 0)
    rcases k with _ | k
    · exact e3
    · rw [← coeff_divX]
      refine coeff_eq_zero_of_dvd n r.divX (fun j => by rw [coeff_divX]; exact h _) ?_ k (by omega)
      rw [e1, e3, add_zero, pow_succ] at hd
      exact Int.dvd_of_mul_dvd_mul_right hB.ne' hd

/-- **The test of the low orders is correct.** -/
theorem lowRow_coeff {P : Panel} {w μ i e k : ℕ} {r : RowD} (he : e < w)
    (hb : (∀ j, |(resP P (P.sol.getD i ([], [])) r).re.coeff j| ≤ 2 ^ e ∧
      (j < 0 ∨ 0 + k ≤ j → (resP P (P.sol.getD i ([], [])) r).re.coeff j = 0)) ∧
      ∀ j, |(resP P (P.sol.getD i ([], [])) r).im.coeff j| ≤ 2 ^ e ∧
        (j < 0 ∨ 0 + k ≤ j → (resP P (P.sol.getD i ([], [])) r).im.coeff j = 0))
    (h : lowRow P w μ i r = true) : ∀ j < μ, (resP P (P.sol.getD i ([], [])) r).re.coeff j = 0 ∧
      (resP P (P.sol.getD i ([], [])) r).im.coeff j = 0 := by
  set R := resP P (P.sol.getD i ([], [])) r with hR
  have hw : 0 < w := by omega
  have key (p : ℤ[X]) (hp : ∀ j, |p.coeff j| ≤ 2 ^ e)
      (hv : (2 ^ w) ^ (μ + 1) ∣ (X * p).eval (2 ^ w))
      (j : ℕ) (hj : j < μ) : p.coeff j = 0 := by
    have h2 : (2 : ℤ) ^ e < 2 ^ w := pow_lt_pow_right₀ (by norm_num) he
    have h1 := coeff_eq_zero_of_dvd (μ + 1) (X * p) (fun k => by
      rcases k with _ | k
      · rw [coeff_X_mul_zero, abs_zero]; positivity
      · rw [coeff_X_mul]; exact (hp k).trans_lt h2) hv (j + 1) (by omega)
    rwa [coeff_X_mul] at h1
  have hq (x : ℤ) (hx : Nat.beq (Nat.mod x.natAbs (Nat.pow 2 (Nat.mul w (Nat.add μ 1)))) 0 = true) :
      ((2 : ℤ) ^ w) ^ (μ + 1) ∣ x := by
    have h1 : 2 ^ (w * (μ + 1)) ∣ x.natAbs := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hx)
    rw [← pow_mul]
    have h2 : ((2 ^ (w * (μ + 1)) : ℕ) : ℤ) ∣ x := Int.natCast_dvd.2 h1
    exact_mod_cast h2
  rw [lowRow, Bool.and_eq_true, rowVal_eq hw, ← hR] at h
  have t1 : ((P2.real X).mul R).re = X * R.re := by simp [P2.mul, P2.real]
  have t2 : ((P2.real X).mul R).im = X * R.im := by simp [P2.mul, P2.real]
  have g1 := hq _ h.1
  have g2 := hq _ h.2
  simp only [P2.map, atZ, coe_evalRingHom, t1, t2] at g1 g2
  exact fun j hj => ⟨key _ (fun j => (hb.1 j).1) g1 j hj, key _ (fun j => (hb.2 j).1) g2 j hj⟩

theorem norm_aeval_low {r : ℤ[X]} {e μ : ℕ} (h : ∀ k, |r.coeff k| ≤ 2 ^ e)
    (h0 : ∀ k < μ, r.coeff k = 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖aeval z r‖ ≤ 2 ^ e * ‖z‖ ^ μ / (1 - ‖z‖) := by
  obtain ⟨s, rfl⟩ := X_pow_dvd_iff.2 h0
  have hs (k : ℕ) : |s.coeff k| ≤ 2 ^ e := by
    have := h (k + μ); rwa [coeff_X_pow_mul] at this
  have h1 : 0 < 1 - ‖z‖ := by linarith
  have h2 : ‖aeval z s‖ ≤ 2 ^ e / (1 - ‖z‖) := by
    rw [aeval_eq_sum_range]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun k => 2 ^ e * ‖z‖ ^ k)
      fun k _ => ?_).trans ?_)
    · rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs k) (by positivity)
    · rw [← Finset.mul_sum, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [geom_sum_eq hz.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (norm_nonneg z) (s.natDegree + 1)])
        h1.le
  rw [map_mul, map_pow, aeval_X, norm_mul, norm_pow]
  calc _ ≤ ‖z‖ ^ μ * (2 ^ e / (1 - ‖z‖)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **The size of the residual**, with a power of `z` for the low orders. -/
theorem norm_resP_le {P : Panel} {w n k e μ i : ℕ} {r : RowD} (hs : solTest P.a n P.sol = true)
    (h : rowTest P w n k e
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
      (kslope w (P.sol.getD i ([], []))) r = true) (hl : lowRow P w μ i r = true) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ‖evC z (resP P (P.sol.getD i ([], [])) r)‖ ≤ 2 ^ (e + 1) * ‖z‖ ^ μ / (1 - ‖z‖) := by
  have h1 := rowTest_coeff hs h
  have he : e < w := by
    simp only [rowTest, Bool.and_eq_true] at h
    have h2 : _ + 2 ^ (e + 1) ≤ 2 ^ w := Nat.le_of_ble_eq_true h.2.1
    have h3 : 2 ^ (e + 1) ≤ 2 ^ w := (Nat.le_add_left _ _).trans h2
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h3
  have h2 := lowRow_coeff he h1 hl
  have g1 := norm_aeval_low (fun j => (h1.1 j).1) (fun j hj => (h2 j hj).1) hz
  have g2 := norm_aeval_low (fun j => (h1.2 j).1) (fun j hj => (h2 j hj).2) hz
  rw [evC]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one]
  refine (add_le_add g1 g2).trans_eq ?_
  rw [pow_succ]; ring

/-- **The residual of the equation from the polynomial of the residual.** -/
theorem evC_resP {P : Panel} {i : ℕ} {r : RowD} (hm : P.m ≠ 0)
    (hent : ∀ e ∈ r.ent, e.2.length ≤ deg r.den + 1) {z : ℂ} (h0 : pev r.den (P.ptC z) ≠ 0) :
    evC z (resP P (P.sol.getD i ([], [])) r) =
      (P.derC i z - P.dir * r.rhs (fun j => P.fnC j z) (P.ptC z)) *
        (P.m ^ (deg r.den + 1) * pev r.den (P.ptC z) * 2 ^ P.p) := by
  have hmC : (P.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have h2p : (2 : ℂ) ^ P.p ≠ 0 := pow_ne_zero _ two_ne_zero
  have e2 : evC z (⟨C (-P.η.re), C (-P.η.im)⟩ : P2 ℤ[X]) = -(P.dir * P.m) := by
    rw [Panel.dir, div_mul_cancel₀ _ hmC]
    simp [evC]; ring
  have e3 : evC z (derP (P.sol.getD i ([], []))) = P.derC i z * 2 ^ P.p := by
    rw [Panel.derC, div_mul_cancel₀ _ h2p]
  have e4 : (r.ent.map fun e => cev e.2 (P.ptC z) * P.fnC e.1 z).sum =
      pev r.den (P.ptC z) * r.rhs (fun j => P.fnC j z) (P.ptC z) := by
    rw [RowD.rhs, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    field_simp
  rw [resP, evC_add, evC_mul, evC_mul, evC_mul, evC_real, evC_prod z _ hm, evC_lin, e2, e3,
    evC_sumP hm z _ _ hent, e4]
  simp only [aevC, Int.cast_natCast]
  ring

end QED.Quadrature.ComplexPanel
end
