/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentrePanel
public import QED.Quadrature.CentreGrowth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the singular point `T = 4` to a point near it

Let `T = 4 + 7 z / 4`. An admitted solution is a combination `∑ c, a c * P c` of vectors of
polynomials, up to the order `m` at `z = 0`. This file bounds the difference at `z = ± 1 / q`.

The functions `0` and `50` are multiplied by `z ^ 2`. Then all rows have at most simple poles. The
growth `K / Y` of the system for `|z| ≤ 1 / q`, in the norm with the weights `u`, is smaller than
`m`. So the difference is bounded by the residuals alone.

* `growStart`: the finite test of the growth of one row, and `resStart`: the finite test of the
  residual of one row of one column.
* `start_le`: the bound at `z = ± 1 / q`.
* `start_at`: the same with other weights and with one error for each column.
-/

@[expose] public section

open Filter Topology Asymptotics Set
open QED.Quadrature QED.Quadrature.ComplexPanel
open QED.Quadrature.ComplexPanel.P2 (cev cev_cons)

namespace QED.FourLoop.SetThree.Num.Final

/-- The segment `|z| ≤ 1 / q` with the weights `u`. -/
def startPanel (q : ℕ) (u : List ℕ) : Panel :=
  { α := ⟨Int.ofNat (Nat.mul 16 q), 0⟩, η := ⟨7, 0⟩, m := Nat.mul 4 q, p := 0, a := 0, sol := [],
    wt := u }

/-- The power of `z` in front of the function `i`. -/
def shift (i : ℕ) : ℕ := if i = 0 ∨ i = 50 then 2 else 0

/-- The lower bound of the denominator of the row `i` without the factors `T - 4`. -/
def lowFree (q : ℕ) (u : List ℕ) (i : ℕ) : ℕ :=
  lowProd (piece (startPanel q u) 1 0) ⟨7, 0⟩ (Nat.mul 1 (Nat.mul 4 q)) (freeRow i).den

/-- The columns of the row `i`: the functions `1, ..., 49`, or `0` and `50` for the integral. -/
def colTest (i : ℕ) : Bool := (freeRow i).ent.all fun e =>
  if i = 50 then e.1 == 0 || e.1 == 50 else decide (0 < e.1 ∧ e.1 < 50)

/-- **The test of the growth** of the row `i` for `|z| ≤ 1 / q`: it is at most `K / Y`. -/
def growStart (q : ℕ) (u G : List ℕ) (Y K i : ℕ) : Bool :=
  let g := G.getD i 0
  let r := freeRow i
  and (and (and (Nat.ble 1 (lowFree q u i)) (Nat.ble 1 (u.getD i 0)))
      (and (entTest 51 (deg r.den) r.ent) (colTest i)))
    (and (Nat.ble (Nat.mul (Nat.mul (Nat.mul (upper ⟨7, 0⟩)
      (rowSum (piece (startPanel q u) 1 0) ⟨7, 0⟩ (Nat.mul 1 (Nat.mul 4 q)) (deg r.den) u r.ent))
        (Nat.pow 10 r.den.length)) Y)
        (Nat.mul (Nat.mul 4 g) (Nat.mul (u.getD i 0) (Nat.mul (Nat.mul 1 (Nat.mul 4 q))
          (lowFree q u i)))))
      (if i = 50 then Nat.ble (14 * Y + 4 * q * g) (7 * K)
        else if i = 0 then Nat.ble (686 * Y + 64 * q * g) (343 * K)
        else if poleAt i = 0 then Nat.ble g K else Nat.ble (4 * q * g) (7 * K)))

/-- **The test of the residual** of the row `i` for a column whose residual has coefficients of at
most `2 ^ e`: it is at most `d` in units of the scale of the column. -/
def resStart (q : ℕ) (u : List ℕ) (d e i : ℕ) : Bool :=
  Nat.ble (2 ^ (e + 1) * q * 4 ^ poleAt i * 10 ^ (freeRow i).den.length *
      (4 * q) ^ deg (freeRow i).den)
    ((q - 1) * 7 ^ poleAt i * (u.getD i 0) * d * 4 ^ (deg (sysRows.getD i ⟨[], []⟩).den + 1) *
      lowFree q u i)

theorem rhs_comb (r : RowD) {C : ℕ} (a : ℕ → ℂ) (Z : ℕ → ℂ) (V : ℕ → ℕ → ℂ) (T : ℂ) :
    r.rhs (fun j => Z j - ∑ c ∈ Finset.range C, a c * V c j) T =
      r.rhs Z T - ∑ c ∈ Finset.range C, a c * r.rhs (V c) T := by
  simp only [RowD.rhs]
  induction r.ent with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, mul_sub, Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    have h : ∑ c ∈ Finset.range C, cev e.2 T / pev r.den T * (a c * V c e.1) =
        ∑ c ∈ Finset.range C, a c * (cev e.2 T / pev r.den T * V c e.1) :=
      Finset.sum_congr rfl fun c _ => by ring
    rw [h]; ring

theorem rhs_congr (r : RowD) {Z Z' : ℕ → ℂ} (T : ℂ) (h : ∀ e ∈ r.ent, Z e.1 = Z' e.1) :
    r.rhs Z T = r.rhs Z' T :=
  congrArg List.sum (List.map_congr_left fun e he => by rw [h e he])

variable {q Y K : ℕ} {u G : List ℕ}

theorem startPanel_dir : (startPanel q u).dir = 7 / (4 * q) := by
  simp [Panel.dir, startPanel]

theorem startPanel_point (hq : 0 < q) (y : ℝ) :
    4 + 7 / 4 * ((y / q : ℝ) : ℂ) = point (piece (startPanel q u) 1 0) (startPanel q u).η
      (Nat.mul 1 (startPanel q u).m) y := by
  have h1 : piece (startPanel q u) 1 0 = ⟨16 * q, 0⟩ := by
    simp [piece, startPanel, Int.subNatNat_eq_coe]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [h1, point]
  simp only [startPanel, P2.map, P2.toC, eq_intCast, Nat.mul_eq]
  push_cast
  field_simp
  ring

/-- **The meaning of the test of the growth.** -/
theorem growStart_sound (hq : 0 < q) (hY : 0 < Y) {i : ℕ}
    (h : growStart q u G Y K i = true) {x : ℝ} (hx : |x| ≤ 1 / q) :
    0 < u.getD i 0 ∧ pev (freeRow i).den (4 + 7 / 4 * (x : ℂ)) ≠ 0 ∧
      (lowFree q u i : ℝ) ≤ 10 ^ (freeRow i).den.length * ((4 * q) ^ deg (freeRow i).den *
        ‖pev (freeRow i).den (4 + 7 / 4 * (x : ℂ))‖) ∧
      (∀ e ∈ (freeRow i).ent, if i = 50 then e.1 = 0 ∨ e.1 = 50 else 0 < e.1 ∧ e.1 < 50) ∧
      ∀ V : ℕ → ℂ, ∀ M : ℝ, 0 ≤ M → (∀ j < 51, ‖V j‖ ≤ (u.getD j 0 : ℝ) * M) →
        ‖(freeRow i).rhs V (4 + 7 / 4 * (x : ℂ))‖ ≤
          (u.getD i 0 : ℝ) * (4 * q / 7 * (G.getD i 0 / Y) * M) := by
  simp only [growStart, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, -⟩ := h
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hy : |x * q| ≤ 1 := by
    rw [abs_mul, abs_of_pos hqR]
    calc |x| * q ≤ 1 / q * q := mul_le_mul_of_nonneg_right hx hqR.le
      _ = 1 := by field_simp
  have hT : 4 + 7 / 4 * (x : ℂ) = point (piece (startPanel q u) 1 0) (startPanel q u).η
      (Nat.mul 1 (startPanel q u).m) (x * q) := by
    rw [← startPanel_point hq, mul_div_cancel_right₀ _ hqR.ne']
  obtain ⟨g1, g2, g3⟩ := rate_point (P := startPanel q u) (N := 51) (s := 1) (t := 0) (Y := Y)
    (g := G.getD i 0) (u := u.getD i 0) (r := freeRow i) (Nat.mul_pos (by norm_num) hq) one_pos
    hY hy
    (entTest_get h3) h1 h5 hT
  refine ⟨Nat.le_of_ble_eq_true h2, g1, ?_, fun e he => ?_, fun V M hM hV => ?_⟩
  · refine g2.trans_eq ?_
    simp only [startPanel, Nat.mul_eq]
    push_cast; ring
  · have := List.all_eq_true.1 h4 e he
    split_ifs with h6
    · rw [ite_eq_left h6] at this; simpa using this
    · rw [ite_eq_right h6] at this; exact of_decide_eq_true this
  · have g4 := g3 V M hM hV
    have e1 : ‖(7 : ℂ) / (4 * q)‖ = 7 / (4 * q) := by simp
    rw [startPanel_dir, norm_mul, e1] at g4
    have h7 : (0 : ℝ) < 7 / (4 * q) := by positivity
    refine le_of_mul_le_mul_left (g4.trans_eq ?_) h7
    push_cast; field_simp

variable {m : ℕ}

theorem shift_add (hm : 3 ≤ m) (i : ℕ) : shift i + ordAt m i = m := by
  rw [shift, ordAt]; split_ifs <;> omega

/-- The growth of the row `i` in the variable `z`. -/
theorem growth_term (hq : 0 < q) (hY : 0 < Y) {i : ℕ} (hi : i < 51)
    (h : growStart q u G Y K i = true) {σ x : ℝ} (hσ : |σ| = 1) (hx0 : 0 < x) (hx : x ≤ 1 / q)
    {d : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ j < 51, ‖(x : ℂ) ^ shift j * d j‖ ≤ (u.getD j 0 : ℝ) * M) :
    ‖(x : ℂ) ^ shift i * (7 / 4 * ((σ * x : ℝ) : ℂ) * (sysRows.getD i ⟨[], []⟩).rhs d
      (4 + 7 / 4 * ((σ * x : ℝ) : ℂ)))‖ ≤ (u.getD i 0 : ℝ) * ((K / Y - shift i) * M) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hz : |σ * x| = x := by rw [abs_mul, hσ, one_mul, abs_of_pos hx0]
  obtain ⟨h1, h2, -, h4, h5⟩ := growStart_sound hq hY h (x := σ * x) (hz.trans_le hx)
  have h6 := h5 (fun j => (x : ℂ) ^ shift j * d j) M hM hd
  simp only [growStart, Bool.and_eq_true] at h
  have h7 := h.2.2
  set z : ℂ := ((σ * x : ℝ) : ℂ) with hzdef
  have hzn : ‖z‖ = x := by rw [hzdef, Complex.norm_real, Real.norm_eq_abs, hz]
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hzn]; exact hx0)
  have hT : 4 + 7 / 4 * z - 4 = 7 / 4 * z := by ring
  have hT4 : 7 / 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  have hxC : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hu : (0 : ℝ) < u.getD i 0 := by exact_mod_cast h1
  have hg : (0 : ℝ) ≤ G.getD i 0 := Nat.cast_nonneg _
  rw [rhs_free hi, hT]
  set R := (freeRow i).rhs (fun j => (x : ℂ) ^ shift j * d j) (4 + 7 / 4 * z) with hR
  -- the numbers of the test
  have fin {f : ℝ} (hf : f * (4 * q / 7 * (G.getD i 0 / Y)) ≤ K / Y - shift i) (hf0 : 0 ≤ f) :
      f * ‖R‖ ≤ (u.getD i 0 : ℝ) * ((K / Y - shift i) * M) := by
    refine (mul_le_mul_of_nonneg_left h6 hf0).trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hM) hu.le
    refine le_of_eq_of_le ?_ this
    ring
  by_cases i50 : i = 50
  · rw [ite_eq_left i50] at h7
    have h8 : ((14 * Y + 4 * q * G.getD i 0 : ℕ) : ℝ) ≤ (7 * K : ℕ) := by
      exact_mod_cast Nat.le_of_ble_eq_true h7
    push_cast at h8
    have hs : shift i = 2 := by rw [i50]; rfl
    have hp : poleAt i = 1 := by rw [i50]; rfl
    have e1 : R = (x : ℂ) ^ 2 * (freeRow i).rhs d (4 + 7 / 4 * z) := by
      rw [hR, ← rhs_smul]
      refine rhs_congr _ _ fun e he => ?_
      have := h4 e he
      rw [ite_eq_left i50] at this
      rcases this with h9 | h9 <;> rw [h9] <;> rfl
    have e2 : (x : ℂ) ^ shift i * (7 / 4 * z * (((7 / 4 * z) ^ poleAt i)⁻¹ *
        (freeRow i).rhs d (4 + 7 / 4 * z))) = R := by
      rw [e1, hs, hp, pow_one, mul_inv_cancel_left₀ hT4]
    rw [e2, ← one_mul ‖R‖]
    refine fin ?_ zero_le_one
    rw [hs, le_sub_iff_add_le, one_mul, le_div_iff₀ hYR]
    push_cast
    field_simp
    linarith
  · rw [ite_eq_right i50] at h7
    have e1 : R = (freeRow i).rhs d (4 + 7 / 4 * z) := by
      refine rhs_congr _ _ fun e he => ?_
      have := h4 e he
      rw [ite_eq_right i50] at this
      rw [shift, ite_eq_right (by omega), pow_zero, one_mul]
    rw [← e1]
    by_cases i0 : i = 0
    · rw [ite_eq_left i0] at h7
      have h8 : ((686 * Y + 64 * q * G.getD i 0 : ℕ) : ℝ) ≤ (343 * K : ℕ) := by
        exact_mod_cast Nat.le_of_ble_eq_true h7
      push_cast at h8
      have hs : shift i = 2 := by rw [i0]; rfl
      have hp : poleAt i = 3 := by rw [i0]; exact first_row.2
      have e2 : ‖(x : ℂ) ^ shift i * (7 / 4 * z * (((7 / 4 * z) ^ poleAt i)⁻¹ * R))‖ =
          16 / 49 * ‖R‖ := by
        rw [hs, hp]
        simp only [norm_mul, norm_pow, norm_inv, norm_div, Complex.norm_ofNat, hzn, hxC]
        field_simp
        ring
      rw [e2]
      refine fin ?_ (by norm_num)
      rw [hs, le_sub_iff_add_le, le_div_iff₀ hYR]
      push_cast
      field_simp
      linarith
    · rw [ite_eq_right i0] at h7
      have hs : shift i = 0 := by rw [shift, ite_eq_right (by omega)]
      by_cases hp : poleAt i = 0
      · rw [ite_eq_left hp] at h7
        have h8 : (G.getD i 0 : ℝ) ≤ K := by exact_mod_cast Nat.le_of_ble_eq_true h7
        have e2 : ‖(x : ℂ) ^ shift i * (7 / 4 * z * (((7 / 4 * z) ^ poleAt i)⁻¹ * R))‖ =
            7 / 4 * x * ‖R‖ := by
          rw [hs, hp]
          simp only [norm_mul, norm_div, Complex.norm_ofNat, hzn, pow_zero, inv_one, one_mul]
        rw [e2]
        refine fin ?_ (by positivity)
        rw [hs, Nat.cast_zero, sub_zero]
        have h9 : 7 / 4 * x ≤ 7 / (4 * q) := by
          calc 7 / 4 * x ≤ 7 / 4 * (1 / q) := mul_le_mul_of_nonneg_left hx (by norm_num)
            _ = _ := by field_simp
        refine (mul_le_mul_of_nonneg_right h9 (by positivity)).trans ?_
        have e3 : 7 / (4 * q) * (4 * q / 7 * (G.getD i 0 / Y)) = (G.getD i 0 : ℝ) / Y := by
          field_simp
        rw [e3]
        exact div_le_div_of_nonneg_right h8 hYR.le
      · rw [ite_eq_right hp] at h7
        have h8 : ((4 * q * G.getD i 0 : ℕ) : ℝ) ≤ (7 * K : ℕ) := by
          exact_mod_cast Nat.le_of_ble_eq_true h7
        push_cast at h8
        have hp1 : poleAt i = 1 := by
          have h9 := (simple (i - 1) (by omega)).2.1
          rw [Nat.sub_add_cancel (by omega)] at h9
          rw [poleAt, ite_eq_right i50] at hp ⊢
          omega
        have e2 : (x : ℂ) ^ shift i * (7 / 4 * z * (((7 / 4 * z) ^ poleAt i)⁻¹ * R)) = R := by
          rw [hs, hp1, pow_one, mul_inv_cancel_left₀ hT4, pow_zero, one_mul]
        rw [e2, ← one_mul ‖R‖]
        refine fin ?_ zero_le_one
        rw [hs, Nat.cast_zero, sub_zero, one_mul, le_div_iff₀ hYR]
        field_simp
        linarith

/-- The residual of one row of a column. -/
theorem residual_term {P : Panel} {w n k d : ℕ} {E : List ℕ} (hP : Column m P w n k E) (hm : 3 ≤ m)
    (hq : 2 ≤ q) (hY : 0 < Y) {i : ℕ} (hi : i < 51) (h : growStart q u G Y K i = true)
    (hr : resStart q u d (E.getD i 0) i = true) {σ x : ℝ} (hσ : |σ| = 1) (hx0 : 0 < x)
    (hx : x ≤ 1 / q) :
    ‖(x : ℂ) ^ shift i * (((σ * x : ℝ) : ℂ) * P.derC i ((σ * x : ℝ) : ℂ) -
      7 / 4 * ((σ * x : ℝ) : ℂ) * (sysRows.getD i ⟨[], []⟩).rhs
        (fun j => P.fnC j ((σ * x : ℝ) : ℂ)) (4 + 7 / 4 * ((σ * x : ℝ) : ℂ)))‖ ≤
      (u.getD i 0 : ℝ) * (d / 2 ^ P.p * x ^ m) := by
  have hq0 : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hz : |σ * x| = x := by rw [abs_mul, hσ, one_mul, abs_of_pos hx0]
  obtain ⟨-, h2, h3, -, -⟩ := growStart_sound hq0 hY h (x := σ * x) (hz.trans_le hx)
  set z : ℂ := ((σ * x : ℝ) : ℂ) with hzdef
  have hzn : ‖z‖ = x := by rw [hzdef, Complex.norm_real, Real.norm_eq_abs, hz]
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hzn]; exact hx0)
  have hx1 : x ≤ 1 / 2 := hx.trans (one_div_le_one_div_of_le (by norm_num) hqR)
  have h4 := hP.res_le hm hi hz0 (by rw [hzn]; linarith) h2
  rw [hzn] at h4
  set Pf := ‖pev (freeRow i).den (4 + 7 / 4 * z)‖ with hPf
  have hPf0 : 0 < Pf := norm_pos_iff.2 h2
  set D := deg (sysRows.getD i ⟨[], []⟩).den + 1 with hD
  set ρ := ‖z * P.derC i z - 7 / 4 * z * (sysRows.getD i ⟨[], []⟩).rhs (fun j => P.fnC j z)
    (4 + 7 / 4 * z)‖ with hρ
  have h5 : (2 : ℝ) ^ (E.getD i 0 + 1) * q * 4 ^ poleAt i * 10 ^ (freeRow i).den.length *
      (4 * q) ^ deg (freeRow i).den ≤ (q - 1) * 7 ^ poleAt i * (u.getD i 0) * d * 4 ^ D *
        lowFree q u i := by
    have h6 := Nat.le_of_ble_eq_true hr
    have h7 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h7]
    exact_mod_cast h6
  have hu : (0 : ℝ) ≤ u.getD i 0 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  -- the bound of the coefficients
  have h6 : (2 : ℝ) ^ (E.getD i 0 + 1) * q ≤
      (q - 1) * ((7 / 4) ^ poleAt i * (u.getD i 0) * d * 4 ^ D * Pf) := by
    have h7 := h5.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have h8 : (0 : ℝ) < 4 ^ poleAt i * 10 ^ (freeRow i).den.length *
      (4 * q) ^ deg (freeRow i).den := by positivity
    refine le_of_mul_le_mul_right ?_ h8
    have e1 : (7 : ℝ) ^ poleAt i = (7 / 4) ^ poleAt i * 4 ^ poleAt i := by
      rw [← mul_pow]; norm_num
    rw [e1] at h7
    linarith
  have h7 : 1 / (1 - x) ≤ q / (q - 1) := by
    rw [div_le_div_iff₀ (by linarith) hq1]
    have h8 : x * q ≤ 1 := by
      calc x * q ≤ 1 / q * q := mul_le_mul_of_nonneg_right hx (by linarith)
        _ = 1 := by field_simp
    linarith
  have h8 : ρ ≤ (u.getD i 0 : ℝ) * (d / 2 ^ P.p * x ^ ordAt m i) := by
    have hA : (0 : ℝ) < 4 ^ D * (7 / 4) ^ poleAt i * Pf * 2 ^ P.p := by positivity
    refine le_of_mul_le_mul_right (h4.trans ?_) hA
    have h9 : (2 : ℝ) ^ (E.getD i 0 + 1) * (q / (q - 1)) ≤
        (7 / 4) ^ poleAt i * (u.getD i 0) * d * 4 ^ D * Pf := by
      rw [mul_div_assoc', div_le_iff₀ hq1]; linarith
    calc (2 : ℝ) ^ (E.getD i 0 + 1) * x ^ ordAt m i / (1 - x) =
          2 ^ (E.getD i 0 + 1) * (1 / (1 - x)) * x ^ ordAt m i := by ring
      _ ≤ 2 ^ (E.getD i 0 + 1) * (q / (q - 1)) * x ^ ordAt m i := by gcongr
      _ ≤ (7 / 4) ^ poleAt i * (u.getD i 0) * d * 4 ^ D * Pf * x ^ ordAt m i := by gcongr
      _ = _ := by field_simp
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans_eq ?_
  conv_rhs => rw [← shift_add hm i, pow_add]
  ring

/-- **The difference at `z = ± 1 / q`** between an admitted solution and a combination of columns
that is exact up to the order `m` at `z = 0`. -/
theorem start_le {S : SysData} (hS : IsFinal S) {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ} {W : ℕ → ℂ → ℂ}
    (hW : Continued S F g W) (hm : 3 ≤ m) (hq : 2 ≤ q) (hY : 0 < Y) (hK : K < m * Y) {C : ℕ}
    {P : ℕ → Panel} {w n k d : ℕ → ℕ} {E : ℕ → List ℕ}
    (hP : ∀ c < C, Column m (P c) (w c) (n c) (k c) (E c))
    (hg : ∀ i < 51, growStart q u G Y K i = true)
    (hr : ∀ c < C, ∀ i < 51, resStart q u (d c) ((E c).getD i 0) i = true) {a : ℕ → ℝ}
    (hO : ∀ i < 51, (fun z : ℂ => W i (4 + 7 / 4 * z) -
      ∑ c ∈ Finset.range C, (a c : ℂ) * (P c).fnC i z) =O[𝓝[≠] 0] fun z => z ^ ordAt m i)
    {σ : ℝ} (hσ : |σ| = 1) {i : ℕ} (hi : i < 51) :
    ‖W i (4 + 7 / 4 * ((σ * (1 / q) : ℝ) : ℂ)) -
      ∑ c ∈ Finset.range C, (a c : ℂ) * (P c).fnC i ((σ * (1 / q) : ℝ) : ℂ)‖ ≤
      (u.getD i 0 : ℝ) * q ^ shift i *
        ((∑ c ∈ Finset.range C, |a c| * (d c / 2 ^ (P c).p)) / (q ^ m * (m - K / Y))) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hσ0 : σ ≠ 0 := fun h => by rw [h, abs_zero] at hσ; exact zero_ne_one hσ
  have hκ : (K : ℝ) / Y < m := by rw [div_lt_iff₀ hYR]; exact_mod_cast hK
  set δ := ∑ c ∈ Finset.range C, |a c| * (d c / 2 ^ (P c).p) with hδ
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun c _ => by positivity
  let e : ℝ → ℕ → ℂ := fun x i => W i (4 + 7 / 4 * ((σ * x : ℝ) : ℂ)) -
    ∑ c ∈ Finset.range C, (a c : ℂ) * (P c).fnC i ((σ * x : ℝ) : ℂ)
  let e' : ℝ → ℕ → ℂ := fun x i => 7 / 4 * σ * (sysRows.getD i ⟨[], []⟩).rhs
      (fun j => W j (4 + 7 / 4 * ((σ * x : ℝ) : ℂ))) (4 + 7 / 4 * ((σ * x : ℝ) : ℂ)) -
    ∑ c ∈ Finset.range C, (a c : ℂ) * ((P c).derC i ((σ * x : ℝ) : ℂ) * σ)
  have hu (i : ℕ) (hi : i < 51) : (0 : ℝ) < u.getD i 0 := by
    exact_mod_cast (growStart_sound hq0 hY (hg i hi) (x := 0) (by rw [abs_zero]; positivity)).1
  have hz (x : ℝ) (hx : 0 < x) : |σ * x| = x := by rw [abs_mul, hσ, one_mul, abs_of_pos hx]
  -- the derivative of the difference
  have hder (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) (1 / q)) (i : ℕ) (hi : i < 51) :
      HasDerivAt (fun x => e x i) (e' x i) x := by
    have h1 : HasDerivAt (fun x : ℝ => ((σ * x : ℝ) : ℂ)) (σ : ℂ) x := by
      have := ((hasDerivAt_id x).const_mul σ).ofReal_comp
      simpa using this
    have h2 : HasDerivAt (fun x : ℝ => 4 + 7 / 4 * ((σ * x : ℝ) : ℂ)) (7 / 4 * σ : ℂ) x :=
      (h1.const_mul (7 / 4 : ℂ)).const_add 4
    have h3 : |σ * x| ≤ 1 / 2 := by
      rw [hz x hx.1]
      exact hx.2.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq))
    have h4 : 0 < (4 + 7 / 4 * ((σ * x : ℝ) : ℂ)).re := by
      have e1 : 4 + 7 / 4 * ((σ * x : ℝ) : ℂ) = ((4 + 7 / 4 * (σ * x) : ℝ) : ℂ) := by push_cast; rfl
      rw [e1, Complex.ofReal_re]
      linarith [(abs_le.1 h3).1]
    have h5 := hW.deriv _ h4 (fun j hj => by
      rw [hS.n] at hj
      rw [den_sysRows hS hj, den_free hj]
      refine mul_ne_zero (pow_ne_zero _ ?_)
        (growStart_sound hq0 hY (hg j hj) (by rw [hz x hx.1]; exact hx.2)).2.1
      have e1 : 4 + 7 / 4 * ((σ * x : ℝ) : ℂ) - 4 = ((7 / 4 * (σ * x) : ℝ) : ℂ) := by
        push_cast; ring
      rw [e1]
      exact_mod_cast mul_ne_zero (by norm_num) (mul_ne_zero hσ0 hx.1.ne')) i
        (by rw [hS.n]; exact hi)
    rw [rhs_sysRows hS hi] at h5
    refine ((h5.comp x h2).sub (HasDerivAt.fun_sum fun c _ =>
      (((P c).hasDerivAt_fnC i _).comp x h1).const_mul (a c : ℂ))).congr_deriv ?_
    simp only [e']; ring
  -- the terms of the equation
  have heq (x : ℝ) (i : ℕ) : (x : ℂ) * e' x i =
      7 / 4 * ((σ * x : ℝ) : ℂ) * (sysRows.getD i ⟨[], []⟩).rhs (e x)
        (4 + 7 / 4 * ((σ * x : ℝ) : ℂ)) -
      ∑ c ∈ Finset.range C, (a c : ℂ) * (((σ * x : ℝ) : ℂ) * (P c).derC i ((σ * x : ℝ) : ℂ) -
        7 / 4 * ((σ * x : ℝ) : ℂ) * (sysRows.getD i ⟨[], []⟩).rhs
          (fun j => (P c).fnC j ((σ * x : ℝ) : ℂ)) (4 + 7 / 4 * ((σ * x : ℝ) : ℂ))) := by
    simp only [e, e', rhs_comb _ (fun c => (a c : ℂ)), mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    push_cast
    have h1 : ∑ c ∈ Finset.range C, (x : ℂ) * ((a c : ℂ) * ((P c).derC i (σ * x) * σ)) =
        ∑ c ∈ Finset.range C, (a c : ℂ) * (σ * x * (P c).derC i (σ * x)) :=
      Finset.sum_congr rfl fun c _ => by ring
    have h2 : ∑ c ∈ Finset.range C, 7 / 4 * ((σ : ℂ) * x) * ((a c : ℂ) *
        (sysRows.getD i ⟨[], []⟩).rhs (fun j => (P c).fnC j (σ * x)) (4 + 7 / 4 * (σ * x))) =
        ∑ c ∈ Finset.range C, (a c : ℂ) * (7 / 4 * (σ * x) *
          (sysRows.getD i ⟨[], []⟩).rhs (fun j => (P c).fnC j (σ * x)) (4 + 7 / 4 * (σ * x))) :=
      Finset.sum_congr rfl fun c _ => by ring
    rw [h1, h2]; ring
  have key := norm_le_of_order (n := 51) (D := fun x i => (x : ℂ) ^ shift i * e x i)
    (D' := fun x i => (shift i : ℂ) * (x : ℂ) ^ (shift i - 1) * e x i + (x : ℂ) ^ shift i * e' x i)
    (w := fun i => (u.getD i 0 : ℝ)) (b := 1 / q) (κ := K / Y) (δ := δ) (m := m)
    (fun i => hu i i.2) hδ0
    (fun x hx i => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ shift i)
          ((shift i : ℂ) * (x : ℂ) ^ (shift i - 1)) x := by
        exact (((hasDerivAt_id x).ofReal_comp).pow (shift i)).congr_deriv (by simp)
      exact h1.mul (hder x hx i i.2))
    (fun x hx M hM hd i => by
      have hx0 := hx.1
      have g1 := growth_term hq0 hY i.2 (hg i i.2) hσ hx.1 hx.2 hM (d := e x)
        fun j hj => hd ⟨j, hj⟩
      have g2 : ‖(x : ℂ) ^ shift i * ∑ c ∈ Finset.range C, (a c : ℂ) * (((σ * x : ℝ) : ℂ) *
          (P c).derC i ((σ * x : ℝ) : ℂ) - 7 / 4 * ((σ * x : ℝ) : ℂ) *
            (sysRows.getD i ⟨[], []⟩).rhs (fun j => (P c).fnC j ((σ * x : ℝ) : ℂ))
              (4 + 7 / 4 * ((σ * x : ℝ) : ℂ)))‖ ≤ (u.getD i 0 : ℝ) * (δ * x ^ m) := by
        rw [Finset.mul_sum, hδ, Finset.sum_mul, Finset.mul_sum]
        refine norm_sum_le_of_le _ fun c hc => ?_
        have hc' := Finset.mem_range.1 hc
        have g3 := residual_term (hP c hc') hm hq hY i.2 (hg i i.2) (hr c hc' i i.2) hσ hx.1 hx.2
        rw [mul_left_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left g3 (abs_nonneg _)).trans_eq ?_
        ring
      have g4 : (x : ℂ) * ((shift i : ℂ) * (x : ℂ) ^ (shift i - 1) * e x i +
          (x : ℂ) ^ shift i * e' x i) = (shift i : ℂ) * ((x : ℂ) ^ shift i * e x i) +
            (x : ℂ) ^ shift i * ((x : ℂ) * e' x i) := by
        rcases Nat.eq_zero_or_pos (shift i) with h0 | h0
        · rw [h0]; simp
        · have : (x : ℂ) ^ shift i = x * (x : ℂ) ^ (shift i - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel h0]
          rw [this]; ring
      have g5 : x * ‖(shift i : ℂ) * (x : ℂ) ^ (shift i - 1) * e x i +
          (x : ℂ) ^ shift i * e' x i‖ = ‖(shift i : ℂ) * ((x : ℂ) ^ shift i * e x i) +
            (x : ℂ) ^ shift i * ((x : ℂ) * e' x i)‖ := by
        rw [← g4, norm_mul (x : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      have g7 := (norm_sub_le _ _).trans (add_le_add g1 g2)
      rw [← mul_sub, ← heq] at g7
      have g6 := mul_le_mul_of_nonneg_left (hd i) (Nat.cast_nonneg (α := ℝ) (shift i))
      rw [g5]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (shift i : ℂ), Complex.norm_natCast]
      refine (add_le_add g6 g7).trans_eq ?_
      ring)
    hκ (C := ∑ i : Fin 51, |Classical.choose (hO i i.2).bound|) ?_ (x := 1 / q)
    ⟨by positivity, le_rfl⟩ ⟨i, hi⟩
  · have h1 : ‖((1 / q : ℝ) : ℂ) ^ shift i * e (1 / q) i‖ = (1 / q) ^ shift i * ‖e (1 / q) i‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 := h1.symm.trans_le key
    have h3 : (0 : ℝ) < q ^ shift i := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3.le
    have e1 : (q : ℝ) ^ shift i * ((1 / q) ^ shift i * ‖e (1 / q) i‖) = ‖e (1 / q) i‖ := by
      rw [← mul_assoc, ← mul_pow, mul_one_div_cancel hqR.ne', one_pow, one_mul]
    rw [e1] at h4
    refine h4.trans_eq ?_
    rw [one_div, inv_pow]
    have : (m : ℝ) - K / Y ≠ 0 := (sub_pos.2 hκ).ne'
    field_simp
  · have h1 : Tendsto (fun x : ℝ => ((σ * x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Continuous.tendsto' (by fun_prop) (0 : ℝ) (0 : ℂ) (by simp)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.2 (mul_ne_zero hσ0 (ne_of_gt hx))
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i : Fin 51, ‖e x i‖ ≤
        Classical.choose (hO i i.2).bound * ‖((σ * x : ℝ) : ℂ) ^ ordAt m i‖ :=
      eventually_all.2 fun i => h1.eventually (Classical.choose_spec (hO i i.2).bound)
    filter_upwards [h2, self_mem_nhdsWithin] with x hx hx0 i
    have hx0 : 0 < x := hx0
    set A := Classical.choose (hO i i.2).bound with hA
    have h3 := hx i
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, hz x hx0] at h3
    have h4 : |A| ≤ ∑ i : Fin 51, |Classical.choose (hO i i.2).bound| :=
      Finset.single_le_sum (f := fun i : Fin 51 => |Classical.choose (hO i i.2).bound|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h5 : (1 : ℝ) ≤ u.getD i 0 := by
      have := hu i i.2
      exact_mod_cast this
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    calc x ^ shift i * ‖e x i‖ ≤ x ^ shift i * (|A| * x ^ ordAt m i) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |A| * x ^ m := by
          conv_rhs => rw [← shift_add hm i, pow_add]
          ring
      _ ≤ (∑ i : Fin 51, |Classical.choose (hO i i.2).bound|) * x ^ m := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h5

/-- **The start of a chain of discs**: the bound at `z = ± 1 / q` for the first `N` functions, with
the weights `v` and one error `e c` for each column. -/
theorem start_at {S : SysData} (hS : IsFinal S) {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ} {W : ℕ → ℂ → ℂ}
    (hW : Continued S F g W) (hm : 3 ≤ m) (hq : 2 ≤ q) (hY : 0 < Y) (hK : K < m * Y) {C : ℕ}
    {P : ℕ → Panel} {w n k d : ℕ → ℕ} {E : ℕ → List ℕ}
    (hP : ∀ c < C, Column m (P c) (w c) (n c) (k c) (E c))
    (hg : ∀ i < 51, growStart q u G Y K i = true)
    (hr : ∀ c < C, ∀ i < 51, resStart q u (d c) ((E c).getD i 0) i = true) {a : ℕ → ℝ}
    (hO : ∀ i < 51, (fun z : ℂ => W i (4 + 7 / 4 * z) -
      ∑ c ∈ Finset.range C, (a c : ℂ) * (P c).fnC i z) =O[𝓝[≠] 0] fun z => z ^ ordAt m i)
    {σ : ℝ} (hσ : |σ| = 1) {N Λ : ℕ} (hN : N ≤ 51) {v : List ℕ}
    (hv : ∀ i < N, u.getD i 0 * q ^ shift i ≤ Λ * v.getD i 0) {e : ℕ → ℝ}
    (he : ∀ c < C, Λ * (d c / 2 ^ (P c).p) / (q ^ m * (m - K / Y)) ≤ e c) {i : ℕ} (hi : i < N) :
    ‖W i (4 + 7 / 4 * ((σ * (1 / q) : ℝ) : ℂ)) -
      ∑ c ∈ Finset.range C, (a c : ℂ) * (P c).fnC i ((σ * (1 / q) : ℝ) : ℂ)‖ ≤
      (v.getD i 0 : ℝ) * ∑ c ∈ Finset.range C, |a c| * e c := by
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hκ : (0 : ℝ) < m - K / Y := by
    rw [sub_pos, div_lt_iff₀ hYR]; exact_mod_cast hK
  have h1 : (u.getD i 0 : ℝ) * q ^ shift i ≤ Λ * v.getD i 0 := by exact_mod_cast hv i hi
  refine (start_le hS hW hm hq hY hK hP hg hr hO hσ (hi.trans_le hN)).trans
    ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_)
  rw [mul_comm (Λ : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (he c (Finset.mem_range.1 hc)) (abs_nonneg _))
  ring

end QED.FourLoop.SetThree.Num.Final
end
