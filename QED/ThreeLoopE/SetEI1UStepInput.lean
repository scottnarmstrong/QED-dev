/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1UStepData
public import QED.ThreeLoopE.SetEI1UStepPrim
public import QED.Polylog.MovingWordValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import QED.Polylog.MovingWordConst

/-!
# The five numbers as sums of products of words at infinity

The numbers `M 0`, `valLa`, `valL`, `valY`, `valMc + valN` of `I1UData` are the values of the
symbolic sums `i1uIn1, …, i1uIn5` at the letters `i1uLet d p`.
-/

@[expose] public section

open Set Filter Real QED.Polylog
open QED.TwoLoop.UnitXClose (dilogI)
open scoped Topology

namespace QED.ThreeLoopE

namespace I1UData

/-- The dilogarithm as a word at infinity. -/
theorem mwordInf_one_pair {x : ℝ} (hx : 0 < x) : mwordInf [1, x] = -D x := by
  have w1 : ∀ r ∈ [1, x], (0 : ℝ) ≤ r := by simp [hx.le]
  have w2 : ∀ r ∈ [(1 : ℝ), 1], (0 : ℝ) ≤ r := by simp
  have w3 : ∀ r ∈ [(1 : ℝ)], (0 : ℝ) ≤ r := by simp
  obtain ⟨_, hD0⟩ : ∃ D', HasDerivAt D D' x := by
    have h : (1 : ℝ) - x ≠ 1 := by simpa using hx.ne'
    exact ⟨_, (i1J3_hasDerivAt_dilogI h).comp x ((hasDerivAt_id x).const_sub 1)⟩
  obtain ⟨_, hD1⟩ : ∃ D', HasDerivAt D D' 1 := by
    have h : (1 : ℝ) - 1 ≠ 1 := by simp
    exact ⟨_, (i1J3_hasDerivAt_dilogI h).comp 1 ((hasDerivAt_id 1).const_sub 1)⟩
  have D1 : D 1 = 0 := by simp [D, dilogI]
  -- the word on `(0, u)`
  have key : ∀ u > 0, mword [1, x] u =
      D ((u + x) / (u + 1)) - D x + mword [1, 1] u - log x * mword [1] u := fun u hu => by
    refine mword_eq_of_deriv (B := u + 1) (c := 0) (d := fun y => (y + 1)⁻¹ * mword [x] y)
      (g := fun u => D ((u + x) / (u + 1)) - D x + mword [1, 1] u - log x * mword [1] u)
      (fun y hy => mword_hasDerivAt w1 hy.1) (fun y hy => ?_) (by simpa using mword_reg_zero w1) ?_
        ⟨hu, by linarith⟩
    · have hy0 : 0 < y := hy.1
      have hr : HasDerivAt (fun y => D ((y + x) / (y + 1)))
          ((y + 1)⁻¹ * (log (y + x) - log (y + 1))) y := by
        rcases eq_or_ne x 1 with rfl | hx1
        · simp only [sub_self, mul_zero]
          refine (hasDerivAt_const y (D 1)).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hy0] with z hz
          rw [div_self (by linarith [mem_Ioi.1 hz])]
        · have h1 : y + 1 ≠ 0 := by positivity
          have h2 : (y + x) / (y + 1) ≠ 1 := by
            rw [ne_eq, div_eq_one_iff_eq h1]; simpa using hx1
          have h3 : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
          refine ((D_hasDerivAt (by positivity) h2).comp y
            (((hasDerivAt_id y).add_const x).div ((hasDerivAt_id y).add_const 1) h1)).congr_deriv ?_
          have h4 : 1 - (y + x) / (y + 1) = (1 - x) / (y + 1) := by field_simp; ring
          simp only [id, h4, log_div (by positivity : y + x ≠ 0) h1]
          field_simp
          ring
      refine (((hr.sub_const (D x)).add (mword_hasDerivAt w2 hy0)).sub
        ((mword_hasDerivAt w3 hy0).const_mul (log x))).congr_deriv ?_
      have h5 : mword [] y = 1 := by simp [mword]
      rw [h5, mword_singleton one_pos hy0, mword_singleton hx hy0, log_one]
      ring
    · have hf : HasDerivAt (fun u : ℝ => (u + x) / (u + 1)) (1 - x) 0 := by
        simpa using frac_hasDerivAt (α := 1) (β := x) one_pos
      have h1 := mwordReg_of_hasDerivAt
        (HasDerivAt.comp (h₂ := D) 0 (by simpa using hD0) hf)
      have h2 := ((h1.sub (mwordReg_const _ (D x))).add (mword_reg_zero w2)).sub
        ((mword_reg_zero w3).const_mul (log x))
      simpa using h2
  have h1 : MwordReg atTop (fun u => D ((u + x) / (u + 1))) 0 := by
    have hr := (((hasDerivAt_id (0 : ℝ)).const_mul x).const_add 1).div
      (((hasDerivAt_id (0 : ℝ)).const_mul 1).const_add 1) (by simp)
    have hf := HasDerivAt.comp (h₂ := D) (h := fun s : ℝ => (1 + x * s) / (1 + 1 * s)) 0
      (by simpa using hD1) hr
    obtain ⟨C, hC⟩ := hf.isBigO_sub.bound
    refine ⟨0, Polynomial.coeff_zero 0, fun n => ?_⟩
    simp only [Polynomial.eval_zero, sub_zero]
    refine mword_remainder_atTop (A := C) (δ := 1) one_pos ?_ n
    filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.mono_right nhdsWithin_le_nhds).eventually hC,
      eventually_gt_atTop 0] with u h2 hu
    have h3 : (1 + x * u⁻¹) / (1 + 1 * u⁻¹) = (u + x) / (u + 1) := by field_simp
    simp only [Function.comp_apply, mul_zero, add_zero, div_one, D1, sub_zero, h3, norm_eq_abs,
      abs_inv, abs_of_pos hu] at h2
    rwa [rpow_neg_one]
  have h2 := ((h1.sub (mwordReg_const _ (D x))).add (mword_reg_atTop w2)).sub
    ((mword_reg_atTop w3).const_mul (log x))
  rw [mwordInf_c1, mwordInf_c11] at h2
  have h3 := (mword_reg_atTop w1).unique_atTop (h2.congr ?_)
  · rw [h3]; ring
  · filter_upwards [eventually_gt_atTop 0] with u hu using (key u hu).symm

theorem D_eq {x : ℝ} (hx : 0 < x) : D x = -mwordInf [1, x] := by
  rw [mwordInf_one_pair hx, neg_neg]

theorem log_eq {x : ℝ} (hx : 0 < x) : log x = -mwordInf [x] := by
  rw [mwordInf_singleton hx, neg_neg]

/-! ### Principal values of short words -/

variable {a c c' : ℝ}

theorem mword_one_eq (ha : 0 < a) (hc : 0 < c) :
    mword [c] a = mwordInf [c / (a + c)] - mwordInf [1] := by
  rw [mword_eq_moeb ha (by simpa using hc)]
  simp [mwordComb, mwordMoeb]
  ring

theorem mword_two_eq (ha : 0 < a) (hc : 0 < c) (hc' : 0 < c') : mword [c, c'] a =
    mwordInf [c / (a + c), c' / (a + c')] - mwordInf [c / (a + c), 1] -
      mwordInf [1, c' / (a + c')] + mwordInf [1, 1] := by
  rw [mword_eq_moeb ha (by simp [hc, hc'])]
  simp [mwordComb, mwordMoeb]
  ring

theorem pvWord_nil (ha : 0 < a) : pvWord a [] = mwordInf [a] - mwordInf [1] := by
  simp [pvWord, mwordConv, mwordComb, mwordMoeb, mwordInf_c0, log_eq ha]
  ring

theorem pvWord_one (ha : 0 < a) (hc : 0 < c) : pvWord a [c] =
    mwordInf [0, c + a] - mwordInf [1, c / (a + c)] + mwordInf [1, 1] +
      (mwordInf [c / (a + c)] - mwordInf [1]) * mwordInf [a] := by
  simp [pvWord, mwordConv, mwordComb, mwordMoeb, mwordInf_c0, log_eq ha,
    mword_one_eq ha hc]
  ring

theorem pvWord_two (ha : 0 < a) (hc : 0 < c) (hc' : 0 < c') : pvWord a [c, c'] =
    mwordInf [0, c + a] * (mwordInf [c' / (a + c')] - mwordInf [1]) +
      mwordInf [0, c + a, c' + a] -
      (mwordInf [1, c / (a + c), c' / (a + c')] - mwordInf [1, c / (a + c), 1] -
        mwordInf [1, 1, c' / (a + c')] + mwordInf [1, 1, 1]) +
      (mwordInf [c / (a + c), c' / (a + c')] - mwordInf [c / (a + c), 1] -
        mwordInf [1, c' / (a + c')] + mwordInf [1, 1]) * mwordInf [a] := by
  simp [pvWord, mwordConv, mwordComb, mwordMoeb, mwordInf_c0, log_eq ha,
    mword_one_eq ha hc', mword_two_eq ha hc hc']
  ring

/-! ### The inputs -/

/-- The letters of the inputs in terms of the constants. -/
noncomputable def letter (d : I1UData) (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => p
  | 3 => d.a
  | 4 => d.c₃ / (d.b + d.c₃)
  | 5 => p / (d.a + p)
  | 6 => p + d.a
  | 7 => d.c₂
  | 8 => d.c₂ / (d.x * d.a)
  | 9 => d.c₅ / (d.b + d.c₅)
  | 10 => d.b
  | 11 => d.c₅
  | 12 => d.c₂ + d.b
  | 13 => d.c₃ + d.b
  | 14 => d.c₅ + d.a
  | 15 => d.c₂ / (d.b + d.c₂)
  | 16 => d.c₅ / (d.a + d.c₅)
  | 17 => d.c₂ / (d.k * d.c₃)
  | 18 => exp d.l
  | 19 => d.c₅ + d.b
  | 20 => d.x * d.a / d.c₄
  | 21 => d.c₄
  | 22 => d.c₂ / d.c₄
  | 23 => d.k * d.c₃ / d.c₄
  | 24 => d.c₄ + d.a
  | 25 => d.c₄ + d.b
  | 26 => d.c₄ / (d.a + d.c₄)
  | 27 => d.c₄ / (d.b + d.c₄)
  | _ => 0

/-- Unfold the value of an input. -/
macro "i1u_input" "[" F:ident "," h:ident "]" : tactic =>
  `(tactic| simp only [$F:ident, MwordTable.inputValue, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, MwordSum.poly, List.foldr_cons,
      List.foldr_nil, mwordK_nil, zero_mul, add_zero, mul_one, Int.cast_one, Int.cast_neg,
      $h:ident, letter])

variable (d : I1UData) {p s y : ℝ} {C K : ℕ → ℝ → ℝ}

theorem l_eq : d.l = -mwordInf [exp d.l] := by rw [mwordInf_singleton (exp_pos _), log_exp, neg_neg]

theorem M_zero_eq (h : ∀ i, C i y = d.letter p i) :
    d.M 0 = MwordTable.inputValue s C K i1uIn1 y := by
  have h2 := d.c₂_pos
  have h4 := d.c₄_pos
  have hx := d.x_pos
  have ha := d.a_pos
  have e : log (d.x * d.a / d.c₂) = mwordInf [d.c₂ / (d.x * d.a)] := by
    rw [mwordInf_singleton (by positivity), ← log_inv, inv_div]
  rw [M_zero, e, D_eq (by positivity), D_eq (by positivity), l_eq]
  i1u_input [i1uIn1, h]
  ring

theorem valLa_eq (h : ∀ i, C i y = d.letter p i) :
    d.valLa = MwordTable.inputValue s C K i1uIn2 y := by
  rw [valLa, pvWord_nil d.a_pos, pvWord_one d.a_pos d.c₄_pos, l_eq]
  i1u_input [i1uIn2, h]
  ring

theorem valLa_sub_eq (h : ∀ i, C i y = d.letter p i) :
    d.valLa - d.valL d.c₂ = MwordTable.inputValue s C K i1uIn3 y := by
  rw [valLa, valL, pvWord_nil d.a_pos, pvWord_one d.a_pos d.c₄_pos, l_eq]
  i1u_input [i1uIn3, h]
  ring

theorem valY_eq (h : ∀ i, C i y = d.letter p i) :
    d.valY d.c₅ = MwordTable.inputValue s C K i1uIn4 y := by
  have h4 := d.c₄_pos
  have hx := d.x_pos
  have ha := d.a_pos
  rw [valY, pvWord_one ha d.c₅_pos, log_eq ha, log_eq (by positivity : 0 < d.x * d.a / d.c₄)]
  i1u_input [i1uIn4, h]
  ring

theorem valMc_add_valN_eq (hp : 0 < p) (h : ∀ i, C i y = d.letter p i) :
    d.valMc p + d.valN = MwordTable.inputValue s C K i1uIn5 y := by
  have h2 := d.c₂_pos
  have h3 := d.c₃_pos
  have h4 := d.c₄_pos
  have h5 := d.c₅_pos
  have hx := d.x_pos
  have ha := d.a_pos
  have hb := d.b_pos
  have hk := d.k_pos
  have e : log (d.x * d.a / d.c₂) = mwordInf [d.c₂ / (d.x * d.a)] := by
    rw [mwordInf_singleton (by positivity), ← log_inv, inv_div]
  rw [valMc, valM, M_zero, valP, valN, N_zero, valLa, valL, valY, e,
    log_eq ha, log_eq (by positivity : 0 < d.x * d.a / d.c₄),
    log_eq (by positivity : 0 < d.c₂ / (d.k * d.c₃)),
    log_eq (by positivity : 0 < d.k * d.c₃ / d.c₄),
    D_eq (by positivity : 0 < d.x * d.a / d.c₄), D_eq (by positivity : 0 < d.c₂ / d.c₄),
    D_eq (by positivity : 0 < d.k * d.c₃ / d.c₄), pvWord_nil ha, pvWord_nil hb,
    pvWord_one ha h4, pvWord_one ha h5, pvWord_one ha hp, pvWord_one hb h2, pvWord_one hb h3,
    pvWord_one hb h5, pvWord_two ha hp h4, pvWord_two ha h4 hp, pvWord_two ha h5 hp,
    pvWord_two hb h2 h4, pvWord_two hb h3 h4, pvWord_two hb h5 h3, pvWord_two hb h5 h4, l_eq]
  i1u_input [i1uIn5, h]
  ring

end I1UData

end QED.ThreeLoopE
