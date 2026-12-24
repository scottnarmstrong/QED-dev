/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BInf
public import QED.ThreeLoopE.SetEI1BInfBridge
public import QED.ThreeLoopE.SetEI1BInfChk
import Mathlib.Tactic.FinCases

/-!
# Side B, chart `gt`: the four regularized values at `s = ∞` are zero

`i1B_family`: the nine letters of the chart as functions of `g`. With it the checks of
`SetEI1BInfChk` give `I1BInfZero` for the four tables, and `i1BA_mem_class`: `s / (w (1 + s))`
times the row pair is in the class, without hypotheses.
-/

@[expose] public section

open Real Set QED.Polylog QED.Polylog.MwordPacked Filter Topology

namespace QED.ThreeLoopE

namespace I1BInf

/-- The kernels in `g`: `g`, `g + 1`, `2 g + 1` and three quadratic polynomials without positive
zeros, as logarithmic derivatives. -/
noncomputable def ker : ℕ → ℝ → ℝ
  | 0, g => (g + 0)⁻¹
  | 1, g => (g + 1)⁻¹
  | 2, g => (g + 1 / 2)⁻¹
  | 3, g => (4 * g + 2) / (2 * g ^ 2 + 2 * g + 1)
  | 4, g => (2 * g + 1) / (g ^ 2 + g + 1)
  | 5, g => (6 * g + 3) / (3 * g ^ 2 + 3 * g + 1)
  | _, _ => 0

/-- The derivatives of the letters. -/
noncomputable def letD (i : ℕ) (g : ℝ) : ℝ :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => -(2 * g) / (g + 1) ^ 3
  | 3 => -(2 * g * (g + 1)) / (2 * g ^ 2 + 2 * g + 1) ^ 2
  | 4 => -1 / (g + 1) ^ 2
  | 5 => 1 / (g + 1) ^ 2
  | 6 => -(4 * g * (g + 1)) / (2 * g ^ 2 + 2 * g + 1) ^ 2
  | 7 => -(g ^ 2 + 2 * g) / (g ^ 2 + g + 1) ^ 2
  | _ => -(3 * g ^ 2 + 2 * g) / (3 * g ^ 2 + 3 * g + 1) ^ 2

/-- The limit letters. -/
noncomputable def limL (i : ℕ) : ℝ := if i = 0 then 0 else 1

theorem ker_good (B : ℝ) (k : ℕ) : MwordGood ker 0 B k := by
  have hc (h : k ≠ 0) : ContinuousOn (ker k) (Ici 0) := by
    match k with
    | 0 => exact absurd rfl h
    | 1 | 2 | 3 | 4 | 5 =>
      intro t (ht : 0 ≤ t)
      refine ContinuousAt.continuousWithinAt ?_
      unfold ker
      fun_prop (disch := positivity)
    | _ + 6 => exact continuousOn_const
  refine ⟨fun h t => by simp [h, ker], ?_, fun h b _ => ?_⟩
  · rcases eq_or_ne k 0 with rfl | h
    · intro t ht
      have := ht.1.ne'
      refine ContinuousAt.continuousWithinAt ?_
      change ContinuousAt (fun g : ℝ => (g + 0)⁻¹) t
      fun_prop (disch := simpa using this)
    · exact (hc h).mono fun t ht => ht.1.le
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
      ((hc h).mono fun t ht => ht.1)
    exact ⟨M, fun t ht => hM t ⟨ht.1.le, ht.2⟩⟩

theorem let_deriv {g : ℝ} (hg : 0 < g) (i : ℕ) :
    HasDerivAt (fun g => i1WB2SGt g i) (letD i g) g := by
  have h1 := hasDerivAt_id' g
  have n1 := (h1.const_mul 2).add_const 1
  have d1 := h1.add_const 1
  have q (a : ℝ) : HasDerivAt (fun g => a * g ^ 2 + a * g + 1) (a * (2 * g) + a) g := by
    simpa using (((h1.pow 2).const_mul a).add (h1.const_mul a)).add_const 1
  have q1 : HasDerivAt (fun g : ℝ => g ^ 2 + g + 1) (2 * g + 1) g := by
    simpa using ((h1.pow 2).add h1).add_const 1
  match i with
  | 0 => exact hasDerivAt_const g 0
  | 1 => exact hasDerivAt_const g 1
  | 2 =>
    refine (n1.div (d1.pow 2) (pow_pos (by positivity) 2).ne').congr_deriv ?_
    simp only [letD, Pi.pow_apply]; field_simp; ring
  | 3 =>
    refine ((d1.pow 2).div (q 2) (by positivity)).congr_deriv ?_
    simp only [letD, Pi.pow_apply]; field_simp; ring
  | 4 =>
    refine ((hasDerivAt_const g 1).div d1 (by positivity)).congr_deriv ?_
    simp only [letD]; field_simp; ring
  | 5 =>
    refine (n1.div d1 (by positivity)).congr_deriv ?_
    simp only [letD]; field_simp; ring
  | 6 =>
    refine (n1.div (q 2) (by positivity)).congr_deriv ?_
    simp only [letD]; field_simp; ring
  | 7 =>
    refine (d1.div q1 (by positivity)).congr_deriv ?_
    simp only [letD]; field_simp; ring
  | _ + 8 =>
    refine ((d1.mul n1).div (q 3) (by positivity)).congr_deriv ?_
    simp only [letD, Pi.mul_apply]; field_simp; ring

theorem let_near {i : ℕ} (hi : 0 < i) {x : ℝ} (h0 : 0 < x) :
    |i1WB2SGt x i - 1| ≤ 4 * x := by
  have bd {n d : ℝ} (hd : 0 < d) (h2 : n - d ≤ 4 * x * d) (h3 : d - n ≤ 4 * x * d) :
      |n / d - 1| ≤ 4 * x := by
    rw [show n / d - 1 = (n - d) / d by field_simp, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact abs_le.2 ⟨by linarith, h2⟩
  match i with
  | 1 => simp only [i1WB2SGt, sub_self, abs_zero]; positivity
  | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
    simp only [i1WB2SGt]
    exact bd (by positivity) (by nlinarith [pow_pos h0 3, sq_nonneg x])
      (by nlinarith [pow_pos h0 3, sq_nonneg x])

theorem let_pos {g : ℝ} (hg : 0 < g) {i : ℕ} (hi : 0 < i) : 0 < i1WB2SGt g i := by
  match i with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp only [i1WB2SGt]; positivity

theorem gaps_val {g : ℝ} (hg : 0 < g) : ∀ p ∈ tab.gaps,
    (p.2.2.map fun k => (k.2 : ℝ) * ker k.1 g).sum * (i1WB2SGt g p.1 - i1WB2SGt g p.2.1) =
      letD p.1 g - letD p.2.1 g := by
  have := hg.ne'
  simp only [tab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ker, i1WB2SGt, letD]
    push_cast
    field_simp
    ring

/-- The letters of the chart `gt` as a family in `g`. -/
theorem i1B_family (B : ℝ) :
    MwordFamily tab B 0 (fun i g => i1WB2SGt g i) letD ker limL where
  zero _ := rfl
  zero' _ := rfl
  pos i hi _ y hy := let_pos hy.1 hi
  deriv i _ _ y hy := let_deriv hy.1 i
  cont i _ _ := by
    intro t ht
    have h0 := ht.1
    refine ContinuousAt.continuousWithinAt ?_
    match i with
    | 0 | 1 => exact continuousAt_const
    | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
      unfold letD
      fun_prop (disch := positivity)
  good := ker_good B
  gap p hp y hy := gaps_val hy.1 p hp
  lim_zero := rfl
  lim_pos i h0 hi := by
    have : i < 9 := hi
    interval_cases i <;> simp [MwordTable.leadOf, tab, limL]
  lead i h0 hi := by
    refine ⟨4, ?_⟩
    have : i < 9 := hi
    have e : (tab.leadOf i) = (0, 1) := by interval_cases i <;> rfl
    filter_upwards [Ioc_mem_nhdsGT one_pos] with y hy
    simpa [e, limL] using let_near h0 hy.1
  atom p hp := by simp [tab] at hp

theorem ker_ok : KerOk ker i1WB2GGt := by
  intro i hi
  interval_cases i <;> simp [ker, i1WB2GGt]

/-- **From an accepted check to the value zero.** -/
theorem infZero_of_check {T : List I1TabTerm} {q fuel : ℕ} (hq : q ≠ 0) {E m : Sum} {F : Target}
    (h : check b1 fuel E m F = true) (hT : tabMatch 1 b1 q T E = true)
    (hm : m.eval (digitProd (atomV limL a1)) = 0) (hF : AllZero (atomV limL a1) F) :
    I1BInfZero T := by
  intro g hg
  have h1 := (i1B_family (g + 1)).packed_eq tab_ok (Gaps.good_of_ok gaps_ok) row1
    (Table.wordOk words_ok) h (y := g) ⟨hg, by linarith⟩
  rw [hm, hF.value, tabMatch_eval (S := i1WB2SGt g) (G := i1WB2GGt) (o := 1) rfl rfl ker_ok hT,
    add_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hq)

/-! ### The constants -/

/-- The value of a limit word. -/
theorem atomV_eq {At : Table} {i : ℕ} {w : List ℕ} (h : atomWord At i = w) :
    atomV limL At i = mwordInf (w.map limL) := by rw [atomV, h]

/-- The values of the `26` limit words, with `ζ(4) = 2 / 5 ζ(2) ^ 2`. -/
noncomputable def atomVal (i : ℕ) : ℝ :=
  [1, 0, i1WB2Const 1, -i1WB2Const 1, 0, 0, 0, zeta3, 0, -2 * zeta3, zeta3, 0,
    7 / 10 * i1WB2Const 1 ^ 2, -21 / 10 * i1WB2Const 1 ^ 2, -7 / 10 * i1WB2Const 1 ^ 2,
    21 / 10 * i1WB2Const 1 ^ 2, 19 / 10 * i1WB2Const 1 ^ 2, -1 / 2 * i1WB2Const 1 ^ 2,
    2 / 5 * i1WB2Const 1 ^ 2, -7 / 10 * i1WB2Const 1 ^ 2, -1 / 2 * i1WB2Const 1 ^ 2,
    -9 / 10 * i1WB2Const 1 ^ 2, -6 / 5 * i1WB2Const 1 ^ 2, 7 / 10 * i1WB2Const 1 ^ 2,
    6 / 5 * i1WB2Const 1 ^ 2, -2 / 5 * i1WB2Const 1 ^ 2, 0].getD i 1

/-- The `26` limit words, after the empty word. -/
def limWords : List (List ℕ) :=
  [[], [1], [0, 1], [1, 0], [1, 1], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1],
    [1, 1, 0], [1, 1, 1], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0], [0, 1, 0, 1],
    [0, 1, 1, 0], [0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1],
    [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1]]

theorem atomV_val_of {At : Table} (hA : (List.range 27).map (atomWord At) = limWords) {i : ℕ}
    (hi : i < 27) : atomV limL At i = atomVal i := by
  have h := congrArg (·[i]?) hA
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at h
  obtain ⟨t1, t2, t3, t4⟩ := inf_three
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := inf_four
  interval_cases i <;> rw [atomV_eq (Option.some.inj h)] <;>
    simp only [List.map_cons, List.map_nil, limL, one_ne_zero, ↓reduceIte, atomVal,
      List.getD_cons_zero, List.getD_cons_succ, i1WB2Const, mwordInf_nil, mwordInf_c1,
      mwordInf_c01, mwordInf_c10, mwordInf_c11, mwordInf_c001, mwordInf_c010, mwordInf_c011,
      mwordInf_c0001, mwordInf_c0010, mwordInf_c0011, mwordInf_c0100, mwordInf_c0101,
      mwordInf_c0110, mwordInf_c0111, t1, t2, t3, t4, f1, f2, f3, f4, f5, f6, f7, f8] <;> ring

theorem atomV_val {i : ℕ} (hi : i < 27) : atomV limL a1 i = atomVal i :=
  atomV_val_of (by decide +kernel) hi

theorem matchE00 : tabMatch 1 b1 1 i1BE00 eE00_1 = true := by decide +kernel

theorem matchE0 : tabMatch 1 b1 1 i1BE0 eE0_1 = true := by decide +kernel

theorem matchE1 : tabMatch 1 b1 1 i1BE1 eE1_1 = true := by decide +kernel

theorem matchA : tabMatch 1 b1 5 i1BA eA_1 = true := by decide +kernel

theorem infE00 : I1BInfZero i1BE00 := by
  refine infZero_of_check one_ne_zero chkE00 matchE00 ?_ ?_
  · norm_num [mE00, Sum.eval, digitProd, atomV_val, atomVal]
  · simp [tE00_1, tE00_2, AllZero, Sum.eval]

theorem infE0 : I1BInfZero i1BE0 := by
  refine infZero_of_check one_ne_zero chkE0 matchE0 ?_ ?_
  · norm_num [mE0, Sum.eval, digitProd, atomV_val, atomVal]
    ring
  · norm_num [tE0_15, tE0_14, tE0_13, tE0_12, tE0_11, tE0_10, tE0_9, tE0_8, tE0_7, tE0_6, tE0_5,
      tE0_4, tE0_3, tE0_2, tE0_1, AllZero, Sum.eval, digitProd, atomV_val, atomVal]

theorem infE1 : I1BInfZero i1BE1 := by
  refine infZero_of_check one_ne_zero chkE1 matchE1 ?_ ?_
  · norm_num [mE1, Sum.eval, digitProd, atomV_val, atomVal]
    try ring
  · norm_num [tE1_12, tE1_11, tE1_10, tE1_9, tE1_8, tE1_7, tE1_6, tE1_5, tE1_4, tE1_3, tE1_2, tE1_1,
      AllZero, Sum.eval, digitProd, atomV_val, atomVal]

theorem infA : I1BInfZero i1BA := by
  refine infZero_of_check (by norm_num) chkA matchA ?_ ?_
  · norm_num [mA, Sum.eval, digitProd, atomV_val, atomVal]
    try ring
  · norm_num [tA_33, tA_32, tA_31, tA_30, tA_29, tA_28, tA_27, tA_26, tA_25, tA_24, tA_23, tA_22,
      tA_21,
      tA_20, tA_19, tA_18, tA_17, tA_16, tA_15, tA_14, tA_13, tA_12, tA_11, tA_10, tA_9, tA_8,
      tA_7, tA_6, tA_5, tA_4, tA_3, tA_2, tA_1, AllZero, Sum.eval, digitProd, atomV_val, atomVal]
    refine ⟨by ring, by ring, by ring⟩

end I1BInf

/-- **`s / (w (1 + s))` times the row pair is in the class.** -/
theorem i1BA_mem_class : WexpMem {0, 1} (i1BRho i1BA) :=
  i1BA_mem_of_inf I1BInf.infA I1BInf.infE0 I1BInf.infE1 I1BInf.infE00

end QED.ThreeLoopE

end
