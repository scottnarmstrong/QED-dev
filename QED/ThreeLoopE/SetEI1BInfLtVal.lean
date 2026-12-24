/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BInfLt
public import QED.ThreeLoopE.SetEI1BInfLtChk
public import QED.ThreeLoopE.SetEI1BInfVal

/-!
# Side B, chart `lt`: the four regularized values at `s = ∞` are zero

The letters are `(g + 1) ^ 2 / g ^ 2` times the letters of the chart `gt`; the letter `1`, index
`9`, is added for the constants. With the checks of `SetEI1BInfLtChk` this gives `I1BLtInfZero` for
the four tables, and `i1BLtA_mem_class`.
-/

@[expose] public section

open Real Set QED.Polylog QED.Polylog.MwordPacked Filter Topology

namespace QED.ThreeLoopE

namespace I1BInfLt

open I1BInf (tabInf tabMatch KerOk AllZero limL atomVal atomV_val_of tabMatch_eval tabInf_congr)

/-- The kernels in `g`: those of the chart `gt`, with the indices `1` and `2` exchanged. -/
noncomputable def ker (k : ℕ) : ℝ → ℝ := I1BInf.ker (if k = 1 then 2 else if k = 2 then 1 else k)

/-- The index of the letter of the chart `gt`. -/
def idx : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 5
  | 5 => 3
  | i => i

/-- The letters: those of the table and the letter `1`. -/
noncomputable def letL (i : ℕ) (g : ℝ) : ℝ := if i = 9 then 1 else i1WB2SLt g i

/-- The derivatives of the letters. -/
noncomputable def letD (i : ℕ) (g : ℝ) : ℝ := if i = 9 then 0 else
  -2 * (g + 1) / g ^ 3 * i1WB2SGt g (idx i) + (g + 1) ^ 2 / g ^ 2 * I1BInf.letD (idx i) g

theorem let_eq {g : ℝ} (hg : 0 < g) (i : ℕ) :
    i1WB2SLt g i = (g + 1) ^ 2 / g ^ 2 * i1WB2SGt g (idx i) := by
  match i with
  | 0 => simp [i1WB2SLt, i1WB2SGt, idx]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp only [i1WB2SLt, i1WB2SGt, idx]; field_simp

theorem idx_pos {i : ℕ} (hi : 0 < i) : 0 < idx i := by
  match i with
  | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp [idx]

theorem let_pos {g : ℝ} (hg : 0 < g) {i : ℕ} (hi : 0 < i) : 0 < letL i g := by
  unfold letL
  split_ifs
  · exact one_pos
  · rw [let_eq hg]
    exact mul_pos (by positivity) (I1BInf.let_pos hg (idx_pos hi))

theorem let_deriv {g : ℝ} (hg : 0 < g) (i : ℕ) : HasDerivAt (letL i) (letD i g) g := by
  unfold letL letD
  split_ifs
  · exact hasDerivAt_const g 1
  · have h1 := hasDerivAt_id' g
    have h2 : HasDerivAt (fun g : ℝ => (g + 1) ^ 2 / g ^ 2) (-2 * (g + 1) / g ^ 3) g := by
      refine (((h1.add_const 1).pow 2).div (h1.pow 2) (pow_pos hg 2).ne').congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp
      ring
    refine (h2.mul (I1BInf.let_deriv hg (idx i))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hg] with x hx using let_eq hx i

theorem gaps_val {g : ℝ} (hg : 0 < g) : ∀ p ∈ tab.gaps,
    (p.2.2.map fun k => (k.2 : ℝ) * ker k.1 g).sum * (letL p.1 g - letL p.2.1 g) =
      letD p.1 g - letD p.2.1 g := by
  have := hg.ne'
  simp only [tab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_37 => simp [letD, idx, i1WB2SGt, I1BInf.letD]
  all_goals
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ker, I1BInf.ker, letL,
      letD, idx, i1WB2SLt, i1WB2SGt, I1BInf.letD, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
      OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    push_cast
    field_simp
    ring

/-- The letters of the chart `lt` as a family in `g`. -/
theorem family (B : ℝ) : MwordFamily tab B 0 letL letD ker limL where
  zero _ := rfl
  zero' _ := by simp [letD, idx, i1WB2SGt, I1BInf.letD]
  pos i hi _ y hy := let_pos hy.1 hi
  deriv i _ _ y hy := let_deriv hy.1 i
  cont i _ _ := by
    intro t ht
    have h0 := ht.1
    have h2 (j : ℕ) : ContinuousAt (I1BInf.letD j) t := by
      match j with
      | 0 | 1 => exact continuousAt_const
      | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 =>
        unfold I1BInf.letD
        fun_prop (disch := positivity)
    have h3 := (I1BInf.let_deriv h0 (idx i)).continuousAt
    have h4 := h2 (idx i)
    refine ContinuousAt.continuousWithinAt ?_
    unfold letD
    split_ifs
    · exact continuousAt_const
    · fun_prop (disch := positivity)
  good k := by
    have h := I1BInf.ker_good B (if k = 1 then 2 else if k = 2 then 1 else k)
    refine ⟨fun hk => ?_, h.cont, fun hk => h.bdd ?_⟩
    · subst hk; exact h.zero rfl
    · split_ifs <;> simp_all
  gap p hp y hy := gaps_val hy.1 p hp
  lim_zero := rfl
  lim_pos i h0 hi := by
    have : i < 10 := hi
    interval_cases i <;> simp [MwordTable.leadOf, tab, limL]
  lead i h0 hi := by
    refine ⟨19, ?_⟩
    have hi : i < 10 := hi
    filter_upwards [Ioc_mem_nhdsGT one_pos] with y hy
    have hy0 := hy.1
    rcases eq_or_ne i 9 with rfl | h9
    · simpa [tab, MwordTable.leadOf, limL, letL] using hy0.le
    · have e : tab.leadOf i = (-2, 1) := by interval_cases i <;> first | rfl | exact absurd rfl h9
      have h2 := I1BInf.let_near (idx_pos h0) hy0
      rw [letL, ite_eq_right h9, let_eq hy0, e]
      set c := i1WB2SGt y (idx i)
      have h3 : (y : ℝ) ^ (-2 : ℤ) = 1 / y ^ 2 := by
        rw [zpow_neg, one_div]; norm_cast
      have h4 : (y : ℝ) ^ (-2 + 1 : ℤ) = 1 / y ^ 2 * y := by
        rw [show (-2 + 1 : ℤ) = -1 by norm_num, zpow_neg_one]; field_simp
      simp only [limL, one_ne_zero, ↓reduceIte, mul_one]
      rw [h3, h4, show (y + 1) ^ 2 / y ^ 2 * c - 1 / y ^ 2 = 1 / y ^ 2 * ((y + 1) ^ 2 * c - 1) by
        ring, abs_mul, abs_of_pos (by positivity : 0 < 1 / y ^ 2), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      obtain ⟨k1, k2⟩ := abs_le.1 h2
      have hy1 := hy.2
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hy0.le (sub_nonneg.2 hy1), mul_pos hy0 hy0]
  atom p hp := by simp [tab] at hp

theorem ker_ok : KerOk ker i1WB2GLt := by
  intro i hi
  interval_cases i <;> simp [ker, I1BInf.ker, i1WB2GLt]

/-- **From an accepted check to the value**, for any table `W` of words. -/
theorem inf_of_check {W : Table} (hW : W.Rows fun w d m => rowOk tab G74 W a1 w d m = true)
    (hL : W.Rows fun w _ _ => WordOk tab (dec 5 w)) {T : List I1TabTerm} {q fuel : ℕ}
    {E m : Sum} {F : Target} (h : check W fuel E m F = true) (hT : tabMatch 9 W q T E = true)
    (hF : AllZero (atomV limL a1) F) (h9 : i1BLetters 9 T) {g : ℝ} (hg : 0 < g) :
    q * i1BLtInf T g = m.eval (digitProd (atomV limL a1)) := by
  have h1 := (family (g + 1)).packed_eq tab_ok (Gaps.good_of_ok gaps_ok) hW hL h (y := g)
    ⟨hg, by linarith⟩
  rw [hF.value, tabMatch_eval (S := (letL · g)) (G := i1WB2GLt) (o := 9) rfl rfl ker_ok hT,
    add_zero, tabInf_congr (S' := i1WB2SLt g) fun c hc a ha => by
      simp [letL, (h9 c hc a ha).ne]] at h1
  exact h1

theorem infZero_of_check {T : List I1TabTerm} {q fuel : ℕ} (hq : q ≠ 0) {E m : Sum} {F : Target}
    (h : check b1 fuel E m F = true) (hT : tabMatch 9 b1 q T E = true)
    (hm : m.eval (digitProd (atomV limL a1)) = 0) (hF : AllZero (atomV limL a1) F)
    (h9 : i1BLetters 9 T) : I1BLtInfZero T := fun g hg =>
  (mul_eq_zero.1 ((inf_of_check row1 (Table.wordOk words_ok) h hT hF h9 hg).trans
    hm)).resolve_left (by exact_mod_cast hq)

theorem atomV_val {i : ℕ} (hi : i < 27) : atomV limL a1 i = atomVal i :=
  atomV_val_of (by decide +kernel) hi

theorem matchE00 : tabMatch 9 b1 1 i1BLtE00 eE00_1 = true := by decide +kernel

theorem matchE0 : tabMatch 9 b1 1 i1BLtE0 eE0_1 = true := by decide +kernel

theorem matchE1 : tabMatch 9 b1 1 i1BLtE1 eE1_1 = true := by decide +kernel

theorem matchA : tabMatch 9 b1 1 i1BLtA eA_1 = true := by decide +kernel

theorem infE00 : I1BLtInfZero i1BLtE00 := by
  refine infZero_of_check one_ne_zero chkE00 matchE00 ?_ ?_
    ((i1BLtA_letters.strip.append i1BLtA_letters.strip).strip.append
      (i1BLtA_letters.strip.append i1BLtA_letters.strip).strip)
  · norm_num [mE00, Sum.eval, digitProd, atomV_val, atomVal]
  · simp [tE00_1, tE00_2, AllZero, Sum.eval]

theorem infE0 : I1BLtInfZero i1BLtE0 := by
  refine infZero_of_check one_ne_zero chkE0 matchE0 ?_ ?_
    (i1BLtA_letters.strip.append i1BLtA_letters.strip)
  · norm_num [mE0, Sum.eval, digitProd, atomV_val, atomVal]
    ring
  · norm_num [tE0_15, tE0_14, tE0_13, tE0_12, tE0_11, tE0_10, tE0_9, tE0_8, tE0_7, tE0_6, tE0_5,
      tE0_4, tE0_3, tE0_2, tE0_1, AllZero, Sum.eval, digitProd, atomV_val, atomVal]

theorem infE1 : I1BLtInfZero i1BLtE1 := by
  refine infZero_of_check one_ne_zero chkE1 matchE1 ?_ ?_
    i1BLtA_letters.strip
  · norm_num [mE1, Sum.eval, digitProd, atomV_val, atomVal]
    try ring
  · norm_num [tE1_12, tE1_11, tE1_10, tE1_9, tE1_8, tE1_7, tE1_6, tE1_5, tE1_4, tE1_3, tE1_2, tE1_1,
      AllZero, Sum.eval, digitProd, atomV_val, atomVal]

theorem infA : I1BLtInfZero i1BLtA := by
  refine infZero_of_check one_ne_zero chkA matchA ?_ ?_
    i1BLtA_letters
  · norm_num [mA, Sum.eval, digitProd, atomV_val, atomVal]
    try ring
  · norm_num [tA_33, tA_32, tA_31, tA_30, tA_29, tA_28, tA_27, tA_26, tA_25, tA_24, tA_23, tA_22,
      tA_21,
      tA_20, tA_19, tA_18, tA_17, tA_16, tA_15, tA_14, tA_13, tA_12, tA_11, tA_10, tA_9, tA_8,
      tA_7, tA_6, tA_5, tA_4, tA_3, tA_2, tA_1, AllZero, Sum.eval, digitProd, atomV_val, atomVal]
    exact ⟨by ring, by ring⟩

end I1BInfLt

/-- **The row pair of the chart `lt` is in the class.** -/
theorem i1BLtA_mem_class : WexpMem {0, 1} (i1BLtRho i1BLtA) :=
  i1BLtA_mem_of_inf I1BInfLt.infA I1BInfLt.infE0 I1BInfLt.infE1 I1BInfLt.infE00

end QED.ThreeLoopE

end
