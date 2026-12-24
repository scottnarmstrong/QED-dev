/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BrConst
public import QED.ThreeLoopE.SetEI1PoleTerm
import Mathlib.Tactic.FieldSimp

/-!
# The constants of the terms as words of the common table

For the letters `c` of `i1IdT` that occur in the constants of the terms: `log c` is the word `-[c]`
(`i1Id_log`) and `dilogI (1 - c)` is the word `-[1, c]` (`i1Id_dilog`). The letters with `u` in a
dilogarithm are linear functions with a root (`5`, `10`) and quotients `κ (u + ρ) / u` (`12`, `13`).
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordSum
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

variable {h D k m u : ℝ}

/-- The polynomials of the letters: `lkQ`, and two others that are positive. -/
theorem i1Id_forms (h D k : ℝ) :
    h ^ 2 + 2 * h * D + 2 * h * k + D ^ 2 + D * k = lkQ h D k ∧
    h * D + 2 * h * k + D ^ 2 + D * k = (h + D) * (D + k) + h * k ∧
    h * D + 2 * h * k + D ^ 2 + 2 * D * k + k ^ 2 = (h + D) * (D + k) + h * k + k * (D + k) := by
  refine ⟨?_, ?_, ?_⟩ <;> (try unfold lkQ) <;> ring

theorem i1IdLim_pos (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k) {l : ℕ}
    (hl : 0 < l) (hl' : l < 26) : 0 < i1IdLim h D k l := by
  have hQ := lkQ_pos hh hH hG
  have hS : 0 < h + D + k := by linarith
  obtain ⟨e1, e2, e3⟩ := i1Id_forms h D k
  interval_cases l <;> simp only [i1IdLim, e1, e2, e3] <;> positivity

/-- The letters with `u`, written with positive factors. -/
theorem i1IdLet_forms (h D k u : ℝ) :
    i1IdLet h D k u 4 = (u + 1) * (h + D + k) ^ 2 * ((h + D) * (D + k) + h * k) /
      (k ^ 2 * (D + k) ^ 2) ∧
    i1IdLet h D k u 5 = (h * k - u * ((h + D) * (D + k))) * k /
      ((h + D + k) * ((h + D) * (D + k) + h * k)) ∧
    i1IdLet h D k u 9 = (u + 1) * lkQ h D k / (k * (D + k)) ∧
    i1IdLet h D k u 10 = (h * k - u * ((h + D) * (D + k))) / lkQ h D k ∧
    i1IdLet h D k u 12 = (u * lkQ h D k + h * (h + D)) / (u * lkQ h D k) ∧
    i1IdLet h D k u 13 = k * (u * lkQ h D k + h * (h + D)) /
      (u * (h + D + k) * ((h + D) * (D + k) + h * k)) ∧
    i1IdLet h D k u 18 = u * (h + D + k) * ((h + D) * (D + k) + h * k) /
      (k * (u * lkQ h D k + h * (h + D))) ∧
    i1IdLet h D k u 19 = u * lkQ h D k / (u * lkQ h D k + h * (h + D)) ∧
    i1IdLet h D k u 20 = (u * lkQ h D k + h * (h + D)) /
      (u * (h * k - u * ((h + D) * (D + k)))) ∧
    i1IdLet h D k u 21 = h * (h + D + k) / (h * k - u * ((h + D) * (D + k))) ∧
    i1IdLet h D k u 22 = h * u * (h + D + k) / (u * lkQ h D k + h * (h + D)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [i1IdLet, lkQ]
  · congr 1; ring
  · rw [← neg_div]; congr 1 <;> ring
  · congr 1; ring
  · rw [← neg_div]; congr 1 <;> ring
  · congr 1 <;> ring
  · congr 1 <;> ring
  · congr 1 <;> ring
  · congr 1 <;> ring
  · rw [← div_neg]; congr 1 <;> ring
  · rw [← div_neg]; congr 1; ring
  · congr 1; ring

/-- The kernels in the letters of the constants. -/
theorem i1IdKer_forms (h D k m : ℝ) :
    i1IdKer h D k m 1 = 1 ∧ i1IdKer h D k m 2 = h * (h + D) / lkQ h D k ∧
    i1IdKer h D k m 3 = -(h * k / ((D + k) * (h + D))) := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [i1IdKer, (i1Id_forms h D k).1]

/-- **The logarithms.** -/
theorem i1Id_log (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {j : ℕ}
    (hj : j ∈ [4, 5, 9, 10, 12, 13, 18, 19, 20, 21, 22] ∨ 23 ≤ j ∧ j < 42) :
    log (i1IdLet h D k u j) = -i1IdH (i1IdL h D k m) h D k m u [j] := by
  have hQ := lkQ_pos hh hH hG
  have hS : 0 < h + D + k := by linarith
  obtain ⟨k1, k2, k3⟩ := i1IdKer_forms h D k m
  have n2 : h * (h + D) / lkQ h D k ≠ 0 := by positivity
  have n3 : -(h * k / ((D + k) * (h + D))) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hE : h * k - u * ((h + D) * (D + k)) ≠ 0 := by
    have h1 := i1Id_add_ne hu huL (j := 3) (by norm_num)
    rw [k3] at h1
    intro e
    apply h1
    field_simp
    linarith
  have f1 : i1IdFac h D k m u 1 = u + 1 := by simp [i1IdFac, k1]
  have f2 : i1IdFac h D k m u 2 = (u * lkQ h D k + h * (h + D)) / (h * (h + D)) := by
    rw [i1IdFac, k2, ite_eq_right (by norm_num)]; field_simp
  have f3 : i1IdFac h D k m u 3 = (h * k - u * ((h + D) * (D + k))) / (h * k) := by
    rw [i1IdFac, k3, ite_eq_right (by norm_num)]; field_simp; ring
  have f0 : i1IdFac h D k m u 0 = u := by simp [i1IdFac]
  obtain ⟨e1, e2, e3⟩ := i1Id_forms h D k
  obtain ⟨c4, c5, c9, c10, c12, c13, c18, c19, c20, c21, c22⟩ := i1IdLet_forms h D k u
  have hj0 : 0 < j ∧ j < 42 := by
    rcases hj with hj | hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    · omega
  have hΛ : 0 < i1IdLim h D k (i1IdT.leadOf j).2 := by
    have : ∀ j < 42, 0 < j → 0 < (i1IdT.leadOf j).2 ∧ (i1IdT.leadOf j).2 < 26 := by decide
    have := this j hj0.2 hj0.1
    exact i1IdLim_pos hh hH hG hk this.1 this.2
  have hP : 0 < u * lkQ h D k + h * (h + D) := by positivity
  rcases hj with hj | hj
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    refine i1Id_log_of hu huL hj0.1 hj0.2 hΛ ?_ ?_
    · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [i1IdT, MwordTable.gap, MwordTable.findGap, k1, k2, k3, n2, n3]
    · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [c4, c5, c9, c10, c12, c13, c18, c19, c20, c21, c22] <;>
        simp [i1IdT, MwordTable.gap, MwordTable.findGap, MwordTable.leadOf, i1IdLim, e1, e2, f0,
          f1, f2, f3] <;> field_simp
  · have h1 : ∀ j < 42, 23 ≤ j → i1IdT.gap 0 j = [] := by decide
    replace h1 := h1 j hj.2 hj.1
    refine i1Id_log_of hu huL hj0.1 hj0.2 hΛ (by simp [h1]) ?_
    rw [h1, List.map_nil, List.prod_nil, mul_one]
    obtain ⟨h1, h2⟩ := hj
    interval_cases j <;> rfl

/-! ### Dilogarithms -/

theorem mwordInf_zero_pos {c : ℝ} (hc : 0 < c) :
    mwordInf [0, c] = π ^ 2 / 6 + log c ^ 2 / 2 := by
  have h := mwordInf_exp (o := 0) (r := fun i => if i = 0 then 0 else 1) rfl 3
    [0, 1] (by simp) (by simp) (log c)
  simp [Finset.sum_range_succ, exp_log hc, mwordScaleVar, mwordVar, mwordGapSum,
    mwordInf_c1, mwordInf_c01] at h
  rw [h]

/-- **The dilogarithm of `1 - κ (u + ρ) / u`** on both sides of the root `r` of its argument. -/
theorem h8_dilog_quot {L : List ℝ} {r ρ κ : ℝ} (hL : (0 :: L).Pairwise (· < ·)) (hr : r ∈ L)
    (hρ : 0 < ρ) (hκ : 0 < κ) (hκr : (1 - κ) * r = κ * ρ) (hu : 0 < u) (huL : u ∉ L) :
    dilogI (1 - κ * (u + ρ) / u) = -(π ^ 2 / 6) - log (κ * ρ) ^ 2 / 2 +
      log (κ * ρ) * mwordGlues 0 L [0] u - mwordGlues 0 L [0, 0] u + mwordGlues 0 L [0, ρ] u -
      (log (κ * ρ) * mwordGlues 0 L [-r] u - mwordGlues 0 L [-r, 0] u +
        mwordGlues 0 L [-r, ρ] u) := by
  have hr0 : 0 < r := List.rel_of_pairwise_cons hL hr
  have hκ1 : 1 - κ ≠ 0 := fun e => by
    rw [e, zero_mul] at hκr
    exact (mul_pos hκ hρ).ne hκr
  have w0 : ∀ a ∈ [(0 : ℝ)], H8Let L a := by simp [H8Let]
  have wρ : ∀ a ∈ [ρ], H8Let L a := by simp [H8Let, hρ.le]
  have w00 : ∀ a ∈ [(0 : ℝ), 0], H8Let L a := by simp [H8Let]
  have w0ρ : ∀ a ∈ [0, ρ], H8Let L a := by simp [H8Let, hρ.le]
  have wr : ∀ a ∈ [-r], H8Let L a := by simp [H8Let, hr]
  have wr0 : ∀ a ∈ [-r, 0], H8Let L a := by simp [H8Let, hr]
  have wrρ : ∀ a ∈ [-r, ρ], H8Let L a := by simp [H8Let, hr, hρ.le]
  have harg (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun u => 1 - κ * (u + ρ) / u) (κ * ρ / x ^ 2) x := by
    refine (((((hasDerivAt_id x).add_const ρ).const_mul κ).div (hasDerivAt_id x)
      hx.ne').const_sub 1).congr_deriv ?_
    simp only [id]; ring
  have hone (x : ℝ) (hx : 0 < x) : 1 - κ * (x + ρ) / x ≠ 1 := by
    have : 0 < κ * (x + ρ) / x := by positivity
    linarith
  have hdiff (x : ℝ) (hx : 0 < x) :
      DifferentiableAt ℝ (fun u => dilogI (1 - κ * (u + ρ) / u)) x :=
    (i1J3_hasDerivAt_dilogI (hone x hx)).differentiableAt.comp (g := dilogI) x
      (harg x hx).differentiableAt
  have hlog (x : ℝ) (hx : 0 < x) (hxL : x ∉ L) : log (κ * (x + ρ) / x) =
      log (κ * ρ) + mwordGlues 0 L [ρ] x - mwordGlues 0 L [0] x := by
    rw [log_div (by positivity) hx.ne', h8_log_pos hL hκ.ne' hρ hx hxL, log_mul hκ.ne' hρ.ne',
      h8_glues_nonneg hL (w := [0]) (by simp) hx hxL]
    simp [mword, mwordK, MwordZeros]
  refine h8_eq (L := L) (c := -(π ^ 2 / 6) - log (κ * ρ) ^ 2 / 2)
    (d := fun x => log (κ * (x + ρ) / x) * (x⁻¹ - (x + -r)⁻¹))
    (f := fun u => dilogI (1 - κ * (u + ρ) / u)) (g := fun u => -(π ^ 2 / 6) -
      log (κ * ρ) ^ 2 / 2 + log (κ * ρ) * mwordGlues 0 L [0] u - mwordGlues 0 L [0, 0] u +
      mwordGlues 0 L [0, ρ] u - (log (κ * ρ) * mwordGlues 0 L [-r] u - mwordGlues 0 L [-r, 0] u +
        mwordGlues 0 L [-r, ρ] u)) (fun x hx hxL => ?_) (fun x hx hxL => ?_)
    (fun s hs => mwordMatch_diff (hdiff s (List.rel_of_pairwise_cons hL hs)))
    (fun s hs => ?_) ?_ ?_ hu huL
  · have hxr : x - r ≠ 0 := sub_ne_zero.2 fun e => hxL (e ▸ hr)
    have e1 : 1 - κ * (x + ρ) / x = (1 - κ) * (x - r) / x := by
      field_simp; linear_combination hκr
    have e0 : 1 - κ * (x + ρ) / x ≠ 0 := by
      rw [e1]; exact div_ne_zero (mul_ne_zero hκ1 hxr) hx.ne'
    refine ((h8_dilog_deriv e0 (hone x hx)).comp x (harg x hx)).congr_deriv ?_
    rw [sub_sub_cancel, e1, ← sub_eq_add_neg, ← hκr]
    field_simp
    ring
  · refine ((((h8_glues_deriv hL w0 hx hxL).const_mul (log (κ * ρ))).const_add _ |>.sub
      (h8_glues_deriv hL w00 hx hxL) |>.add (h8_glues_deriv hL w0ρ hx hxL)).sub
      (((h8_glues_deriv hL wr hx hxL).const_mul (log (κ * ρ))).sub
        (h8_glues_deriv hL wr0 hx hxL) |>.add (h8_glues_deriv hL wrρ hx hxL))).congr_deriv ?_
    rw [hlog x hx hxL, h8_glues_nil hL, add_zero]
    ring
  · have M {w : List ℝ} (hw : ∀ a ∈ w, H8Let L a) := h8_glues_match hL hw s hs
    exact ((((mwordMatch_const s _).add ((mwordMatch_const s _).mul (M w0))).sub (M w00)).add
      (M w0ρ)).sub ((((mwordMatch_const s _).mul (M wr)).sub (M wr0)).add (M wrρ))
  · have hq : HasDerivAt (fun u => u / (κ * (u + ρ)))
        ((1 * (κ * (0 + ρ)) - 0 * (κ * 1)) / (κ * (0 + ρ)) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).div (((hasDerivAt_id (0 : ℝ)).add_const ρ).const_mul κ)
        (by simpa using ⟨hκ.ne', hρ.ne'⟩)
    have a1 : MwordReg (𝓝[>] 0) (fun u => log (κ * (u + ρ))) (log (κ * ρ)) := by
      simpa using mwordReg_of_hasDerivAt ((((hasDerivAt_id (0 : ℝ)).add_const ρ).const_mul κ).log
        (by simpa using ⟨hκ.ne', hρ.ne'⟩))
    have a2 := (mwordReg_log (𝓝[>] (0 : ℝ))).sub a1
    have a3 : MwordReg (𝓝[>] 0) (fun u => dilogI (u / (κ * (u + ρ)))) 0 := by
      have h0 : HasDerivAt dilogI (-QED.TwoLoop.UnitXClose.dilogKer 0) (0 / (κ * (0 + ρ))) := by
        rw [zero_div]; exact i1J3_hasDerivAt_dilogI zero_ne_one
      simpa [Function.comp_def] using mwordReg_of_hasDerivAt (h0.comp 0 hq)
    have a5 : MwordReg (𝓝[>] 0) (fun u => log (1 - u / (κ * (u + ρ)))) 0 := by
      simpa using mwordReg_of_hasDerivAt ((hq.const_sub 1).log (by simp))
    have a4 := ((((a2.pow 2).const_mul (-1 / 2)).sub (mwordReg_const _ (π ^ 2 / 6))).add
      (a2.mul a5)).add a3
    have e : -1 / 2 * (0 - log (κ * ρ)) ^ 2 - π ^ 2 / 6 + (0 - log (κ * ρ)) * 0 + 0 =
        -(π ^ 2 / 6) - log (κ * ρ) ^ 2 / 2 := by ring
    rw [e] at a4
    refine a4.congr ?_
    have hlt : ∀ᶠ x in 𝓝[>] (0 : ℝ), x / (κ * (x + ρ)) < 1 :=
      nhdsWithin_le_nhds (hq.continuousAt.eventually_lt_const (by simp))
    filter_upwards [self_mem_nhdsWithin, hlt] with x hx b1
    have hx : 0 < x := hx
    have b0 : 0 < x / (κ * (x + ρ)) := by positivity
    have b2 := i1J3_dilogI_landen b0
    have b3 := i1J3_dilogI_reflection b0.ne' b1
    rw [one_div_div] at b2
    rw [log_div hx.ne' (by positivity)] at b2 b3
    linarith
  · have R {w : List ℝ} (hw : ∀ a ∈ w, H8Let L a) := h8_glues_reg hL hw
    simpa using ((((mwordReg_const _ (-(π ^ 2 / 6) - log (κ * ρ) ^ 2 / 2)).add
      ((R w0).const_mul (log (κ * ρ)))).sub (R w00)).add (R w0ρ)).sub
        ((((R wr).const_mul (log (κ * ρ))).sub (R wr0)).add (R wrρ))

/-- The fibrations of the words `[1, j]`. -/
theorem i1Id_fib_two :
    ([(5, 9, 5), (10, 5, 8)].all fun j => equal (i1IdT.fib 2 [1, j.1]) [([[], [1, j.2.2]], [1]),
      ([[3], [1]], [-1]), ([[j.2.1], [1]], [1]), ([[j.2.1], [j.2.2]], [-1]),
      ([[j.2.1, 3]], [1])]) = true ∧
    equal (i1IdT.fib 2 [1, 12]) [([[], [0, 10]], [1]), ([[0], [10]], [1]), ([[0, 0]], [1]),
      ([[0, 2]], [-1]), ([[2], [1]], [-1])] = true ∧
    equal (i1IdT.fib 2 [1, 13]) [([[], [0, 11]], [1]), ([[0], [11]], [1]), ([[0, 0]], [1]),
      ([[0, 2]], [-1]), ([[2], [1]], [-1]), ([[3], [1]], [1]), ([[3], [11]], [-1]),
      ([[3, 0]], [-1]), ([[3, 2]], [1])] = true ∧
    ([23, 26, 27, 29, 31, 32, 33, 35, 37, 40, 41].all fun j => equal (i1IdT.fib 2 [1, j])
      [([[], [1, (i1IdT.leadOf j).2]], [1])]) = true := by decide +kernel

/-- **The dilogarithms.** -/
theorem i1Id_dilog (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {j : ℕ}
    (hj : j ∈ [5, 10, 12, 13] ∨ j ∈ [23, 26, 27, 29, 31, 32, 33, 35, 37, 40, 41]) :
    dilogI (1 - i1IdLet h D k u j) = -i1IdH (i1IdL h D k m) h D k m u [1, j] := by
  have hQ := lkQ_pos hh hH hG
  have hS : 0 < h + D + k := by linarith
  have hL := i1IdL_pair h D k m
  obtain ⟨k1, k2, k3⟩ := i1IdKer_forms h D k m
  obtain ⟨e1, e2, e3⟩ := i1Id_forms h D k
  obtain ⟨c4, c5, c9, c10, c12, c13, c18, c19, c20, c21, c22⟩ := i1IdLet_forms h D k u
  obtain ⟨F1, F12, F13, F2⟩ := i1Id_fib_two
  have hr : h * k / ((D + k) * (h + D)) ∈ i1IdL h D k m :=
    i1IdL_mem.2 ⟨⟨3, by norm_num, by rw [k3, neg_neg]⟩, by positivity⟩
  have hY (v : List ℕ) : i1IdY (i1IdL h D k m) h D k m u v =
      mwordGlues 0 (i1IdL h D k m) (v.map (i1IdKer h D k m)) u := rfl
  have l1 : i1IdLim h D k 1 = 1 := rfl
  have l0 : i1IdLim h D k 0 = 0 := rfl
  have k0 : i1IdKer h D k m 0 = 0 := rfl
  have hΛ {l : ℕ} (hl : 0 < l) (hl' : l < 26) := i1IdLim_pos hh hH hG hk hl hl'
  rcases hj with hj | hj
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · have F := List.all_eq_true.1 F1 (5, 9, 5) (by simp)
      have k9 : i1IdKer h D k m 9 = ((h + D) * (D + k) + h * k + k * (D + k)) / (k * (D + k)) := by
        simp only [i1IdKer, e3]
      have l5 : i1IdLim h D k 5 = h * k ^ 2 / ((h + D + k) * ((h + D) * (D + k) + h * k)) := by
        simp only [i1IdLim, e2]
      have p5 := hΛ (l := 5) (by norm_num) (by norm_num)
      have H := h8_dilog_root (κ := (h + D) * (D + k) * k /
        ((h + D + k) * ((h + D) * (D + k) + h * k))) hL hr (ρ := i1IdKer h D k m 9)
        (by rw [k9]; positivity) (by rw [k9]; field_simp; ring) hu huL
      rw [i1IdH, List.length_cons, List.length_singleton, value_eq_of_equal F]
      simp only [value_cons, value_nil, keyValue, poly, List.headD_cons, List.tail_cons,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h8_glues_nil hL, hY, l1,
        k3, mwordInf_c1, mwordInf_singleton p5, List.foldr_cons, List.foldr_nil]
      have a1 : 1 - i1IdLet h D k u 5 = (h + D) * (D + k) * k /
          ((h + D + k) * ((h + D) * (D + k) + h * k)) * (u + i1IdKer h D k m 9) := by
        rw [c5, k9]; field_simp; ring
      have a2 : (h + D) * (D + k) * k / ((h + D + k) * ((h + D) * (D + k) + h * k)) *
          i1IdKer h D k m 9 = 1 - i1IdLim h D k 5 := by
        rw [k9, l5]; field_simp; ring
      have a3 : (h + D) * (D + k) * k / ((h + D + k) * ((h + D) * (D + k) + h * k)) *
          (h * k / ((D + k) * (h + D))) = i1IdLim h D k 5 := by
        rw [l5]; field_simp
      rw [a1, H, a2, a3, dilog_inf p5]
      push_cast; ring
    · have F := List.all_eq_true.1 F1 (10, 5, 8) (by simp)
      have k5 : i1IdKer h D k m 5 = (h + D + k) / (D + k) := rfl
      have l8 : i1IdLim h D k 8 = h * k / lkQ h D k := by simp only [i1IdLim, e1]
      have p8 := hΛ (l := 8) (by norm_num) (by norm_num)
      have hQ' : lkQ h D k = (h + D) * (h + D + k) + h * k := by unfold lkQ; ring
      have H := h8_dilog_root (κ := (h + D) * (D + k) / lkQ h D k) hL hr (ρ := i1IdKer h D k m 5)
        (by rw [k5]; positivity) (by rw [k5]; field_simp; rw [hQ']) hu huL
      rw [i1IdH, List.length_cons, List.length_singleton, value_eq_of_equal F]
      simp only [value_cons, value_nil, keyValue, poly, List.headD_cons, List.tail_cons,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h8_glues_nil hL, hY, l1,
        k3, mwordInf_c1, mwordInf_singleton p8, List.foldr_cons, List.foldr_nil]
      have a1 : 1 - i1IdLet h D k u 10 = (h + D) * (D + k) / lkQ h D k *
          (u + i1IdKer h D k m 5) := by
        rw [c10, k5]; field_simp; rw [hQ']; ring
      have a2 : (h + D) * (D + k) / lkQ h D k * i1IdKer h D k m 5 = 1 - i1IdLim h D k 8 := by
        rw [k5, l8]; field_simp; rw [hQ']; ring
      have a3 : (h + D) * (D + k) / lkQ h D k * (h * k / ((D + k) * (h + D))) =
          i1IdLim h D k 8 := by
        rw [l8]; field_simp
      rw [a1, H, a2, a3, dilog_inf p8]
      push_cast; ring
    · have p := hΛ (l := 10) (by norm_num) (by norm_num)
      have l10 : i1IdLim h D k 10 = i1IdKer h D k m 2 := rfl
      have H := h8_dilog_inv p hu
      have g {v : List ℝ} (hv : ∀ a ∈ v, 0 ≤ a) := h8_glues_nonneg hL hv hu huL
      rw [← g (by simp), ← g (by simp), ← g (by simp [p.le])] at H
      rw [i1IdH, List.length_cons, List.length_singleton, value_eq_of_equal F12]
      simp only [value_cons, value_nil, keyValue, poly, List.headD_cons, List.tail_cons,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h8_glues_nil hL, hY, l1, l0,
        k0, mwordInf_c1, mwordInf_singleton p, mwordInf_zero_pos p, List.foldr_cons, List.foldr_nil]
      have a1 : 1 - i1IdLet h D k u 12 = -(i1IdLim h D k 10 / u) := by
        rw [c12, l10, k2]; field_simp; ring
      rw [a1, H, ← l10]
      push_cast; ring
    · have p := hΛ (l := 11) (by norm_num) (by norm_num)
      have l11 : i1IdLim h D k 11 =
          h * k * (h + D) / ((h + D + k) * ((h + D) * (D + k) + h * k)) := by
        simp only [i1IdLim, e2]
      have a3 : k * lkQ h D k / ((h + D + k) * ((h + D) * (D + k) + h * k)) *
          i1IdKer h D k m 2 = i1IdLim h D k 11 := by
        rw [l11, k2]; field_simp
      have H := h8_dilog_quot (κ := k * lkQ h D k / ((h + D + k) * ((h + D) * (D + k) + h * k)))
        hL hr (ρ := i1IdKer h D k m 2) (by rw [k2]; positivity) (by positivity)
        (by rw [k2]; field_simp; unfold lkQ; ring) hu huL
      rw [i1IdH, List.length_cons, List.length_singleton, value_eq_of_equal F13]
      simp only [value_cons, value_nil, keyValue, poly, List.headD_cons, List.tail_cons,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h8_glues_nil hL, hY, l1, l0, k0,
        k3, mwordInf_c1, mwordInf_singleton p, mwordInf_zero_pos p, List.foldr_cons, List.foldr_nil]
      have a1 : 1 - i1IdLet h D k u 13 = 1 - k * lkQ h D k /
          ((h + D + k) * ((h + D) * (D + k) + h * k)) * (u + i1IdKer h D k m 2) / u := by
        rw [c13, k2]; field_simp
      rw [a1, H, a3]
      push_cast; ring
  · have F := List.all_eq_true.1 F2 j hj
    have hc : i1IdLet h D k u j = i1IdLim h D k (i1IdT.leadOf j).2 ∧
        0 < (i1IdT.leadOf j).2 ∧ (i1IdT.leadOf j).2 < 26 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by decide, by decide⟩
    rw [i1IdH, List.length_cons, List.length_singleton, value_eq_of_equal F, hc.1,
      dilog_inf (hΛ hc.2.1 hc.2.2)]
    simp [keyValue, poly, l1]

end QED.ThreeLoopE

end
