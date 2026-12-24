/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVGlueFP
import QED.Polylog.PVPrimCalc
public import QED.ThreeLoopE.SetEI1J3Dilog
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Continued words of length at most two in elementary functions

`pvLogWord [c] u = log |1 + u / c|`, and `pvLogWord [c, c'] u` is a sum of a product of two such
logarithms and two values of the real dilogarithm. `mwordGlue_eq_pvLogWord`: these are the words
continued through a root.
-/

@[expose] public section

open Set Filter Real QED.Polylog
open QED.TwoLoop.UnitXClose (dilogI dilogKer)
open scoped Topology

namespace QED.ThreeLoopE

/-- Words of length at most `2` in real logarithms and dilogarithms, outermost letter first. The
letter `c` stands for `du / (u + c)`. `Real.log x` is `log |x|`. -/
noncomputable def pvLogWord : List ℝ → ℝ → ℝ
  | [], _ => 1
  | [c], u => if c = 0 then log u else log (1 + u / c)
  | [c, c'], u => if c = 0 then -dilogI (-u / c') else
      log (1 - c / c') * log (1 + u / c) - dilogI ((u + c) / (c - c')) + dilogI (c / (c - c'))
  | _, _ => 0

/-- A primitive with the right behaviour at `0` and at `b` is the continued word. -/
theorem mwordGlue_unique {b c : ℝ} {w : List ℝ} {f : ℝ → ℝ} {ℓ : ℝ} (hb : 0 < b)
    (hw : ∀ r ∈ c :: w, (0 ≤ r ∨ r ≤ -b) ∧ 0 ≤ r + b) (hd : c = -b → w.head? ≠ some (-b))
    (hf : ∀ u > 0, u ≠ b → HasDerivAt f ((u + c)⁻¹ * mwordGlue b mword w u) u)
    (h0 : MwordReg (𝓝[>] 0) f 0) (hl : Tendsto (fun u => f u - (if c = -b then mwordAt b w else 0) *
      log |u - b|) (𝓝[≠] b) (𝓝 ℓ)) {u : ℝ} (hu : 0 < u) (hub : u ≠ b) :
    mwordGlue b mword (c :: w) u = f u := by
  have hc := mwordCont_mword.glue hb
  obtain ⟨ℓ', hG⟩ : ∃ ℓ', Tendsto (fun u => mwordGlue b mword (c :: w) u -
      (if c = -b then mwordAt b w else 0) * log |u - b|) (𝓝[≠] b) (𝓝 ℓ') := by
    split_ifs with h
    · subst h; exact ⟨_, mwordCont_mword.glue_pole hb hw (hd rfl)⟩
    · exact ⟨_, by simpa using mwordCont_mword.glue_tendsto hb hw (by simpa using h)⟩
  have hD (y : ℝ) (hy : 0 < y) (hyb : y ≠ b) :
      HasDerivAt (fun u => mwordGlue b mword (c :: w) u - f u) 0 y :=
    ((hc.deriv c w hw y hy (by simpa using hyb)).sub (hf y hy hyb)).congr_deriv (sub_self _)
  have hlD : Tendsto (fun u => mwordGlue b mword (c :: w) u - f u) (𝓝[≠] b) (𝓝 (ℓ' - ℓ)) :=
    (hG.sub hl).congr fun u => by ring
  have hz : MwordReg (𝓝[>] 0) (mwordGlue b mword (c :: w)) 0 := by
    simpa using (mword_reg_zero_any hb fun r hr => (hw r hr).1).congr (hc.near _ hw).symm
  have hL : EqOn (mwordGlue b mword (c :: w)) f (Ioo 0 b) :=
    mword_eq_of_deriv (d := fun u => (u + c)⁻¹ * mwordGlue b mword w u)
      (fun y hy => hc.deriv c w hw y hy.1 (by simpa using hy.2.ne))
      (fun y hy => hf y hy.1 hy.2.ne) hz h0
  have hℓ : ℓ' - ℓ = 0 := by
    refine tendsto_nhds_unique (l := 𝓝[<] b) (hlD.mono_left (nhdsLT_le_nhdsNE b))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hb] with x hx
    rw [hL hx, sub_self]
  rcases lt_or_gt_of_ne hub with h | h
  · exact hL ⟨hu, h⟩
  · have hR (x : ℝ) (hx : b < x) : mwordGlue b mword (c :: w) x - f x =
        mwordGlue b mword (c :: w) u - f u := by
      refine (convex_Ioi b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun u => mwordGlue b mword (c :: w) u - f u)
        (fun y hy => (hD y (hb.trans hy) (ne_of_gt hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_) hx h
      have h1 := (hD y (hb.trans hy) (ne_of_gt hy)).hasFDerivAt.hasFDerivWithinAt (s := Ioi b)
      rw [h1.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hy)]
      ext; simp
    have h2 := tendsto_nhds_unique (l := 𝓝[>] b) (hlD.mono_left (nhdsGT_le_nhdsNE b))
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx using (hR x hx).symm))
    linarith

/-- Derivative of the formula for two letters. -/
theorem pvLogWord_two_hasDerivAt {c c' u : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hne : c ≠ c')
    (h1 : u + c ≠ 0) (h2 : u + c' ≠ 0) :
    HasDerivAt (pvLogWord [c, c']) ((u + c)⁻¹ * log (1 + u / c')) u := by
  have h3 : c - c' ≠ 0 := sub_ne_zero.2 hne
  have h4 : (u + c) / (c - c') ≠ 1 := fun h => h2 (by
    rw [div_eq_one_iff_eq h3] at h; linarith)
  have e1 : 1 + u / c ≠ 0 := by
    rw [show 1 + u / c = (u + c) / c by field_simp; ring]; exact div_ne_zero h1 hc
  have h5 := (((hasDerivAt_id u).div_const c).const_add 1).log e1
  have h6 := (i1J3_hasDerivAt_dilogI h4).comp u (((hasDerivAt_id u).add_const c).div_const (c - c'))
  have h7 := ((h5.const_mul (log (1 - c / c'))).sub h6).add_const (dilogI (c / (c - c')))
  refine (h7.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp [pvLogWord, hc]
  · have e2 : 1 - c / c' ≠ 0 := by
      rw [show 1 - c / c' = -(c - c') / c' by field_simp; ring]
      exact div_ne_zero (neg_ne_zero.2 h3) hc'
    have e3 : 1 - (u + c) / (c - c') ≠ 0 := sub_ne_zero.2 h4.symm
    have e4 : log (1 + u / c') = log (1 - c / c') + log (1 - (u + c) / (c - c')) := by
      rw [← log_mul e2 e3]; congr 1; field_simp; ring
    have e5 : (u + c) / (c - c') ≠ 0 := div_ne_zero h1 h3
    simp only [dilogKer, e5, ite_false, id, e4]
    generalize log (1 - c / c') = A
    generalize log (1 - (u + c) / (c - c')) = B
    have e6 : 1 / c / (1 + u / c) = (u + c)⁻¹ := by
      rw [show 1 + u / c = (u + c) / c by field_simp; ring]; field_simp
    have e7 : B / ((u + c) / (c - c')) * (1 / (c - c')) = B * (u + c)⁻¹ := by field_simp
    rw [e6, neg_mul, e7]
    ring

theorem pvLogWord_reg_zero {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hne : c ≠ c') :
    MwordReg (𝓝[>] 0) (pvLogWord [c, c']) 0 := by
  have h := mwordReg_of_hasDerivAt
    (pvLogWord_two_hasDerivAt (u := 0) hc hc' hne (by simpa using hc) (by simpa using hc'))
  simpa [pvLogWord, hc] using h

variable {b q u : ℝ}

theorem mwordGlue_one (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c ∨ c = -b) (hu : 0 < u) (hub : u ≠ b) :
    mwordGlue b mword [c] u = pvLogWord [c] u := by
  rcases hc with hc | rfl
  · rw [mwordGlue_of_nonneg hb (by simpa using hc) hub, pvLogWord]
    split_ifs with h
    · subst h
      simp [mword, mwordK_of_zeros (show MwordZeros (0 : ℝ) [0] by simp [MwordZeros])]
    · have hc : 0 < c := lt_of_le_of_ne hc (Ne.symm h)
      rw [mword_singleton hc hu, ← log_div (by positivity) hc.ne']
      congr 1; field_simp; ring
  · have hd (y : ℝ) (hy : y ≠ b) : HasDerivAt (fun u => log (1 - u / b)) ((y + -b)⁻¹ * 1) y := by
      simpa [← sub_eq_add_neg] using log_one_sub_div_hasDerivAt hb hy
    rw [pvLogWord, ite_eq_right (neg_ne_zero.2 hb.ne'), div_neg, ← sub_eq_add_neg]
    refine mwordGlue_unique (f := fun u => log (1 - u / b)) (ℓ := -log b) hb (by simp) (by simp)
      (fun y _ hy => ?_) ?_ ?_ hu hub
    · rw [(mwordCont_mword.glue hb).nil]; exact hd y hy
    · simpa using mwordReg_of_hasDerivAt (hd 0 hb.ne)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : x - b ≠ 0 := sub_ne_zero.2 hx
      rw [ite_eq_left rfl, mwordAt_nil, one_mul, log_abs,
        show 1 - x / b = -(x - b) / b by field_simp; ring, log_div (neg_ne_zero.2 hx) hb.ne',
        log_neg_eq_log]
      ring

theorem letters_ok (hb : 0 < b) {v : List ℝ} (hv : ∀ r ∈ v, 0 < r ∨ r = -b) :
    ∀ r ∈ v, (0 ≤ r ∨ r ≤ -b) ∧ 0 ≤ r + b := fun r hr => (hv r hr).elim
  (fun h => ⟨Or.inl h.le, by positivity⟩) fun h => ⟨Or.inr h.le, by simp [h]⟩

/-- The inner letter vanishes. -/
theorem mwordGlue_inner (hb : 0 < b) (hq : 0 < q) (hu : 0 < u) (hub : u ≠ b) :
    mwordGlue b mword [q, -b] u = pvLogWord [q, -b] u := by
  have hne : q ≠ -b := by linarith
  have hb' : -b ≠ 0 := neg_ne_zero.2 hb.ne'
  refine mwordGlue_unique (ℓ := pvLogWord [q, -b] b) hb (letters_ok hb (by simp [hq]))
    (fun h => absurd h hne) (fun y hy hyb => ?_) (pvLogWord_reg_zero hq.ne' hb' hne) ?_ hu hub
  · rw [mwordGlue_one hb (Or.inr rfl) hy hyb, pvLogWord, ite_eq_right hb']
    exact pvLogWord_two_hasDerivAt hq.ne' hb' hne (by positivity)
      (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 hyb)
  · rw [ite_eq_right hne]
    simp only [zero_mul, sub_zero]
    have hc : ContinuousAt (pvLogWord [q, -b]) b := by
      have h1 : 1 + b / q ≠ 0 := by positivity
      have h2 : ContinuousAt (fun u => dilogI ((u + q) / (q - -b))) b :=
        i1J3_continuous_dilogI.continuousAt.comp (by fun_prop)
      change ContinuousAt (fun u => pvLogWord [q, -b] u) b
      simp only [pvLogWord, hq.ne', ite_false]
      have h3 : ContinuousAt (fun u : ℝ => log (1 + u / q)) b := ContinuousAt.log (by fun_prop) h1
      exact ((continuousAt_const.mul h3).sub h2).add continuousAt_const
    exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The outer letter vanishes. -/
theorem mwordGlue_outer (hb : 0 < b) (hq : 0 < q) (hu : 0 < u) (hub : u ≠ b) :
    mwordGlue b mword [-b, q] u = pvLogWord [-b, q] u := by
  have hne : -b ≠ q := by linarith
  have hb' : -b ≠ 0 := neg_ne_zero.2 hb.ne'
  have hA : mwordAt b [q] = log (1 - -b / q) := by
    rw [mwordAt_of_nonneg hb (by simpa using hq.le), mword_singleton hq hb,
      ← log_div (by positivity) hq.ne']
    congr 1; field_simp; ring
  refine mwordGlue_unique (ℓ := -(log (1 - -b / q) * log b) - dilogI 0 + dilogI (-b / (-b - q))) hb
    (letters_ok hb (by simp [hq])) (fun _ => by simpa using hne.symm) (fun y hy hyb => ?_)
    (pvLogWord_reg_zero hb' hq.ne' hne) ?_ hu hub
  · rw [mwordGlue_one hb (Or.inl hq.le) hy hyb, pvLogWord, ite_eq_right hq.ne']
    exact pvLogWord_two_hasDerivAt hb' hq.ne' hne
      (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 hyb) (by positivity)
  · have h2 : Tendsto (fun u => dilogI ((u + -b) / (-b - q))) (𝓝[≠] b) (𝓝 (dilogI 0)) :=
      ((i1J3_continuous_dilogI.comp (by fun_prop : Continuous fun u : ℝ =>
        (u + -b) / (-b - q))).tendsto' b _ (by simp)).mono_left nhdsWithin_le_nhds
    refine ((h2.const_sub (-(log (1 - -b / q) * log b))).add_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : x - b ≠ 0 := sub_ne_zero.2 hx
    rw [ite_eq_left rfl, hA, pvLogWord, ite_eq_right hb', log_abs,
      show 1 + x / -b = -(x - b) / b by field_simp; ring, log_div (neg_ne_zero.2 hx) hb.ne',
      log_neg_eq_log]
    ring

/-- The outer letter is `0`. -/
theorem mwordGlue_zero (hb : 0 < b) (hq : 0 < q) (hu : 0 < u) (hub : u ≠ b) :
    mwordGlue b mword [0, q] u = pvLogWord [0, q] u := by
  have hw : ∀ r ∈ [0, q], 0 ≤ r := by simp [hq.le]
  rw [mwordGlue_of_nonneg hb hw hub, pvLogWord, ite_eq_left rfl]
  have hd (y : ℝ) (hy : 0 ≤ y) : HasDerivAt (fun u => -dilogI (-u / q))
      (-dilogKer (-y / q) / q) y := by
    have h1 : -y / q ≠ 1 := by
      have : -y / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq.le
      linarith
    refine ((i1J3_hasDerivAt_dilogI h1).comp y ((hasDerivAt_id y).neg.div_const q)).neg.congr_deriv
      ?_
    ring
  refine mword_eq_of_deriv (B := u + 1) (c := 0) (d := fun y => (y + 0)⁻¹ * mword [q] y)
    (f := mword [0, q]) (g := fun u => -dilogI (-u / q)) (fun y hy => mword_hasDerivAt hw hy.1)
    (fun y hy => (hd y hy.1.le).congr_deriv ?_) (by simpa using mword_reg_zero hw)
    (by simpa [dilogI] using mwordReg_of_hasDerivAt (hd 0 le_rfl)) ⟨hu, by linarith⟩
  have hy : 0 < y := hy.1
  rw [mword_singleton hq hy, ← log_div (by positivity) hq.ne', dilogKer,
    ite_eq_right (div_ne_zero (neg_ne_zero.2 hy.ne') hq.ne'),
    show 1 - -y / q = (y + q) / q by field_simp; ring]
  field_simp
  ring

end QED.ThreeLoopE
