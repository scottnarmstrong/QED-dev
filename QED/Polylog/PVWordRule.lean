/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordDeriv
public import QED.Polylog.PVGlueWord
public import QED.Polylog.MovingWordConst
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Derivative rule for principal values of words
-/

@[expose] public section

open Set Filter Real Topology

namespace QED.Polylog

variable {a x y : ℝ}

/-- Trailing zeros. -/
noncomputable def pvTau (a x : ℝ) : ℝ := if x = 0 then log a else 0

theorem mwordInfPV_neg_nil (ha : 0 < a) : mwordInfPV (-a) [] = -log a := by
  simp [mwordInfPV, not_le.2 ha, mwordGlueInf, mwordConv, mwordAt, mwordTanV, mwordLeft, mwordVal,
    mwordTan, mwordMoebV, mwordComb, mwordInf_c0, mwordInf_c1, ha.ne']

theorem mwordInfPV_neg_one (ha : 0 < a) (hx : 0 ≤ x) : mwordInfPV (-a) [x] =
    mwordInf [0, x + a] - mwordInf [1, x / (a + x)] -
      log a * (mwordInf [x / (a + x)] + pvTau a x) := by
  have h1 : a + x ≠ 0 := by positivity
  have h2 : x ≠ -a := by linarith
  simp [mwordInfPV, not_le.2 ha, mwordGlueInf, mwordConv, mwordAt, mwordTanV, mwordLeft, mwordVal,
    mwordTan, mwordMoebV, mwordComb, mwordInf_c0, mwordInf_c1, mwordInf_c11, ha.ne', h1, h2, pvTau]
  split_ifs <;> ring

theorem mwordInfPV_neg_two (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) : mwordInfPV (-a) [x, y] =
    mwordInf [0, x + a, y + a] + mwordInf [0, x + a] * (mwordInf [y / (a + y)] + pvTau a y) +
      (mwordInf [1, 1, y / (a + y)] + mwordInf [1, x / (a + x), 1] -
        mwordInf [1, x / (a + x), y / (a + y)]) - mwordInf [1, x / (a + x)] * pvTau a y -
      log a * (mwordInf [x / (a + x), y / (a + y)] - mwordInf [1, y / (a + y)] -
        mwordInf [x / (a + x), 1] + mwordInf [x / (a + x)] * pvTau a y +
          pvTau a x * pvTau a y / 2) := by
  have h1 : a + x ≠ 0 := by positivity
  have h2 : x ≠ -a := by linarith
  have h3 : a + y ≠ 0 := by positivity
  have h4 : y ≠ -a := by linarith
  have h5 : mwordInf [1, 1, 1] = 0 := by
    have := mwordInf_mul [1] [1, 1] (by simp) (by simp)
    simp [mwordInf_c1, HPL.shuffle, HPL.shuffleAux] at this
    linarith
  simp [mwordInfPV, not_le.2 ha, mwordGlueInf, mwordConv, mwordAt, mwordTanV, mwordLeft, mwordVal,
    mwordTan, mwordMoebV, mwordComb, mwordInf_c0, mwordInf_c1, mwordInf_c11, ha.ne', h1, h2, h3, h4,
    h5, pvTau]
  split_ifs <;> simp_all <;> ring

/-- Words in nonnegative letters, cut at `a`. -/
theorem mwordInf_eq_glue (ha : 0 < a) {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) :
    mwordInf w = mwordGlueInf a mwordInf w :=
  (mword_reg_atTop hw).unique_atTop (((mwordCont_mword.glue ha).atTop w fun r hr =>
    ⟨Or.inl (hw r hr), add_nonneg (hw r hr) ha.le⟩).congr
      ((eventually_gt_atTop a).mono fun _ hu => mwordGlue_of_nonneg ha hw hu.ne'))

theorem mwordInf_cut_one (ha : 0 < a) (hx : 0 ≤ x) :
    mwordInf [x] = mwordInf [x + a] + (mwordInf [x / (a + x)] + pvTau a x) := by
  have h1 : a + x ≠ 0 := by positivity
  have h2 : x ≠ -a := by linarith
  rw [mwordInf_eq_glue ha (by simpa using hx)]
  simp [mwordGlueInf, mwordConv, mwordAt, mwordTanV, mwordLeft, mwordVal,
    mwordTan, mwordMoebV, mwordComb, mwordInf_c1, h1, h2, pvTau]
  split_ifs <;> ring

theorem mwordInf_cut_two (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mwordInf [x, y] = mwordInf [x + a, y + a] +
      mwordInf [x + a] * (mwordInf [y / (a + y)] + pvTau a y) +
      (mwordInf [x / (a + x), y / (a + y)] - mwordInf [1, y / (a + y)] -
        mwordInf [x / (a + x), 1] + mwordInf [x / (a + x)] * pvTau a y +
          pvTau a x * pvTau a y / 2) := by
  have h1 : a + x ≠ 0 := by positivity
  have h2 : x ≠ -a := by linarith
  have h3 : a + y ≠ 0 := by positivity
  have h4 : y ≠ -a := by linarith
  rw [mwordInf_eq_glue ha (by simp [hx, hy])]
  simp [mwordGlueInf, mwordConv, mwordAt, mwordTanV, mwordLeft, mwordVal,
    mwordTan, mwordMoebV, mwordComb, mwordInf_c1, mwordInf_c11, h1, h2, h3, h4, pvTau]
  split_ifs <;> simp_all <;> ring

/-! ### The derivative rule -/

section Rule

variable {c c' : ℕ → ℝ → ℝ} {g : ℕ → ℕ → ℝ → ℝ} {a a' : ℝ → ℝ} {U : Set ℝ} {i j : ℕ} {u : ℝ}

/-- Letters and their differences on an open set where `a > 0`. -/
structure PvLetters (c c' : ℕ → ℝ → ℝ) (g : ℕ → ℕ → ℝ → ℝ) (a a' : ℝ → ℝ) (U : Set ℝ)
    (S : List ℕ) : Prop where
  isOpen : IsOpen U
  pole : ∀ u ∈ U, 0 < a u
  pole' : ∀ u ∈ U, HasDerivAt a (a' u) u
  poleC : ContinuousOn a' U
  zero : ∀ u, c 0 u = 0
  zero' : ∀ u, c' 0 u = 0
  pos : ∀ i ∈ S, i ≠ 0 → ∀ u ∈ U, 0 < c i u
  deriv : ∀ i ∈ S, ∀ u ∈ U, HasDerivAt (c i) (c' i u) u
  cont : ∀ i ∈ S, ContinuousOn (c' i) U
  symm : ∀ i j u, g i j u = g j i u
  self : ∀ i u, g i i u = 0
  gapC : ∀ i ∈ S, ∀ j ∈ S, ContinuousOn (g i j) U
  gap : ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ U, g i j u * (c i u - c j u) = c' i u - c' j u

/-- The logarithmic derivative of `a + c i`. -/
noncomputable def pvGap (c c' : ℕ → ℝ → ℝ) (a a' : ℝ → ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  (c' i u + a' u) / (c i u + a u)

/-- The letters shifted by `a`; `none` is the pole. -/
def pvShift (c : ℕ → ℝ → ℝ) (a : ℝ → ℝ) : Option ℕ → ℝ → ℝ
  | none, _ => 0
  | some i, u => c i u + a u

/-- The letters of the part below the pole; `none` is the pole. -/
noncomputable def pvBelow (c : ℕ → ℝ → ℝ) (a : ℝ → ℝ) : Option ℕ → ℝ → ℝ
  | none, _ => 1
  | some i, u => c i u / (a u + c i u)

/-- Derivatives of the letters `pvBelow`. -/
noncomputable def pvBelow' (c c' : ℕ → ℝ → ℝ) (a a' : ℝ → ℝ) : Option ℕ → ℝ → ℝ
  | none, _ => 0
  | some i, u => (c' i u * (a u + c i u) - c i u * (a' u + c' i u)) / (a u + c i u) ^ 2

/-- Differences of the letters `pvShift`. -/
noncomputable def pvShiftGap (c c' : ℕ → ℝ → ℝ) (g : ℕ → ℕ → ℝ → ℝ) (a a' : ℝ → ℝ) :
    Option ℕ → Option ℕ → ℝ → ℝ
  | none, none, _ => 0
  | none, some i, u | some i, none, u => pvGap c c' a a' i u
  | some i, some j, u => g i j u

/-- Differences of the letters `pvBelow`. -/
noncomputable def pvBelowGap (c c' : ℕ → ℝ → ℝ) (g : ℕ → ℕ → ℝ → ℝ) (a a' : ℝ → ℝ) :
    Option ℕ → Option ℕ → ℝ → ℝ
  | none, none, _ => 0
  | none, some i, u | some i, none, u => a' u / a u - pvGap c c' a a' i u
  | some i, some j, u => if i = j then 0 else
      g i j u + a' u / a u - pvGap c c' a a' i u - pvGap c c' a a' j u

namespace PvLetters

variable {S : List ℕ} (h : PvLetters c c' g a a' U S)

include h

theorem nonneg (hi : i ∈ S) (hu : u ∈ U) : 0 ≤ c i u := by
  by_cases h0 : i = 0
  · rw [h0, h.zero]
  · exact (h.pos i hi h0 u hu).le

theorem pvGapC (hi : i ∈ S) : ContinuousOn (pvGap c c' a a' i) U := by
  have h1 : ContinuousOn (c i) U := fun u hu => (h.deriv i hi u hu).continuousAt.continuousWithinAt
  have h2 : ContinuousOn a U := fun u hu => (h.pole' u hu).continuousAt.continuousWithinAt
  exact ((h.cont i hi).add h.poleC).div (h1.add h2) fun u hu =>
    (add_pos_of_nonneg_of_pos (h.nonneg hi hu) (h.pole u hu)).ne'

/-- Words above the pole. -/
theorem shift_hasDerivAt {w : List (Option ℕ)} (hw : ∀ i, some i ∈ w → i ∈ S) (hu : u ∈ U) :
    HasDerivAt (fun u => mwordInf (w.map (pvShift c a · u)))
      (mwordVar (fun i j => pvShiftGap c c' g a a' i j u) none
        (fun v => mwordInf (v.map (pvShift c a · u))) w) u := by
  have hp (i : ℕ) (hi : some i ∈ w) (u : ℝ) (hu : u ∈ U) : 0 < c i u + a u :=
    add_pos_of_nonneg_of_pos (h.nonneg (hw i hi) hu) (h.pole u hu)
  refine mwordInf_hasDerivAt (c' := pvShift c' a') h.isOpen
    (fun _ _ => rfl) ?_ ?_ ?_ ?_ ?_ (fun _ => rfl) (fun u hu => ?_) hu
  · rintro (_ | i) hi h0 u hu
    exacts [absurd rfl h0, hp i hi u hu]
  · rintro (_ | i) hi u hu
    · exact hasDerivAt_const u 0
    · exact (h.deriv i (hw i (by simpa using hi)) u hu).add (h.pole' u hu)
  · rintro (_ | i) hi
    exacts [continuousOn_const, (h.cont i (hw i (by simpa using hi))).add h.poleC]
  · rintro (_ | i) hi (_ | j) hj
    exacts [continuousOn_const, h.pvGapC (hw j (by simpa using hj)),
      h.pvGapC (hw i (by simpa using hi)),
      h.gapC i (hw i (by simpa using hi)) j (hw j (by simpa using hj))]
  · rintro (_ | i) (_ | j) u
    exacts [rfl, rfl, rfl, h.symm i j u]
  · refine (List.pairwise_of_forall_mem_list (l := w ++ [none]) ?_).isChain
    rintro (_ | i) hi (_ | j) hj
    · simp [pvShiftGap, pvShift]
    · have := hp j (by simpa using hj) u hu
      simp only [pvShiftGap, pvGap, pvShift]; field_simp; ring
    · have := hp i (by simpa using hi) u hu
      simp only [pvShiftGap, pvGap, pvShift]; field_simp; ring
    · simp only [pvShiftGap, pvShift, add_sub_add_right_eq_sub]
      exact h.gap i (hw i (by simpa using hi)) j (hw j (by simpa using hj)) u hu

/-- Words below the pole. -/
theorem below_hasDerivAt {w : List (Option ℕ)} (h0 : 0 ∈ S) (hw : ∀ i, some i ∈ w → i ∈ S)
    (hu : u ∈ U) : HasDerivAt (fun u => mwordInf (w.map (pvBelow c a · u)))
      (mwordVar (fun i j => pvBelowGap c c' g a a' i j u) (some 0)
        (fun v => mwordInf (v.map (pvBelow c a · u))) w) u := by
  have hp (i : ℕ) (hi : i ∈ S) (u : ℝ) (hu : u ∈ U) : 0 < a u + c i u :=
    add_pos_of_pos_of_nonneg (h.pole u hu) (h.nonneg hi hu)
  have hs (i : ℕ) (hi : some i ∈ some 0 :: w) : i ∈ S := by
    rcases List.mem_cons.1 hi with e | hi
    exacts [by simpa using (Option.some.inj e) ▸ h0, hw i hi]
  refine mwordInf_hasDerivAt (c' := pvBelow' c c' a a') h.isOpen (fun u _ => by simp [pvBelow, h.zero]) ?_ ?_ ?_
    ?_ ?_ (fun _ => by simp [pvBelowGap]) (fun u hu => ?_) hu
  · rintro (_ | i) hi h0 u hu
    · exact one_pos
    · exact div_pos (h.pos i (hw i hi) (fun e => h0 (by rw [e])) u hu) (hp i (hw i hi) u hu)
  · rintro (_ | i) hi u hu
    · exact hasDerivAt_const u 1
    · exact (h.deriv i (hs i hi) u hu).div ((h.pole' u hu).add (h.deriv i (hs i hi) u hu))
        (hp i (hs i hi) u hu).ne'
  · rintro (_ | i) hi
    · exact continuousOn_const
    · have h1 : ContinuousOn (c i) U := fun u hu =>
        (h.deriv i (hs i hi) u hu).continuousAt.continuousWithinAt
      have h2 : ContinuousOn a U := fun u hu => (h.pole' u hu).continuousAt.continuousWithinAt
      exact (((h.cont i (hs i hi)).mul (h2.add h1)).sub (h1.mul (h.poleC.add
        (h.cont i (hs i hi))))).div ((h2.add h1).pow 2) fun u hu =>
          pow_ne_zero 2 (hp i (hs i hi) u hu).ne'
  · have h0 : ContinuousOn (fun u => a' u / a u) U := h.poleC.div (fun u hu =>
      (h.pole' u hu).continuousAt.continuousWithinAt) fun u hu => (h.pole u hu).ne'
    rintro (_ | i) hi (_ | j) hj
    · exact continuousOn_const
    · exact h0.sub (h.pvGapC (hs j hj))
    · exact h0.sub (h.pvGapC (hs i hi))
    · by_cases e : i = j
      · exact (continuousOn_const (c := (0 : ℝ))).congr fun u _ => by simp [pvBelowGap, e]
      · exact ((((h.gapC i (hs i hi) j (hs j hj)).add h0).sub (h.pvGapC (hs i hi))).sub
          (h.pvGapC (hs j hj))).congr fun u _ => by simp [pvBelowGap, e]
  · rintro (_ | i) (_ | j) u
    · rfl
    · rfl
    · rfl
    · simp only [pvBelowGap, eq_comm (a := i), h.symm i j]; split_ifs <;> ring
  · have ha := h.pole u hu
    refine (List.pairwise_of_forall_mem_list (l := w ++ [some 0]) ?_).isChain
    rintro (_ | i) hi (_ | j) hj
    · simp [pvBelowGap, pvBelow, pvBelow']
    · have := hp j (hs j (by simpa [or_comm] using hj)) u hu
      have h1 : c j u + a u ≠ 0 := by linarith
      simp only [pvBelowGap, pvGap, pvBelow, pvBelow']; field_simp; ring
    · have := hp i (hs i (by simpa [or_comm] using hi)) u hu
      have h1 : c i u + a u ≠ 0 := by linarith
      simp only [pvBelowGap, pvGap, pvBelow, pvBelow']; field_simp; ring
    · by_cases e : i = j
      · simp [pvBelowGap, e]
      · have h1 := hp j (hs j (by simpa [or_comm] using hj)) u hu
        have h2 := hp i (hs i (by simpa [or_comm] using hi)) u hu
        have h3 := h.gap i (hs i (by simpa [or_comm] using hi)) j
          (hs j (by simpa [or_comm] using hj)) u hu
        simp only [pvBelowGap, pvGap, pvBelow, pvBelow', e, ite_false, add_comm (c _ u)]
        generalize g i j u = γ at h3 ⊢
        rw [← sub_eq_zero] at h3 ⊢
        rw [← mul_zero (a u / ((a u + c i u) * (a u + c j u))), ← h3]
        field_simp
        ring

variable {j : ℕ}

theorem tau_eq (hi : i ∈ S) (hu : u ∈ U) :
    pvTau (a u) (c i u) = if i = 0 then log (a u) else 0 := by
  by_cases h0 : i = 0
  · simp [pvTau, h0, h.zero]
  · simp [pvTau, h0, (h.pos i hi h0 u hu).ne']

theorem gap_zero : pvGap c c' a a' 0 u = a' u / a u := by
  simp [pvGap, h.zero, h.zero']

theorem log_deriv (hu : u ∈ U) : HasDerivAt (fun u => log (a u)) (a' u / a u) u :=
  (h.pole' u hu).log (h.pole u hu).ne'

/-- Derivative rule for `[-a]`. -/
theorem pv_nil (hu : u ∈ U) :
    HasDerivAt (fun u => mwordInfPV (-a u) []) (-pvGap c c' a a' 0 u) u := by
  rw [h.gap_zero]
  refine (h.log_deriv hu).neg.congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds hu] with v hv using mwordInfPV_neg_nil (h.pole v hv)

/-- Derivative rule for `[-a, x]`. -/
theorem pv_one (h0 : 0 ∈ S) (hi : i ∈ S) (hu : u ∈ U) :
    HasDerivAt (fun u => mwordInfPV (-a u) [c i u])
      (-pvGap c c' a a' i u * mwordInf [c i u] +
        (pvGap c c' a a' i u - g i 0 u) * mwordInfPV (-a u) []) u := by
  have e (v : ℝ) (hv : v ∈ U) := mwordInfPV_neg_one (h.pole v hv) (h.nonneg hi hv)
  have h1 := h.shift_hasDerivAt (w := [none, some i]) (by simpa using hi) hu
  have h2 := h.below_hasDerivAt (w := [none, some i]) h0 (by simpa using hi) hu
  have h3 := h.below_hasDerivAt (w := [some i]) h0 (by simpa using hi) hu
  have h5 := ((h1.sub h2).sub ((h.log_deriv hu).mul h3)).sub
    (((h.log_deriv hu).pow 2).const_mul (if i = 0 then 1 else 0))
  refine (h5.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h.isOpen.mem_nhds hu] with v hv
    simp only [e v hv, h.tau_eq hi hv, pvShift, pvBelow, List.map_cons, List.map_nil, Pi.sub_apply,
      Pi.mul_apply, Pi.pow_apply]
    split_ifs <;> ring
  · rw [mwordInfPV_neg_nil (h.pole u hu), mwordInf_cut_one (h.pole u hu) (h.nonneg hi hu),
      h.tau_eq hi hu]
    simp only [mwordVar, mwordGapSum, pvShiftGap, pvBelowGap, pvShift, pvBelow, List.map_cons,
      List.map_nil, List.headD_cons, List.headD_nil, mwordInf_c0, mwordInf_c1,
      mwordInf_nil, h.gap_zero]
    by_cases hi0 : i = 0
    · subst hi0; simp [h.gap_zero, h.self, h.zero, mwordInf_c0]; ring
    · simp [hi0]; ring

/-- Derivative rule for `[-a, x, y]`. -/
theorem pv_two (h0 : 0 ∈ S) (hi : i ∈ S) (hj : j ∈ S) (hu : u ∈ U) :
    HasDerivAt (fun u => mwordInfPV (-a u) [c i u, c j u])
      (-pvGap c c' a a' i u * mwordInf [c i u, c j u] +
        ((pvGap c c' a a' i u - g i j u) * mwordInfPV (-a u) [c j u] +
          (g i j u - g j 0 u) * mwordInfPV (-a u) [c i u])) u := by
  have e (v : ℝ) (hv : v ∈ U) :=
    mwordInfPV_neg_two (h.pole v hv) (h.nonneg hi hv) (h.nonneg hj hv)
  have hs (w : List (Option ℕ)) (hw : ∀ k, some k ∈ w → k = i ∨ k = j) :=
    h.shift_hasDerivAt (w := w) (fun k hk => (hw k hk).elim (· ▸ hi) (· ▸ hj)) hu
  have hb (w : List (Option ℕ)) (hw : ∀ k, some k ∈ w → k = i ∨ k = j) :=
    h.below_hasDerivAt (w := w) h0 (fun k hk => (hw k hk).elim (· ▸ hi) (· ▸ hj)) hu
  have hl := h.log_deriv hu
  set p : ℝ := if i = 0 then 1 else 0 with hp
  set q : ℝ := if j = 0 then 1 else 0 with hq
  have h1 := (((hs [none, some i, some j] (by simp)).add ((hs [none, some i] (by simp)).mul
    ((hb [some j] (by simp)).add (hl.const_mul q)))).add
      (((hb [none, none, some j] (by simp)).add (hb [none, some i, none] (by simp))).sub
        (hb [none, some i, some j] (by simp)))).sub
          ((hb [none, some i] (by simp)).mul (hl.const_mul q))
  have h2 := h1.sub (hl.mul (((((hb [some i, some j] (by simp)).sub
    (hb [none, some j] (by simp))).sub (hb [some i, none] (by simp))).add
      ((hb [some i] (by simp)).mul (hl.const_mul q))).add ((hl.pow 2).const_mul (p * q / 2))))
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h.isOpen.mem_nhds hu] with v hv
    simp only [e v hv, h.tau_eq hi hv, h.tau_eq hj hv, pvShift, pvBelow, List.map_cons,
      List.map_nil, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, hp, hq]
    split_ifs <;> ring
  · have ha := h.pole u hu
    have h3 := h.nonneg hi hu
    have h4 := h.nonneg hj hu
    rw [mwordInfPV_neg_one ha h3, mwordInfPV_neg_one ha h4, mwordInf_cut_two ha h3 h4,
      h.tau_eq hi hu, h.tau_eq hj hu]
    simp only [mwordVar, mwordGapSum, pvShiftGap, pvBelowGap, pvShift, pvBelow, List.map_cons,
      List.map_nil, List.headD_cons, List.headD_nil, mwordInf_c0, mwordInf_c1, mwordInf_c11,
      mwordInf_nil, h.gap_zero, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hp, hq]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = 0
      · subst hi0; simp [h.gap_zero, h.self, h.zero, mwordInf_c0]; ring
      · simp [hi0, h.self]; ring
    · by_cases hj0 : j = 0
      · subst hj0; simp [hij, h.gap_zero, h.self, h.zero, mwordInf_c0]; ring
      · by_cases hi0 : i = 0
        · subst hi0; simp [hij, hj0, h.gap_zero, h.zero, mwordInf_c0, h.symm j 0]; ring
        · simp [hij, hi0, hj0]; ring

end PvLetters

end Rule

end QED.Polylog
