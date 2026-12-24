/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLValues4
public import QED.Polylog.MovingWordInf
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import QED.Polylog.HPLValues

/-!
# Regularized values at infinity for the letters `0` and `1`

With `t = u / (1 - u)` the kernels become `dt / t = du / u + du / (1 - u)` and
`dt / (t + 1) = du / (1 - u)`. The difference of two words that differ in the first letter only
has a limit at infinity, which is a sum of harmonic polylogarithms at `1`. Since the values of the
one-letter words are `0`, the shuffle products determine all values. The name of a theorem
lists the letters: `mwordInf_c01` is the word `[0, 1]`, that is `G(0, -1; ∞)`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.Polylog.HPL QED.Polylog.HPL.Letter

namespace QED.Polylog

/-- The letters `0` and `1`. -/
noncomputable def mwordBit (b : Bool) : ℝ := if b then 1 else 0

/-- The words in the variable `u`, where `t = u / (1 - u)`. -/
def mwordSubst : List Bool → List (List Letter)
  | [] => [[]]
  | false :: w => (mwordSubst w).map (zero :: ·) ++ (mwordSubst w).map (one :: ·)
  | true :: w => (mwordSubst w).map (one :: ·)

/-- Sum of the values of a list of words. -/
noncomputable def mwordSubstValue (L : List (List Letter)) (u : ℝ) : ℝ :=
  (L.map (hpl · u)).sum

theorem mwordSubstValue_append (L M : List (List Letter)) (u : ℝ) :
    mwordSubstValue (L ++ M) u = mwordSubstValue L u + mwordSubstValue M u := by
  simp [mwordSubstValue]

theorem mwordSubstValue_hasDerivAt (a : Letter) (L : List (List Letter)) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivAt (mwordSubstValue (L.map (a :: ·)))
      (a.kernel u * mwordSubstValue L u) u := by
  induction L with
  | nil =>
    exact (hasDerivAt_const u (0 : ℝ)).congr_deriv (by simp [mwordSubstValue])
  | cons w L ih =>
    refine (((hasDerivAt_hpl_cons a w hu).add ih).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp [mwordSubstValue]
    · simp only [mwordSubstValue, List.map_cons, List.sum_cons]; ring

theorem mwordSubst_tendsto {w : List Bool} (hw : true ∈ w) :
    Tendsto (mwordSubstValue (mwordSubst w)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ∀ v ∈ mwordSubst w, ¬AllZero v := by
    induction w with
    | nil => simp at hw
    | cons b w ih =>
      intro v hv
      cases b with
      | true =>
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
        simp [allZero_cons]
      | false =>
        rcases List.mem_append.1 hv with hv | hv
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
          exact fun h => ih (by simpa using hw) x hx (allZero_cons.1 h).2
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
          simp [allZero_cons]
  have h2 := tendsto_list_sum (f := fun v : List Letter => hpl v) (x := 𝓝[>] (0 : ℝ))
    (a := fun _ => (0 : ℝ)) (mwordSubst w) fun v hv => tendsto_hpl_zero (h1 v hv)
  simp only [List.map_const', List.sum_replicate, smul_zero] at h2
  exact h2

theorem mwordBit_nonneg (w : List Bool) : ∀ r ∈ w.map mwordBit, 0 ≤ r := by
  intro r hr
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr
  cases b <;> simp [mwordBit]

/-- Words with last letter `1` in the variable `u`. -/
theorem mword_eq_subst (v : List Bool) : ∀ u ∈ Ioo (0 : ℝ) 1,
    mword ((v ++ [true]).map mwordBit) (u / (1 - u)) =
      mwordSubstValue (mwordSubst (v ++ [true])) u := by
  have step (b : Bool) (w : List Bool) (hw : true ∈ b :: w) (h : ∀ u ∈ Ioo (0 : ℝ) 1,
      mword (w.map mwordBit) (u / (1 - u)) = mwordSubstValue (mwordSubst w) u) :
      ∀ u ∈ Ioo (0 : ℝ) 1, mword ((b :: w).map mwordBit) (u / (1 - u)) =
        mwordSubstValue (mwordSubst (b :: w)) u := by
    intro u hu
    have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun u => mword ((b :: w).map mwordBit) (u / (1 - u)) -
          mwordSubstValue (mwordSubst (b :: w)) u) 0 x := by
      have h0 := hx.1
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : HasDerivAt (fun u : ℝ => u / (1 - u)) (1 / (1 - x) ^ 2) x := by
        refine ((hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_sub 1) h1.ne').congr_deriv ?_
        field_simp
        ring
      have h3 := (mword_hasDerivAt (mwordBit_nonneg (b :: w)) (div_pos h0 h1)).comp x h2
      rw [h x hx] at h3
      cases b with
      | true =>
        refine (h3.sub (mwordSubstValue_hasDerivAt one (mwordSubst w) hx)).congr_deriv ?_
        simp only [mwordBit, kernel_one, ite_true]
        field_simp
        ring
      | false =>
        refine ((h3.sub ((mwordSubstValue_hasDerivAt zero (mwordSubst w) hx).add
          (mwordSubstValue_hasDerivAt one (mwordSubst w) hx))).congr_of_eventuallyEq
            (Eventually.of_forall fun x => ?_)).congr_deriv ?_
        · simp only [mwordSubst, mwordSubstValue_append, Pi.sub_apply, Pi.add_apply,
            Function.comp_apply, List.map_cons]
        · simp only [mwordBit, kernel_one, kernel_zero, Bool.false_eq_true, ite_false, add_zero]
          field_simp
          ring
    have hz : ¬MwordZeros 0 ((b :: w).map mwordBit) := fun hz => by
      have := hz _ (List.mem_map_of_mem hw)
      simp [mwordBit] at this
    have ht : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun u : ℝ => u / (1 - u)) 0 :=
          continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp)
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
        exact div_pos hx.1 (by linarith [hx.2])
    have hl := ((mwordK_tendsto_zero one_pos (fun a ha =>
      mwordGood_real (Or.inl (mwordBit_nonneg _ a ha))) hz).comp ht).sub (mwordSubst_tendsto hw)
    rw [sub_zero] at hl
    exact sub_eq_zero.1 (eq_of_hasDerivAt_zero_of_tendsto_right one_pos hd hl u hu)
  induction v with
  | nil => exact step true [] (by simp) fun u _ => by simp [mword, mwordSubst, mwordSubstValue]
  | cons b v ih => exact step b (v ++ [true]) (by simp) ih

/-- Two words that differ in the first letter only. -/
theorem mwordInf_sub (v : List Bool) :
    mwordInf (0 :: (v ++ [true]).map mwordBit) - mwordInf (1 :: (v ++ [true]).map mwordBit) =
      ((mwordSubst (v ++ [true])).map fun w => hpl (zero :: w) 1).sum := by
  set w := v ++ [true]
  have h0 : MwordReg atTop (mword (0 :: w.map mwordBit)) _ :=
    mword_reg_atTop (mwordBit_nonneg (false :: w))
  have h1 : MwordReg atTop (mword (1 :: w.map mwordBit)) _ :=
    mword_reg_atTop (mwordBit_nonneg (true :: w))
  refine ((h0.sub h1).eq_of_tendsto_atTop ?_).symm
  have hu : Tendsto (fun t : ℝ => t / (1 + t)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
        tendsto_id)).const_sub 1
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      have : 1 + t ≠ 0 := by positivity
      simp only [Function.comp_apply, id]
      field_simp
      ring
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact (div_lt_one (by positivity)).2 (by linarith)
  have h3 := (tendsto_list_sum (f := fun x : List Letter => hpl (zero :: x)) (mwordSubst w)
    fun x _ => tendsto_hpl_one (by decide) x).comp hu
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h4 : 1 + t ≠ 0 := by positivity
  have h5 : t / (1 + t) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have h6 : t / (1 + t) / (1 - t / (1 + t)) = t := by field_simp; ring
  have h7 := mword_eq_subst (false :: v) _ h5
  have h8 := mword_eq_subst (true :: v) _ h5
  rw [h6] at h7 h8
  change mword (0 :: w.map mwordBit) t = mwordSubstValue (mwordSubst (false :: w)) _ at h7
  change mword (1 :: w.map mwordBit) t = mwordSubstValue (mwordSubst (true :: w)) _ at h8
  rw [h7, h8, mwordSubst, mwordSubst, mwordSubstValue_append]
  simp [mwordSubstValue, Function.comp_def]

section Values

theorem mwordInf_c0 : mwordInf [0] = 0 := mwordInf_zeros (by simp [MwordZeros]) (by simp)

theorem mwordInf_c1 : mwordInf [1] = 0 := by rw [mwordInf_singleton one_pos, log_one, neg_zero]

/-- Shuffle relation with a one-letter word. -/
private theorem rel (a : Bool) (v : List Bool) :
    ((shuffle [mwordBit a] (v.map mwordBit)).map mwordInf).sum = 0 := by
  refine (mwordInf_mul [mwordBit a] _ (mwordBit_nonneg [a]) (mwordBit_nonneg v)).symm.trans ?_
  cases a <;> simp [mwordBit, mwordInf_c0, mwordInf_c1]

local macro "mword_expand" h:ident : tactic =>
  `(tactic| simp [shuffle, shuffleAux, mwordBit, mwordSubst] at $h:ident)

theorem mwordInf_c11 : mwordInf [1, 1] = 0 := by
  have h := rel true [true]
  mword_expand h
  linarith

theorem mwordInf_c01 : mwordInf [0, 1] = π ^ 2 / 6 := by
  have h := mwordInf_sub []
  mword_expand h
  rw [mwordInf_c11, hpl_zero_one_at_one] at h
  linarith

theorem mwordInf_c10 : mwordInf [1, 0] = -(π ^ 2 / 6) := by
  have h := rel false [true]
  mword_expand h
  linarith [mwordInf_c01]

private theorem c111 : mwordInf [1, 1, 1] = 0 := by
  have h := rel true [true, true]
  mword_expand h
  linarith

theorem mwordInf_c011 : mwordInf [0, 1, 1] = zeta3 := by
  have h := mwordInf_sub [true]
  mword_expand h
  rw [c111, hpl_zero_one_one_at_one] at h
  linarith

private theorem c101 : mwordInf [1, 0, 1] = -2 * zeta3 := by
  have h := rel true [false, true]
  mword_expand h
  linarith [mwordInf_c011]

theorem mwordInf_c001 : mwordInf [0, 0, 1] = 0 := by
  have h := mwordInf_sub [false]
  mword_expand h
  rw [c101, hpl_zero_zero_one_at_one, hpl_zero_one_one_at_one] at h
  linarith

theorem mwordInf_c010 : mwordInf [0, 1, 0] = 0 := by
  have h := rel false [false, true]
  mword_expand h
  linarith [mwordInf_c001]

private theorem c1111 : mwordInf [1, 1, 1, 1] = 0 := by
  have h := rel true [true, true, true]
  mword_expand h
  linarith

theorem mwordInf_c0111 : mwordInf [0, 1, 1, 1] = π ^ 4 / 90 := by
  have h := mwordInf_sub [true, true]
  mword_expand h
  rw [c1111, hpl_zero_one_one_one_at_one] at h
  linarith

theorem mwordInf_c0011 : mwordInf [0, 0, 1, 1] = -7 * π ^ 4 / 360 := by
  have h := mwordInf_sub [false, true]
  have h1 := rel true [false, true, true]
  mword_expand h
  mword_expand h1
  rw [hpl_zero_zero_one_one_at_one, hpl_zero_one_one_one_at_one] at h
  linarith [mwordInf_c0111]

theorem mwordInf_c0101 : mwordInf [0, 1, 0, 1] = 19 * π ^ 4 / 360 := by
  have h := mwordInf_mul [0, 1] [0, 1] (by simp) (by simp)
  rw [mwordInf_c01] at h
  mword_expand h
  linarith [mwordInf_c0011]

theorem mwordInf_c0001 : mwordInf [0, 0, 0, 1] = 7 * π ^ 4 / 360 := by
  have h := mwordInf_sub [false, false]
  have h1 := rel true [false, false, true]
  mword_expand h
  mword_expand h1
  rw [hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_one_at_one,
    hpl_zero_one_zero_one_at_one, hpl_zero_one_one_one_at_one] at h
  linarith [mwordInf_c0011, mwordInf_c0101]

theorem mwordInf_c0010 : mwordInf [0, 0, 1, 0] = -7 * π ^ 4 / 120 := by
  have h := rel false [false, false, true]
  mword_expand h
  linarith [mwordInf_c0001]

theorem mwordInf_c0100 : mwordInf [0, 1, 0, 0] = 7 * π ^ 4 / 120 := by
  have h := rel false [false, true, false]
  mword_expand h
  linarith [mwordInf_c0010]

theorem mwordInf_c0110 : mwordInf [0, 1, 1, 0] = -π ^ 4 / 72 := by
  have h := rel false [false, true, true]
  mword_expand h
  linarith [mwordInf_c0011, mwordInf_c0101]

end Values

end QED.Polylog

end
