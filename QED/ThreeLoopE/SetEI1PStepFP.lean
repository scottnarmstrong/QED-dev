/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVGlueWord
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import QED.Polylog.PVPrimCalc

/-!
# Finite parts of a word against a pole

`hasFP_word_zero`, `hasFP_word_simple`, `hasFP_word_double`: the finite part over `(0, ∞)` for the
measure `dt / t` of a word in nonnegative letters times `1`, `t / (t + r)` or `t / (t + r) ^ 2`.
`mword_eq_left`: a word at a point `a > 0` in terms of words at infinity.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog

namespace QED.ThreeLoopE

variable {r a : ℝ} {w : List ℝ}

/-- Another form of the value. -/
theorem _root_.QED.Polylog.HasFP.congr_val {f : ℝ → ℝ} {c d : ℝ} (h : HasFP f c) (e : c = d) :
    HasFP f d := e ▸ h

/-- A word times a function with logarithmic expansions, from a primitive. -/
theorem hasFP_mul_word {g : ℝ → ℝ} {v c₀ c₁ : ℝ} (hw : ∀ x ∈ w, 0 ≤ x)
    (hg : ∀ u > 0, ContinuousAt g u) (r0 : MwordReg (𝓝[>] 0) g c₀) (r1 : MwordReg atTop g c₁)
    (hP : MwordPrimitive (fun t => g t / t * mword w t) v) :
    HasFP (fun t => g t * mword w t) v := by
  obtain ⟨G, h1, h2, h3⟩ := hP
  have hc (u : ℝ) (hu : 0 < u) : ContinuousAt (fun t => g t * mword w t) u :=
    (hg u hu).mul ((mword_continuousOn hw).continuousAt (Ioi_mem_nhds hu))
  have hf : FPable fun t => g t * mword w t :=
    fpable_of_reg (S := ∅) finite_empty (fun u hu _ => hc u hu)
      (fun u hu => .of_continuousAt (hc u hu)) (r0.mul (mword_reg_zero hw))
      (r1.mul (mword_reg_atTop hw))
  simpa using hasFP_of_primitive (fun x hx => (h1 x hx).congr_deriv (by ring)) hf h2 h3

theorem hasFP_word_zero (hw : ∀ x ∈ w, 0 ≤ x) : HasFP (mword w) (mwordInf (0 :: w)) := by
  have hw0 : ∀ x ∈ (0 : ℝ) :: w, 0 ≤ x := by simpa using hw
  have h := hasFP_mul_word (g := fun _ => 1) (v := mwordInf (0 :: w)) hw
    (fun _ _ => continuousAt_const) (mwordReg_const _ 1) (mwordReg_const _ 1)
    ⟨mword (0 :: w), fun t ht => (mword_hasDerivAt hw0 ht).congr_deriv (by simp),
      by simpa using mword_reg_zero hw0, mword_reg_atTop hw0⟩
  simpa using h

private theorem reg_zero (hr : 0 < r) : MwordReg (𝓝[>] 0) (fun t => (t + r)⁻¹) r⁻¹ := by
  have h : HasDerivAt (fun t : ℝ => (t + r)⁻¹) (-1 / (0 + r) ^ 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add_const r).inv (by simpa using hr.ne')
  simpa using mwordReg_of_hasDerivAt h

private theorem reg_zero_mul (hr : 0 < r) : MwordReg (𝓝[>] 0) (fun t => t * (t + r)⁻¹) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t + r)⁻¹) (-1 / (0 + r) ^ 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add_const r).inv (by simpa using hr.ne')
  have h1 := mwordReg_of_hasDerivAt ((hasDerivAt_id (0 : ℝ)).mul h)
  rw [Pi.mul_apply, id, zero_mul] at h1
  exact h1

private theorem reg_top_mul (r : ℝ) : MwordReg atTop (fun t => t * (t + r)⁻¹) 1 := by
  have h := (mwordReg_const atTop 1).add ((mwordReg_inv_atTop r).const_mul (-r))
  rw [mul_zero, add_zero] at h
  refine h.congr ?_
  filter_upwards [eventually_gt_atTop (-r)] with t ht
  have : t + r ≠ 0 := by linarith
  field_simp
  ring

theorem hasFP_word_simple (hr : 0 < r) (hw : ∀ x ∈ w, 0 ≤ x) :
    HasFP (fun t => t * (t + r)⁻¹ * mword w t) (mwordInf (r :: w)) := by
  have e : mwordPole 0 r w = mwordInf (r :: w) := by cases w <;> rfl
  rw [← e]
  refine hasFP_mul_word hw (fun u hu => ?_) (reg_zero_mul hr) (reg_top_mul r)
    ((mwordPrimitive_pole hw 0 (.inl hr)).congr (fun t ht => ?_) rfl)
  · have : u + r ≠ 0 := by positivity
    fun_prop (disch := assumption)
  · rw [zero_add, pow_one, mul_div_cancel_left₀ _ ht.ne']

theorem hasFP_word_double (hr : 0 < r) (hw : ∀ x ∈ w, 0 ≤ x) :
    HasFP (fun t => t * ((t + r) ^ 2)⁻¹ * mword w t) (mwordPole 1 r w) := by
  refine hasFP_mul_word hw (fun u hu => ?_)
    (((reg_zero_mul hr).mul (reg_zero hr)).congr (.of_forall fun t => ?_))
    (((reg_top_mul r).mul (mwordReg_inv_atTop r)).congr (.of_forall fun t => ?_))
    ((mwordPrimitive_pole hw 1 (.inl hr)).congr (fun t ht => ?_) rfl)
  · have : (u + r) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  · beta_reduce; rw [pow_two, mul_inv]; ring
  · beta_reduce; rw [pow_two, mul_inv]; ring
  · rw [mul_div_cancel_left₀ _ ht.ne']

/-- The double pole against the empty word. -/
theorem mwordPole_one_nil (r : ℝ) : mwordPole 1 r [] = r⁻¹ := by simp [mwordPole, mwordPoles]

/-- The double pole against a word that begins with another letter. -/
theorem mwordPole_one_cons {x : ℝ} (h : x ≠ r) (w : List ℝ) :
    mwordPole 1 r (x :: w) = (mwordInf (x :: w) - mwordInf (r :: w)) / (r - x) := by
  have e : mwordPoles r w 0 = mwordInf (r :: w) := by cases w <;> rfl
  simp [mwordPole, mwordPoles, mwordPoleStep, h, e]

/-- **A word at the point `a`** as a sum of words at infinity and powers of `log a`. -/
theorem mword_eq_left (ha : 0 < a) (hw : ∀ x ∈ w, 0 ≤ x) : mword w a = mwordLeft a w := by
  refine tendsto_nhds_unique (((mword_continuousOn hw).continuousAt
    (Ioi_mem_nhds ha)).tendsto.mono_left
    nhdsWithin_le_nhds) (mword_left ha (fun x hx => .inl (hw x hx)) fun h => ?_)
  have := hw _ (List.mem_of_mem_head? h)
  linarith

end QED.ThreeLoopE
