/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordIntegral
public import QED.Polylog.PVGlueFP
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Words against a rational function with one pole of either sign

`hasPVFP_words`: the finite part of the integral of a sum of words against a rational function with
simple poles at `-1`, `-c`, `-r` and a double pole at `-r`, where `r > 0`. If `c < 0`, it is a
principal value at `-c`; if `c > 0`, there is no singularity.
-/

@[expose] public section

open Set Filter Real Topology Polynomial

namespace QED.Polylog

variable {a c r : ℝ} {w : List ℝ} {f g : ℝ → ℝ} {v v' : ℝ}

/-- The value at infinity of a word with the letter `c` in front, a principal value if `c < 0`. -/
noncomputable def mwordInfPV (c : ℝ) (w : List ℝ) : ℝ :=
  if 0 ≤ c then mwordInf (c :: w) else mwordGlueInf (-c) mwordInf (c :: w)

theorem PVPrim.add {κ κ' : ℝ} (hf : PVPrim a f κ v) (hg : PVPrim a g κ' v') :
    PVPrim a (fun t => f t + g t) (κ + κ') (v + v') := by
  obtain ⟨F, ℓ, h1, h2, h3, h4⟩ := hf
  obtain ⟨G, ℓ', h5, h6, h7, h8⟩ := hg
  exact ⟨fun t => F t + G t, _, fun u hu h => (h1 u hu h).add (h5 u hu h), by simpa using h2.add h6,
    h3.add h7, (h4.add h8).congr fun t => by ring⟩

theorem PVPrim.const_mul {κ : ℝ} (hf : PVPrim a f κ v) (q : ℝ) :
    PVPrim a (fun t => q * f t) (q * κ) (q * v) := by
  obtain ⟨F, ℓ, h1, h2, h3, h4⟩ := hf
  exact ⟨fun t => q * F t, _, fun u hu h => (h1 u hu h).const_mul q, by simpa using h2.const_mul q,
    h3.const_mul q, (h4.const_mul q).congr fun t => by ring⟩

/-- Without a pole. -/
theorem MwordPrimitive.pvPrim (ha : 0 < a) (hf : MwordPrimitive f v) : PVPrim a f 0 v := by
  obtain ⟨F, h1, h2, h3⟩ := hf
  exact ⟨F, F a, fun u hu _ => h1 u hu, h2, h3,
    by simpa using (h1 a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- A word against a simple pole of either sign. -/
theorem pvPrim_pole (hc : c ≠ 0) (hw : ∀ x ∈ w, 0 ≤ x) :
    ∃ κ, PVPrim |c| (fun t => (t + c)⁻¹ * mword w t) κ (mwordInfPV c w) := by
  rcases lt_or_gt_of_ne hc with h | h
  · have ha : 0 < -c := neg_pos.2 h
    have hl : ∀ x ∈ c :: w, (0 ≤ x ∨ x ≤ - -c) ∧ 0 ≤ x + -c := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · exact ⟨.inl (hw x hx), by linarith [hw x hx]⟩
    have hG := mwordCont_mword.glue ha
    have hp := mwordCont_mword.glue_pole ha (w := w) (by simpa using hl) fun e => by
      cases w with
      | nil => simp at e
      | cons x w => simp only [List.head?_cons, Option.some.injEq, neg_neg] at e
                    linarith [hw x List.mem_cons_self]
    rw [neg_neg] at hp
    rw [abs_of_neg h, mwordInfPV, ite_eq_right (not_le.2 h)]
    refine ⟨_, mwordGlue (-c) mword (c :: w), _, fun u hu hne => ?_, ?_, hG.atTop _ hl, hp⟩
    · beta_reduce
      rw [← mwordGlue_of_nonneg ha hw hne]
      exact hG.deriv c w hl u hu (by simpa using hne)
    · have h0 := (mword_reg_zero_any ha fun x hx => (hl x hx).1).congr (hG.near _ hl).symm
      simpa using h0
  · refine ⟨0, ?_⟩
    rw [abs_of_pos h, mwordInfPV, ite_eq_left h.le]
    simpa [mwordPole, show mwordPoles c w 0 = mwordInf (c :: w) by cases w <;> rfl] using
      (mwordPrimitive_pole hw 0 (.inl h)).pvPrim h

theorem mwordReg_inv_atTop (c : ℝ) : MwordReg atTop (fun t => (t + c)⁻¹) 0 := by
  refine ⟨0, coeff_zero 0, fun n => ?_⟩
  simp only [eval_zero, sub_zero]
  refine mword_remainder_atTop (A := 2) one_pos ?_ n
  filter_upwards [eventually_gt_atTop (2 * |c|), eventually_gt_atTop 0] with t h1 h0
  have h2 : t / 2 ≤ t + c := by linarith [neg_abs_le c]
  rw [rpow_neg_one, abs_of_pos (inv_pos.2 (by linarith)), ← div_eq_mul_inv,
    inv_le_comm₀ (by linarith) (by positivity), inv_div]
  exact h2

/-- **Words against a rational function.** -/
theorem hasPVFP_words (hc : c ≠ 0) (hr : 0 < r) (A₁ A₂ B₁ B₂ : ℝ) (L : List (ℝ × List ℝ))
    (hL : ∀ q ∈ L, ∀ x ∈ q.2, 0 ≤ x) :
    HasPVFP (fun t => t * (A₁ * (t + 1)⁻¹ + A₂ * (t + c)⁻¹ + B₁ * (t + r)⁻¹ +
        B₂ * ((t + r) ^ 2)⁻¹) * (L.map fun q => q.1 * mword q.2 t).sum) |c|
      (L.map fun q => q.1 * (A₁ * mwordInf (1 :: q.2) + A₂ * mwordInfPV c q.2 +
        B₁ * mwordInf (r :: q.2) + B₂ * mwordPole 1 r q.2)).sum := by
  have ha : 0 < |c| := abs_pos.2 hc
  set R : ℝ → ℝ := fun t => A₁ * (t + 1)⁻¹ + A₂ * (t + c)⁻¹ + B₁ * (t + r)⁻¹ +
    B₂ * ((t + r) ^ 2)⁻¹ with hR
  have e0 (r : ℝ) (w : List ℝ) : mwordPole 0 r w = mwordInf (r :: w) := by cases w <;> rfl
  -- the primitive
  have hP : ∃ κ, PVPrim |c| (fun t => R t * (L.map fun q => q.1 * mword q.2 t).sum) κ
      (L.map fun q => q.1 * (A₁ * mwordInf (1 :: q.2) + A₂ * mwordInfPV c q.2 +
        B₁ * mwordInf (r :: q.2) + B₂ * mwordPole 1 r q.2)).sum := by
    induction L with
    | nil => exact ⟨0, by simpa using MwordPrimitive.zero.pvPrim ha⟩
    | cons q L ih =>
      obtain ⟨κ, h1⟩ := ih fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have hw := hL q List.mem_cons_self
      obtain ⟨κ', h2⟩ := pvPrim_pole hc hw
      have h3 := (mwordPrimitive_pole hw 0 (.inl one_pos)).pvPrim ha
      have h4 := (mwordPrimitive_pole hw 0 (.inl hr)).pvPrim ha
      have h5 := (mwordPrimitive_pole hw 1 (.inl hr)).pvPrim ha
      simp only [e0, zero_add, pow_one, Nat.reduceAdd] at h3 h4 h5
      have h6 := ((((h3.const_mul A₁).add (h2.const_mul A₂)).add (h4.const_mul B₁)).add
        (h5.const_mul B₂)).const_mul q.1 |>.add h1
      simp only [List.map_cons, List.sum_cons]
      refine ⟨_, Eq.mp (congrArg (PVPrim |c| · _ _) (funext fun t => ?_)) h6⟩
      simp only [hR]
      ring
  obtain ⟨κ, G, ℓ, h1, h2, h3, h4⟩ := hP
  -- the density
  have hRc (u : ℝ) (hu : 0 < u) (hne : u ≠ |c|) : ContinuousAt R u := by
    have h0 : u + c ≠ 0 := fun h => hne (by rw [show c = -u by linarith, abs_neg, abs_of_pos hu])
    have h1 : u + 1 ≠ 0 := by positivity
    have h2 : u + r ≠ 0 := by positivity
    fun_prop (disch := first | assumption | exact pow_ne_zero 2 h2)
  have hS (u : ℝ) (hu : 0 < u) :
      ContinuousAt (fun t => (L.map fun q => q.1 * mword q.2 t).sum) u := by
    refine tendsto_list_sum _ fun q hq => ((mword_continuousOn (hL q hq)).continuousAt
      (Ioi_mem_nhds hu)).const_mul q.1
  have hφ (u : ℝ) (hu : 0 < u) (hne : u ≠ |c|) :
      ContinuousAt (fun t => t * R t * (L.map fun q => q.1 * mword q.2 t).sum) u :=
    (continuousAt_id.mul (hRc u hu hne)).mul (hS u hu)
  have hd (x : ℝ) (hx : x ≠ 0) : DifferentiableAt ℝ (fun t => (t + x)⁻¹) 0 :=
    (differentiableAt_id.add_const x).inv (by simpa using hx)
  have hreg {l : Filter ℝ} (h : ∀ x ≠ 0, ∃ v, MwordReg l (fun t => t * (t + x)⁻¹) v)
      (h' : ∃ v, MwordReg l (fun t => (t + r)⁻¹) v) : ∃ v, MwordReg l (fun t => t * R t) v := by
    obtain ⟨x1, h1⟩ := h 1 one_ne_zero
    obtain ⟨x2, h2⟩ := h c hc
    obtain ⟨x3, h3⟩ := h r hr.ne'
    obtain ⟨x4, h4⟩ := h'
    exact ⟨_, ((((h1.const_mul A₁).add (h2.const_mul A₂)).add (h3.const_mul B₁)).add
      ((h3.mul h4).const_mul B₂)).congr (.of_forall fun t => by
        simp only [hR, pow_two, mul_inv]; ring)⟩
  obtain ⟨v₀, r0⟩ := hreg (l := 𝓝[>] 0) (fun x hx =>
    ⟨_, mwordReg_of_hasDerivAt (differentiableAt_id.mul (hd x hx)).hasDerivAt⟩)
    ⟨_, mwordReg_of_hasDerivAt (hd r hr.ne').hasDerivAt⟩
  obtain ⟨v₁, r1⟩ := hreg (l := atTop) (fun x _ => ⟨_, ((mwordReg_const _ 1).add
    ((mwordReg_inv_atTop x).const_mul (-x))).congr (by
      filter_upwards [eventually_gt_atTop (-x)] with t ht
      have : t + x ≠ 0 := by linarith
      field_simp
      ring)⟩) ⟨_, mwordReg_inv_atTop r⟩
  have hb1 : |c| + 1 ≠ |c| := by linarith
  refine hasPVFP_of_primitive (b := |c| + 1) ha hb1 (fun u hu hne _ => (h1 u hu hne).congr_deriv
    (by rw [mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt hu)])) h2 h3 h4 ((h1 _ (by positivity) hb1).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (by positivity) fun ε hε => fpable_pvCut (S := ∅) ha hε finite_empty
        (fun u hu hne _ => hφ u hu hne) (fun u hu hne => .of_continuousAt (hφ u hu hne))
        (r0.mul (mwordReg_sum L fun q hq => (mword_reg_zero (hL q hq)).const_mul q.1))
        (r1.mul (mwordReg_sum L fun q hq => (mword_reg_atTop (hL q hq)).const_mul q.1))

end QED.Polylog
