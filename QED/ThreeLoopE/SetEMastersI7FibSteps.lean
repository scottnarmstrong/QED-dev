/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibWords
public import QED.ThreeLoopE.SetEMastersI7FibGlue
public import QED.ThreeLoopE.SetEMastersI7FibCheckV
public import QED.ThreeLoopE.SetEMastersI7FibCheckA
public import QED.Polylog.MovingWordFamily
import QED.Polylog.ExtraIntegrals

/-!
# The integrands of the second and third integrations of the I7 fiber

The dilogarithm left by the innermost integration is written in words of `z`. The fibration
theorem then turns the integrand in `z`, and later the one in `a`, into words of the current
variable with simple poles.
-/

public section

open Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

variable {s a z : ℝ}

private theorem i7Fib_wordV (hs : 0 < s) (ha : 0 < a) (w : List ℕ) (y : ℝ) :
    mwordK (i7FibKernel (i7FibRV s a)) 0 w y = mword (w.map (i7FibRV s a)) y := by
  refine mwordK_eq_mword (fun k _ => ?_) (fun _ _ _ => rfl) y
  cases k with
  | zero => simp [i7FibRV]
  | succ k => simpa using (i7FibRV_pos hs ha k).ne'

private theorem i7Fib_kappa_words (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibKappa s a z = -mwordInf [i7FibCV s a 8 z] +
      mwordK (i7FibKernel (i7FibRV s a)) 0 [3] z -
      mwordK (i7FibKernel (i7FibRV s a)) 0 [0] z := by
  have hV := i7FibV_pos hs ha hz
  have h3 : 0 < i7FibRV s a 3 := i7FibRV_pos hs ha 2
  have h8 : 0 < i7FibCV s a 8 z := by simp only [i7FibCV]; positivity
  have h0 : mword [0] z = log z := by simp [mword, mwordK_of_zeros]
  rw [i7Fib_wordV hs ha, i7Fib_wordV hs ha, List.map_cons, List.map_nil, List.map_cons,
    List.map_nil, mword_singleton h3 hz, show i7FibRV s a 0 = 0 from rfl, h0,
    mwordInf_singleton h8, neg_neg, i7FibKappa, ← log_div (by positivity) hV.ne',
    show (1 + i7FibV s a z) / i7FibV s a z =
      i7FibCV s a 8 z * ((z + i7FibRV s a 3) / i7FibRV s a 3) / z by
        rw [i7FibV_eq hs hz]
        simp only [i7FibCV, i7FibRV]
        field_simp
        ring,
    log_div (by positivity) hz.ne', log_mul h8.ne' (by positivity),
    log_div (by positivity) h3.ne']

private theorem i7Fib_q₀_mem (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibQ₀ s a z ∈ Ioo (0 : ℝ) 1 := by
  have h := i7Fib_q_mem hs ha hz le_rfl
  simpa [i7FibQ] using h

private theorem i7Fib_dilog_left (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    HasDerivAt (fun z => Li₂ (i7FibQ₀ s a z))
      (i7FibKappa s a z * ((z + 1)⁻¹ - (z + i7FibRV s a 3)⁻¹)) z := by
  have hq := i7Fib_q₀_mem hs ha hz
  have hV := i7FibV_pos hs ha hz
  have hd : HasDerivAt (i7FibQ₀ s a)
      (i7FibQ₀ s a z * ((z + 1)⁻¹ - (z + i7FibRV s a 3)⁻¹)) z := by
    refine i7Fib_deriv_ratio s s 0 0 0 s (a * s + a + s) 0 0 0 (fun t => ?_) (by positivity) ?_
    · unfold i7FibQ₀
      exact congrArg₂ (· / ·) (by ring) (by ring)
    · simp only [i7FibQ₀, i7FibRV]
      field_simp
      ring
  refine ((hasDerivAt_Li₂' hq).comp z hd).congr_deriv ?_
  have h1 : 1 - i7FibQ₀ s a z = i7FibV s a z / (1 + i7FibV s a z) := by
    rw [i7FibQ₀_eq hs ha hz]
    field_simp
    ring
  rw [h1, log_div hV.ne' (by positivity), i7FibKappa]
  have := hq.1.ne'
  field_simp
  ring

private theorem i7Fib_dilog_right (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    HasDerivAt (i7FibDilog s a)
      (i7FibKappa s a z * ((z + 1)⁻¹ - (z + i7FibRV s a 3)⁻¹)) z := by
  have hg := i7Fib_kernel_good (R := i7FibRV s a) rfl (i7FibRV_pos hs ha) (z + 1)
  have hz1 : z ∈ Ioo 0 (z + 1) := ⟨hz, by linarith⟩
  have h (k : ℕ) (w : List ℕ) := mwordK_hasDerivAt (a := k) (w := w) (fun c _ => hg c) hz1
  have e : i7FibDilog s a = fun z =>
      -mwordInf [s / (a * (s + 1))] * mwordK (i7FibKernel (i7FibRV s a)) 0 [1] z +
      mwordK (i7FibKernel (i7FibRV s a)) 0 [1, 3] z -
      mwordK (i7FibKernel (i7FibRV s a)) 0 [1, 0] z +
      mwordInf [s / (a * (s + 1))] * mwordK (i7FibKernel (i7FibRV s a)) 0 [3] z -
      mwordK (i7FibKernel (i7FibRV s a)) 0 [3, 3] z +
      mwordK (i7FibKernel (i7FibRV s a)) 0 [3, 0] z := by
    funext z
    simp only [i7FibDilog, MwordTable.inputValue, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.prod_cons, List.prod_nil, MwordSum.poly_cons, MwordSum.poly_nil,
      i7FibCV]
    push_cast
    ring
  rw [e]
  refine ((((((h 1 []).const_mul _).add (h 1 [3])).sub (h 1 [0])).add
    ((h 3 []).const_mul _)).sub (h 3 [3])).add (h 3 [0]) |>.congr_deriv ?_
  rw [i7Fib_kappa_words hs ha hz]
  simp only [i7FibCV, mwordK_nil, i7FibKernel, show i7FibRV s a 1 = 1 from rfl]
  ring

/-- **The remaining dilogarithm in words.** -/
theorem i7Fib_dilog_eq (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    Li₂ (i7FibQ₀ s a z) = Li₂ 1 + i7FibDilog s a z := by
  let c := Li₂ (i7FibQ₀ s a z) - i7FibDilog s a z
  have hc : ∀ t ∈ Ioi (0 : ℝ), Li₂ (i7FibQ₀ s a t) = i7FibDilog s a t + c := by
    have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun t => Li₂ (i7FibQ₀ s a t) - i7FibDilog s a t) 0 t :=
      ((i7Fib_dilog_left hs ha ht).sub (i7Fib_dilog_right hs ha ht)).congr_deriv (sub_self _)
    intro t ht
    have h := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) ht (show z ∈ Ioi (0 : ℝ) from hz)
    simp only [c]
    linarith
  have hg := i7Fib_kernel_good (R := i7FibRV s a) rfl (i7FibRV_pos hs ha) 1
  have hr (w : List ℕ) (hw : w ≠ []) :
      MwordReg (𝓝[>] 0) (mwordK (i7FibKernel (i7FibRV s a)) 0 w) 0 := by
    simpa [hw] using mwordK_reg_zero (w := w) one_pos fun k _ => hg k
  have h0 : MwordReg (𝓝[>] 0) (i7FibDilog s a) 0 := by
    have h := mwordReg_sum (l := 𝓝[>] (0 : ℝ)) [(-mwordInf [s / (a * (s + 1))], [1]),
      (1, [1, 3]), (-1, [1, 0]), (mwordInf [s / (a * (s + 1))], [3]), (-1, [3, 3]), (1, [3, 0])]
      (F := fun q t => q.1 * mwordK (i7FibKernel (i7FibRV s a)) 0 q.2 t) (A := fun q => q.1 * 0)
      (fun q hq => (hr q.2 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)).const_mul q.1)
    simp only [mul_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp only [i7FibDilog, MwordTable.inputValue, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.prod_cons, List.prod_nil, MwordSum.poly_cons, MwordSum.poly_nil,
      i7FibCV]
    push_cast
    ring
  have h1 : MwordReg (𝓝[>] 0) (fun t => Li₂ (i7FibQ₀ s a t)) (0 + c) := by
    refine (h0.add (mwordReg_const _ c)).congr ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hc t ht).symm
  have h2 : Tendsto (i7FibQ₀ s a) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt (i7FibQ₀ s a) 0 := by
        unfold i7FibQ₀
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hs.ne')
      have h3 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [show i7FibQ₀ s a 0 = 1 by simp [i7FibQ₀, hs.ne']] at h3
    · filter_upwards [self_mem_nhdsWithin] with t ht using (i7Fib_q₀_mem hs ha ht).2
  have h3 : Tendsto (fun t => Li₂ (i7FibQ₀ s a t)) (𝓝[>] 0) (𝓝 (Li₂ 1)) := by
    rw [Li₂_one]
    exact tendsto_Li₂_one_left.comp h2
  have h4 := h1.eq_of_tendsto_zero h3
  rw [hc z hz, h4]
  ring

/-! ### The integrand in `z` -/

/-- The value of the innermost integral. -/
@[expose] noncomputable def i7FibW₂ (s a z : ℝ) : ℝ :=
  (1 + z) / a ^ 2 * (Li₂ (i7FibQ₀ s a z) + ((i7FibTerms (i7FibU₁ s a z) (i7FibU₂ s a z)
    (i7FibU₃ s a z) (i7FibU₄ s a z) (i7FibKappa s a z) (i7FibMu s a z)).map fun q =>
      q.1 * mwordPole q.2.1 q.2.2.1 q.2.2.2).sum)

/-- The poles of the integrand in `z`, with their coefficients and sums of words. -/
@[expose] noncomputable def i7FibPolesV (s a : ℝ) : List (ℝ × ℝ × MwordSum) :=
  [((s + 1) / (a * s) * Li₂ 1, i7FibRV s a 1, MwordSum.one),
    ((s + 1) / (a * s), i7FibRV s a 1, i7FibOutV₁),
    ((s + 1) / (a * s), i7FibRV s a 2, i7FibOutV₂),
    ((s + 1) / (a * s), i7FibRV s a 3, i7FibOutV₃)]

/-- **The integrand of the second integration in words of `z`.** -/
theorem i7Fib_integrand_V (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibJac s a z * i7FibW₂ s a z = ((i7FibPolesV s a).map fun q =>
      q.1 * (z + q.2.1)⁻¹ * q.2.2.value s (i7FibLimV s a)
        fun w => mword (w.map (i7FibRV s a)) z).sum := by
  have hF := i7Fib_familyV hs ha (z + 1)
  have hz1 : z ∈ Ioo 0 (z + 1) := ⟨hz, by linarith⟩
  have hB : 0 < z + 1 := by linarith
  have e1 := hF.expand_eq hB i7Fib_tabV_ok i7Fib_checkV₁ hz1
  have e2 := hF.expand_eq hB i7Fib_tabV_ok i7Fib_checkV₂ hz1
  have e3 := hF.expand_eq hB i7Fib_tabV_ok i7Fib_checkV₃ hz1
  simp only [i7Fib_wordV hs ha] at e1 e2 e3
  have hv := i7Fib_terms_value hs ha hz
  have p1 := i7Fib_partial_one hs ha hz
  have p2 := i7Fib_partial_two hs ha hz
  have p3 := i7Fib_partial_three hs ha hz
  have p4 := i7Fib_partial_four hs ha hz
  have p0 := i7Fib_jac_mul hs ha hz
  have ho : MwordSum.value s (i7FibLimV s a) (fun w => mword (w.map (i7FibRV s a)) z)
      MwordSum.one = 1 := by
    simp [MwordSum.one, MwordSum.keyValue, mword]
  simp only [i7FibPolesV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ho, ← e1,
    ← e2, ← e3, i7FibInV₁, i7FibInV₂, i7FibInV₃, i7Fib_input_append, i7Fib_input_scale]
  rw [i7FibW₂, i7Fib_dilog_eq hs ha hz, add_assoc, hv]
  simp only [MwordSum.poly_cons, MwordSum.poly_nil, i7FibRV]
  push_cast
  generalize i7FibJac s a z = J at *
  linear_combination (Li₂ 1 + MwordTable.inputValue s (i7FibCV s a)
      (i7FibKernel (i7FibRV s a)) i7FibS₀ z) * p0 +
    MwordTable.inputValue s (i7FibCV s a) (i7FibKernel (i7FibRV s a)) i7FibS₁ z * p1 +
    MwordTable.inputValue s (i7FibCV s a) (i7FibKernel (i7FibRV s a)) i7FibS₂ z * p2 +
    MwordTable.inputValue s (i7FibCV s a) (i7FibKernel (i7FibRV s a)) i7FibS₃ z * p3 +
    MwordTable.inputValue s (i7FibCV s a) (i7FibKernel (i7FibRV s a)) i7FibS₄ z * p4

/-! ### The integrand in `a` -/

/-- The value of the second integral. -/
@[expose] noncomputable def i7FibW₃ (s a : ℝ) : ℝ :=
  ((i7FibPolesV s a).map fun q => q.1 * q.2.2.value s (i7FibLimV s a)
    fun w => mwordInf (q.2.1 :: w.map (i7FibRV s a))).sum

/-- **The integrand of the third integration in words of `a`.** -/
theorem i7Fib_integrand_A (hs : 0 < s) (ha : 0 < a) :
    i7FibW₃ s a = ([((s + 1) / s, (0 : ℝ), i7FibOutA)].map fun q =>
      q.1 * (a + q.2.1)⁻¹ * q.2.2.value s (i7FibLimA s)
        fun w => mword (w.map (i7FibRA s)) a).sum := by
  have hF := i7Fib_familyA hs (a + 1)
  have ha1 : a ∈ Ioo 0 (a + 1) := ⟨ha, by linarith⟩
  have e := hF.expand_eq (by linarith) i7Fib_tabA_ok i7Fib_checkA ha1
  rw [i7Fib_inA_value] at e
  have hw (w : List ℕ) : mwordK (i7FibKernel (i7FibRA s)) 0 w a = mword (w.map (i7FibRA s)) a := by
    refine mwordK_eq_mword (fun k _ => ?_) (fun _ _ _ => rfl) a
    cases k with
    | zero => simp [i7FibRA]
    | succ k => simpa using (i7FibRA_pos hs k).ne'
  simp only [hw] at e
  have i1 : mwordInf [1] = 0 := by rw [mwordInf_singleton one_pos, log_one, neg_zero]
  have ho : MwordSum.value s (i7FibLimV s a)
      (fun w => mwordInf (i7FibRV s a 1 :: w.map (i7FibRV s a))) MwordSum.one = 0 := by
    simp [MwordSum.one, MwordSum.keyValue, i7FibRV, i1]
  simp only [i7FibW₃, i7FibPolesV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ho,
    ← e]
  field_simp
  ring

/-- The value of the third integral. -/
@[expose] noncomputable def i7FibW₄ (s : ℝ) : ℝ := (s + 1) / s * i7FibValueA s

end QED.ThreeLoopE
