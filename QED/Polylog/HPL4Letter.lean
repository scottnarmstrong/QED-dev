/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Harmonic polylogarithms with the quarter letters

The alphabet `{0, 1, -1}` of the harmonic polylogarithms is enlarged by the two real letters
`qa` and `qb` with kernels `1 / (1 + t²)` and `t / (1 + t²)`. The iterated integrals
`QED.Polylog.HPL4.hpl4 w x` are the case of `QED.Polylog.mwordK` with these kernels; the leftmost
letter is outermost, and `hpl4 0ⁿ x = logⁿ x / n!`.

## Main results

* `QED.Polylog.HPL4.good_kernel`: the kernels satisfy `QED.Polylog.MwordGood` on `(0, 1)`, so
  the calculus and the shuffle product of `mwordK` apply.
* `QED.Polylog.HPL4.abs_hpl4_le_one_sub_rpow`: every word is `O((1 - t) ^ (-ε))` at `1`.
* `QED.Polylog.HPL4.tendsto_hpl4_one`: a word whose first letter is not `1` is continuous at `1`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.Polylog.HPL

namespace QED.Polylog.HPL4

/-- The letters `0`, `1`, `-1` and the two quarter letters `qa`, `qb`. -/
inductive Letter4 where
  /-- The letter `0`, with kernel `1 / t`. -/
  | zero
  /-- The letter `1`, with kernel `1 / (1 - t)`. -/
  | one
  /-- The letter `-1`, with kernel `1 / (1 + t)`. -/
  | negOne
  /-- The letter `qa`, with kernel `1 / (1 + t²)`. -/
  | qa
  /-- The letter `qb`, with kernel `t / (1 + t²)`. -/
  | qb
  deriving DecidableEq, Repr

namespace Letter4

/-- The kernel of a letter. -/
noncomputable def kernel : Letter4 → ℝ → ℝ
  | zero, t => t⁻¹
  | one, t => (1 - t)⁻¹
  | negOne, t => (1 + t)⁻¹
  | qa, t => (1 + t ^ 2)⁻¹
  | qb, t => t * (1 + t ^ 2)⁻¹

@[simp] theorem kernel_zero (t : ℝ) : zero.kernel t = t⁻¹ := rfl

@[simp] theorem kernel_one (t : ℝ) : one.kernel t = (1 - t)⁻¹ := rfl

@[simp] theorem kernel_negOne (t : ℝ) : negOne.kernel t = (1 + t)⁻¹ := rfl

@[simp] theorem kernel_qa (t : ℝ) : qa.kernel t = (1 + t ^ 2)⁻¹ := rfl

@[simp] theorem kernel_qb (t : ℝ) : qb.kernel t = t * (1 + t ^ 2)⁻¹ := rfl

end Letter4

open Letter4

/-- The iterated integral of a word in the five letters, leftmost letter outermost. -/
noncomputable def hpl4 (w : List Letter4) (x : ℝ) : ℝ := mwordK kernel zero w x

@[simp] theorem hpl4_nil (x : ℝ) : hpl4 [] x = 1 := mwordK_nil _ _ _

/-- The integral recursion for a word that is not all zeros. -/
theorem hpl4_cons {a : Letter4} {w : List Letter4} (h : ¬MwordZeros zero (a :: w)) (x : ℝ) :
    hpl4 (a :: w) x = ∫ t in (0 : ℝ)..x, a.kernel t * hpl4 w t := mwordK_cons h x

theorem kernel_qa_bound (t : ℝ) : 0 < qa.kernel t ∧ qa.kernel t ≤ 1 :=
  ⟨by rw [kernel_qa]; positivity,
    by rw [kernel_qa]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])⟩

theorem abs_kernel_qb_le (t : ℝ) : |qb.kernel t| ≤ 1 := by
  rw [kernel_qb, ← div_eq_mul_inv, abs_div, abs_of_pos (by positivity : 0 < 1 + t ^ 2),
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]

/-- All five kernels are admissible on `(0, 1)`. -/
theorem good_kernel (a : Letter4) : MwordGood kernel zero 1 a := by
  refine ⟨fun h t => by rw [h, kernel_zero], fun t ht => ContinuousAt.continuousWithinAt ?_,
    fun h b hb => ⟨(1 - b)⁻¹ + 1, fun t ht => ?_⟩⟩
  · have h0 : t ≠ 0 := ht.1.ne'
    have h1 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
    have h2 : 1 + t ≠ 0 := by linarith [ht.1]
    have h3 : 1 + t ^ 2 ≠ 0 := by positivity
    cases a <;> unfold kernel <;> fun_prop (disch := assumption)
  · have hb' : 0 < 1 - b := by linarith
    have hi := inv_pos.2 hb'
    have ht0 := ht.1
    cases a with
    | zero => exact absurd rfl h
    | one =>
      rw [kernel_one, abs_of_pos (inv_pos.2 (by linarith [ht.2]))]
      have := inv_anti₀ hb' (by linarith [ht.2] : 1 - b ≤ 1 - t)
      linarith
    | negOne =>
      rw [kernel_negOne, abs_of_pos (inv_pos.2 (by linarith))]
      have := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + t)
      linarith
    | qa =>
      have := kernel_qa_bound t
      rw [abs_of_pos this.1]
      linarith [this.2]
    | qb => linarith [abs_kernel_qb_le t]

theorem hpl4_continuousOn (w : List Letter4) : ContinuousOn (hpl4 w) (Ioo 0 1) :=
  mwordK_continuousOn fun a _ => good_kernel a

theorem hpl4_hasDerivAt (a : Letter4) (w : List Letter4) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hpl4 (a :: w)) (a.kernel x * hpl4 w x) x :=
  mwordK_hasDerivAt (fun c _ => good_kernel c) hx

theorem hpl4_tendsto_zero {w : List Letter4} (hw : ¬MwordZeros zero w) :
    Tendsto (hpl4 w) (𝓝[>] 0) (𝓝 0) :=
  mwordK_tendsto_zero one_pos (fun a _ => good_kernel a) hw

/-- Uniqueness of the primitive that vanishes at `0`. -/
theorem eq_hpl4_cons_of_hasDerivAt {a : Letter4} {w : List Letter4}
    (haw : ¬MwordZeros zero (a :: w)) {F : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (a.kernel x * hpl4 w x) x)
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 0)) : ∀ x ∈ Ioo (0 : ℝ) 1, hpl4 (a :: w) x = F x := by
  have := eq_of_hasDerivAt_zero_of_tendsto_right (F := fun x => hpl4 (a :: w) x - F x)
    (c := 0) zero_lt_one
    (fun x hx => by
      have h := (hpl4_hasDerivAt a w hx).sub (hd x hx)
      rwa [sub_self] at h)
    (by simpa using (hpl4_tendsto_zero haw).sub h0)
  intro x hx
  linarith [this x hx]

/-! ### The endpoint `1` -/

/-- Kernels other than that of `1` are at most `2` on `[1/2, 1)`. -/
theorem abs_kernel_le_two {a : Letter4} (ha : a ≠ one) {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    |a.kernel t| ≤ 2 := by
  have h0 : 0 < t := by linarith [ht.1]
  cases a with
  | zero => exact HPL.abs_kernel_le_two (a := Letter.zero) (by simp) ht
  | one => exact absurd rfl ha
  | negOne => exact HPL.abs_kernel_le_two (a := Letter.negOne) (by simp) ht
  | qa =>
    have := kernel_qa_bound t
    rw [abs_of_pos this.1]
    linarith [this.2]
  | qb => linarith [abs_kernel_qb_le t]

/-- Every kernel is at most `1 / (1 - t)` on `[1/2, 1)`. -/
theorem abs_kernel_le_inv (a : Letter4) {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    |a.kernel t| ≤ (1 - t)⁻¹ := by
  have h : 0 < 1 - t := by linarith [ht.2]
  by_cases ha : a = one
  · rw [ha, kernel_one, abs_of_pos (inv_pos.2 h)]
  · refine (abs_kernel_le_two ha ht).trans ?_
    rw [le_inv_comm₀ (by norm_num) h]
    linarith [ht.1]

/-- Every word is `O((1 - t) ^ (-ε))` on `[1/2, 1)`. -/
theorem abs_hpl4_le_one_sub_rpow (w : List Letter4) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ico (1 / 2 : ℝ) 1, |hpl4 w t| ≤ C * (1 - t) ^ (-ε) := by
  induction w with
  | nil =>
    exact ⟨1, zero_le_one, fun t ht => by
      rw [hpl4_nil, abs_one, one_mul]; exact one_le_one_sub_rpow ht hε.le⟩
  | cons a w ih =>
    obtain ⟨C, hC, h⟩ := ih
    set g := fun t => a.kernel t * hpl4 w t with hg
    have hgc : ContinuousOn g (Ioo 0 1) := (good_kernel a).cont.mul (hpl4_continuousOn w)
    refine ⟨|hpl4 (a :: w) (1 / 2)| + C / ε, by positivity, fun x hx => ?_⟩
    have hb : ∀ t ∈ Ico (1 / 2 : ℝ) 1, |g t| ≤ C * (1 - t) ^ (-1 - ε) := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      simp only [hg, abs_mul]
      calc |a.kernel t| * |hpl4 w t| ≤ (1 - t)⁻¹ * (C * (1 - t) ^ (-ε)) :=
            mul_le_mul (abs_kernel_le_inv a ht) (h t ht) (abs_nonneg _) (by positivity)
        _ = C * (1 - t) ^ (-1 - ε) := by
          rw [show -1 - ε = -ε - 1 by ring, rpow_sub_one h1t.ne']
          field_simp
    have hI := abs_integral_half_le hx (by linarith : (-1 - ε) ≠ -1) hb
    rw [show -1 - ε + 1 = -ε by ring] at hI
    have hsub : uIcc (1 / 2) x ⊆ Ioo (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1]
      exact fun t ht => ⟨by linarith [ht.1], ht.2.trans_lt hx.2⟩
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hpl4_hasDerivAt a w (hsub ht)) (hgc.mono hsub).intervalIntegrable
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hI' : |∫ t in (1 / 2 : ℝ)..x, g t| ≤ C / ε * (1 - x) ^ (-ε) := by
      have e : C * (((1 / 2 : ℝ) ^ (-ε) - (1 - x) ^ (-ε)) / -ε) =
          C / ε * (1 - x) ^ (-ε) - C / ε * (1 / 2 : ℝ) ^ (-ε) := by
        have := hε.ne'
        field_simp
        ring
      have : 0 ≤ C / ε * (1 / 2 : ℝ) ^ (-ε) := by positivity
      linarith
    have hF' : hpl4 (a :: w) x = hpl4 (a :: w) (1 / 2) + ∫ t in (1 / 2 : ℝ)..x, g t := by
      rw [hF]; ring
    rw [hF', add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ hI')
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_one_sub_rpow hx hε.le)

/-- The integrand is integrable up to `1` if the first letter is not `1`. -/
theorem intervalIntegrable_kernel_mul_hpl4_one {a : Letter4} (ha : a ≠ one)
    {w : List Letter4} (haw : ¬MwordZeros zero (a :: w)) :
    IntervalIntegrable (fun t => a.kernel t * hpl4 w t) volume 0 1 := by
  set g := fun t => a.kernel t * hpl4 w t with hg
  have h0 : IntervalIntegrable g volume 0 (1 / 2) :=
    mwordK_integrable (fun c _ => good_kernel c) haw ⟨by norm_num, by norm_num⟩
  refine h0.trans ?_
  obtain ⟨C, hC, h⟩ := abs_hpl4_le_one_sub_rpow w (ε := 1 / 2) (by norm_num)
  have hdom : IntervalIntegrable (fun t : ℝ => 2 * C * (1 - t) ^ (-(1 / 2) : ℝ)) volume
      (1 / 2) 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
    have := this.const_mul (2 * C)
    norm_num at this ⊢
    exact this.symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hdom ⊢
  have hgc : ContinuousOn g (Ioo 0 1) := (good_kernel a).cont.mul (hpl4_continuousOn w)
  refine hdom.mono' ((hgc.mono
    (fun t ht => ⟨by linarith [ht.1], ht.2⟩ : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1)).aestronglyMeasurable
    measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
  rw [Real.norm_eq_abs, hg]
  simp only [abs_mul, mul_assoc]
  exact mul_le_mul (abs_kernel_le_two ha ⟨ht.1.le, ht.2⟩) (h t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
    (by norm_num)

/-- A word whose first letter is not `1` tends to its value at `1`. -/
theorem tendsto_hpl4_one {a : Letter4} (ha : a ≠ one) (w : List Letter4) :
    Tendsto (hpl4 (a :: w)) (𝓝[<] 1) (𝓝 (hpl4 (a :: w) 1)) := by
  have hc : ContinuousWithinAt (hpl4 (a :: w)) (Icc 0 1) 1 := by
    by_cases haw : MwordZeros zero (a :: w)
    · rw [show hpl4 (a :: w) = fun x => log x ^ (a :: w).length /
        ((a :: w).length.factorial : ℝ) from funext (mwordK_of_zeros haw)]
      exact (((continuousAt_log one_ne_zero).pow _).div_const _).continuousWithinAt
    · rw [show hpl4 (a :: w) = fun x => ∫ t in (0 : ℝ)..x, a.kernel t * hpl4 w t from
        funext (hpl4_cons haw)]
      have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
        (intervalIntegrable_kernel_mul_hpl4_one ha haw)
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
        (by rwa [uIcc_of_le zero_le_one])
      rw [uIcc_of_le zero_le_one] at this
      exact this 1 ⟨zero_le_one, le_rfl⟩
  exact hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))

end QED.Polylog.HPL4
