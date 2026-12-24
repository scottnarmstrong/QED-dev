/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVGlueWord
public import QED.ThreeLoopE.SetEI1J3Def
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import QED.ThreeLoopE.SetEI1J3Dilog

/-!
# The weight-two term as a sum of words in `t`

`lk_T_words`: a term `log a log |ρ| + Li₂(1 - x) - Li₂(1 - ρ x)`, whose arguments are products of
linear factors in `t` with negative roots, is a sum of words in `t` of length at most two.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog
open QED.TwoLoop.UnitXClose (dilogI dilogKer dilogI_zero)

namespace QED.ThreeLoopE

/-- The words whose first letter is `rM`. -/
noncomputable def lkWordsM (ρ₀ rM r8 r10 rA : ℝ) : List (ℝ × List ℝ) :=
  [(log ρ₀, [rM]), (1, [rM, r10]), (-1, [rM, r8]), (-1, [rM, rA])]

/-- The other words. -/
noncomputable def lkWordsR (α ρ₀ r8 r10 rA rN r2 rX : ℝ) : List (ℝ × List ℝ) :=
  [(log α * log ρ₀ - dilogI (1 - ρ₀), []),
    (log ρ₀, [0]), (2, [0, r10]), (-1, [0, r8]), (-2, [0, rA]), (-1, [0, rN]), (1, [0, r2]),
    (log ρ₀, [1]), (1, [1, r10]), (-1, [1, r8]), (-1, [1, rA]),
    (log α, [r10]), (1, [r10, 0]), (1, [r10, 1]), (1, [r10, rA]), (1, [r10, rN]),
    (-1, [r10, r10]),
    (-log α - log ρ₀, [r8]), (-1, [r8, 0]), (-1, [r8, 1]), (-1, [r8, rN]), (1, [r8, r8]),
    (-log α, [rA]), (-1, [rA, 0]), (-1, [rA, 1]), (-1, [rA, r2]),
    (log ρ₀, [rX]), (1, [rX, rN]), (-1, [rX, r8]), (-1, [rX, r2])]

/-- The derivative of a word. -/
noncomputable def lkWordD (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | r :: w => (t + r)⁻¹ * mword w t

theorem lk_sum_hasDerivAt {t : ℝ} (ht : 0 < t) (L : List (ℝ × List ℝ))
    (hL : ∀ q ∈ L, ∀ x ∈ q.2, 0 ≤ x) : HasDerivAt (fun t => (L.map fun q => q.1 * mword q.2 t).sum)
      (L.map fun q => q.1 * lkWordD t q.2).sum t := by
  induction L with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (HasDerivAt.const_mul q.1 ?_).add (ih fun p hp => hL p (List.mem_cons_of_mem _ hp))
    have hw := hL q List.mem_cons_self
    revert hw
    cases q.2 with
    | nil =>
      exact fun _ => (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun t => mwordK_nil mwordKernel 0 t)
    | cons r w => exact fun hw => mword_hasDerivAt hw ht

theorem lk_lin {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    HasDerivAt (fun t => t / r + 1) ((t / r + 1) * (t + r)⁻¹) t := by
  refine (((hasDerivAt_id t).div_const r).add_const 1).congr_deriv ?_
  field_simp

theorem lk_log {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : log (t / r + 1) = mword [r] t := by
  rw [mword_singleton hr ht, ← log_div (by positivity) hr.ne']
  congr 1
  field_simp

variable {α ρ₀ C rM r8 r10 rA rN r2 rX : ℝ}

/-- **The term as a sum of words.** -/
theorem lk_T_words (hM : 0 < rM) (h8 : 0 < r8) (h10 : 0 < r10) (hA : 0 < rA) (hN : 0 < rN)
    (h2 : 0 < r2) (hX : 0 < rX) (hα : 0 < α) (h0 : ρ₀ ≠ 0) (h1 : 1 - ρ₀ ≠ 0) (hC : C ≠ 0)
    {a ρ x : ℝ → ℝ} (ea : ∀ t > 0, a t = α * (t * (t + 1) * (t / r2 + 1)))
    (eρ : ∀ t > 0, ρ t = ρ₀ * ((t / r10 + 1) / ((t / r8 + 1) * (t / rA + 1))))
    (ex : ∀ t > 0, x t = (t / rA + 1) * (t / rN + 1) / ((t / r10 + 1) * (t / r2 + 1)))
    (e1 : ∀ t > 0, 1 - x t = C * (t * (t / rM + 1) / ((t / r10 + 1) * (t / r2 + 1))))
    (e2 : ∀ t > 0, 1 - ρ t * x t =
      (1 - ρ₀) * ((t / rM + 1) * (t / rX + 1) / ((t / r8 + 1) * (t / r2 + 1))))
    {t : ℝ} (ht : 0 < t) : log (a t) * log (ρ t) + dilogI (1 - x t) - dilogI (1 - ρ t * x t) =
      ((lkWordsM ρ₀ rM r8 r10 rA ++ lkWordsR α ρ₀ r8 r10 rA rN r2 rX).map
        fun q => q.1 * mword q.2 t).sum := by
  set L := lkWordsM ρ₀ rM r8 r10 rA ++ lkWordsR α ρ₀ r8 r10 rA rN r2 rX with hL
  have hLp : ∀ q ∈ L, ∀ y ∈ q.2, 0 ≤ y := by
    simp [hL, lkWordsM, lkWordsR, hM.le, h8.le, h10.le, hA.le, hN.le, h2.le, hX.le]
  set X₁ : ℝ → ℝ := fun t => C * (t * (t / rM + 1) / ((t / r10 + 1) * (t / r2 + 1))) with hX₁
  set X₂ : ℝ → ℝ := fun t =>
    (1 - ρ₀) * ((t / rM + 1) * (t / rX + 1) / ((t / r8 + 1) * (t / r2 + 1))) with hX₂
  have l0 {t : ℝ} (ht : 0 < t) : mword [0] t = log t := by
    rw [mword, mwordK_of_zeros (by simp [MwordZeros])]; simp
  have l1 {t : ℝ} (ht : 0 < t) : log (t + 1) = mword [1] t := by
    simpa using lk_log one_pos ht
  -- logarithms
  have la {t : ℝ} (ht : 0 < t) :
      log (a t) = log α + mword [0] t + mword [1] t + mword [r2] t := by
    rw [ea t ht, log_mul hα.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul ht.ne' (by positivity), l0 ht, l1 ht, lk_log h2 ht]; ring
  have lρ {t : ℝ} (ht : 0 < t) :
      log (ρ t) = log ρ₀ + mword [r10] t - mword [r8] t - mword [rA] t := by
    rw [eρ t ht, log_mul h0 (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), lk_log h10 ht, lk_log h8 ht, lk_log hA ht]; ring
  have lx {t : ℝ} (ht : 0 < t) :
      log (x t) = mword [rA] t + mword [rN] t - mword [r10] t - mword [r2] t := by
    rw [ex t ht, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), lk_log hA ht, lk_log hN ht, lk_log h10 ht,
      lk_log h2 ht]; ring
  -- dilogarithms
  have dl {X : ℝ → ℝ} {t p : ℝ} (h : HasDerivAt X (X t * p) t) (hz : X t ≠ 0) (h' : X t ≠ 1) :
      HasDerivAt (fun t => dilogI (X t)) (-log (1 - X t) * p) t := by
    refine ((i1J3_hasDerivAt_dilogI h').comp t h).congr_deriv ?_
    rw [dilogKer, ite_eq_right hz]; field_simp
  have d1 {t : ℝ} (ht : 0 < t) : HasDerivAt X₁
      (X₁ t * (t⁻¹ + (t + rM)⁻¹ - (t + r10)⁻¹ - (t + r2)⁻¹)) t := by
    have p1 : t / r10 + 1 ≠ 0 := by positivity
    have p2 : t / r2 + 1 ≠ 0 := by positivity
    refine ((((hasDerivAt_id t).mul (lk_lin hM ht.le)).div ((lk_lin h10 ht.le).mul
      (lk_lin h2 ht.le)) (mul_ne_zero p1 p2)).const_mul C).congr_deriv ?_
    simp only [hX₁, id, Pi.mul_apply]
    generalize t / r10 + 1 = f1 at *
    generalize t / r2 + 1 = f2 at *
    generalize (t + rM)⁻¹ = i1, (t + r10)⁻¹ = i2, (t + r2)⁻¹ = i3
    field_simp
    ring
  have d2 {t : ℝ} (ht : 0 < t) : HasDerivAt X₂
      (X₂ t * ((t + rM)⁻¹ + (t + rX)⁻¹ - (t + r8)⁻¹ - (t + r2)⁻¹)) t := by
    have p1 : t / r8 + 1 ≠ 0 := by positivity
    have p2 : t / r2 + 1 ≠ 0 := by positivity
    refine ((((lk_lin hM ht.le).mul (lk_lin hX ht.le)).div ((lk_lin h8 ht.le).mul
      (lk_lin h2 ht.le)) (mul_ne_zero p1 p2)).const_mul (1 - ρ₀)).congr_deriv ?_
    simp only [hX₂, Pi.mul_apply]
    generalize t / r8 + 1 = f1 at *
    generalize t / r2 + 1 = f2 at *
    generalize (t + rM)⁻¹ = i1, (t + r8)⁻¹ = i2, (t + r2)⁻¹ = i3, (t + rX)⁻¹ = i4
    field_simp
    ring
  have hx0 {t : ℝ} (ht : 0 < t) : x t ≠ 0 := by rw [ex t ht]; positivity
  have hρ0 {t : ℝ} (ht : 0 < t) : ρ t ≠ 0 := by
    rw [eρ t ht]; exact mul_ne_zero h0 (by positivity)
  have z1 {t : ℝ} (ht : 0 < t) : X₁ t ≠ 0 ∧ X₁ t ≠ 1 :=
    ⟨mul_ne_zero hC (by positivity), fun h => hx0 ht (by linarith [e1 t ht])⟩
  have z2 {t : ℝ} (ht : 0 < t) : X₂ t ≠ 0 ∧ X₂ t ≠ 1 :=
    ⟨mul_ne_zero h1 (by positivity), fun h =>
      mul_ne_zero (hρ0 ht) (hx0 ht) (by linarith [e2 t ht])⟩
  have r0 {f : ℝ → ℝ} (h : DifferentiableAt ℝ f 0) (hf : f 0 ≠ 1) :
      MwordReg (𝓝[>] 0) (fun t => dilogI (f t)) (dilogI (f 0)) :=
    mwordReg_of_hasDerivAt ((i1J3_hasDerivAt_dilogI hf).comp 0 h.hasDerivAt)
  have rw0 {r : ℝ} (hr : 0 ≤ r) : MwordReg (𝓝[>] 0) (mword [r]) 0 := by
    simpa using mword_reg_zero (w := [r]) (by simpa using hr)
  have dw {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) : HasDerivAt (mword [r]) (t + r)⁻¹ t := by
    simpa [mword] using mword_hasDerivAt (w := []) (by simpa using hr) ht
  have key := mword_eq_of_deriv (B := t + 1)
    (f := fun t => (log α + mword [0] t + mword [1] t + mword [r2] t) *
      (log ρ₀ + mword [r10] t - mword [r8] t - mword [rA] t) + dilogI (X₁ t) - dilogI (X₂ t))
    (g := fun t => (L.map fun q => q.1 * mword q.2 t).sum)
    (fun y hy => (((((dw le_rfl hy.1).const_add _).add (dw zero_le_one hy.1)).add
      (dw h2.le hy.1)).mul ((((dw h10.le hy.1).const_add _).sub (dw h8.le hy.1)).sub
        (dw hA.le hy.1))).add (dl (d1 hy.1) (z1 hy.1).1 (z1 hy.1).2) |>.sub
          (dl (d2 hy.1) (z2 hy.1).1 (z2 hy.1).2))
    (fun y hy => (lk_sum_hasDerivAt hy.1 L hLp).congr_deriv ?_)
    (((((((mwordReg_const _ (log α)).add (rw0 le_rfl)).add (rw0 zero_le_one)).add
      (rw0 h2.le)).mul ((((mwordReg_const _ (log ρ₀)).add (rw0 h10.le)).sub (rw0 h8.le)).sub
        (rw0 hA.le))).add (r0 (f := X₁) ?_ ?_)).sub (r0 (f := X₂) ?_ ?_)) ?_
    (show t ∈ Ioo 0 (t + 1) from ⟨ht, by linarith⟩)
  · rw [la ht, lρ ht, e1 t ht, e2 t ht]; exact key
  · have g1 : 1 - X₁ y = x y := by linarith [e1 y hy.1]
    have g2 : 1 - X₂ y = ρ y * x y := by linarith [e2 y hy.1]
    rw [g1, g2, log_mul (hρ0 hy.1) (hx0 hy.1), lx hy.1, lρ hy.1]
    simp only [hL, lkWordsM, lkWordsR, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, lkWordD, add_zero]
    simp only [mword, mwordK_nil, Pi.add_apply, Pi.sub_apply]
    ring
  · fun_prop (disch := simp)
  · simp [hX₁]
  · fun_prop (disch := simp)
  · simpa [hX₂] using h0
  · convert mwordReg_sum L fun q hq => (mword_reg_zero (hLp q hq)).const_mul q.1 using 1
    simp [hL, lkWordsM, lkWordsR, hX₁, hX₂, dilogI_zero]

end QED.ThreeLoopE
