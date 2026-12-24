/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVGlueWord
public import QED.ThreeLoopE.SetEI1LinkWords
public import QED.ThreeLoopE.SetEI1UStepChart
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import QED.Polylog.MovingWordScale
import QED.ThreeLoopE.SetEI1J3Dilog

/-!
# The slice as a part of the `t` integral of one term of `J₃`

`lkK p q u t` is the summand of `J₃` with `T(10,8;2)` in the chart
`y = (u t, p (1 + t), 1, t, q (1 + t))`, times `t (1 + t)²`. For `p = g² s / (1 + g)²` and
`q = (1 + g)² / g² - 1 + s`, `lk_principalValue`: the integral of `lkK` over `t > 0`, a principal
value if `δ` vanishes, is `lkC s g u * slW s g u + lkR`, where `slW` is the numerator of the slice,
`lkC` has the pole of the slice and no denominator of `lkR` has it as a factor. `lk_slice`: the `u`
integral of the first part is a multiple of the 173 terms `slF`. `lk_T_words` writes the weight-two
term as a sum of words in `t`.
Notation: `h = s g²`, `D = 2 g + 1`, `k = g²`, so that `D + k = (g + 1)²`.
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
  [(log α * log ρ₀ - dilogI (1 - ρ₀), []), (log ρ₀, [0]), (2, [0, r10]), (-1, [0, r8]),
    (-2, [0, rA]), (-1, [0, rN]), (1, [0, r2]), (log ρ₀, [1]), (1, [1, r10]), (-1, [1, r8]),
    (-1, [1, rA]), (log α, [r10]), (1, [r10, 0]), (1, [r10, 1]), (1, [r10, rA]), (1, [r10, rN]),
    (-1, [r10, r10]), (-log α - log ρ₀, [r8]), (-1, [r8, 0]), (-1, [r8, 1]), (-1, [r8, rN]),
    (1, [r8, r8]), (-log α, [rA]), (-1, [rA, 0]), (-1, [rA, 1]), (-1, [rA, r2]),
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
  have dq {n : ℝ → ℝ} {t p c₁ c₂ K : ℝ} (hn : HasDerivAt n (n t * p) t) (ht : 0 < t)
      (h₁ : 0 < c₁) (h₂ : 0 < c₂) : HasDerivAt (fun t => K * (n t / ((t / c₁ + 1) * (t / c₂ + 1))))
        (K * (n t / ((t / c₁ + 1) * (t / c₂ + 1))) * (p - (t + c₁)⁻¹ - (t + c₂)⁻¹)) t := by
    have p1 : (t / c₁ + 1) * (t / c₂ + 1) ≠ 0 := by positivity
    refine ((hn.div ((lk_lin h₁ ht.le).mul (lk_lin h₂ ht.le)) p1).const_mul K).congr_deriv ?_
    simp only [Pi.mul_apply]
    generalize (t + c₁)⁻¹ = i1, (t + c₂)⁻¹ = i2
    field_simp
    ring
  have d1 {t : ℝ} (ht : 0 < t) :
      HasDerivAt X₁ (X₁ t * (t⁻¹ + (t + rM)⁻¹ - (t + r10)⁻¹ - (t + r2)⁻¹)) t :=
    dq (n := fun t => t * (t / rM + 1)) (((hasDerivAt_id t).mul (lk_lin hM ht.le)).congr_deriv
      (by simp only [id]; field_simp)) ht h10 h2
  have d2 {t : ℝ} (ht : 0 < t) :
      HasDerivAt X₂ (X₂ t * ((t + rM)⁻¹ + (t + rX)⁻¹ - (t + r8)⁻¹ - (t + r2)⁻¹)) t :=
    dq (n := fun t => (t / rM + 1) * (t / rX + 1)) (((lk_lin hM ht.le).mul
      (lk_lin hX ht.le)).congr_deriv (by ring)) ht h8 h2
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

/-- The term `-y₂ T(10,8;2) / (2 δ β²)` of `J₃` in the chart, times `t (1 + t)²`. -/
noncomputable def lkK (p q u t : ℝ) : ℝ :=
  -(t * (1 + t) ^ 2 * (i1UChart p q t u 2 / (2 * (i1J3Alpha (i1UChart p q t u) -
    i1J3Beta (i1UChart p q t u))) * (i1J3T (i1UChart p q t u) 10 8 2 /
      i1J3Beta (i1UChart p q t u) ^ 2)))

/-- `lkK` is one summand of `i1J3GroupRest`. -/
theorem lkK_summand (p q u t : ℝ) : let y := i1UChart p q t u
    t * (1 + t) ^ 2 * i1J3GroupRest y = lkK p q u t + t * (1 + t) ^ 2 *
      (y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) *
        ((i1J3T y 8 13 4 - i1J3T y 8 13 6 + i1J3T y 9 10 1 - i1J3T y 9 10 3 + i1J3T y 9 13 7 -
            i1J3T y 9 13 5) / i1J3Beta y ^ 2 +
          (-i1J3T y 8 12 2 - i1J3T y 8 11 4 + i1J3T y 8 12 6 + i1J3T y 11 9 1 - i1J3T y 12 9 3 -
            i1J3T y 11 9 5 + i1J3T y 12 9 7) / i1J3Alpha y ^ 2) +
      i1J3D y 0 * (i1J3N y 8 6 - i1J3N y 8 2 - i1J3N y 8 4) +
      i1J3D y 1 * (i1J3N y 9 1 + i1J3N y 9 7 - i1J3N y 9 3 - i1J3N y 9 5) +
      i1J3D y 2 * (i1J3N y 12 2 + i1J3N y 12 7 - i1J3N y 12 3 - i1J3N y 12 6) +
      i1J3D y 3 * (i1J3N y 13 4 + i1J3N y 13 7 - i1J3N y 13 5 - i1J3N y 13 6)) := by
  simp only [i1J3GroupRest, lkK]; ring

/-- The common quadratic form. -/
def lkQ (h D k : ℝ) : ℝ := h ^ 2 + 2 * h * (D + k) + (D + k) * D

/-- Minus the roots in `t` of the linear forms of the term. -/
noncomputable def lkRt (u h D k : ℝ) : ℕ → ℝ
  | 0 => (h + u * (D + k) + (D + k)) / (h + u * (D + k))
  | 1 => (h + (D + k)) / (h + u * (D + k))
  | 2 => (h + (D + k)) / h
  | 3 => lkQ h D k / (h * (h + (D + k)))
  | 4 => (u + 1) * (h + (D + k)) / (h * u + h + u * (D + k))
  | 5 => (u + 1) * lkQ h D k / (h * (h + D) + u * lkQ h D k)
  | _ => (u + 1) * (h + (D + k)) * (h + D) / (h * (h + D) + u * lkQ h D k)

/-- The value of `r₈ / r₁₀` at `t = 0`. -/
noncomputable def lkRho (u h D k : ℝ) : ℝ := (h * k - u * (D + k) * (h + D)) / lkQ h D k

/-- Minus the root of `β` in `t`. -/
noncomputable def lkTb (h D : ℝ) : ℝ := (h + D) / h

/-- Minus the root of `δ` in `t`. -/
noncomputable def lkTd (u h D k : ℝ) : ℝ :=
  (h + D) * (h + (D + k)) / (h * (h + D) - u * (D + k) * k)

/-- The constant of the prefactor. -/
noncomputable def lkKap (h D k : ℝ) : ℝ := k ^ 3 * (D + k) ^ 3 / (2 * (h + (D + k)) ^ 2 * h ^ 2)

/-- The partial fractions of the prefactor: residues at `-1`, `-lkTd`, and the double pole. -/
noncomputable def lkPf (u h D k : ℝ) : ℕ → ℝ
  | 0 => -lkKap h D k * h ^ 2 / (D ^ 2 * (D + k) * (h + D + u * k))
  | 1 => lkKap h D k * (h + (D + k)) * h ^ 2 * (h * (h + D) - u * (D + k) * k) /
      ((D + k) * (h + D + u * k) * (h + D) * k ^ 2 * (h + u * (D + k)) ^ 2)
  | _ => lkKap h D k * h / (D * k * (h + u * (D + k)))

/-- The words of the term with first letter `lkRt 0`, and the other words. -/
noncomputable def lkM (u h D k : ℝ) : List (ℝ × List ℝ) :=
  lkWordsM (lkRho u h D k) (lkRt u h D k 0) (lkRt u h D k 1) (lkRt u h D k 2) (lkRt u h D k 3)

@[inherit_doc lkM]
noncomputable def lkN (u h D k : ℝ) : List (ℝ × List ℝ) :=
  lkWordsR ((u + 1) * lkQ h D k / (k * (D + k))) (lkRho u h D k) (lkRt u h D k 1) (lkRt u h D k 2)
    (lkRt u h D k 3) (lkRt u h D k 4) (lkRt u h D k 5) (lkRt u h D k 6)

/-- The remainder: rational functions times values at infinity of words in `t`. -/
noncomputable def lkR (u h D k : ℝ) : ℝ :=
  ((lkM u h D k ++ lkN u h D k).map fun q => q.1 * (lkPf u h D k 0 * mwordInf (1 :: q.2) +
    lkPf u h D k 1 * mwordInfPV (lkTd u h D k) q.2 -
      (lkPf u h D k 0 + lkPf u h D k 1) * mwordInf (lkTb h D :: q.2))).sum +
    lkPf u h D k 2 * ((lkN u h D k).map fun q => q.1 * mwordPole 1 (lkTb h D) q.2).sum

variable {u h D k s g : ℝ}

theorem lkRt_pos (hu : 0 < u) (hh : 0 < h) (hD : 0 < D) (hk : 0 < k) (i : ℕ) :
    0 < lkRt u h D k i := by
  unfold lkRt lkQ; split <;> positivity

theorem lk_term (hu : 0 < u) (hh : 0 < h) (hD : 0 < D) (hk : 0 < k)
    (hb : h * k - u * (D + k) * (h + D) ≠ 0) {t : ℝ} (ht : 0 < t) :
    i1J3T (i1UChart (h / (D + k)) ((h + D) / k) t u) 10 8 2 =
      ((lkM u h D k ++ lkN u h D k).map fun q => q.1 * mword q.2 t).sum := by
  have hQ : 0 < lkQ h D k := by unfold lkQ; positivity
  have h1 : 1 - lkRho u h D k = (h + D) * (h + u * (D + k) + (D + k)) / lkQ h D k := by
    rw [lkRho, eq_div_iff hQ.ne', sub_mul, div_mul_cancel₀ _ hQ.ne', lkQ]; ring
  have R := lkRt_pos hu hh hD hk
  have hκ : 0 < h * (h + D) + u * lkQ h D k := by positivity
  let y := i1UChart (h / (D + k)) ((h + D) / k) (u := u)
  have a2 (t : ℝ) (ht : 0 < t) : (i1LastAffine (y t) 2).1 = t * (t + 1) *
      (t * (h * (h + D) + u * lkQ h D k) + (u + 1) * lkQ h D k) / (k * (D + k)) := by
    simp [y, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have e2 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 2 = (t + 1) *
      (t * (h * (h + D) + u * lkQ h D k) + (u + 1) * lkQ h D k) /
        (k * (t * (h * u + h + u * (D + k)) + (u + 1) * (h + (D + k)))) := by
    rw [i1J3Ratio, a2 t ht]; simp [y, i1LastAffine, i1UChart]; field_simp; ring
  have e8 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 8 = (t + 1) * (h * k - u * (D + k) * (h + D)) /
      (k * (h + (D + k) + t * (h + u * (D + k)))) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart]; field_simp; ring
  have e10 (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 10 = (t + 1) *
      (t * h * (h + (D + k)) + lkQ h D k) / (k * (h + (D + k) + t * h)) := by
    simp [y, i1J3Ratio, i1LastAffine, i1UChart, lkQ]; field_simp; ring
  have ex (t : ℝ) (ht : 0 < t) : i1J3Ratio (y t) 8 / i1J3Ratio (y t) 10 *
      (i1J3Ratio (y t) 10 / i1J3Ratio (y t) 2) = i1J3Ratio (y t) 8 / i1J3Ratio (y t) 2 := by
    have : i1J3Ratio (y t) 10 ≠ 0 := by rw [e10 t ht]; positivity
    field_simp
  have H := lk_T_words (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) (R 6)
    (α := (u + 1) * lkQ h D k / (k * (D + k))) (ρ₀ := lkRho u h D k)
    (C := -(h * k * (h + u * (D + k) + (D + k))) / ((u + 1) * (h + (D + k)) * lkQ h D k))
    (by positivity) (div_ne_zero hb hQ.ne') (by rw [h1]; positivity)
    (div_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity))
    (a := fun t => (i1LastAffine (y t) 2).1) (ρ := fun t => i1J3Ratio (y t) 8 / i1J3Ratio (y t) 10)
    (x := fun t => i1J3Ratio (y t) 10 / i1J3Ratio (y t) 2)
    (fun t ht => by simp only [a2 t ht, lkRt]; field_simp)
    (fun t ht => by simp only [e8 t ht, e10 t ht, lkRt, lkRho]; field_simp; ring)
    (fun t ht => by simp only [e2 t ht, e10 t ht, lkRt]; field_simp; ring)
    (fun t ht => by simp only [e2 t ht, e10 t ht, lkRt]; field_simp; simp only [lkQ]; ring)
    (fun t ht => by
      simp only [ex t ht, h1]; simp only [e2 t ht, e8 t ht, lkRt]; field_simp
      simp only [lkQ]; ring) ht
  simp only [ex t ht] at H
  exact H

/-- Partial fractions of the prefactor, for any term `τ` in place of `T(10,8;2)`. -/
theorem lk_pf (hu : 0 < u) (hh : 0 < h) (hD : D ≠ 0) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hd : h * (h + D) - u * (D + k) * k ≠ 0) {t : ℝ} (ht : 0 < t) (hc : t + lkTd u h D k ≠ 0)
    (τ : ℝ) : let y := i1UChart (h / (D + k)) ((h + D) / k) t u;
    -(t * (1 + t) ^ 2 * (y 2 / (2 * (i1J3Alpha y - i1J3Beta y)) * (τ / i1J3Beta y ^ 2))) =
      (lkPf u h D k 0 * (t + 1)⁻¹ + lkPf u h D k 1 * (t + lkTd u h D k)⁻¹ + -(lkPf u h D k 0 +
        lkPf u h D k 1) * (t + lkTb h D)⁻¹ + lkPf u h D k 2 * ((t + lkTb h D) ^ 2)⁻¹) * τ := by
  intro y
  have n1 : (t + 1) * h + D ≠ 0 := by rw [add_mul, one_mul, add_assoc]; positivity
  have e1 : i1J3Beta (i1UChart (h / (D + k)) ((h + D) / k) t u) =
      (t + 1) * (h + (D + k)) * (h * t + h + D) / (k * (D + k)) := by
    simp [i1J3Beta, i1UChart]; field_simp; ring
  set Δ := t * (h * (h + D) - u * (D + k) * k) + (h + D) * (h + (D + k)) with hΔ
  have e2 : t + lkTd u h D k = Δ / (h * (h + D) - u * (D + k) * k) := by
    rw [lkTd, hΔ, add_div, mul_div_cancel_right₀ _ hd]
  have hΔ0 : Δ ≠ 0 := fun h => hc (by rw [e2, h, zero_div])
  have e3 : i1J3Alpha (i1UChart (h / (D + k)) ((h + D) / k) t u) -
      i1J3Beta (i1UChart (h / (D + k)) ((h + D) / k) t u) = -(t + 1) * Δ / (k * (D + k)) := by
    rw [e1, hΔ]; simp [i1J3Alpha, i1UChart]; field_simp; ring
  have e4 : i1UChart (h / (D + k)) ((h + D) / k) t u 2 = 1 := by simp [i1UChart]
  simp only [y]
  rw [e3, e1, e2, e4, inv_div]
  clear_value Δ
  simp only [lkPf, lkKap, lkTb]
  field_simp
  rw [hΔ]
  ring

/-- Scaling of a word of length two. -/
theorem lk_scale {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    mwordInf [c * a, c * b] = mwordInf [a, b] + log c * log b + log c ^ 2 / 2 := by
  have h := mwordInf_exp (o := 0) (r := fun i => if i = 0 then 0 else if i = 1 then a else b) rfl 3
    [1, 2] (by simp) (by simp [ha, hb]) (log c)
  simp [Finset.sum_range_succ, exp_log hc, mwordScaleVar, mwordVar, mwordGapSum,
    mwordInf_singleton hb] at h
  rw [h]

/-- The coefficient of `slW`. -/
noncomputable def lkC (s g u : ℝ) : ℝ := g ^ 4 * (g + 1) ^ 6 /
  (2 * (2 * g + 1) * (s * g ^ 2 + (g + 1) ^ 2) ^ 2 * (s * g ^ 4 - u * ((g + 1) ^ 2 * (2 * g + 1))))

local notation "𝓡" => lkRt u (s * g ^ 2) (2 * g + 1) (g ^ 2)
local notation "𝓟" => lkPf u (s * g ^ 2) (2 * g + 1) (g ^ 2)
local notation "𝓣" => lkTb (s * g ^ 2) (2 * g + 1)

/-- The double pole against the words with first letter `lkRt 0` is the numerator of the slice. -/
theorem lk_double (hs : 0 < s) (hg : 0 < g) (hu : 0 < u) (hb : u ≠ lkB s g)
    (ha : s * g ^ 4 - u * ((g + 1) ^ 2 * (2 * g + 1)) ≠ 0) :
    𝓟 2 * ((lkM u (s * g ^ 2) (2 * g + 1) (g ^ 2)).map
      fun q => q.1 * mwordPole 1 𝓣 q.2).sum = lkC s g u * slW s g u := by
  have hG : 2 * g + 1 + g ^ 2 = (g + 1) ^ 2 := by ring
  have hh : 0 < s * g ^ 2 := by positivity
  have R := lkRt_pos hu hh (D := 2 * g + 1) (k := g ^ 2) (by positivity) (by positivity)
  have hT : 0 < 𝓣 := by unfold lkTb; positivity
  have hB : 0 < lkB s g := by unfold lkB; positivity
  set c := s * g ^ 2 / (s * g ^ 2 + (g + 1) ^ 2) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨v1, v2, v3, v4, v5⟩ : (lkRatU s g 1).val u = c * 𝓡 0 ∧ (lkRatU s g 2).val u = c * 𝓡 1 ∧
      (lkRatU s g 3).val u = c * 𝓣 ∧ (lkRatU s g 4).val u = c * 𝓡 2 ∧
        (lkRatU s g 5).val u = c * 𝓡 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [lkRt, lkTb, lkQ, hG, hc] <;> sl_unfold [lkRatU] <;>
      first | (field_simp; done) | (field_simp; ring1)
  have v6 : 0 < (lkRatU s g 6).val u := by sl_unfold [lkRatU]; positivity
  have hρ : log (lkRho u (s * g ^ 2) (2 * g + 1) (g ^ 2)) =
      log ((lkRatU s g 6).val u) + lkY s g u [1] := by
    have hne : 1 + u / -lkB s g ≠ 0 := fun h => hb (by
      rw [div_neg, ← sub_eq_add_neg, sub_eq_zero, eq_comm, div_eq_one_iff_eq hB.ne'] at h; exact h)
    rw [← lkY_eq hs hg hu hb (by simp), List.map_singleton,
      show lkRootsU s g 1 = -lkB s g from rfl, pvLogWord, ite_eq_right (neg_ne_zero.2 hB.ne'),
      ← log_mul v6.ne' hne]
    congr 1
    simp only [lkRho, lkQ, lkB, hG]; sl_unfold [lkRatU]; field_simp; ring
  have hd : 𝓟 2 / (𝓣 - 𝓡 0) = -lkC s g u ∧ 𝓡 0 ≠ 𝓣 := by
    have e : 𝓣 - 𝓡 0 =
        -(s * g ^ 4 - u * ((g + 1) ^ 2 * (2 * g + 1))) /
          (s * g ^ 2 * (s * g ^ 2 + u * (g + 1) ^ 2)) := by
      simp only [lkTb, lkRt, hG]; field_simp; ring
    refine ⟨?_, fun h => ?_⟩
    · rw [e, lkC]; simp only [lkPf, lkKap, hG]; field_simp
    · rw [h, sub_self] at e
      exact div_ne_zero (neg_ne_zero.2 ha) (by positivity) e.symm
  rw [lk_slW hs hg hu hb]
  have hY : lkY s g u [] = 1 := (mwordCont_mword.glue hB).nil u
  simp only [lkInput, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, hY, v1, v2, v3, v4, v5, MwordSum.poly_cons, MwordSum.poly_nil,
    lk_scale hc0 (R _) (R _), lk_scale hc0 hT (R _),
    mwordInf_singleton v6, mwordInf_singleton (mul_pos hc0 (R 0)),
    mwordInf_singleton (mul_pos hc0 hT), log_mul hc0.ne' (R 0).ne', log_mul hc0.ne' hT.ne',
    lkM, lkWordsM, hρ, mwordPole, mwordPoles, mwordPoleStep, ite_eq_right hd.2,
    mwordInf_singleton (R 0), mwordInf_singleton hT]
  push_cast
  linear_combination ((log ((lkRatU s g 6).val u) + lkY s g u [1]) * (log 𝓣 - log (𝓡 0)) +
    mwordInf [𝓡 0, 𝓡 2] - mwordInf [𝓣, 𝓡 2] - mwordInf [𝓡 0, 𝓡 1] + mwordInf [𝓣, 𝓡 1] -
    mwordInf [𝓡 0, 𝓡 3] + mwordInf [𝓣, 𝓡 3]) * hd.1

/-- **The `t` integral.** For `u` off the three roots of `P₂`, `P₁` and of the leading coefficient
of `δ`, the integral of `lkK` over `t > 0`, as a finite part in `dlog t` and as a principal value
at the zero of `δ` if there is one, is `lkC s g u * slW s g u` plus the remainder. -/
theorem lk_principalValue (hs : 0 < s) (hg : 0 < g) (hu : 0 < u)
    (hb : u * ((g + 1) ^ 2 * (s * g ^ 2 + 2 * g + 1)) ≠ s * g ^ 4)
    (ha : u * ((g + 1) ^ 2 * (2 * g + 1)) ≠ s * g ^ 4)
    (hd : u * (g + 1) ^ 2 * g ^ 2 ≠ s * g ^ 2 * (s * g ^ 2 + 2 * g + 1)) :
    HasPVFP (fun t => t * lkK (g ^ 2 * s / (1 + g) ^ 2) ((1 + g) ^ 2 / g ^ 2 - 1 + s) u t)
      |lkTd u (s * g ^ 2) (2 * g + 1) (g ^ 2)|
      (lkC s g u * slW s g u + lkR u (s * g ^ 2) (2 * g + 1) (g ^ 2)) := by
  have hG : 2 * g + 1 + g ^ 2 = (g + 1) ^ 2 := by ring
  have hh : 0 < s * g ^ 2 := by positivity
  have hD : 0 < 2 * g + 1 := by positivity
  have hk : 0 < g ^ 2 := by positivity
  have hb' : u ≠ lkB s g := fun h => hb (by rw [h, lkB]; field_simp)
  have hd' : s * g ^ 2 * (s * g ^ 2 + (2 * g + 1)) - u * (2 * g + 1 + g ^ 2) * g ^ 2 ≠ 0 := fun h =>
    hd (by rw [hG] at h; linarith)
  have hc : lkTd u (s * g ^ 2) (2 * g + 1) (g ^ 2) ≠ 0 := div_ne_zero (by positivity) hd'
  have hT : 0 < 𝓣 := by unfold lkTb; positivity
  have R := lkRt_pos hu hh hD hk
  set L := lkM u (s * g ^ 2) (2 * g + 1) (g ^ 2) ++ lkN u (s * g ^ 2) (2 * g + 1) (g ^ 2) with hL
  have hLp : ∀ q ∈ L, ∀ y ∈ q.2, 0 ≤ y := by
    simp [hL, lkM, lkN, lkWordsM, lkWordsR, (R _).le]
  have H := hasPVFP_words hc hT (𝓟 0) (𝓟 1) (-(𝓟 0 + 𝓟 1)) (𝓟 2) L hLp
  have e1 : g ^ 2 * s / (1 + g) ^ 2 = s * g ^ 2 / (2 * g + 1 + g ^ 2) := by rw [hG]; ring
  have e2 : (1 + g) ^ 2 / g ^ 2 - 1 + s = (s * g ^ 2 + (2 * g + 1)) / g ^ 2 := by field_simp; ring
  convert H.congr (b := 0) (abs_pos.2 hc) fun t ht hne _ => ?_ using 1
  · rw [← lk_double hs hg hu hb' fun h => ha (by linarith), lkR, add_left_comm, ← mul_add,
      ← List.sum_append, ← List.map_append, ← List.sum_map_mul_left, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun q _ => by ring)
  · have h0 : t + lkTd u (s * g ^ 2) (2 * g + 1) (g ^ 2) ≠ 0 := fun h => hne (by
      rw [← abs_neg, ← eq_neg_of_add_eq_zero_left h, abs_of_pos ht])
    rw [e1, e2, lkK, lk_pf hu hh hD.ne' (by positivity) (by positivity) hk hd' ht h0,
      lk_term hu hh hD hk (fun h => hb (by
      rw [hG] at h; linarith)) ht]
    ring

/-- **The slice as a `u` integral.** The `u` integral of `lkC * slW`, a principal value at the root
of `P₁`, is a multiple of the 173 terms. -/
theorem lk_slice (hs : 0 < s) (hg : 0 < g) :
    HasPVFP (fun u => u * (lkC s g u * slW s g u)) (g ^ 4 * s / ((g + 1) ^ 2 * (2 * g + 1)))
      (g ^ 4 * (g + 1) ^ 4 / (2 * (2 * g + 1) ^ 2 * (s * g ^ 2 + (g + 1) ^ 2) ^ 2) * slF s g) := by
  refine ((sl_principalValue hs hg).const_mul _).congr (b := 0) (by positivity)
    fun u _ _ _ => ?_
  rw [slDensity, lkC]
  generalize s * g ^ 4 - u * ((g + 1) ^ 2 * (2 * g + 1)) = P
  field_simp

end QED.ThreeLoopE
