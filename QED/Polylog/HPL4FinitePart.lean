/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Convergent
public import QED.Polylog.HPL4ExpansionOne
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Finite parts over `g` of tables of words in five letters

Let `y = g / (1 + g)`. A table is a list of rows `(c, f, w)`: a real coefficient, a factor `f` and
a word `w`. The factor is a letter (with its kernel), the double pole `(1 - y)⁻²`, or the double
pole `(1 + y)⁻²`. The row stands for the form `c f(y) hpl4 w y dy`, which is
`c y (1 - y) f(y) hpl4 w y dg / g`.

The finite part over `g ∈ (0, ∞)` with respect to `dg / g` of a table is the explicit combination
`∑ c · val4 f w` of regularized values (`hasFP_table`), under one condition: the terms with the
double pole at `y = 1`, that is `g = ∞`, have no power divergence. This is a condition on numbers
(`leadReg`), one for each power of the logarithm.

There is no shift by a logarithm: `log (1 - y) = -log (1 + g)`, so the finite part in `g` is the
value with the regularization `H(1; 1) = 0`.

## Main definitions

* `QED.Polylog.HPL4.Fac4`, `QED.Polylog.HPL4.gFac`: the factors.
* `QED.Polylog.HPL4.val4`: the combination of words for one row.

## Main results

* `QED.Polylog.HPL4.hasFP_sqNeg`: one row with the double pole at `y = -1`.
* `QED.Polylog.HPL4.hasFP_sqOne`: the rows with the double pole at `y = 1`.
* `QED.Polylog.HPL4.hasFP_table`: the finite part of a table.
-/

@[expose] public section

open Real Set Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.Polylog.HPL4

open Letter4

/-! ### Data -/

/-- The factors of a table: a letter, `(1 - y)⁻²`, `(1 + y)⁻²`. -/
inductive Fac4 where
  /-- The kernel of a letter. -/
  | letter (d : Letter4)
  /-- The double pole at `y = 1`. -/
  | sqOne
  /-- The double pole at `y = -1`. -/
  | sqNeg
  deriving DecidableEq, Repr

/-- The factor for the measure `dg / g`: `y (1 - y) f(y)`. -/
noncomputable def gFac : Fac4 → ℝ → ℝ
  | .letter d, g => gKernel d g
  | .sqOne, g => gy g * (1 - gy g) * ((1 - gy g) ^ 2)⁻¹
  | .sqNeg, g => gy g * (1 - gy g) * ((1 + gy g) ^ 2)⁻¹

/-- Partial fractions of `f_d(y) / (1 - y)`, for `d ≠ 1`. -/
def pfOne : Letter4 → List (ℚ × Letter4)
  | zero => [(1, zero), (1, one)]
  | one => []
  | negOne => [(1 / 2, one), (1 / 2, negOne)]
  | qa => [(1 / 2, one), (1 / 2, qa), (1 / 2, qb)]
  | qb => [(1 / 2, one), (-1 / 2, qa), (1 / 2, qb)]

/-- Partial fractions of `f_d(y) / (1 + y)`, for `d ≠ -1`. -/
def pfNeg : Letter4 → List (ℚ × Letter4)
  | zero => [(1, zero), (-1, negOne)]
  | one => [(1 / 2, one), (1 / 2, negOne)]
  | negOne => []
  | qa => [(1 / 2, negOne), (1 / 2, qa), (-1 / 2, qb)]
  | qb => [(-1 / 2, negOne), (1 / 2, qa), (1 / 2, qb)]

/-- A combination of letters times a word. -/
def pfWord (L : List (ℚ × Letter4)) (w : List Letter4) : List (ℚ × List Letter4) :=
  L.map fun r => (r.1, r.2 :: w)

/-- The finite part of `(1 + y)⁻² hpl4 w y dy`. -/
def valNeg : List Letter4 → List (ℚ × List Letter4)
  | [] => [(1 / 2, [])]
  | negOne :: w => (-1 / 2, negOne :: w) :: valNeg w
  | d :: w => (-1 / 2, d :: w) :: pfWord (pfNeg d) w

/-- The contribution of `(1 - y)⁻² hpl4 w y dy` to a finite part. -/
def valOne : List Letter4 → List (ℚ × List Letter4)
  | [] => [(-1, [])]
  | one :: w => (coefOne (one :: w)).getD 0 [] ++ smulQ (-1) (valOne w)
  | d :: w => (coefOne (d :: w)).getD 0 [] ++ smulQ (-1) (pfWord (pfOne d) w)

/-- The combination of words for one row of a table. -/
def val4 : Fac4 → List Letter4 → List (ℚ × List Letter4)
  | .letter d, w => [(1, d :: w)]
  | .sqOne, w => valOne w
  | .sqNeg, w => valNeg w

/-! ### Simple factors and the double pole at `-1` -/

theorem hasFP_pfWord (w : List Letter4) : ∀ L : List (ℚ × Letter4),
    HasFP (fun g => (L.map fun r => (r.1 : ℝ) * gKernel r.2 g).sum * hpl4 w (gy g))
      (regEval (pfWord L w))
  | [] => by simpa [pfWord] using hasFP_zero
  | r :: L => by
    have h := ((hasFP_hpl4 r.2 w).const_mul (r.1 : ℝ)).add (hasFP_pfWord w L)
    simp only [pfWord, List.map_cons, regEval_cons, List.sum_cons] at h ⊢
    exact h.congr fun g _ => by ring

theorem pfNeg_kernel {d : Letter4} (hd : d ≠ negOne) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (1 + y)⁻¹ * d.kernel y = ((pfNeg d).map fun r => (r.1 : ℝ) * r.2.kernel y).sum := by
  have h0 : y ≠ 0 := hy.1.ne'
  have h1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
  have h2 : 1 + y ≠ 0 := by linarith [hy.1]
  have h3 : 1 + y ^ 2 ≠ 0 := by positivity
  cases d <;> try exact absurd rfl hd
  all_goals
    simp only [pfNeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, kernel_zero,
      kernel_one, kernel_negOne, kernel_qa, kernel_qb]
    push_cast
    field_simp
    ring

theorem pfOne_kernel {d : Letter4} (hd : d ≠ one) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (1 - y)⁻¹ * d.kernel y = ((pfOne d).map fun r => (r.1 : ℝ) * r.2.kernel y).sum := by
  have h0 : y ≠ 0 := hy.1.ne'
  have h1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
  have h2 : 1 + y ≠ 0 := by linarith [hy.1]
  have h3 : 1 + y ^ 2 ≠ 0 := by positivity
  cases d <;> try exact absurd rfl hd
  all_goals
    simp only [pfOne, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, kernel_zero,
      kernel_one, kernel_negOne, kernel_qa, kernel_qb]
    push_cast
    field_simp
    ring

theorem sum_gKernel (L : List (ℚ × Letter4)) (g : ℝ) :
    (L.map fun r => (r.1 : ℝ) * gKernel r.2 g).sum =
      gy g * (1 - gy g) * (L.map fun r => (r.1 : ℝ) * r.2.kernel (gy g)).sum := by
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [gKernel]
  ring

theorem classE_gy : ClassE gy := wexpE_gy.classE.congr fun x hx => by rw [exp_log hx]

theorem classE_one_sub_gy : ClassE fun g => 1 - gy g :=
  wexpE_one_sub_gy.classE.congr fun x hx => by rw [exp_log hx]

theorem classE_inv_one_add_gy : ClassE fun g => (1 + gy g)⁻¹ :=
  wexpE_inv_one_add.classE.congr fun x hx => by rw [exp_log hx]

theorem tendsto_gy_zero : Tendsto gy (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt gy 0 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by simp)
  have h1 := h.tendsto
  rw [show gy 0 = 0 by simp [gy]] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem reg_inv_one_add_gy : MwordReg (𝓝[>] 0) (fun g => (1 + gy g)⁻¹) 1 ∧
    MwordReg atTop (fun g => (1 + gy g)⁻¹) (1 / 2) := by
  constructor
  · refine mwordReg_of_le_zero (A := 1) (g := fun _ => 1) one_pos ?_ (mwordReg_const _ 1)
    filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
    have h0 := (gy_mem hg).1
    rw [show (1 + gy g)⁻¹ - 1 = -(gy g / (1 + gy g)) by field_simp; ring, abs_neg,
      abs_of_pos (by positivity), rpow_one, one_mul]
    exact (div_le_self h0.le (by linarith)).trans (div_le_self hg.le (by linarith))
  · obtain ⟨c, hc⟩ := wexpE_inv_one_add.reg_atTop
    have h1 : MwordReg atTop (fun g => (1 + gy g)⁻¹) c := hc.congr (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [exp_log hx])
    have h2 : Tendsto (fun g => (1 + gy g)⁻¹) atTop (𝓝 (1 + 1)⁻¹) :=
      ((tendsto_gy_atTop.mono_right nhdsWithin_le_nhds).const_add 1).inv₀ (by norm_num)
    rw [show (1 / 2 : ℝ) = (1 + 1)⁻¹ by norm_num, h1.eq_of_tendsto_atTop h2]
    exact h1

/-- **The double pole at `y = -1`.** -/
theorem hasFP_sqNeg : ∀ w : List Letter4,
    HasFP (fun g => gFac .sqNeg g * hpl4 w (gy g)) (regEval (valNeg w)) := by
  have hE (w : List Letter4) : ClassE fun g => gFac .sqNeg g * hpl4 w (gy g) :=
    (((classE_gy.mul classE_one_sub_gy).mul (classE_inv_one_add_gy.mul classE_inv_one_add_gy)).mul
      (classE_hpl4 w)).congr fun g _ => by rw [gFac, sq, mul_inv]
  have hinv {g : ℝ} (hg : 0 < g) : HasDerivAt (fun g => -(1 + gy g)⁻¹) (gFac .sqNeg g / g) g := by
    have h1 : 1 + gy g ≠ 0 := by linarith [(gy_mem hg).1]
    refine (((hasDerivAt_gy hg).const_add 1).inv h1).neg.congr_deriv ?_
    rw [gFac]
    field_simp
  -- the primitive `-(1 + y)⁻¹ w`
  have key (w : List Letter4) (R : ℝ → ℝ) (c : ℝ) (hR : HasFP R c)
      (hd : ∀ g, 0 < g → HasDerivAt (fun g => hpl4 w (gy g)) ((1 + gy g) * R g / g) g) :
      HasFP (fun g => gFac .sqNeg g * hpl4 w (gy g))
        (-1 / 2 * hpl4Reg w + (if w = [] then 1 else 0) + c) := by
    have h1 (g : ℝ) (hg : 0 < g) : HasDerivAt (fun g => -(1 + gy g)⁻¹ * hpl4 w (gy g))
        ((gFac .sqNeg g * hpl4 w (gy g) + -1 * R g) / g) g := by
      have h2 : 1 + gy g ≠ 0 := by linarith [(gy_mem hg).1]
      refine ((hinv hg).mul (hd g hg)).congr_deriv ?_
      field_simp
    obtain ⟨c', hc'⟩ := (hE w).fpable
    have h2 := hasFP_of_primitive h1 ⟨_, hc'.add (hR.const_mul (-1))⟩
      ((((reg_inv_one_add_gy.1).const_mul (-1)).congr (.of_forall fun g => by ring)).mul
        (hpl4_gy_reg_zero w))
      ((((reg_inv_one_add_gy.2).const_mul (-1)).congr (.of_forall fun g => by ring)).mul
        (hpl4Reg_spec w))
    have h3 := h2.add hR
    convert h3.congr fun g _ => ?_ using 1
    · ring
    · ring
  intro w
  induction w with
  | nil =>
    have h := key [] (fun _ => 0) 0 hasFP_zero fun g _ => by
      simpa using hasDerivAt_const g (1 : ℝ)
    convert h using 1
    simp only [valNeg, regEval_cons, regEval_nil, hpl4Reg_nil, ↓reduceIte]
    norm_num
  | cons d w ih =>
    by_cases hd : d = negOne
    · subst hd
      have h := key (negOne :: w) _ _ ih fun g hg => by
        have h2 : 1 + gy g ≠ 0 := by linarith [(gy_mem hg).1]
        refine (hasDerivAt_hpl4_gy negOne w hg).congr_deriv ?_
        rw [gKernel, gFac, kernel_negOne]
        field_simp
      convert h using 1
      simp [valNeg]
    · have h := key (d :: w) _ _ (hasFP_pfWord w (pfNeg d)) fun g hg => by
        have h2 : 1 + gy g ≠ 0 := by linarith [(gy_mem hg).1]
        refine (hasDerivAt_hpl4_gy d w hg).congr_deriv ?_
        rw [sum_gKernel, ← pfNeg_kernel hd (gy_mem hg), gKernel]
        field_simp
      convert h using 1
      cases d <;> first | exact absurd rfl hd | simp [valNeg]

/-! ### The double pole at `1` -/

theorem one_add_mul_one_sub_gy {g : ℝ} (hg : 0 < g) : (1 + g) * (1 - gy g) = 1 := by
  rw [one_sub_gy hg, mul_inv_cancel₀ (by positivity)]

theorem gFac_sqOne {g : ℝ} (hg : 0 < g) : gFac .sqOne g = g := by
  have h : 1 + g ≠ 0 := by positivity
  rw [gFac, one_sub_gy hg, gy]
  field_simp

theorem classE_poly_log_one_add (q : ℝ[X]) : ClassE fun g => q.eval (log (1 + g)) := by
  have h : ClassE fun g => log (1 + g) := (classE_hpl4 [one]).congr fun g hg => hpl4_one_gy hg
  induction q using Polynomial.induction_on' with
  | add r s hr hs => simpa using hr.add hs
  | monomial n a =>
    simp only [eval_monomial]
    refine ClassE.const_mul ?_ a
    induction n with
    | zero => simpa using classE_const 1
    | succ n ih => simpa only [pow_succ] using ih.mul h

/-- The function `(1 + g) F(y)` when the leading term of `F` at `y = 1` vanishes. -/
theorem classE_one_add_mul {F : ℝ → ℝ} {q : ℝ[X]} (hF : ExpOne F 0 q)
    (hc : ContinuousOn (fun g => F (gy g)) (Ioi 0)) (hE : ClassE fun g => F (gy g)) :
    ClassE (fun g => (1 + g) * F (gy g)) ∧
      MwordReg atTop (fun g => (1 + g) * F (gy g)) (q.eval 0) := by
  obtain ⟨C, hC, h⟩ := hF
  -- the remainder at infinity
  have hb (g : ℝ) (hg : 1 ≤ g) :
      |(1 + g) * F (gy g) - q.eval (log (1 + g))| ≤ C * g ^ (-(1 / 2) : ℝ) := by
    have hg0 : 0 < g := by linarith
    have hg1 : 0 < 1 + g := by linarith
    have h1 := h (gy g) ⟨by rw [gy, div_le_div_iff₀ two_pos hg1]; linarith, (gy_mem hg0).2⟩
    rw [eval_zero, zero_add, one_sub_gy hg0, log_inv, neg_neg] at h1
    rw [show (1 + g) * F (gy g) - q.eval (log (1 + g)) =
      (1 + g) * (F (gy g) - q.eval (log (1 + g)) * (1 + g)⁻¹) by field_simp, abs_mul,
      abs_of_pos hg1]
    calc _ ≤ (1 + g) * (C * (1 + g)⁻¹ ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 hg1.le
      _ = C * (1 + g) ^ (-(1 / 2) : ℝ) := by
        rw [inv_rpow hg1.le, ← rpow_neg hg1.le, mul_left_comm]
        congr 1
        nth_rewrite 1 [← rpow_one (1 + g)]
        rw [← rpow_add hg1]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hg0 (by linarith) (by norm_num)) hC
  constructor
  · have hq := classE_poly_log_one_add q
    have h1 : ClassE fun g => logTail 1 0 g * (1 + g) := by
      refine ⟨((classE_logTail 1 0).1).mul (ContinuousOn.aestronglyMeasurable_dlog (by fun_prop)),
        1, one_pos, 1, 1, 0, fun x hx hx1 => ?_, fun x hx => ?_⟩
      · rw [rpow_one, one_mul, eval_one]
        by_cases h2 : x < 1
        · simp [logTail, h2, abs_of_pos hx]
        · have : x = 1 := le_antisymm hx1 (not_lt.1 h2)
          simp [logTail, this]
      · simp only [logTail, not_lt.2 hx, ↓reduceIte, eval_zero, zero_mul, sub_zero, abs_zero]
        positivity
    have h2 : ClassE fun g => logTail 0 1 g * ((1 + g) * F (gy g) - q.eval (log (1 + g))) := by
      refine ⟨((classE_logTail 0 1).1).mul (((ContinuousOn.aestronglyMeasurable_dlog
        (by fun_prop)).mul (hc.aestronglyMeasurable_dlog)).sub hq.1), 1 / 2, by norm_num, C, 0, 0,
        fun x hx hx1 => ?_, fun x hx => ?_⟩
      · rw [eval_zero, sub_zero]
        by_cases h2 : x < 1
        · simp only [logTail, h2, ↓reduceIte, eval_zero, zero_mul, abs_zero]
          positivity
        · have h3 : x = 1 := le_antisymm hx1 (not_lt.1 h2)
          subst h3
          simpa [logTail] using hb 1 le_rfl
      · simpa [logTail, not_lt.2 hx] using hb x hx
    refine (((h1.mul hE).add h2).add ((classE_logTail 0 1).mul hq)).congr fun g hg => ?_
    by_cases h3 : g < 1
    · simp [logTail, h3]
    · simp [logTail, h3]
  · have hr := mwordReg_poly_log_one_add q
    have he : MwordReg atTop (fun g => (1 + g) * F (gy g) - q.eval (log (1 + g))) 0 := by
      refine ⟨0, Polynomial.coeff_zero 0, fun n => ?_⟩
      simp only [eval_zero, sub_zero]
      refine mword_remainder_atTop (A := C) (δ := 1 / 2) (by norm_num) ?_ n
      filter_upwards [eventually_ge_atTop 1] with x hx using hb x hx
    simpa using he.add hr

theorem expOne_sum : ∀ L : List (ℝ × List Letter4), ∃ p q : ℝ[X],
    ExpOne (fun y => (L.map fun r => r.1 * hpl4 r.2 y).sum) p q ∧
    (∀ j, (derivative^[j] p).eval 0 = (L.map fun r => r.1 * leadReg j r.2).sum) ∧
    q.eval 0 = (L.map fun r => r.1 * regEval ((coefOne r.2).getD 0 [])).sum
  | [] => ⟨0, 0, ⟨0, le_rfl, fun y _ => by simp⟩, fun j => by simp, by simp⟩
  | r :: L => by
    obtain ⟨p, q, ⟨C, hC, h⟩, hp, hq⟩ := expOne_sum L
    obtain ⟨p', q', ⟨D, hD, h'⟩, hp', hq'⟩ := hpl4_expansion_one r.2
    refine ⟨Polynomial.C r.1 * p' + p, Polynomial.C r.1 * q' + q,
      ⟨|r.1| * D + C, by positivity, fun y hy => ?_⟩, fun j => ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C]
      have h1 := mul_le_mul_of_nonneg_left (h' y hy) (abs_nonneg r.1)
      rw [← abs_mul] at h1
      have h2 := (abs_add_le _ _).trans (add_le_add h1 (h y hy))
      refine le_of_eq_of_le (congrArg _ ?_) (h2.trans (le_of_eq ?_)) <;> ring
    · rw [iterate_map_add, iterate_derivative_C_mul, eval_add, eval_mul, eval_C, hp, hp']
      simp
    · have := hq' 0
      simp only [Function.iterate_zero, id] at this
      rw [eval_add, eval_mul, eval_C, hq, this]
      simp

/-- The rows that start with the letter `1`, without this letter. -/
def dropOne : List (ℝ × List Letter4) → List (ℝ × List Letter4)
  | [] => []
  | (c, one :: w) :: L => (c, w) :: dropOne L
  | _ :: L => dropOne L

/-- The value of the partial fractions of a row whose first letter is not `1`. -/
def restWord : List Letter4 → List (ℚ × List Letter4)
  | [] => []
  | d :: w => pfWord (pfOne d) w

/-- The function `(1 + g) g d/dg` of a word whose first letter is not `1`. -/
noncomputable def restFun : List Letter4 → ℝ → ℝ
  | [], _ => 0
  | d :: w, g => ((pfOne d).map fun r => (r.1 : ℝ) * gKernel r.2 g).sum * hpl4 w (gy g)

theorem hasFP_restFun : ∀ w : List Letter4, HasFP (restFun w) (regEval (restWord w))
  | [] => hasFP_zero
  | d :: w => hasFP_pfWord w (pfOne d)

/-- Sums over the rows, split by the first letter. -/
theorem sum_dropOne (A : List Letter4 → ℝ) (B : List Letter4 → ℝ) (T : List Letter4 → ℝ)
    (h1 : ∀ w, T (one :: w) = A w + B (one :: w)) (h2 : ∀ w, w.head? ≠ some one → T w = B w) :
    ∀ L : List (ℝ × List Letter4), (L.map fun r => r.1 * T r.2).sum =
      ((dropOne L).map fun r => r.1 * A r.2).sum + (L.map fun r => r.1 * B r.2).sum
  | [] => by simp [dropOne]
  | (c, w) :: L => by
    have ih := sum_dropOne A B T h1 h2 L
    by_cases hw : w.head? = some one
    · obtain ⟨w, rfl⟩ : ∃ v, w = one :: v := by
        cases w with
        | nil => simp at hw
        | cons d w => exact ⟨w, by simpa using hw⟩
      simp only [dropOne, List.map_cons, List.sum_cons, ih, h1]
      ring
    · have e : dropOne ((c, w) :: L) = dropOne L := by
        cases w with
        | nil => rfl
        | cons d w => cases d <;> first | rfl | exact absurd rfl hw
      simp only [e, List.map_cons, List.sum_cons, ih, h2 w hw]
      ring

theorem length_dropOne {n : ℕ} : ∀ {L : List (ℝ × List Letter4)},
    (∀ r ∈ L, r.2.length < n + 1) → ∀ r ∈ dropOne L, r.2.length < n
  | [], _, r, hr => by simp [dropOne] at hr
  | (c, w) :: L, hL, r, hr => by
    have ih := length_dropOne fun s hs => hL s (List.mem_cons_of_mem _ hs)
    by_cases hw : w.head? = some one
    · obtain ⟨w, rfl⟩ : ∃ v, w = one :: v := by
        cases w with
        | nil => simp at hw
        | cons d w => exact ⟨w, by simpa using hw⟩
      rw [dropOne, List.mem_cons] at hr
      rcases hr with rfl | hr
      · have := hL _ List.mem_cons_self
        simpa using this
      · exact ih r hr
    · have e : dropOne ((c, w) :: L) = dropOne L := by
        cases w with
        | nil => rfl
        | cons d w => cases d <;> first | rfl | exact absurd rfl hw
      rw [e] at hr
      exact ih r hr

theorem hasFP_list_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ} {c : β → ℝ}
    (h : ∀ r ∈ L, HasFP (F r) (c r)) : HasFP (fun g => (L.map fun r => F r g).sum)
      (L.map c).sum := by
  induction L with
  | nil => simpa using hasFP_zero
  | cons r L ih =>
    simpa using (h r List.mem_cons_self).add (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- The part of the value of a word with the double pole at `1` that comes from its derivative. -/
noncomputable def tailVal : List Letter4 → ℝ
  | one :: v => regEval (valOne v)
  | v => regEval (restWord v)

theorem tailVal_of_head {w : List Letter4} (hw : w.head? ≠ some one) :
    tailVal w = regEval (restWord w) := by
  cases w with
  | nil => rfl
  | cons d w => cases d <;> first | rfl | exact absurd rfl hw

/-- The value of a word with the double pole at `1`, in its three parts. -/
theorem regEval_valOne (w : List Letter4) : regEval (valOne w) =
    regEval ((coefOne w).getD 0 []) - (if w = [] then 1 else 0) - tailVal w := by
  cases w with
  | nil => simp [valOne, coefOne, restWord, tailVal]
  | cons d w =>
    cases d <;> simp only [valOne, regEval_append, regEval_smulQ, restWord, tailVal, reduceCtorEq,
      ↓reduceIte] <;> push_cast <;> ring

/-- **The double pole at `y = 1`.** The rows `(c, w)` stand for `c (1 - y)⁻² hpl4 w y dy`. If the
power-divergent terms at `y = 1` cancel in the sum over the rows, the sum has a finite part. -/
theorem hasFP_sqOne : ∀ (n : ℕ) (L : List (ℝ × List Letter4)), (∀ r ∈ L, r.2.length < n) →
    (∀ j, (L.map fun r => r.1 * leadReg j r.2).sum = 0) →
    HasFP (fun g => (L.map fun r => r.1 * (gFac .sqOne g * hpl4 r.2 (gy g))).sum)
      (L.map fun r => r.1 * regEval (valOne r.2)).sum
  | 0, L, hL, _ => by
    have : L = [] := List.eq_nil_iff_forall_not_mem.2 fun r hr => absurd (hL r hr) (by simp)
    subst this
    simpa using hasFP_zero
  | n + 1, L, hL, h0 => by
    -- the part with derivatives of the words
    have hA := hasFP_sqOne n (dropOne L) (length_dropOne hL) fun j => by
      have h1 := sum_dropOne (leadReg j) (fun _ => 0) (leadReg (j + 1)) (fun w => by simp [leadReg])
        (fun w hw => by
          cases w with
          | nil => rfl
          | cons d w => cases d <;> first | rfl | exact absurd rfl hw) L
      rw [h0 (j + 1)] at h1
      simpa using h1.symm
    have hB := hasFP_list_sum L fun r _ => (hasFP_restFun r.2).const_mul r.1
    have hAB := hA.add hB
    -- the function and its expansion
    set S : ℝ → ℝ := fun y => (L.map fun r => r.1 * hpl4 r.2 y).sum with hS
    obtain ⟨p, q, hE, hp, hq⟩ := expOne_sum L
    have hp0 : p = 0 := poly_eq_zero_of_derivs fun j => (hp j).trans (h0 j)
    rw [hp0] at hE
    have hSE : ClassE fun g => S (gy g) :=
      ClassE.list_sum L fun r _ => (classE_hpl4 r.2).const_mul r.1
    have hSd : ∀ g, 0 < g → HasDerivAt (fun g => S (gy g))
        ((((dropOne L).map fun r => r.1 * (gFac .sqOne g * hpl4 r.2 (gy g))).sum +
          (L.map fun r => r.1 * restFun r.2 g).sum) / ((1 + g) * g)) g := by
      intro g hg
      have hg1 : 1 + g ≠ 0 := by positivity
      have hu := one_sub_gy hg
      let T : List Letter4 → ℝ := fun w => match w with
        | one :: v => gFac .sqOne g * hpl4 v (gy g)
        | v => restFun v g
      have hT (w : List Letter4) : HasDerivAt (fun g => hpl4 w (gy g)) (T w / ((1 + g) * g)) g := by
        cases w with
        | nil => simpa [T, restFun] using hasDerivAt_const g (1 : ℝ)
        | cons d w =>
          refine (hasDerivAt_hpl4_gy d w hg).congr_deriv ?_
          by_cases hd : d = one
          · subst hd
            simp only [T]
            rw [gFac_sqOne hg, gKernel, kernel_one, hu, gy]
            field_simp
          · have e : T (d :: w) = restFun (d :: w) g := by
              cases d <;> first | rfl | exact absurd rfl hd
            rw [e, restFun, sum_gKernel, ← pfOne_kernel hd (gy_mem hg), gKernel, hu]
            field_simp
      have h1 := sum_dropOne (fun w => gFac .sqOne g * hpl4 w (gy g)) (fun w => restFun w g) T
        (fun w => by simp [T, restFun, pfOne]) (fun w hw => by
          cases w with
          | nil => rfl
          | cons d w => cases d <;> first | rfl | exact absurd rfl hw) L
      have hder : ∀ M : List (ℝ × List Letter4),
          HasDerivAt (fun g => (M.map fun r => r.1 * hpl4 r.2 (gy g)).sum)
            ((M.map fun r => r.1 * T r.2).sum / ((1 + g) * g)) g := by
        intro M
        induction M with
        | nil => simpa using hasDerivAt_const g (0 : ℝ)
        | cons r M ih =>
          simp only [List.map_cons, List.sum_cons]
          refine (((hT r.2).const_mul r.1).add ih).congr_deriv ?_
          ring
      rw [← h1]
      exact hder L
    have hSc : ContinuousOn (fun g => S (gy g)) (Ioi 0) := fun g hg =>
      (hSd g hg).continuousAt.continuousWithinAt
    obtain ⟨hΨ, hΨ1⟩ : ClassE (fun g => (1 + g) * S (gy g)) ∧
      MwordReg atTop (fun g => (1 + g) * S (gy g)) (q.eval 0) := classE_one_add_mul hE hSc hSE
    have hΨ0 : MwordReg (𝓝[>] 0) (fun g => (1 + g) * S (gy g))
        (1 * (L.map fun r => r.1 * (if r.2 = [] then 1 else 0)).sum) := by
      refine MwordReg.mul ?_ (mwordReg_sum L fun r _ => (hpl4_gy_reg_zero r.2).const_mul r.1)
      refine mwordReg_of_le_zero (A := 1) (g := fun _ => 1) one_pos ?_ (mwordReg_const _ 1)
      filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
      rw [add_sub_cancel_left, abs_of_pos hg, rpow_one, one_mul]
    have hsum (g : ℝ) (hg : 0 < g) :
        (L.map fun r => r.1 * (gFac .sqOne g * hpl4 r.2 (gy g))).sum = g * S (gy g) := by
      rw [hS, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
      rw [gFac_sqOne hg]
      ring
    have hF : FPable fun g => (L.map fun r => r.1 * (gFac .sqOne g * hpl4 r.2 (gy g))).sum := by
      refine ((classE_gy.mul hΨ).congr fun g hg => ?_).fpable
      have hg1 : 1 + g ≠ 0 := by positivity
      rw [hsum g hg, gy]
      field_simp
    obtain ⟨c, hc⟩ := hF
    have h2 := hasFP_of_primitive (F := fun g => (1 + g) * S (gy g))
      (f := fun g => (L.map fun r => r.1 * (gFac .sqOne g * hpl4 r.2 (gy g))).sum +
        (((dropOne L).map fun r => r.1 * (gFac .sqOne g * hpl4 r.2 (gy g))).sum +
          (L.map fun r => r.1 * restFun r.2 g).sum)) (fun g hg => by
        have hg1 : 1 + g ≠ 0 := by positivity
        have e (s Z : ℝ) : 1 * s + (1 + g) * (Z / ((1 + g) * g)) = (g * s + Z) / g := by
          field_simp
        refine (((hasDerivAt_id' g).const_add 1).mul (hSd g hg)).congr_deriv ?_
        rw [hsum g hg]
        exact e _ _) ⟨_, hc.add hAB⟩ hΨ0 hΨ1
    have h3 := h2.sub hAB
    have h4 := sum_dropOne (fun w => regEval (valOne w)) (fun w => regEval (restWord w))
      tailVal (fun w => by simp [tailVal, restWord, pfOne, pfWord])
      (fun w hw => tailVal_of_head hw) L
    have h5 : (L.map fun r => r.1 * regEval (valOne r.2)).sum =
        q.eval 0 - 1 * (L.map fun r => r.1 * (if r.2 = [] then 1 else 0)).sum -
          (((dropOne L).map fun r => r.1 * regEval (valOne r.2)).sum +
            (L.map fun r => r.1 * regEval (restWord r.2)).sum) := by
      rw [hq, ← h4, one_mul]
      clear * -
      induction L with
      | nil => simp
      | cons r L ih =>
        simp only [List.map_cons, List.sum_cons, ih, regEval_valOne r.2]
        ring
    rw [h5]
    exact h3.congr fun g _ => by ring

/-! ### Tables -/

/-- The part of a row in the power-divergent term with the `j`-th power of the logarithm. -/
noncomputable def leadRow (j : ℕ) : Fac4 → List Letter4 → ℝ
  | .sqOne, w => leadReg j w
  | _, _ => 0

/-- **The finite part of a table** over `g ∈ (0, ∞)` with respect to `dg / g`, `y = g / (1 + g)`.
The row `(c, f, w)` stands for `c y (1 - y) f(y) hpl4 w y`. The hypothesis says that the terms with
the double pole at `y = 1` have no power divergence. The value is a combination of the regularized
values, which `hpl4Reg_eq_hpl4Conv` writes in convergent words. -/
theorem hasFP_table (L : List (ℝ × Fac4 × List Letter4))
    (h0 : ∀ j, (L.map fun r => r.1 * leadRow j r.2.1 r.2.2).sum = 0) :
    HasFP (fun g => (L.map fun r => r.1 * (gFac r.2.1 g * hpl4 r.2.2 (gy g))).sum)
      (L.map fun r => r.1 * regEval (val4 r.2.1 r.2.2)).sum := by
  -- the rows with the double pole at `1`
  let D : List (ℝ × Fac4 × List Letter4) → List (ℝ × List Letter4) := fun L =>
    (L.filter fun r => r.2.1 = .sqOne).map fun r => (r.1, r.2.2)
  have key (A : Fac4 → List Letter4 → ℝ) : ∀ L : List (ℝ × Fac4 × List Letter4),
      (L.map fun r => r.1 * A r.2.1 r.2.2).sum = ((D L).map fun r => r.1 * A .sqOne r.2).sum +
        (L.map fun r => r.1 * (if r.2.1 = .sqOne then 0 else A r.2.1 r.2.2)).sum := by
    intro L
    induction L with
    | nil => simp [D]
    | cons r L ih =>
      simp only [D] at ih ⊢
      by_cases hr : r.2.1 = .sqOne
      · rw [List.filter_cons_of_pos (by simpa using hr)]
        simp only [List.map_cons, List.sum_cons, ih, hr, ↓reduceIte]
        ring
      · rw [List.filter_cons_of_neg (by simpa using hr)]
        simp only [List.map_cons, List.sum_cons, ih, hr, ↓reduceIte]
        ring
  have hle : ∀ M : List (ℝ × List Letter4), ∃ n, ∀ r ∈ M, r.2.length < n := by
    intro M
    induction M with
    | nil => exact ⟨0, by simp⟩
    | cons r M ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max n (r.2.length + 1), fun s hs => ?_⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      · exact (hn s hs).trans_le (le_max_left _ _)
  obtain ⟨n, hn⟩ := hle (D L)
  have h1 := hasFP_sqOne n (D L) hn fun j => by
    have h := key (leadRow j) L
    rw [h0 j] at h
    have e : (L.map fun r => r.1 * (if r.2.1 = .sqOne then 0 else leadRow j r.2.1 r.2.2)).sum =
        0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨⟨c, f, w⟩, -, rfl⟩ := List.mem_map.1 hx
      cases f <;> simp [leadRow]
    rw [e, add_zero] at h
    exact h.symm
  have h2 := hasFP_list_sum L (F := fun r g => r.1 * (if r.2.1 = .sqOne then 0 else
      gFac r.2.1 g * hpl4 r.2.2 (gy g)))
    (c := fun r => r.1 * (if r.2.1 = .sqOne then 0 else regEval (val4 r.2.1 r.2.2))) fun r _ => by
      refine HasFP.const_mul ?_ r.1
      obtain ⟨c, f, w⟩ := r
      cases f with
      | letter d => simpa [gFac, val4] using hasFP_hpl4 d w
      | sqOne => simpa using hasFP_zero
      | sqNeg => simpa [val4] using hasFP_sqNeg w
  rw [key (fun f w => regEval (val4 f w)) L]
  exact (h1.add h2).congr fun g _ => (key (fun f w => gFac f g * hpl4 w (gy g)) L).symm

end QED.Polylog.HPL4

end
