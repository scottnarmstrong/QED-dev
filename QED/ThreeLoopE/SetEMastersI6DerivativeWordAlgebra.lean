/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6MovingHPLTransfer
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Word algebra for the remaining logarithmic period

A term has a rational coefficient, a power of the chart share, two
words in the integration arguments and a product of endpoint constants.
Products use the shuffle in each argument. The primitive and the
regular endpoint operations are defined on these terms.
-/

public section

open Set Real Filter Topology QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- A monomial in the two word arguments and the fixed endpoint values. -/
structure I6PeriodTerm where
  coefficient : ℚ := 1
  sharePower : ℕ := 0
  shareWord : List I6MovingLetter := []
  scaleWord : List I6MovingLetter := []
  constants : List (List I6MovingLetter) := []
  deriving DecidableEq

/-- A finite sum of word monomials. -/
abbrev I6PeriodExpr := List I6PeriodTerm

namespace I6PeriodTerm

/-- The factor of a term that is independent of the scale argument. -/
@[expose] noncomputable def scaleCoefficient (r s : ℝ) (p : I6PeriodTerm) : ℝ :=
  (p.coefficient : ℝ) * r ^ p.sharePower * i6MovingHPL 1 p.shareWord s *
    (p.constants.map (i6MovingReg 1)).prod

/-- Evaluation of one term. -/
@[expose] noncomputable def value (r s t : ℝ) (p : I6PeriodTerm) : ℝ :=
  p.scaleCoefficient r s * i6MovingHPL s p.scaleWord t

/-- The common data of the products of two terms. -/
@[expose] def productAt (p q : I6PeriodTerm) (u v : List I6MovingLetter) : I6PeriodTerm :=
  ⟨p.coefficient * q.coefficient, p.sharePower + q.sharePower,
    u, v, p.constants ++ q.constants⟩

/-- Multiply two terms by shuffling in both arguments. -/
@[expose] def multiply (p q : I6PeriodTerm) : I6PeriodExpr :=
  (shuffle p.shareWord q.shareWord).flatMap fun u =>
    (shuffle p.scaleWord q.scaleWord).map fun v => p.productAt q u v

/-- Prefix a letter to the scale word. -/
@[expose] def prefixScale (a : I6MovingLetter) (p : I6PeriodTerm) : I6PeriodTerm :=
  {p with scaleWord := a :: p.scaleWord}

/-- Scale the coefficient of a term by a rational. -/
@[expose] def scale (c : ℚ) (p : I6PeriodTerm) : I6PeriodTerm :=
  {p with coefficient := c * p.coefficient}

/-- Multiply a term by the chart share. -/
@[expose] def timesShare (p : I6PeriodTerm) : I6PeriodTerm :=
  {p with sharePower := p.sharePower + 1}

/-- The terms of the constant coefficient in the scale endpoint logarithm. -/
@[expose] def regularScale (p : I6PeriodTerm) : I6PeriodExpr :=
  (i6MovingRegExpandWord p.scaleWord).filterMap fun c =>
    if c.2.1 = 0 then some {p with coefficient := p.coefficient * c.1, scaleWord := c.2.2}
    else none

end I6PeriodTerm

namespace I6PeriodExpr

/-- Evaluate a finite sum of terms. -/
@[expose] noncomputable def value (r s t : ℝ) (P : I6PeriodExpr) : ℝ :=
  (P.map (I6PeriodTerm.value r s t)).sum

/-- Multiply two expressions. -/
@[expose] def multiply (P Q : I6PeriodExpr) : I6PeriodExpr :=
  P.flatMap fun p => Q.flatMap fun q => p.multiply q

/-- Prefix a scale differential to every term. -/
@[expose] def prefixScale (a : I6MovingLetter) (P : I6PeriodExpr) : I6PeriodExpr :=
  P.map (I6PeriodTerm.prefixScale a)

/-- Multiply an expression by a rational. -/
@[expose] def scale (c : ℚ) (P : I6PeriodExpr) : I6PeriodExpr := P.map (I6PeriodTerm.scale c)

/-- Multiply an expression by the chart share. -/
@[expose] def timesShare (P : I6PeriodExpr) : I6PeriodExpr := P.map I6PeriodTerm.timesShare

/-- Take the formal constant term in the scale endpoint logarithm. -/
@[expose] def regularScale (P : I6PeriodExpr) : I6PeriodExpr := P.flatMap I6PeriodTerm.regularScale

theorem value_append (r s t : ℝ) (P Q : I6PeriodExpr) :
    value r s t (P ++ Q) = value r s t P + value r s t Q := by
  simp [value]

theorem value_scale (r s t : ℝ) (c : ℚ) (P : I6PeriodExpr) :
    value r s t (scale c P) = (c : ℝ) * value r s t P := by
  unfold scale value
  rw [← List.sum_map_mul_left, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_def, I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient,
    I6PeriodTerm.scale, Rat.cast_mul]
  ring

theorem value_timesShare (r s t : ℝ) (P : I6PeriodExpr) :
    value r s t (timesShare P) = r * value r s t P := by
  unfold timesShare value
  rw [← List.sum_map_mul_left, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_def, I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient,
    I6PeriodTerm.timesShare, pow_succ]
  ring

private theorem i6_sum_map_tensor {α β : Type*} (A : List α) (B : List β)
    (f : α → ℝ) (g : β → ℝ) :
    (A.flatMap fun a => B.map fun b => f a * g b).sum = (A.map f).sum * (B.map g).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons, List.sum_append, List.sum_map_mul_left, ih,
      List.map_cons, List.sum_cons]
    ring

private theorem i6_value_single_multiply {r s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (p q : I6PeriodTerm) :
    value r s t (p.multiply q) = p.value r s t * q.value r s t := by
  let c := (p.coefficient : ℝ) * (q.coefficient : ℝ) * r ^ p.sharePower * r ^ q.sharePower *
    (p.constants.map (i6MovingReg 1)).prod * (q.constants.map (i6MovingReg 1)).prod
  have he (u v : List I6MovingLetter) : (p.productAt q u v).value r s t =
      c * (i6MovingHPL 1 u s * i6MovingHPL s v t) := by
    unfold I6PeriodTerm.value I6PeriodTerm.scaleCoefficient I6PeriodTerm.productAt c
    simp only [Rat.cast_mul, pow_add, List.map_append, List.prod_append]
    ring
  unfold value I6PeriodTerm.multiply
  simp only [List.map_flatMap, List.map_map, Function.comp_def, he]
  have hC : ∀ (A B : List (List I6MovingLetter)),
      (A.flatMap fun u => B.map fun v => c * (i6MovingHPL 1 u s * i6MovingHPL s v t)).sum =
        c * (A.flatMap fun u => B.map fun v => i6MovingHPL 1 u s * i6MovingHPL s v t).sum := by
    intro A B
    induction A with
    | nil => simp
    | cons a A ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.sum_append, List.sum_append,
        List.sum_map_mul_left, ih, mul_add]
  rw [hC, i6_sum_map_tensor,
    ← i6_movingHPL_mul ⟨one_pos,le_rfl⟩ p.shareWord q.shareWord hs,
    ← i6_movingHPL_mul ⟨hs.1,hs.2.le⟩ p.scaleWord q.scaleWord ht]
  unfold c I6PeriodTerm.value I6PeriodTerm.scaleCoefficient
  ring

/-- Symbolic multiplication evaluates to ordinary multiplication. -/
theorem value_multiply {r s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (P Q : I6PeriodExpr) : value r s t (multiply P Q) = value r s t P * value r s t Q := by
  have h (p : I6PeriodTerm) (Q : I6PeriodExpr) :
      value r s t (Q.flatMap fun q => p.multiply q) = p.value r s t * value r s t Q := by
    induction Q with
    | nil => simp [value]
    | cons q Q ih =>
      rw [List.flatMap_cons, value_append, i6_value_single_multiply hs ht p q, ih]
      simp only [value, List.map_cons, List.sum_cons]
      ring
  unfold multiply
  induction P with
  | nil => simp [value]
  | cons p P ih =>
    rw [List.flatMap_cons, value_append, h, ih]
    simp only [value, List.map_cons, List.sum_cons]
    ring

/-- A prefixed scale expression is the primitive against one moving letter. -/
theorem hasDerivAt_prefixScale {r s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (a : I6MovingLetter) (P : I6PeriodExpr) :
    HasDerivAt (fun t => value r s t (prefixScale a P)) (a.kernel s t * value r s t P) t := by
  induction P with
  | nil =>
    simp only [value, prefixScale, List.map_nil, List.sum_nil, mul_zero]
    exact hasDerivAt_const _ _
  | cons p P ih =>
    simp only [prefixScale, value, List.map_cons, List.sum_cons] at ih ⊢
    refine (((i6_movingHPL_hasDerivAt_argument hs ht a p.scaleWord).const_mul
      (p.scaleCoefficient r s)).fun_add ih).congr_deriv ?_
    unfold I6PeriodTerm.value
    ring

private theorem i6_value_term_regularScale (r s : ℝ) (p : I6PeriodTerm) :
    value r s 1 p.regularScale = p.scaleCoefficient r s * i6MovingReg s p.scaleWord := by
  unfold I6PeriodTerm.regularScale i6MovingReg i6MovingEvalExp
  generalize i6MovingRegExpandWord p.scaleWord = L
  induction L with
  | nil => simp [value]
  | cons l L ih =>
    rcases l with ⟨c,n,w⟩
    cases n with
    | zero =>
      simp only [List.filterMap_cons, ite_true, value, List.map_cons, List.sum_cons,
        pow_zero, mul_one]
      have he := ih
      unfold value at he
      rw [he]
      simp only [I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient, Rat.cast_mul]
      ring
    | succ n =>
      have h : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [List.filterMap_cons, ite_eq_right h, List.map_cons, List.sum_cons, zero_pow h,
        mul_zero, zero_mul, zero_add]
      exact ih

theorem i6_value_regularScale (r s : ℝ) (P : I6PeriodExpr) :
    value r s 1 (regularScale P) =
      (P.map fun p => p.scaleCoefficient r s * i6MovingReg s p.scaleWord).sum := by
  unfold regularScale
  induction P with
  | nil => simp [value]
  | cons p P ih =>
    rw [List.flatMap_cons, value_append, i6_value_term_regularScale, ih,
      List.map_cons, List.sum_cons]

/-- A finite scale endpoint limit is obtained by taking the shuffle constant term. -/
theorem limit_scale_eq_regular {r s c : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (P : I6PeriodExpr)
    (h : Tendsto (fun t => value r s t P) (𝓝[<] 1) (𝓝 c)) :
    c = value r s 1 (regularScale P) := by
  let Q : I6WordCombination := P.map fun p => (p.scaleCoefficient r s,p.scaleWord)
  have he (t : ℝ) (P : I6PeriodExpr) :
      i6MovingWordSum s t (P.map fun p => (p.scaleCoefficient r s,p.scaleWord)) =
        value r s t P := by
    unfold value
    induction P with
    | nil => rfl
    | cons p P ih =>
      simp only [List.map_cons, List.sum_cons, i6MovingWordSum, I6PeriodTerm.value, ih]
  have h' : Tendsto (fun t => i6MovingWordSum s t Q) (𝓝[<] 1) (𝓝 c) := by simpa only [Q, he]
  have hv := i6_moving_wordSum_limit_eq_reg hs Q h'
  rw [i6_value_regularScale, hv]
  simp only [Q, List.map_map, Function.comp_def]

end I6PeriodExpr

end QED.ThreeLoopE
