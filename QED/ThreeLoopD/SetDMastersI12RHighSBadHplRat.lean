/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCalculus
public import QED.Polylog.Basic
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Set (d), master I₁₂: differentiation of rational HPL expressions

The rational factors have poles at the three letters of the HPL
alphabet. A term records the three integer exponents and the HPL word.
Differentiation preserves the same form.
-/

public section

open Real Set QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopD

open Letter

/-- A rational multiple of a constant monomial and a rational HPL factor. -/
structure I12HSBadHplTerm where
  coeff : ℚ
  logTwoPower : ℕ
  piSquarePower : ℕ
  zetaThreePower : ℕ
  xPower : ℤ
  oneSubPower : ℤ
  oneAddPower : ℤ
  word : List Letter
  deriving DecidableEq

/-- The factor containing the three transcendental constants. -/
@[expose] noncomputable def I12HSBadHplTerm.constant (m : I12HSBadHplTerm) : ℝ :=
  (m.coeff : ℝ) * log 2 ^ m.logTwoPower * (π ^ 2) ^ m.piSquarePower *
    zeta3 ^ m.zetaThreePower

/-- Evaluate a single rational HPL term. -/
@[expose] noncomputable def I12HSBadHplTerm.eval (m : I12HSBadHplTerm) (x : ℝ) : ℝ :=
  m.constant * (x ^ m.xPower * (1 - x) ^ m.oneSubPower * (1 + x) ^ m.oneAddPower) *
    hpl m.word x

/-- Evaluate a list of rational HPL terms. -/
@[expose] noncomputable def i12HSBadHplEval (ms : List I12HSBadHplTerm) (x : ℝ) : ℝ :=
  (ms.map (·.eval x)).sum

theorem i12HSBadHplEval_append (ms ns : List I12HSBadHplTerm) (x : ℝ) :
    i12HSBadHplEval (ms ++ ns) x = i12HSBadHplEval ms x + i12HSBadHplEval ns x := by
  simp [i12HSBadHplEval]

/-- Divide a term by the linear factor of an HPL letter. -/
@[expose] def I12HSBadHplTerm.divLetter (m : I12HSBadHplTerm) : Letter → I12HSBadHplTerm
  | zero => {m with xPower := m.xPower - 1}
  | one => {m with oneSubPower := m.oneSubPower - 1}
  | negOne => {m with oneAddPower := m.oneAddPower - 1}

private theorem I12HSBadHplTerm.divLetter_eval (m : I12HSBadHplTerm) (a : Letter)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (m.divLetter a).eval x = a.kernel x * m.eval x := by
  have hp := sub_pos.mpr hx.2
  have hq : 0 < 1 + x := by linarith [hx.1]
  cases a <;> simp only [I12HSBadHplTerm.divLetter, I12HSBadHplTerm.eval,
    I12HSBadHplTerm.constant, kernel_zero, kernel_one, kernel_negOne,
    zpow_sub₀ hx.1.ne', zpow_sub₀ hp.ne', zpow_sub₀ hq.ne', zpow_one] <;> ring

/-- Differentiate the rational factor and, for a nonempty word, the HPL. -/
@[expose] def I12HSBadHplTerm.derivative (m : I12HSBadHplTerm) : List I12HSBadHplTerm :=
  [({m with coeff := m.coeff * m.xPower}).divLetter zero,
   ({m with coeff := -(m.coeff * m.oneSubPower)}).divLetter one,
   ({m with coeff := m.coeff * m.oneAddPower}).divLetter negOne] ++
    match m.word with
    | [] => []
    | a :: w => [({m with word := w}).divLetter a]

/-- Differentiate a list of rational HPL terms termwise. -/
@[expose] def i12HSBadHplDeriv (ms : List I12HSBadHplTerm) : List I12HSBadHplTerm :=
  ms.flatMap I12HSBadHplTerm.derivative

private theorem i12HSBad_hpl_word_deriv (w : List Letter) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hpl w) (match w with | [] => 0 | a :: v => a.kernel x * hpl v x) x := by
  cases w with
  | nil =>
    have h : hpl [] = fun _ => (1 : ℝ) := funext hpl_nil
    rw [h]
    exact hasDerivAt_const _ _
  | cons a v => exact hasDerivAt_hpl_cons a v hx

private theorem I12HSBadHplTerm.hasDerivAt_eval (m : I12HSBadHplTerm) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt m.eval (i12HSBadHplEval m.derivative x) x := by
  have hp := sub_pos.mpr hx.2
  have hq : 0 < 1 + x := by linarith [hx.1]
  have d₀ := hasDerivAt_zpow m.xPower x (Or.inl hx.1.ne')
  have d₁ := (hasDerivAt_zpow m.oneSubPower (1 - x) (Or.inl hp.ne')).comp x
    ((hasDerivAt_id' x).const_sub 1)
  have d₂ := (hasDerivAt_zpow m.oneAddPower (1 + x) (Or.inl hq.ne')).comp x
    ((hasDerivAt_id' x).const_add 1)
  have h := ((((d₀.mul d₁).mul d₂).const_mul m.constant).mul (i12HSBad_hpl_word_deriv m.word hx))
  apply h.congr_deriv
  rcases hw : m.word with _ | ⟨a, w⟩
  · simp [Function.comp_apply, Pi.mul_apply, i12HSBadHplEval,
      I12HSBadHplTerm.derivative, I12HSBadHplTerm.divLetter, I12HSBadHplTerm.eval,
      I12HSBadHplTerm.constant, hw]
    ring
  · cases a <;> simp [Function.comp_apply, Pi.mul_apply, i12HSBadHplEval,
      I12HSBadHplTerm.derivative, I12HSBadHplTerm.divLetter, I12HSBadHplTerm.eval,
      I12HSBadHplTerm.constant, hw, zpow_sub₀ hx.1.ne', zpow_sub₀ hp.ne', zpow_sub₀ hq.ne'] <;> ring

/-- The derivative data is correct at every interior scale. -/
theorem hasDerivAt_i12HSBadHplEval (ms : List I12HSBadHplTerm) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadHplEval ms) (i12HSBadHplEval (i12HSBadHplDeriv ms) x) x := by
  induction ms with
  | nil => exact hasDerivAt_const _ _
  | cons m ms ih =>
    have he : i12HSBadHplEval (m :: ms) = fun t => m.eval t + i12HSBadHplEval ms t := rfl
    rw [he, i12HSBadHplDeriv, List.flatMap_cons, i12HSBadHplEval_append]
    exact (m.hasDerivAt_eval hx).add ih

end QED.ThreeLoopD
