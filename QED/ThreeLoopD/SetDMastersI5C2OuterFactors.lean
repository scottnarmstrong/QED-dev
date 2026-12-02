/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterWords
import QED.ThreeLoopD.SetDMastersI5C2MPLLogs
import QED.ThreeLoopD.SetDMastersI5C2MPLLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Factorization of outer logarithm arguments

The triangle expressions use products and quotients of nine positive
factors. Each logarithm has one constant and a finite sum of
singleton seven-pole words.
-/

public section

open Set Real

namespace QED.ThreeLoopD

/-- Positive factors in the arguments of the outer logarithms. -/
inductive I5C2OuterFactor
  | p | y | oneAddP | v | oneSubV | n | d | b | ell
  deriving DecidableEq

namespace I5C2OuterFactor

/-- Evaluate a factor at a point of the open unit square. -/
@[expose] def value (s v : ℝ) : I5C2OuterFactor → ℝ
  | .p => s ^ 2
  | .y => 1 - s ^ 2
  | .oneAddP => 1 + s ^ 2
  | .v => v
  | .oneSubV => 1 - v
  | .n => 1 - s ^ 2 + s ^ 2 * v
  | .d => 1 - v + s ^ 2 * v
  | .b => 1 + s ^ 2 * v
  | .ell => 1 + s ^ 2 * v ^ 2

/-- The constant term of the factor's logarithm in the outer variable. -/
@[expose] noncomputable def logConstant (s : ℝ) : I5C2OuterFactor → ℂ
  | .p => (log (s ^ 2) : ℂ)
  | .y | .n => (log (1 - s ^ 2) : ℂ)
  | .oneAddP => (log (1 + s ^ 2) : ℂ)
  | _ => 0

/-- The singleton letters in a factor's logarithm, each of weight one. -/
@[expose] def logLetters : I5C2OuterFactor → List I5C2Pole
  | .p | .y | .oneAddP => []
  | .v => [.zero]
  | .oneSubV => [.one]
  | .n => [.negSubInv]
  | .d => [.aboveOne]
  | .b => [.negInv]
  | .ell => [.posImag, .negImag]

theorem value_pos {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterFactor) : 0 < value s v a := by
  have hs0 := hs.1
  have hv0 := hv.1
  have hy : 0 < 1 - s ^ 2 := by nlinarith [hs.2]
  have hw : 0 < 1 - v := sub_pos.mpr hv.2
  cases a <;> simp only [value] <;> positivity

private theorem log_value {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (a : I5C2OuterFactor) :
    (log (value s v a) : ℂ) = logConstant s a +
      ((logLetters a).map fun k => I5C2Pole.iterated s [k] v).sum := by
  have hy : 0 < 1 - s ^ 2 := value_pos hs hv .y
  have hn : 0 < 1 - s ^ 2 + s ^ 2 * v := value_pos hs hv .n
  cases a with
  | p | y | oneAddP => simp [value, logConstant, logLetters]
  | v => simp [value, logConstant, logLetters, I5C2Pole.iterated_zero_log]
  | oneSubV => simp [value, logConstant, logLetters, I5C2Pole.iterated_one_singleton hs hv]
  | n =>
    simp only [value, logConstant, logLetters, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, I5C2Pole.iterated_negSubInv_log hs hv]
    have he : 1 - s ^ 2 + s ^ 2 * v = (1 - s ^ 2) * (1 + s ^ 2 * v / (1 - s ^ 2)) := by
      field_simp [hy.ne']
    have hp : 1 + s ^ 2 * v / (1 - s ^ 2) ≠ 0 := by
      intro h
      rw [he, h, mul_zero] at hn
      exact (lt_irrefl _ hn)
    rw [he, log_mul hy.ne' hp, Complex.ofReal_add]
  | d =>
    simp only [value, logConstant, logLetters, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, zero_add, I5C2Pole.iterated_aboveOne_log hs hv]
    congr 2
    ring
  | b => simp [value, logConstant, logLetters, I5C2Pole.iterated_negInv_log hs hv]
  | ell => simpa [value, logConstant, logLetters] using (I5C2Pole.iterated_imagPair_log hs hv).symm

/-- The product represented by the signed factor exponents. -/
@[expose] noncomputable def factorProduct (s v : ℝ) : List (I5C2OuterFactor × ℤ) → ℝ
  | [] => 1
  | (f, e) :: rest => (value s v f) ^ e * factorProduct s v rest

theorem factorProduct_pos {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (u : List (I5C2OuterFactor × ℤ)) : 0 < factorProduct s v u := by
  induction u with
  | nil => exact zero_lt_one
  | cons a u ih =>
    rcases a with ⟨f,e⟩
    exact mul_pos (zpow_pos (value_pos hs hv f) e) ih

/-- Constant part of the logarithm of a factored argument. -/
@[expose] noncomputable def factorLogConstant (s : ℝ) : List (I5C2OuterFactor × ℤ) → ℂ
  | [] => 0
  | (f, e) :: rest => (e : ℂ) * logConstant s f + factorLogConstant s rest

/-- The weights of the singleton pole words for a factored argument. -/
@[expose] def factorLogWeights : List (I5C2OuterFactor × ℤ) → List (ℂ × I5C2Pole)
  | [] => []
  | (f, e) :: rest => (logLetters f).map (fun k => ((e : ℂ), k)) ++ factorLogWeights rest

theorem log_factorProduct {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (u : List (I5C2OuterFactor × ℤ)) :
    (log (factorProduct s v u) : ℂ) =
      I5C2Pole.evalDeletions s
        ((factorLogConstant s u, []) :: (factorLogWeights u).map (fun k => (k.1, [k.2]))) v := by
  induction u with
  | nil => simp [factorProduct, factorLogConstant, factorLogWeights,
      I5C2Pole.evalDeletions, I5C2Pole.iterated_nil]
  | cons a u ih =>
    rcases a with ⟨f,e⟩
    simp only [factorProduct, factorLogConstant, factorLogWeights]
    rw [log_mul (zpow_pos (value_pos hs hv f) e).ne' (factorProduct_pos hs hv u).ne',
      log_zpow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, log_value hs hv, ih]
    simp only [List.map_append, I5C2Pole.evalDeletions, List.map_cons, List.sum_cons,
      I5C2Pole.iterated_nil, mul_one, List.sum_append, List.map_map, Function.comp_def]
    have he (W : List I5C2Pole) :
        (W.map fun k => (e : ℂ) * I5C2Pole.iterated s [k] v).sum =
          (e : ℂ) * (W.map fun k => I5C2Pole.iterated s [k] v).sum := by
      induction W with
      | nil => simp
      | cons k W ihW => simp only [List.map_cons, List.sum_cons, ihW, mul_add]
    rw [he]
    ring

end I5C2OuterFactor

end QED.ThreeLoopD
