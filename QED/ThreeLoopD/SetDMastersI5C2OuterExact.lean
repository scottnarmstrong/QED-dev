/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterWords
public import QED.Polylog.DilogPM
import Mathlib.Data.List.Basic

/-!
# Rational outer word expressions

Scalar coefficients use monomials in the functions of the radial
parameter and the constant periods. Both the coefficient algebra and
the outer shuffle are evaluated by specialization.
-/

public section

open Set Real QED.Polylog
open QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- Scalar functions occurring in the outer words. -/
inductive I5C2OuterScalar
  | logP | logY | logOneAddP | negLi2P | logTwo | zetaTwo | zetaThree | residueRatio
  deriving DecidableEq, BEq

namespace I5C2OuterScalar

/-- Specialize an outer scalar at the radial parameter. -/
@[expose] noncomputable def value (s : ℝ) : I5C2OuterScalar → ℂ
  | .logP => (log (s ^ 2) : ℂ)
  | .logY => (log (1 - s ^ 2) : ℂ)
  | .logOneAddP => (log (1 + s ^ 2) : ℂ)
  | .negLi2P => (Li₂ (-s ^ 2) : ℂ)
  | .logTwo => (log 2 : ℂ)
  | .zetaTwo => ((π ^ 2 / 6 : ℝ) : ℂ)
  | .zetaThree => (zeta3 : ℂ)
  | .residueRatio => (((1 - s ^ 2) / (1 + s ^ 2) : ℝ) : ℂ)

end I5C2OuterScalar

/-- A rational multiple of a scalar monomial times an outer word. -/
abbrev I5C2OuterTerm := ℚ × List I5C2OuterScalar × List I5C2Pole

namespace I5C2OuterTerm

/-- Specialize a rational coefficient and its scalar factors. -/
@[expose] noncomputable def coefficient (s : ℝ) (p : I5C2OuterTerm) : ℂ :=
  (p.1 : ℂ) * (p.2.1.map (I5C2OuterScalar.value s)).prod

/-- Extend specialization to an outer word with symbolic coefficients. -/
@[expose] noncomputable def specialize (s : ℝ) (L : List I5C2OuterTerm) :
    List (ℂ × List I5C2Pole) :=
  L.map fun p => (coefficient s p, p.2.2)

/-- Evaluate a symbolic word sum. -/
@[expose] noncomputable def eval (s v : ℝ) (L : List I5C2OuterTerm) : ℂ :=
  I5C2Pole.evalDeletions s (specialize s L) v

/-- The constant term with scalar monomial and rational weight. -/
@[expose] def const (c : ℚ) (m : List I5C2OuterScalar) : List I5C2OuterTerm :=
  [(c, m, [])]

/-- Multiply each weight by a rational constant. -/
@[expose] def scale (c : ℚ) (L : List I5C2OuterTerm) : List I5C2OuterTerm :=
  L.map fun p => (c * p.1, p.2)

/-- Multiply two outer expressions by shuffle. -/
@[expose] def mul (L M : List I5C2OuterTerm) : List I5C2OuterTerm :=
  L.flatMap fun p => M.flatMap fun q =>
    (shuffle p.2.2 q.2.2).map fun w => (p.1 * q.1, p.2.1 ++ q.2.1, w)

/-- Prepend weighted letters with scalar monomials to all outer terms. -/
@[expose] def prepend (K : List (ℚ × List I5C2OuterScalar × I5C2Pole))
    (L : List I5C2OuterTerm) : List I5C2OuterTerm :=
  K.flatMap fun k => L.map fun p => (k.1 * p.1, k.2.1 ++ p.2.1, k.2.2 :: p.2.2)

/-- Specialize the coefficients of a weighted letter list. -/
@[expose] noncomputable def specializeLetters (s : ℝ)
    (K : List (ℚ × List I5C2OuterScalar × I5C2Pole)) : List (ℂ × I5C2Pole) :=
  K.map fun k => (coefficient s (k.1, k.2.1, []), k.2.2)

private theorem coefficient_product (s : ℝ) (p q : I5C2OuterTerm) (w : List I5C2Pole) :
    coefficient s (p.1 * q.1, p.2.1 ++ q.2.1, w) = coefficient s p * coefficient s q := by
  simp only [coefficient, Rat.cast_mul, List.map_append, List.prod_append]
  ring

theorem specialize_mul (s : ℝ) (L M : List I5C2OuterTerm) :
    specialize s (mul L M) = I5C2Pole.wordProduct (specialize s L) (specialize s M) := by
  simp only [specialize, mul, I5C2Pole.wordProduct, List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  apply List.flatMap_congr
  intro q _
  simp only [List.map_map, Function.comp_def, coefficient_product]

theorem specialize_prefix (s : ℝ)
    (K : List (ℚ × List I5C2OuterScalar × I5C2Pole)) (L : List I5C2OuterTerm) :
    specialize s (prepend K L) =
      I5C2Pole.prependWeights (specializeLetters s K) (specialize s L) := by
  simp only [specialize, prepend, specializeLetters, I5C2Pole.prependWeights, List.map_flatMap,
    List.flatMap_map]
  apply List.flatMap_congr
  intro k _
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p _
  exact Prod.ext (coefficient_product s (k.1, k.2.1, []) p _) rfl

theorem specialize_scale (s : ℝ) (c : ℚ) (L : List I5C2OuterTerm) :
    specialize s (scale c L) =
      (specialize s L).map (fun p => ((c : ℂ) * p.1, p.2)) := by
  simp only [specialize, scale, List.map_map, Function.comp_def, coefficient,
    Rat.cast_mul, mul_assoc]

theorem eval_scale (s v : ℝ) (c : ℚ) (L : List I5C2OuterTerm) :
    eval s v (scale c L) = (c : ℂ) * eval s v L := by
  rw [eval, specialize_scale, I5C2Pole.evalDeletions_scale]
  rfl

theorem eval_const (s v : ℝ) (c : ℚ) (m : List I5C2OuterScalar) :
    eval s v (const c m) = (c : ℂ) * (m.map (I5C2OuterScalar.value s)).prod := by
  simp [eval, const, specialize, coefficient, I5C2Pole.evalDeletions, I5C2Pole.iterated_nil]

theorem eval_append (s v : ℝ) (L M : List I5C2OuterTerm) :
    eval s v (L ++ M) = eval s v L + eval s v M := by
  simp only [eval, specialize, List.map_append, I5C2Pole.evalDeletions_append]

theorem eval_mul {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (L M : List I5C2OuterTerm) :
    eval s v (mul L M) = eval s v L * eval s v M := by
  rw [eval, specialize_mul, I5C2Pole.evalDeletions_mul hs hv]
  rfl

theorem hasDerivAt_eval_prefix {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (K : List (ℚ × List I5C2OuterScalar × I5C2Pole)) (L : List I5C2OuterTerm) :
    HasDerivAt (fun x => eval s x (prepend K L))
      (I5C2Pole.evalKernelWeights s (specializeLetters s K) v * eval s v L) v := by
  simp only [eval, specialize_prefix]
  exact I5C2Pole.hasDerivAt_evalDeletions_prepend hs hv _ _

end I5C2OuterTerm

end QED.ThreeLoopD
