/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite parts on the half-line, and decompositions for the swap rule: definitions

All integrals are taken against `dx / x` on `(0, ∞)`, which is the measure `dlogMeasure`.

* `HasFP f c`: after subtraction of a polynomial in `log x` on `(0, 1)` and of another one on
  `[1, ∞)`, the function `f` is integrable, and the integral of the difference is `c`. The two
  polynomials and the value `c` are determined by `f` (`logTailR_eq_zero` and `HasFP.unique` in
  `FinitePartLog`).
* `FPable f`: such a `c` exists. This is the class "E + L¹".
* `FP f`: the value `c`. It has a meaning only for `FPable f`.
* `ClassE f`: logarithmic polynomials at `0` and at `∞`, up to a power of `x`.
* `HasIterFP F A`: the finite part in `x`, first, then in `y`, exists and equals `A`.
* `SwapDecomp m F h`: the decomposition of `F` that is the hypothesis of the swap rule.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real

namespace QED.Polylog

/-- The measure `dx / x` on `(0, ∞)`. -/
noncomputable def dlogMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal x⁻¹

/-- The function equal to `P (log x)` for `x < 1` and to `Q (log x)` for `x ≥ 1`. -/
noncomputable def logTail (P Q : ℝ[X]) (x : ℝ) : ℝ :=
  if x < 1 then P.eval (log x) else Q.eval (log x)

/-- `c` is the finite part of `∫ f dx / x` over `(0, ∞)`. -/
def HasFP (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ P Q : ℝ[X], Integrable (fun x => f x - logTail P Q x) dlogMeasure ∧
    ∫ x, (f x - logTail P Q x) ∂dlogMeasure = c

/-- The functions with a finite part: a logarithmic polynomial near `0`, another one near `∞`,
and an integrable remainder. -/
def FPable (f : ℝ → ℝ) : Prop := ∃ c, HasFP f c

open Classical in
/-- The finite part of `f`, for `f` with `FPable f`. -/
noncomputable def FP (f : ℝ → ℝ) : ℝ := if h : FPable f then h.choose else 0

/-- Class E: expansions in powers of `log x` at `0` and at `∞` with an error of power size.
Only the values of `f` on `(0, ∞)` matter. The two bounds imply local boundedness. -/
def ClassE (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f dlogMeasure ∧ ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∃ P Q : ℝ[X],
    (∀ x, 0 < x → x ≤ 1 → |f x - P.eval (log x)| ≤ C * x ^ η) ∧
    ∀ x, 1 ≤ x → |f x - Q.eval (log x)| ≤ C * x ^ (-η)

/-- `A` is the iterated finite part of `F`, in the first variable first: almost every section
`x ↦ F x y` has a finite part, and the finite part of these values, as a function of `y`,
is `A`. -/
def HasIterFP (F : ℝ → ℝ → ℝ) (A : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, (∀ᵐ y ∂dlogMeasure, HasFP (fun x => F x y) (G y)) ∧ HasFP G A

/-- The corner term `1_{y < 1} (log y)ᵏ h (x / y)`. -/
noncomputable def cornerTerm (k : ℕ) (h : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if y < 1 then log y ^ k * h (x / y) else 0

/-- The hypothesis of the swap rule. On `(0, ∞)²` the function `F` is a finite sum of products
`a x * b y` with factors that have finite parts, plus the corner terms with profiles
`h 0, …, h m` in class E, plus a function integrable for `dx dy / (x y)`. -/
def SwapDecomp (m : ℕ) (F : ℝ → ℝ → ℝ) (h : ℕ → ℝ → ℝ) : Prop :=
  (∀ k, ClassE (h k)) ∧ ∃ (L : List ((ℝ → ℝ) × (ℝ → ℝ))) (R : ℝ → ℝ → ℝ),
    (∀ p ∈ L, FPable p.1 ∧ FPable p.2) ∧
    Integrable (Function.uncurry R) (dlogMeasure.prod dlogMeasure) ∧
    ∀ x, 0 < x → ∀ y, 0 < y → F x y = (L.map fun p => p.1 x * p.2 y).sum +
      ∑ k ∈ Finset.range (m + 1), cornerTerm k (h k) x y + R x y

end QED.Polylog
