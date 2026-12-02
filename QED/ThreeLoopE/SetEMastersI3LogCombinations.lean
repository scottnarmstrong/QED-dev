/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3LogProductPrimitive
public import QED.ThreeLoopE.SetEMastersI3ElectronGroups

/-!
# Finite combinations of affine logarithms

A logarithmic coefficient consists of a constant and a finite list of
affine logarithms. An outer logarithm and one linear pole are integrated
term by term with the elementary dilogarithm and trilogarithm primitives.
-/

public section

open Real Set QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The seven affine factors used in the third electron integration. -/
inductive I3eElectronLetter
  | zero | plusQ | minusP | mass | left | right | plusE

/-- The additive constants of the seven factors f+offset. -/
@[expose] noncomputable def i3eElectronOffset (x e : ℝ) : I3eElectronLetter → ℝ
  | .zero => 0
  | .plusQ => (x * (1 - x)) * e / (x * (1 - x) + e)
  | .minusP => -(x * (1 - x) / e)
  | .mass => x * (1 - x)
  | .left => x
  | .right => 1 - x
  | .plusE => 1 + e

/-- The alphabet factors are nonzero away from the single positive pole. -/
theorem i3eElectronFactor_ne_zero {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) (k : I3eElectronLetter) :
    f + i3eElectronOffset x e k ≠ 0 := by
  have hc : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hx₀ : 0 < x := hx.1
  have hy₀ : 0 < 1 - x := sub_pos.mpr hx.2
  cases k
  · simpa only [i3eElectronOffset, add_zero] using hf.ne'
  · unfold i3eElectronOffset; positivity
  · change f - x * (1 - x) / e ≠ 0
    intro h
    exact hne.symm (sub_eq_zero.mp (by rw [i3e_gap_factor he.ne', h, mul_zero]))
  · unfold i3eElectronOffset; positivity
  · unfold i3eElectronOffset; positivity
  · unfold i3eElectronOffset; positivity
  · unfold i3eElectronOffset; positivity

/-- A constant plus a linear combination of logs of electron factors. -/
structure I3eElectronLogExpr where
  constant : ℝ
  terms : List (ℝ × I3eElectronLetter)

namespace I3eElectronLogExpr

/-- The value of a logarithmic expression at the third electron parameter. -/
@[expose] noncomputable def value (E : I3eElectronLogExpr) (x e f : ℝ) : ℝ :=
  E.constant + (E.terms.map fun t => t.1 * log (f + i3eElectronOffset x e t.2)).sum

/-- Addition of logarithmic expressions. -/
@[expose] def add (E F : I3eElectronLogExpr) : I3eElectronLogExpr :=
  ⟨E.constant + F.constant, E.terms ++ F.terms⟩

/-- Scalar multiplication of a logarithmic expression. -/
@[expose] def scale (r : ℝ) (E : I3eElectronLogExpr) : I3eElectronLogExpr :=
  ⟨r * E.constant, E.terms.map fun t => (r * t.1, t.2)⟩

/-- Addition evaluates pointwise. -/
theorem value_add (E F : I3eElectronLogExpr) (x e f : ℝ) :
    (E.add F).value x e f = E.value x e f + F.value x e f := by
  simp only [add, value, List.map_append, List.sum_append]
  ring

/-- Scaling evaluates pointwise. -/
theorem value_scale (r : ℝ) (E : I3eElectronLogExpr) (x e f : ℝ) :
    (E.scale r).value x e f = r * E.value x e f := by
  simp only [scale, value, List.map_map, Function.comp_def, mul_assoc,
    List.sum_map_mul_left, mul_add]

/-- Primitive after multiplying by an outer logarithm and dividing by one letter. -/
@[expose] noncomputable def primitive (E : I3eElectronLogExpr) (x e : ℝ)
    (outer pole : I3eElectronLetter) (f : ℝ) : ℝ :=
  let a := i3eElectronOffset x e outer
  let r := i3eElectronOffset x e pole
  E.constant * i3eAffineLogPrim a r f +
    (E.terms.map fun t =>
      t.1 * i3eAffineLogProductPrim a (i3eElectronOffset x e t.2) r f).sum

/-- The primitive of a logarithmic expression times an outer log over one pole. -/
theorem hasDerivAt_primitive {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e)
    (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) (E : I3eElectronLogExpr)
    (outer pole : I3eElectronLetter) :
    HasDerivAt (E.primitive x e outer pole)
      (log (f + i3eElectronOffset x e outer) * E.value x e f /
        (f + i3eElectronOffset x e pole)) f := by
  let a := i3eElectronOffset x e outer
  let r := i3eElectronOffset x e pole
  have hNZ := i3eElectronFactor_ne_zero hx he hf hne
  have hSum (ts : List (ℝ × I3eElectronLetter)) :
      HasDerivAt (fun y => (ts.map fun t =>
        t.1 * i3eAffineLogProductPrim a (i3eElectronOffset x e t.2) r y).sum)
        (log (f + a) * (ts.map fun t => t.1 * log (f + i3eElectronOffset x e t.2)).sum /
          (f + r)) f := by
    induction ts with
    | nil =>
        simpa only [List.map_nil, List.sum_nil, mul_zero, zero_div] using hasDerivAt_const f (0 : ℝ)
    | cons t ts ih =>
        have ht := (hasDerivAt_i3eAffineLogProductPrim (hNZ outer) (hNZ t.2)
          (hNZ pole)).const_mul t.1
        refine (ht.add ih).congr_deriv ?_
        simp only [List.map_cons, List.sum_cons]
        ring
  have h0 := (hasDerivAt_i3eAffineLogPrim (hNZ outer) (hNZ pole)).const_mul E.constant
  refine (h0.add (hSum E.terms)).congr_deriv ?_
  unfold value
  ring

end I3eElectronLogExpr

/-- Evaluation of a finite table of logarithmic coefficients over simple poles. -/
@[expose] noncomputable def i3eElectronLogRate
    (table : List (I3eElectronLetter × I3eElectronLogExpr)) (x e f : ℝ) : ℝ :=
  (table.map fun t => t.2.value x e f / (f + i3eElectronOffset x e t.1)).sum

/-- Primitive of the table times an outer logarithm. -/
@[expose] noncomputable def i3eElectronLogRatePrim
    (table : List (I3eElectronLetter × I3eElectronLogExpr)) (x e : ℝ)
    (outer : I3eElectronLetter) (f : ℝ) : ℝ :=
  (table.map fun t => t.2.primitive x e outer t.1 f).sum

/-- Differentiation of the finite sum of logarithmic primitives. -/
theorem hasDerivAt_i3eElectronLogRatePrim {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (hne : x * (1 - x) ≠ e * f)
    (table : List (I3eElectronLetter × I3eElectronLogExpr)) (outer : I3eElectronLetter) :
    HasDerivAt (i3eElectronLogRatePrim table x e outer)
      (log (f + i3eElectronOffset x e outer) * i3eElectronLogRate table x e f) f := by
  induction table with
  | nil =>
      simp only [i3eElectronLogRate, List.map_nil, List.sum_nil, mul_zero]
      exact hasDerivAt_const _ _
  | cons t ts ih =>
      have ht := I3eElectronLogExpr.hasDerivAt_primitive hx he hf hne t.2 outer t.1
      refine (ht.add ih).congr_deriv ?_
      simp only [i3eElectronLogRate, List.map_cons, List.sum_cons]
      ring

end QED.ThreeLoopE
