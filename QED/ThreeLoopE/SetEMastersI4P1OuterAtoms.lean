/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterAlphabet

/-!
# Set (e), master I₄: integrating the linear partial fractions

An individual term pairs a constant, an affine logarithm, a product of
two affine logarithms, or a dilogarithm with a monomial or simple pole.
Linearity gives the primitive of a finite sum of such terms.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- The possible roots of the affine factors in the reciprocal coordinate. -/
inductive I4OuterRoot
  | zero | left | right | one | prod

/-- Evaluate a root at a fixed ray. -/
def I4OuterRoot.value (z : ℝ) : I4OuterRoot → ℝ
  | .zero => 0
  | .left => z
  | .right => 1 - z
  | .one => 1
  | .prod => z * (1 - z)

/-- The rational weights in the polynomial and simple-pole decomposition. -/
inductive I4OuterWeight
  | poly (linear : Bool)
  | pole (r : I4OuterRoot)

/-- The transcendental factors in the linear scale value. -/
inductive I4OuterAtom
  | unit
  | log (r : I4OuterRoot)
  | logProduct (r s : I4OuterRoot)
  | dilog (a : I4OuterArg)

/-- Evaluate a rational weight on a ray. -/
noncomputable def I4OuterWeight.value (z t : ℝ) : I4OuterWeight → ℝ
  | .poly n => i4OuterPolyWeight n t
  | .pole r => (t - r.value z)⁻¹

/-- Evaluate a transcendental factor on a ray. -/
noncomputable def I4OuterAtom.value (z t : ℝ) : I4OuterAtom → ℝ
  | .unit => 1
  | .log r => Real.log (t - r.value z)
  | .logProduct r s => Real.log (t - r.value z) * Real.log (t - s.value z)
  | .dilog a => i4RealDilog (i4OuterArgument a z t)

/-- The primitive of a weighted transcendental factor. -/
noncomputable def i4OuterAtomPrim (w : I4OuterWeight) (a : I4OuterAtom) (z t : ℝ) : ℝ :=
  match w, a with
  | .poly n, .unit => i4OuterPolyPrim n t
  | .poly n, .log r => i4OuterLogPolyPrim n (r.value z) t
  | .poly n, .logProduct r s => i4OuterLogProductPolyPrim n (r.value z) (s.value z) t
  | .poly n, .dilog a =>
    i4OuterDilogPolyPrim n (i4OuterArgument a z) (log (i4OuterCompData a z).1)
      (i4OuterFactorPowers (i4OuterArgData a z).2)
      (i4OuterFactorPowers (i4OuterCompData a z).2) t
  | .pole e, .unit => log (t - e.value z)
  | .pole e, .log r => i4OuterLogPolePrim (r.value z) (e.value z) t
  | .pole e, .logProduct r s => i4OuterLogProductPrim (r.value z) (s.value z) (e.value z) t
  | .pole e, .dilog a =>
    i4OuterDilogPrim (i4OuterArgument a z) (log (i4OuterCompData a z).1)
      (i4OuterFactorPowers (i4OuterArgData a z).2)
      (i4OuterFactorPowers (i4OuterCompData a z).2) (e.value z) t

private theorem i4_deriv_outer_atom (w : I4OuterWeight) (a : I4OuterAtom)
    {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : ∀ a : I4OuterRoot, p ≠ a.value z) :
    HasDerivAt (fun t => i4OuterAtomPrim w a z t) (w.value z p * a.value z p) p := by
  have hD (a : I4OuterArg) := i4_outer_argument_calculus a (hp .zero) (hp .one) hz.1.ne'
    (sub_pos.mpr hz.2).ne' (hp .left) (hp .right) (hp .prod)
  cases w with
  | poly n =>
    cases a with
    | unit =>
      cases n
      · simpa [I4OuterWeight.value, I4OuterAtom.value, i4OuterAtomPrim, i4OuterPolyPrim,
          i4OuterPolyWeight] using hasDerivAt_id' p
      · have h := ((hasDerivAt_id' p).pow 2).div_const 2
        simpa [I4OuterWeight.value, I4OuterAtom.value, i4OuterAtomPrim, i4OuterPolyPrim,
          i4OuterPolyWeight] using h
    | log r => exact i4_hasDerivAt_outer_log_poly n (hp r)
    | logProduct r s =>
      exact (i4_hasDerivAt_outer_log_product_poly n (hp r) (hp s)).congr_deriv (by
        dsimp only [I4OuterWeight.value, I4OuterAtom.value]
        ring)
    | dilog a =>
      obtain ⟨hR, h0, h1, hu, hv, hL⟩ := hD a
      exact i4_hasDerivAt_outer_dilog_poly hR h0 h1 hu hv hL
  | pole e =>
    cases a with
    | unit =>
      have h := ((hasDerivAt_id' p).sub_const (e.value z)).log (sub_ne_zero.mpr (hp e))
      simpa only [I4OuterWeight.value, I4OuterAtom.value, mul_one, one_div,
        i4OuterAtomPrim] using h
    | log r =>
      simpa only [I4OuterWeight.value, I4OuterAtom.value, div_eq_mul_inv, mul_comm,
        i4OuterAtomPrim] using i4_hasDerivAt_outer_log_pole (hp r) (hp e)
    | logProduct r s =>
      refine (i4_hasDerivAt_outer_log_product (hp r) (hp s) (hp e)).congr_deriv ?_
      dsimp only [I4OuterWeight.value, I4OuterAtom.value]
      rw [div_eq_mul_inv, mul_comm]
    | dilog a =>
      obtain ⟨hR, h0, h1, hu, hv, hL⟩ := hD a
      have h := i4_hasDerivAt_outer_dilog_pole hR h0 h1 (hp e) hu hv hL
      simpa only [I4OuterWeight.value, I4OuterAtom.value, div_eq_mul_inv, mul_comm,
        i4OuterAtomPrim] using h

/-- Collect the weighted atoms, with coefficients constant in the reciprocal coordinate. -/
noncomputable def i4OuterTermsValue (ts : List (ℝ × I4OuterWeight × I4OuterAtom))
    (z t : ℝ) : ℝ :=
  (ts.map fun (c, w, a) => c * (w.value z t * a.value z t)).sum

/-- Linearly extend the atom primitives to a finite sum. -/
noncomputable def i4OuterTermsPrim (ts : List (ℝ × I4OuterWeight × I4OuterAtom))
    (z t : ℝ) : ℝ :=
  (ts.map fun (c, w, a) => c * i4OuterAtomPrim w a z t).sum

theorem i4_hasDerivAt_outer_terms (ts : List (ℝ × I4OuterWeight × I4OuterAtom))
    {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : ∀ a : I4OuterRoot, p ≠ a.value z) :
    HasDerivAt (i4OuterTermsPrim ts z) (i4OuterTermsValue ts z p) p := by
  induction ts with
  | nil => exact hasDerivAt_const p 0
  | cons x ts ih =>
    obtain ⟨c, w, a⟩ := x
    exact ((i4_deriv_outer_atom w a hz hp).const_mul c).add ih

end QED.ThreeLoopE

end
