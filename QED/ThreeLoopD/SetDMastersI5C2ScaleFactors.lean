/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2ScaleKernel
public import QED.ThreeLoopD.SetDMastersI5C2PoleDiff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Products of the radial factors

The logarithmic derivative of a product is the sum of its factor
derivatives with integer multiplicity. We use this for differences
between moving poles.
-/

public section

open Set Filter Topology Complex

namespace QED.ThreeLoopD

open I5C2ScaleLetter

/-- The factor product with signed multiplicities. -/
@[expose] noncomputable def scaleFactorProduct (terms : List (I5C2ScaleLetter × ℤ))
    (s : ℝ) : ℂ :=
  (terms.map fun p => p.1.factor s ^ p.2).prod

/-- The sum of logarithmic derivatives with signed multiplicities. -/
@[expose] noncomputable def scaleKernelSum (terms : List (I5C2ScaleLetter × ℤ))
    (s : ℝ) : ℂ :=
  (terms.map fun p => (p.2 : ℂ) * p.1.kernel s).sum

private theorem scale_hasDerivAt_factor (a : I5C2ScaleLetter) (s : ℝ) :
    HasDerivAt a.factor (a.slope s) s := by
  have h : HasDerivAt Complex.ofReal (1 : ℂ) s := by
    simpa only [id_eq, ofReal_one] using (hasDerivAt_id s).ofReal_comp
  have hq := h.fun_pow 2
  have hI := h.const_mul I
  cases a
  case zero => exact h
  case one => exact h.sub_const 1
  case negOne => exact h.add_const 1
  case posI => exact h.sub_const I
  case negI => exact h.add_const I
  case quadPos =>
    exact ((hq.fun_sub hI).sub_const 1).congr_deriv
      (by simp only [slope, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one])
  case quadNeg =>
    exact ((hq.fun_add hI).sub_const 1).congr_deriv
      (by simp only [slope, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one])

theorem hasDerivAt_scaleFactorProduct (terms : List (I5C2ScaleLetter × ℤ))
    {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (scaleFactorProduct terms)
      (scaleFactorProduct terms s * scaleKernelSum terms s) s := by
  induction terms with
  | nil =>
    change HasDerivAt (fun _ => 1) ((1 : ℂ) * 0) s
    rw [mul_zero]
    exact hasDerivAt_const s 1
  | cons p terms ih =>
    have hF := scale_hasDerivAt_factor p.1 s
    have hn := scaleFactor_ne_zero p.1 hs
    have hm := (hasDerivAt_zpow p.2 (p.1.factor s) (Or.inl hn)).comp s hF
    have h := hm.fun_mul ih
    refine h.congr_deriv ?_
    change (p.2 : ℂ) * p.1.factor s ^ (p.2 - 1) * p.1.slope s * scaleFactorProduct terms s +
      p.1.factor s ^ p.2 * (scaleFactorProduct terms s * scaleKernelSum terms s) =
      (p.1.factor s ^ p.2 * scaleFactorProduct terms s) *
        ((p.2 : ℂ) * (p.1.slope s / p.1.factor s) + scaleKernelSum terms s)
    rw [zpow_sub₀ hn, zpow_one]
    ring

/-- A verified factorization of a pole difference gives its logarithmic derivative. -/
theorem i5C2Pole.edge_eq_scaleKernelSum_of_factorization {a b : I5C2Pole}
    {s : ℝ} (hs : s ∈ Ioo 0 1) (hab : a ≠ b)
    (terms : List (I5C2ScaleLetter × ℤ)) (C : ℂ)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1,
      a.position t - b.position t = C * scaleFactorProduct terms t) :
    I5C2Pole.edge s a b = scaleKernelSum terms s := by
  have hd := ((hasDerivAt_scaleFactorProduct terms hs).const_mul C).congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using hf t ht)
  have he := ((I5C2Pole.hasDerivAt_position hs a).fun_sub
    (I5C2Pole.hasDerivAt_position hs b)).unique hd
  have hn : I5C2Pole.position s a - I5C2Pole.position s b ≠ 0 :=
    sub_ne_zero.mpr ((I5C2Pole.position_injective hs).ne hab)
  unfold I5C2Pole.edge
  rw [div_eq_iff hn, he, hf s hs]
  ring

end QED.ThreeLoopD
