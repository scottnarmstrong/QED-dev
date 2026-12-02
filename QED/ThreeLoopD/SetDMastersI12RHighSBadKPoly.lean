/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKHpl

/-!
# Set (d), master I₁₂: finite Taylor polynomials of the scale system

Truncating the HPL recursion yields a polynomial pair whose derivative
is the regulator times the previous truncation. Both endpoint values
agree with the original normalized system.
-/

public section

open Set Filter Complex
open scoped Topology

namespace QED.ThreeLoopD

/-- Truncation of the central component below order (n). -/
@[expose] noncomputable def i12HSBadKFPoly (n : ℕ) (ε : ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, ε ^ j * (i12HSBadKFCoeff j x : ℂ)

/-- Truncation of the second component below order (n). -/
@[expose] noncomputable def i12HSBadKSPoly (n : ℕ) (ε : ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, ε ^ j * (i12HSBadKSCoeff j x : ℂ)

theorem i12HSBadKFPoly_succ (n : ℕ) (ε : ℂ) (x : ℝ) :
    i12HSBadKFPoly (n + 1) ε x = i12HSBadKFPoly n ε x + ε ^ n * (i12HSBadKFCoeff n x : ℂ) :=
  Finset.sum_range_succ _ _

theorem i12HSBadKSPoly_succ (n : ℕ) (ε : ℂ) (x : ℝ) :
    i12HSBadKSPoly (n + 1) ε x = i12HSBadKSPoly n ε x + ε ^ n * (i12HSBadKSCoeff n x : ℂ) :=
  Finset.sum_range_succ _ _

theorem i12HSBadKFPoly_zero (ε : ℂ) (x : ℝ) : i12HSBadKFPoly 0 ε x = 0 := rfl

theorem i12HSBadKSPoly_zero (ε : ℂ) (x : ℝ) : i12HSBadKSPoly 0 ε x = 0 := rfl

private theorem i12HSBad_K_ofReal_deriv {f : ℝ → ℝ} {a x : ℝ} (h : HasDerivAt f a x) :
    HasDerivAt (fun z : ℝ => (f z : ℂ)) (a : ℂ) x := by
  have hc : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 (f x) := Complex.ofRealCLM.hasDerivAt
  simpa only [real_smul, mul_one, Function.comp_def] using hc.scomp x h

theorem hasDerivAt_i12HSBadKFPoly (ε : ℂ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKFPoly (n + 1) ε)
      (ε * (i12HSBadKSPoly n ε x + 6 * (x : ℂ) * i12HSBadKFPoly n ε x) /
        (i12HSBadKUnit x : ℂ)) x := by
  induction n with
  | zero =>
    have he : i12HSBadKFPoly 1 ε = fun _ => 1 := by
      funext y
      simp only [i12HSBadKFPoly_succ, i12HSBadKFPoly_zero, i12HSBadKFCoeff_zero, pow_zero,
        ofReal_one, one_mul, zero_add]
    rw [he, i12HSBadKSPoly_zero, i12HSBadKFPoly_zero, mul_zero, add_zero, mul_zero, zero_div]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have h := (i12HSBad_K_ofReal_deriv (hasDerivAt_i12HSBadKFCoeff_succ n hx)).const_mul
      (ε ^ (n + 1))
    have he : i12HSBadKFPoly (n + 1 + 1) ε = fun y =>
        i12HSBadKFPoly (n + 1) ε y + ε ^ (n + 1) * (i12HSBadKFCoeff (n + 1) y : ℂ) :=
      funext (i12HSBadKFPoly_succ (n + 1) ε)
    rw [he]
    refine (ih.add h).congr_deriv ?_
    simp only [i12HSBadKFPoly_succ n, i12HSBadKSPoly_succ n, ofReal_div, ofReal_add, ofReal_mul,
      ofReal_ofNat, pow_succ]
    ring

theorem hasDerivAt_i12HSBadKSPoly (ε : ℂ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKSPoly (n + 1) ε)
      (-4 / (x : ℂ) *
        (ε * (i12HSBadKSPoly n ε x + 6 * (x : ℂ) * i12HSBadKFPoly n ε x) /
          (i12HSBadKUnit x : ℂ))) x := by
  induction n with
  | zero =>
    have he : i12HSBadKSPoly 1 ε = fun _ => 0 := by
      funext y
      simp only [i12HSBadKSPoly_succ, i12HSBadKSPoly_zero, i12HSBadKSCoeff_zero, ofReal_zero,
        mul_zero, add_zero]
    rw [he, i12HSBadKSPoly_zero, i12HSBadKFPoly_zero, mul_zero, add_zero, mul_zero, zero_div,
      mul_zero]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have h := (i12HSBad_K_ofReal_deriv (hasDerivAt_i12HSBadKSCoeff_succ n hx)).const_mul
      (ε ^ (n + 1))
    have he : i12HSBadKSPoly (n + 1 + 1) ε = fun y =>
        i12HSBadKSPoly (n + 1) ε y + ε ^ (n + 1) * (i12HSBadKSCoeff (n + 1) y : ℂ) :=
      funext (i12HSBadKSPoly_succ (n + 1) ε)
    rw [he]
    refine (ih.add h).congr_deriv ?_
    simp only [i12HSBadKFPoly_succ n, i12HSBadKSPoly_succ n, ofReal_div, ofReal_add, ofReal_mul,
      ofReal_ofNat, ofReal_neg, pow_succ, div_mul_eq_div_div_swap]
    ring

theorem tendsto_i12HSBadKFPoly_succ_zero (ε : ℂ) (n : ℕ) :
    Tendsto (i12HSBadKFPoly (n + 1) ε) (𝓝[>] 0) (𝓝 1) := by
  induction n with
  | zero =>
    have he : i12HSBadKFPoly 1 ε = fun _ => 1 := by
      funext y
      simp [i12HSBadKFPoly_succ, i12HSBadKFPoly_zero, i12HSBadKFCoeff_zero]
    rw [he]
    exact tendsto_const_nhds
  | succ n ih =>
    have h := (continuous_ofReal.continuousAt (x := 0)).tendsto.comp
      (tendsto_i12HSBadKFCoeff_succ_zero n)
    have hlim := ih.add (h.const_mul (ε ^ (n + 1)))
    rw [show i12HSBadKFPoly (n + 1 + 1) ε =
      fun y => i12HSBadKFPoly (n + 1) ε y + ε ^ (n + 1) * (i12HSBadKFCoeff (n + 1) y : ℂ)
      from funext (i12HSBadKFPoly_succ (n + 1) ε)]
    simpa only [Function.comp_def, ofReal_zero, mul_zero, add_zero] using hlim

theorem tendsto_i12HSBadKSPoly_zero (ε : ℂ) (n : ℕ) :
    Tendsto (i12HSBadKSPoly n ε) (𝓝[>] 0) (𝓝 0) := by
  induction n with
  | zero =>
    have h : i12HSBadKSPoly 0 ε = fun _ => 0 := funext (i12HSBadKSPoly_zero ε)
    rw [h]
    exact tendsto_const_nhds
  | succ n ih =>
    have h := (continuous_ofReal.continuousAt (x := 0)).tendsto.comp
      (tendsto_i12HSBadKSCoeff_zero n)
    have hlim := ih.add (h.const_mul (ε ^ n))
    rw [show i12HSBadKSPoly (n + 1) ε =
      fun y => i12HSBadKSPoly n ε y + ε ^ n * (i12HSBadKSCoeff n y : ℂ)
      from funext (i12HSBadKSPoly_succ n ε)]
    simpa only [Function.comp_def, ofReal_zero, mul_zero, add_zero] using hlim

end QED.ThreeLoopD
