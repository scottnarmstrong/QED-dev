/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeDensity
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The vertex class: integration over the cross term

At fixed weights `a` and `d` the density of the vertex class in the squared photon momentum is a
derivative in the cross term `X`, of the function `crossPrim` (`hasDerivAt_crossPrim`). So the
integral over the line that carries both momenta is a difference of boundary values. The result is
`integral_slice`: at fixed `a` the integral over the other weights is the sum of four integrals of
`crossPrim` over the boundary of a rectangle.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-- The integrand of the part of the primitive with a denominator that depends on the root. -/
def angleSlope (s L t : ℝ) : ℝ := 16 * (t ^ 2 / 3 - 1) * ((L - s * t ^ 2) / (L + s * t ^ 2))

/-- The odd function `∫₀ᵗ 16 (τ² / 3 - 1) (L - s τ²) / (L + s τ²) dτ`. -/
def anglePrim (s L t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, angleSlope s L τ

/-- The variable `t = X q`. -/
def crossT (a s L d X : ℝ) : ℝ := X * root (coefN d s) (a * (1 - a)) (s * X ^ 2) L

/-- The polynomial part of the primitive, before division by the denominator. -/
def crossPoly (a d s L t : ℝ) : ℝ :=
  16 * (t ^ 3 / 3 + t ^ 2 / 2 - t + 2 * (d * (1 - d) * t -
    (d * (1 - a) + a * (1 - d)) * t ^ 2 / 2 + a * (1 - a) * t ^ 3 / 3)) +
    8 * ((a - d) * (1 - a - d)) * (L * t - s * t ^ 3 / 3)

/-- **The primitive of the vertex class in the cross term.** -/
def crossPrim (a s L d X : ℝ) : ℝ :=
  crossPoly a d s L (crossT a s L d X) / (coefN d s + a * (1 - a) * L) +
    anglePrim s L (crossT a s L d X)

/-- The density of the vertex class as a function of `d` and `X`, divided by `a`. -/
def crossDens (a s L d X : ℝ) : ℝ :=
  numerB a d (crossT a s L d X) * root (coefN d s) (a * (1 - a)) (s * X ^ 2) L /
      gap (coefN d s) (a * (1 - a)) (s * X ^ 2) L +
    16 * (X ^ 2 * root (coefN d s) (a * (1 - a)) (s * X ^ 2) L ^ 3 / 3 -
      root (coefN d s) (a * (1 - a)) (s * X ^ 2) L +
      (a - d) * (1 - a - d) * root (coefN d s) (a * (1 - a)) (s * X ^ 2) L ^ 2 / 2)

section Prim

variable {s L : ℝ} (hs : 0 ≤ s) (hL : 0 < L)
include hs hL

theorem continuous_angleSlope : Continuous (angleSlope s L) := by
  unfold angleSlope
  exact Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
    fun t => by positivity)

theorem hasDerivAt_anglePrim (t : ℝ) : HasDerivAt (anglePrim s L) (angleSlope s L t) t :=
  ((continuous_angleSlope hs hL).integral_hasStrictDerivAt 0 t).hasDerivAt

omit hs hL in
theorem anglePrim_neg (t : ℝ) : anglePrim s L (-t) = -anglePrim s L t := by
  have h := intervalIntegral.integral_comp_neg (f := angleSlope s L) (a := 0) (b := t)
  have e : ∀ x, angleSlope s L (-x) = angleSlope s L x := fun x => by simp [angleSlope]
  simp only [e, neg_zero] at h
  rw [anglePrim, anglePrim, h, intervalIntegral.integral_symm]

variable {a d X : ℝ} (A : Admissible (coefN d s) (a * (1 - a)) (s * X ^ 2))
include A

omit hs in
theorem hasDerivAt_crossT : HasDerivAt (crossT a s L d)
    ((coefN d s + a * (1 - a) * L) * root (coefN d s) (a * (1 - a)) (s * X ^ 2) L /
      gap (coefN d s) (a * (1 - a)) (s * X ^ 2) L) X := by
  have h1 := A.disc hL.le
  have h2 := A.den_ge hL.le
  have hg := A.gap_pos hL.le
  have h4 := A.gap_sq hL.le
  have dY : HasDerivAt (fun X => (coefN d s + a * (1 - a) * L) ^ 2 - 4 * (s * X ^ 2) * L)
      (-(8 * s * X * L)) X := by
    have := ((((hasDerivAt_id X).fun_pow 2).const_mul s).const_mul 4).mul_const L |>.const_sub
      ((coefN d s + a * (1 - a) * L) ^ 2)
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    ring
  have dg : HasDerivAt (fun X => gap (coefN d s) (a * (1 - a)) (s * X ^ 2) L)
      (-(4 * s * X * L) / gap (coefN d s) (a * (1 - a)) (s * X ^ 2) L) X := by
    refine (dY.sqrt (by linarith)).congr_deriv ?_
    rw [← gap]
    field_simp
    ring
  have dq := ((hasDerivAt_const X (2 * L)).fun_div (dg.const_add (coefN d s + a * (1 - a) * L))
    (by linarith : coefN d s + a * (1 - a) * L + gap (coefN d s) (a * (1 - a)) (s * X ^ 2) L ≠ 0))
  refine ((hasDerivAt_id X).fun_mul dq).congr_deriv ?_
  simp only [root, id]
  generalize gap (coefN d s) (a * (1 - a)) (s * X ^ 2) L = g at *
  generalize coefN d s + a * (1 - a) * L = D at *
  have h5 : D + g ≠ 0 := by linarith
  field_simp
  linear_combination 2 * L * h4

/-- **The primitive in the cross term.** -/
theorem hasDerivAt_crossPrim : HasDerivAt (crossPrim a s L d) (crossDens a s L d X) X := by
  have h2 := A.den_ge hL.le
  have hg := A.gap_pos hL.le
  have hq := A.root_pos hL
  have e1 := A.root_eq hL.le
  have e2 := A.root_mul_gap hL.le
  have dt := hasDerivAt_crossT hL A
  have dP : ∀ t, HasDerivAt (crossPoly a d s L)
      (numerB a d t + 8 * ((a - d) * (1 - a - d)) * (L - s * t ^ 2)) t := fun t => by
    have h0 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    refine ((((((h3.div_const 3).fun_add (h2.div_const 2)).fun_sub h0).fun_add
      ((((h0.const_mul (d * (1 - d))).fun_sub ((h2.const_mul (d * (1 - a) + a * (1 - d))).div_const
        2)).fun_add ((h3.const_mul (a * (1 - a))).div_const 3)).const_mul 2)).const_mul 16).fun_add
      (((h0.const_mul L).fun_sub ((h3.const_mul s).div_const 3)).const_mul
        (8 * ((a - d) * (1 - a - d))))).congr_deriv ?_
    unfold numerB
    ring
  refine ((((dP _).comp X dt).div_const _).add
    ((hasDerivAt_anglePrim hs hL _).comp X dt)).congr_deriv ?_
  unfold crossDens angleSlope
  have e3 : L + s * crossT a s L d X ^ 2 =
      (coefN d s + a * (1 - a) * L) * root (coefN d s) (a * (1 - a)) (s * X ^ 2) L := by
    unfold crossT
    linear_combination e1
  have e4 : L - s * crossT a s L d X ^ 2 = root (coefN d s) (a * (1 - a)) (s * X ^ 2) L *
      gap (coefN d s) (a * (1 - a)) (s * X ^ 2) L := by
    unfold crossT
    linear_combination -e2
  have e5 : X ^ 2 * root (coefN d s) (a * (1 - a)) (s * X ^ 2) L ^ 3 =
      crossT a s L d X ^ 2 * root (coefN d s) (a * (1 - a)) (s * X ^ 2) L := by
    unfold crossT
    ring
  rw [e3, e4, e5]
  generalize crossT a s L d X = t
  generalize root (coefN d s) (a * (1 - a)) (s * X ^ 2) L = q at *
  generalize gap (coefN d s) (a * (1 - a)) (s * X ^ 2) L = g at *
  generalize coefN d s + a * (1 - a) * L = D at *
  have h6 : D ≠ 0 := by linarith
  field_simp
  ring

/-- The primitive is differentiable in both variables. -/
theorem differentiableAt_crossPrim :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => crossPrim a s L p.1 p.2) (d, X) := by
  have h1 := A.disc hL.le
  have h2 := A.den_ge hL.le
  have hg := A.gap_pos hL.le
  have hD : DifferentiableAt ℝ (fun p : ℝ × ℝ => coefN p.1 s + a * (1 - a) * L) (d, X) := by
    unfold coefN
    fun_prop
  have hG : DifferentiableAt ℝ (fun p : ℝ × ℝ => gap (coefN p.1 s) (a * (1 - a))
      (s * p.2 ^ 2) L) (d, X) := by
    unfold gap
    refine DifferentiableAt.sqrt ((hD.pow 2).sub (by fun_prop)) ?_
    simp only
    linarith
  have hT : DifferentiableAt ℝ (fun p : ℝ × ℝ => crossT a s L p.1 p.2) (d, X) := by
    have h : DifferentiableAt ℝ (fun p : ℝ × ℝ => (coefN p.1 s + a * (1 - a) * L +
        gap (coefN p.1 s) (a * (1 - a)) (s * p.2 ^ 2) L)⁻¹) (d, X) :=
      (hD.fun_add hG).fun_inv (by simp only; linarith)
    simp only [crossT, root, div_eq_mul_inv]
    fun_prop
  have hP : DifferentiableAt ℝ (fun p : ℝ × ℝ => anglePrim s L (crossT a s L p.1 p.2)) (d, X) :=
    (hasDerivAt_anglePrim hs hL _).differentiableAt.comp (d, X) hT
  have hI : DifferentiableAt ℝ (fun p : ℝ × ℝ => (coefN p.1 s + a * (1 - a) * L)⁻¹) (d, X) :=
    hD.fun_inv (by simp only; linarith)
  have hQ : DifferentiableAt ℝ (fun p : ℝ × ℝ => crossPoly a p.1 s L (crossT a s L p.1 p.2))
      (d, X) := by
    unfold crossPoly
    fun_prop
  simp only [crossPrim, div_eq_mul_inv]
  exact (hQ.fun_mul hI).fun_add hP

end Prim

/-! ### The rectangle -/

/-- The cross term is admissible for nonnegative weights of the four lines. -/
theorem admissible_weights {a s v w : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s)
    (hv : v ∈ Icc (0 : ℝ) (1 - a)) (hw : w ∈ Icc (0 : ℝ) a) :
    Admissible (coefN (v + w) s) (a * (1 - a)) (s * (w - a * (v + w)) ^ 2) := by
  refine admissible ha hs ?_
  have h1 := hv.1
  have h2 := hw.1
  have h3 : 0 ≤ 1 - a - v := by linarith [hv.2]
  have h4 : 0 ≤ a - w := by linarith [hw.2]
  have : 0 ≤ (1 - a - v) * v * (a - w) + (1 - a - v) * v * w + (1 - a - v) * (a - w) * w +
      v * (a - w) * w := by positivity
  nlinarith

section Slice

variable {a s L : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) (hL : 0 < L)
include ha hs hL

theorem continuousOn_crossDens :
    ContinuousOn (fun p : ℝ × ℝ => crossDens a s L (p.1 + p.2) (p.2 - a * (p.1 + p.2)))
      (Icc 0 (1 - a) ×ˢ Icc 0 a) := by
  have hN : Continuous fun p : ℝ × ℝ => coefN (p.1 + p.2) s := by unfold coefN; fun_prop
  have hG : ContinuousOn (fun p : ℝ × ℝ => gap (coefN (p.1 + p.2) s) (a * (1 - a))
      (s * (p.2 - a * (p.1 + p.2)) ^ 2) L) (Icc 0 (1 - a) ×ˢ Icc 0 a) := by
    unfold gap
    fun_prop
  have hR : ContinuousOn (fun p : ℝ × ℝ => root (coefN (p.1 + p.2) s) (a * (1 - a))
      (s * (p.2 - a * (p.1 + p.2)) ^ 2) L) (Icc 0 (1 - a) ×ˢ Icc 0 a) := by
    unfold root
    refine continuousOn_const.div (ContinuousOn.add (hN.add continuous_const).continuousOn hG)
      fun p hp => ?_
    have A := admissible_weights ha hs hp.1 hp.2
    linarith [A.den_ge hL.le, A.gap_pos hL.le]
  unfold crossDens numerB crossT
  refine ContinuousOn.add (ContinuousOn.div (by fun_prop) hG fun p hp => ?_) (by fun_prop)
  exact ((admissible_weights ha hs hp.1 hp.2).gap_pos hL.le).ne'

/-- **The integral over the two weights at fixed `a`** as a sum over the four sides. -/
theorem integral_slice :
    ∫ v in (0 : ℝ)..(1 - a), ∫ w in (0 : ℝ)..a, crossDens a s L (v + w) (w - a * (v + w)) =
      (∫ v in (0 : ℝ)..(1 - a), crossPrim a s L (v + a) (a - a * (v + a))) -
        (∫ v in (0 : ℝ)..(1 - a), crossPrim a s L v (-(a * v))) -
        (∫ w in (0 : ℝ)..a, crossPrim a s L (1 - a + w) (w - a * (1 - a + w))) +
        ∫ w in (0 : ℝ)..a, crossPrim a s L w (w - a * w) := by
  set F : ℝ × ℝ → ℝ := fun p => crossPrim a s L (p.1 + p.2) (p.2 - a * (p.1 + p.2)) with hF
  have a0 := ha.1
  have a1 : 0 < 1 - a := by linarith [ha.2]
  have u1 : uIcc 0 (1 - a) = Icc 0 (1 - a) := uIcc_of_le a1.le
  have u2 : uIcc 0 a = Icc 0 a := uIcc_of_le a0.le
  have dF : ∀ p ∈ Icc (0 : ℝ) (1 - a) ×ˢ Icc (0 : ℝ) a, HasFDerivAt F (fderiv ℝ F p) p ∧
      fderiv ℝ F p (-1, 1) = crossDens a s L (p.1 + p.2) (p.2 - a * (p.1 + p.2)) := by
    intro p hp
    have A := admissible_weights ha hs hp.1 hp.2
    have h1 : DifferentiableAt ℝ F p := by
      have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (p.1 + p.2, p.2 - a * (p.1 + p.2))) p := by
        fun_prop
      exact (differentiableAt_crossPrim hs hL A).comp p h2
    refine ⟨h1.hasFDerivAt, ?_⟩
    have l1 : HasDerivAt (fun h : ℝ => (p.1 - h, p.2 + h)) (-1, 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2)
    have l2 : HasDerivAt (fun h : ℝ => F (p.1 - h, p.2 + h)) (fderiv ℝ F p (-1, 1)) 0 := by
      have h3 : HasFDerivAt F (fderiv ℝ F p) (p.1 - 0, p.2 + 0) := by
        simpa using h1.hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) l1
    have l3 : HasDerivAt (fun h : ℝ => F (p.1 - h, p.2 + h))
        (crossDens a s L (p.1 + p.2) (p.2 - a * (p.1 + p.2))) 0 := by
      have h4 : HasDerivAt (fun h : ℝ => p.2 - a * (p.1 + p.2) + h) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add _
      have h5 : HasDerivAt (crossPrim a s L (p.1 + p.2))
          (crossDens a s L (p.1 + p.2) (p.2 - a * (p.1 + p.2)))
          (p.2 - a * (p.1 + p.2) + 0) := by
        simpa using hasDerivAt_crossPrim hs hL A
      have h6 := h5.comp (0 : ℝ) h4
      rw [mul_one] at h6
      refine h6.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
      simp only [hF, Function.comp_apply]
      congr 1 <;> ring
    exact l2.unique l3
  have cF : ContinuousOn F (Icc (0 : ℝ) (1 - a) ×ˢ Icc (0 : ℝ) a) := fun p hp =>
    (dF p hp).1.continuousAt.continuousWithinAt
  have split : ∀ p, (-fderiv ℝ F p) (1, 0) + fderiv ℝ F p (0, 1) = fderiv ℝ F p (-1, 1) :=
    fun p => by
      have : ((-1, 1) : ℝ × ℝ) = -(1, 0) + (0, 1) := by ext <;> simp
      rw [this, map_add, map_neg]
      rfl
  have key := integral2_divergence_prod_of_hasFDerivAt (fun p => -F p) F
    (fun p => -fderiv ℝ F p) (fun p => fderiv ℝ F p) 0 0 (1 - a) a
    (by rw [u1, u2]; exact cF.neg) (by rw [u1, u2]; exact cF)
    (fun p hp => by
      rw [min_eq_left a1.le, max_eq_right a1.le, min_eq_left a0.le, max_eq_right a0.le] at hp
      exact (dF p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).1.neg)
    (fun p hp => by
      rw [min_eq_left a1.le, max_eq_right a1.le, min_eq_left a0.le, max_eq_right a0.le] at hp
      exact (dF p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).1)
    (by
      rw [u1, u2]
      simp only [split]
      refine ((continuousOn_crossDens ha hs hL).congr fun p hp => (dF p hp).2).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))
  simp only [split] at key
  have e : ∫ v in (0 : ℝ)..(1 - a), ∫ w in (0 : ℝ)..a,
      crossDens a s L (v + w) (w - a * (v + w)) =
      ∫ v in (0 : ℝ)..(1 - a), ∫ w in (0 : ℝ)..a, fderiv ℝ F (v, w) (-1, 1) := by
    refine intervalIntegral.integral_congr fun v hv => intervalIntegral.integral_congr
      fun w hw => ?_
    rw [u1] at hv
    rw [u2] at hw
    exact (dF (v, w) ⟨hv, hw⟩).2.symm
  rw [e, key]
  simp only [hF, intervalIntegral.integral_neg, add_zero, zero_sub, zero_add]
  ring

end Slice

end

end QED.FourLoop.DressedLoop.Bridge

end
