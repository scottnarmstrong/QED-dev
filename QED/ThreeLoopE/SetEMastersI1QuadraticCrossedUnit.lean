/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1CrossedSmoothBounds
public import QED.ThreeLoopE.SetEMastersI1QuadraticCoefficient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth reciprocal-scale factor of the quadratic-log coefficient

The total scale and the two crossed pair sizes are factored out.
Every remaining denominator stays positive on the compact square
at fixed distinct internal fractions.
-/

public section

open Set Real MeasureTheory
open scoped ContDiff

namespace QED.ThreeLoopE

/-- Smooth factor after removing the scale and the crossed end poles. -/
@[expose] noncomputable def i1QuadraticCrossedUnit (x y r u : ℝ) : ℝ :=
  let S := 1-r
  let A := u*x+(1-u)*y
  let B := 1-A
  let W := A*B
  let P := r+A*S
  let R := r+B*S
  let L := x*r+(1-x)*A*S
  let M := (1-y)*r+y*B*S
  let U := r+(1-x)*A*S
  let Z := r+y*B*S
  let Q := r+W*S
  let pc := x*y/A^2
  let qc := (1-x)*(1-y)/B^2
  let pq := x*(1-y)/W
  let E₀ := -A^2*(pc+qc)-W*pq+(2*A-1)*qc
  let E₁ := E₀-A*pc+(A-1)*qc
  let E₂ := -(A*pc+B*qc)
  let E := r^2*E₀+r*S*W*E₁+(S*W)^2*E₂
  (-Q/(2*(x-y)*L*M)-S*r*W/(2*x*(1-y))*
    ((1-u)*E/(W*L*P*R*U*Z)-u/(B*L*M)*((1-x)*(1-y)/Z+x/P)))

private theorem i1QuadraticUnit_mix_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < t*a+(1-t)*b := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h,hb]
  · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb.le)

private theorem i1QuadraticUnit_fraction {x y u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    u*x+(1-u)*y ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨i1QuadraticUnit_mix_pos hx.1 hy.1 hu,?_⟩
  have H := i1QuadraticUnit_mix_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) hu
  nlinarith

/-- The factor remains smooth through both types of compact boundary. -/
theorem contDiffAt_i1QuadraticCrossedUnit {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x ≠ y) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1) :
    ContDiffAt ℝ 2 (fun t : ℝ × ℝ => i1QuadraticCrossedUnit x y t.1 t.2) z := by
  let r := z.1
  let u := z.2
  let A := u*x+(1-u)*y
  let B := 1-A
  let S := 1-r
  have hA := i1QuadraticUnit_fraction hx hy hz.2
  have hB : 0 < B := sub_pos.mpr hA.2
  have hx' := sub_pos.mpr hx.2
  have hy' := sub_pos.mpr hy.2
  have hP : 0 < r+A*S := by
    simpa [S,mul_comm A] using i1QuadraticUnit_mix_pos zero_lt_one hA.1 hz.1
  have hR : 0 < r+B*S := by
    simpa [S,mul_comm B] using i1QuadraticUnit_mix_pos zero_lt_one hB hz.1
  have hL : 0 < x*r+(1-x)*A*S := by
    simpa only [mul_comm x r,mul_comm ((1-x)*A) S] using
      i1QuadraticUnit_mix_pos hx.1 (mul_pos hx' hA.1) hz.1
  have hM : 0 < (1-y)*r+y*B*S := by
    simpa only [mul_comm (1-y) r,mul_comm (y*B) S] using
      i1QuadraticUnit_mix_pos hy' (mul_pos hy.1 hB) hz.1
  have hU : 0 < r+(1-x)*A*S := by
    simpa only [S,mul_one,mul_comm ((1-x)*A) (1-r)] using
      i1QuadraticUnit_mix_pos zero_lt_one (mul_pos hx' hA.1) hz.1
  have hZ : 0 < r+y*B*S := by
    simpa only [S,mul_one,mul_comm (y*B) (1-r)] using
      i1QuadraticUnit_mix_pos zero_lt_one (mul_pos hy.1 hB) hz.1
  have eA := hA.1.ne'
  have eB := hB.ne'
  have eP := hP.ne'
  have eR := hR.ne'
  have eL := hL.ne'
  have eM := hM.ne'
  have eU := hU.ne'
  have eZ := hZ.ne'
  have ex := hx.1.ne'
  have ey := hy'.ne'
  have exy := sub_ne_zero.mpr hxy
  unfold i1QuadraticCrossedUnit
  dsimp only
  fun_prop (disch := first | assumption | positivity | solve_by_elim [mul_ne_zero,pow_ne_zero])

/-- The normalized leading coefficient at infinite scale is constant in the fraction. -/
theorem i1QuadraticCrossedUnit_zero {x y u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x ≠ y) (hu : u ∈ Icc (0 : ℝ) 1) :
    i1QuadraticCrossedUnit x y 0 u = -1/(2*(x-y)*(1-x)*y) := by
  let A := u*x+(1-u)*y
  have hA : A ∈ Ioo (0 : ℝ) 1 := i1QuadraticUnit_fraction hx hy hu
  simp only [i1QuadraticCrossedUnit,sub_zero,mul_zero,zero_mul,zero_add,add_zero,zero_div,mul_one]
  change -(A*(1-A))/(2*(x-y)*((1-x)*A)*(y*(1-A))) = _
  field_simp [hA.1.ne',(sub_pos.mpr hA.2).ne',sub_ne_zero.mpr hxy,
    (sub_pos.mpr hx.2).ne',hy.1.ne']

/-- The exact endpoint-subtracted compact block is absolutely integrable at fixed shapes. -/
theorem integrableOn_i1QuadraticCrossedSubtracted {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x ≠ y) :
    let F (z : ℝ × ℝ) := i1QuadraticCrossedUnit x y z.1 z.2
    let W (u : ℝ) := (u*x+(1-u)*y)*(1-(u*x+(1-u)*y))
    let G (z : ℝ × ℝ) := F z*log (z.1+(1-z.1)*W z.2)
    IntegrableOn (i1CrossedSubtractedBlock F G) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1)
      ((volume : Measure ℝ).prod volume) := by
  refine integrableOn_i1CrossedSubtractedBlock_of_contDiff
    (fun z hz => contDiffAt_i1QuadraticCrossedUnit hx hy hxy hz) ?_
  intro z hz
  let A := z.2*x+(1-z.2)*y
  have hA : A ∈ Ioo (0 : ℝ) 1 := i1QuadraticUnit_fraction hx hy hz.2
  have hW : 0 < A*(1-A) := mul_pos hA.1 (sub_pos.mpr hA.2)
  have he : 0 < z.1+(1-z.1)*(A*(1-A)) := by
    simpa only [mul_one] using i1QuadraticUnit_mix_pos zero_lt_one hW hz.1
  have hF := contDiffAt_i1QuadraticCrossedUnit hx hy hxy hz
  have hL : ContDiffAt ℝ 2
      (fun z : ℝ × ℝ => z.1+(1-z.1)*((z.2*x+(1-z.2)*y)*(1-(z.2*x+(1-z.2)*y)))) z := by
    fun_prop
  exact hF.mul (hL.log he.ne')

end QED.ThreeLoopE
