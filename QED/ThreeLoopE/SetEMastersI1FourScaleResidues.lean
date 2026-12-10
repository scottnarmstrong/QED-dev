/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdFourTerm
public import QED.ThreeLoopE.SetEMastersI1ThirdAffine

/-!
# Simple photon coefficients in the electron scale

The two determinant factors and two correction factors of the four-term
kernel have simple residue coefficients with only three scale factors in
their denominators. The equal coefficients of both determinant terms at
each simple photon pole follow from their affine crosses.
-/

public section

namespace QED.ThreeLoopE

/-- Electron parameters at fixed amplitudes and a variable common scale. -/
@[expose] def i1ScaleAmplitudePoint (s a b c d : ℝ) : Fin 8 → ℝ :=
  ![s*a,s*b,1,s*c,s*d,0,0,0]

/-- Difference of affine evaluations after clearing the slope at the first root. -/
@[expose] def i1FourPhotonCross (y : Fin 8 → ℝ) (i j : Fin 14) : ℝ :=
  (i1LastAffine y j).1*(i1LastAffine y i).2 - (i1LastAffine y j).2*(i1LastAffine y i).1

/-- Simple photon coefficient at a single factor with one other single and one doubled root. -/
@[expose] noncomputable def i1FourDeterminantSimple (y : Fin 8 → ℝ)
    (logNum doubleRoot simpleRoot otherRoot : Fin 14) : ℝ :=
  (i1FourPhotonCross y simpleRoot logNum)^2 /
    (2*(i1FourPhotonCross y simpleRoot doubleRoot)^2*
      i1FourPhotonCross y simpleRoot otherRoot)

/-- Its counterpart at the doubled root of either of the two correction weights. -/
@[expose] noncomputable def i1FourCorrectionDoubleRootSimple (y : Fin 8 → ℝ)
    (numerator simpleRoot doubleRoot : Fin 14) : ℝ :=
  i1FourPhotonCross y numerator simpleRoot / (2*(i1FourPhotonCross y simpleRoot doubleRoot)^2)

private theorem i1FourScaleCross_10_11 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 10 11 =
      s*((a+c*(a+b)*s)-(d+b*(c+d)*s)) := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_11_12 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 11 12 =
      -s^2*(a+c*(a+b)*s)*((a+c*(a+b)*s)-(d+b*(c+d)*s)) := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_10_13 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 10 13 =
      -s^2*(d+b*(c+d)*s)*((a+c*(a+b)*s)-(d+b*(c+d)*s)) := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_10_0 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 10 0 =
      s*(a+c*(a+b)*s+c) := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_11_0 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 11 0 =
      s*(c+d)*(1+(a+b)*s) := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_10_8 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 10 8 =
      -s^2*(d+b*(c+d)*s)*(a+c*(a+b)*s+c) := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_11_8 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 11 8 =
      -s^2*(c+d)*(1+(a+b)*s)*(a+c*(a+b)*s) := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_10_1 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 10 1 =
      c*s+1 := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_11_1 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 11 1 =
      (c+d)*s+1 := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_10_9 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 10 9 =
      -s*(c*s+1)*(d+b*(c+d)*s) := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourScaleCross_11_9 (s a b c d : ℝ) :
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) 11 9 =
      -s*((c+d)*s+1)*(a+c*(a+b)*s) := by
  norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint]
  ring

private theorem i1FourWeighCross_swap (y : Fin 8 → ℝ) (i j : Fin 14) :
    i1FourPhotonCross y j i = -i1FourPhotonCross y i j := by
  unfold i1FourPhotonCross
  ring

/-- The simple coefficients at the doubled correction roots have fixed scale denominators. -/
theorem i1FourCorrectionScaleSimple {s a b c d : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hK : a+c*(a+b)*s ≠ d+b*(c+d)*s) :
    let y := i1ScaleAmplitudePoint s a b c d
    let L := a+c*(a+b)*s
    let M := d+b*(c+d)*s
    let K := L-M
    (s^3*i1FourCorrectionDoubleRootSimple y 10 11 12 = 1/(2*L^2*K)) ∧
      (s^3*i1FourCorrectionDoubleRootSimple y 11 10 13 = -1/(2*M^2*K)) := by
  let L := a+c*(a+b)*s
  let M := d+b*(c+d)*s
  let K := L-M
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hK' : K ≠ 0 := sub_ne_zero.mpr hK
  dsimp only
  constructor
  · rw [i1FourCorrectionDoubleRootSimple, i1FourScaleCross_10_11, i1FourScaleCross_11_12]
    change s^3*(s*K/(2*(-s^2*L*K)^2)) = 1/(2*L^2*K)
    field_simp [hL.ne', hK', hs.ne']
  · rw [i1FourCorrectionDoubleRootSimple, i1FourWeighCross_swap _ 10 11,
      i1FourScaleCross_10_11, i1FourScaleCross_10_13]
    change s^3*(-(s*K)/(2*(-s^2*M*K)^2)) = -1/(2*M^2*K)
    field_simp [hM.ne', hK', hs.ne']

/-- Both determinant numerators have the same two simple photon coefficients. -/
theorem i1FourDeterminantScaleSimple {s a b c d : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hK : a+c*(a+b)*s ≠ d+b*(c+d)*s) :
    let y := i1ScaleAmplitudePoint s a b c d
    let L := a+c*(a+b)*s
    let M := d+b*(c+d)*s
    let K := L-M
    (s^3*i1FourDeterminantSimple y 0 8 10 11 = 1/(2*M^2*K)) ∧
      (s^3*i1FourDeterminantSimple y 0 8 11 10 = -1/(2*L^2*K)) ∧
      (s^3*i1FourDeterminantSimple y 1 9 10 11 = 1/(2*M^2*K)) ∧
      (s^3*i1FourDeterminantSimple y 1 9 11 10 = -1/(2*L^2*K)) := by
  let L := a+c*(a+b)*s
  let M := d+b*(c+d)*s
  let K := L-M
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hK' : K ≠ 0 := sub_ne_zero.mpr hK
  have hp : 0 < L+c := by positivity
  have hq : 0 < (c+d)*(1+(a+b)*s) := by positivity
  have hr : 0 < c*s+1 := by positivity
  have ht : 0 < (c+d)*s+1 := by positivity
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [i1FourDeterminantSimple, i1FourScaleCross_10_0, i1FourScaleCross_10_8,
      i1FourScaleCross_10_11]
    change s^3*((s*(L+c))^2/(2*(-s^2*M*(L+c))^2*(s*K))) = 1/(2*M^2*K)
    field_simp [hM.ne', hK', hs.ne', hp.ne']
  · rw [i1FourDeterminantSimple, i1FourWeighCross_swap _ 10 11,
      i1FourScaleCross_11_0, i1FourScaleCross_11_8, i1FourScaleCross_10_11]
    rw [mul_assoc s (c+d), mul_assoc (-s^2) (c+d)]
    let q := (c+d)*(1+(a+b)*s)
    change s^3*((s*q)^2/(2*(-s^2*q*L)^2*(-(s*K)))) = -1/(2*L^2*K)
    field_simp [hL.ne', hK', hs.ne', show q ≠ 0 from hq.ne']
  · rw [i1FourDeterminantSimple, i1FourScaleCross_10_1, i1FourScaleCross_10_9,
      i1FourScaleCross_10_11]
    change s^3*((c*s+1)^2/(2*(-s*(c*s+1)*M)^2*(s*K))) = 1/(2*M^2*K)
    field_simp [hM.ne', hK', hs.ne', hr.ne']
  · rw [i1FourDeterminantSimple, i1FourWeighCross_swap _ 10 11,
      i1FourScaleCross_11_1, i1FourScaleCross_11_9, i1FourScaleCross_10_11]
    change s^3*(((c+d)*s+1)^2/(2*(-s*((c+d)*s+1)*L)^2*(-(s*K)))) = -1/(2*L^2*K)
    field_simp [hL.ne', hK', hs.ne', ht.ne']

end QED.ThreeLoopE
