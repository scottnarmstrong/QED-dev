/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourScaleResidues
public import QED.ThreeLoopE.SetEMastersI1ThirdWeights
import QED.ThreeLoopE.SetEMastersI1MixedPhotonPoles

/-!
# Affine partial fractions of the four physical photon weights

Along the last photon, the two corrections have one simple and one
double pole. The determinant terms have two simple poles and one
double pole. Their coefficients are expressed by the affine table's
cross-products.
-/

public section

namespace QED.ThreeLoopE

/-- Root of a nonconstant affine factor in the last photon. -/
@[expose] noncomputable def i1FourPhotonRoot (y : Fin 8 → ℝ) (i : Fin 14) : ℝ :=
  -(i1LastAffine y i).1/(i1LastAffine y i).2

private theorem i1FourPhotonAffineValue (y : Fin 8 → ℝ) (i : Fin 14) (x : ℝ) :
    i1LastValue y i x = (i1LastAffine y i).1+(i1LastAffine y i).2*x := by
  unfold i1LastValue i1AffineAt
  exact add_comm _ _

/-- The factor evaluated at a root is its affine cross divided by the root factor's slope. -/
theorem i1FourPhotonCross_eval (y : Fin 8 → ℝ) (i j : Fin 14)
    (hi : (i1LastAffine y i).2 ≠ 0) :
    i1LastValue y j (i1FourPhotonRoot y i) =
      i1FourPhotonCross y i j/(i1LastAffine y i).2 := by
  unfold i1LastValue i1AffineAt i1FourPhotonRoot i1FourPhotonCross
  field_simp
  ring

/-- The affine slope times the distance to the root gives the original factor. -/
theorem i1FourPhotonFactor (y : Fin 8 → ℝ) (i : Fin 14) (x : ℝ)
    (hi : (i1LastAffine y i).2 ≠ 0) :
    i1LastValue y i x = (i1LastAffine y i).2*(x-i1FourPhotonRoot y i) := by
  unfold i1LastValue i1AffineAt i1FourPhotonRoot
  field_simp
  ring

/-- The difference of two roots, after clearing their slopes. -/
theorem i1FourPhotonCross_roots (y : Fin 8 → ℝ) (i j : Fin 14)
    (hi : (i1LastAffine y i).2 ≠ 0) (hj : (i1LastAffine y j).2 ≠ 0) :
    i1FourPhotonCross y i j =
      (i1LastAffine y i).2*(i1LastAffine y j).2*
        (i1FourPhotonRoot y i-i1FourPhotonRoot y j) := by
  have H := (i1FourPhotonCross_eval y i j hi).symm.trans
    (i1FourPhotonFactor y j (i1FourPhotonRoot y i) hj)
  apply (div_eq_iff hi).mp at H
  rw [H]
  ring

/-- The coefficient of the doubled pole in a correction weight. -/
@[expose] noncomputable def i1FourCorrectionDouble (y : Fin 8 → ℝ)
    (n j k : Fin 14) : ℝ :=
  i1FourPhotonCross y k n/(2*(i1LastAffine y k).2^2*i1FourPhotonCross y k j)

/-- The coefficient of the doubled pole in a determinant weight. -/
@[expose] noncomputable def i1FourDeterminantDouble (y : Fin 8 → ℝ)
    (n k j l : Fin 14) : ℝ :=
  (i1FourPhotonCross y k n)^2 /
    (2*(i1LastAffine y k).2^2*i1FourPhotonCross y k j*i1FourPhotonCross y k l)

private theorem i1FourPhotonCross_antisym (y : Fin 8 → ℝ) (i j : Fin 14) :
    i1FourPhotonCross y i j = -i1FourPhotonCross y j i := by
  unfold i1FourPhotonCross
  ring

/-- The two partial-fraction coefficients of a correction weight, in the affine table. -/
theorem i1FourCorrection_partialFraction {y : Fin 8 → ℝ} {n j k : Fin 14} {x : ℝ}
    (hj : (i1LastAffine y j).2 ≠ 0) (hk : (i1LastAffine y k).2 ≠ 0)
    (hjk : i1FourPhotonRoot y j ≠ i1FourPhotonRoot y k)
    (hxj : x ≠ i1FourPhotonRoot y j) (hxk : x ≠ i1FourPhotonRoot y k) :
    let r := i1FourPhotonRoot y j
    let q := i1FourPhotonRoot y k
    let c := i1FourCorrectionDoubleRootSimple y n j k
    let d := i1FourCorrectionDouble y n j k
    i1LastValue y n x/(2*i1LastValue y j x*(i1LastValue y k x)^2) =
      -c/(x-r)+c/(x-q)+d/(x-q)^2 := by
  let r := i1FourPhotonRoot y j
  let q := i1FourPhotonRoot y k
  let bj := (i1LastAffine y j).2
  let bk := (i1LastAffine y k).2
  let a := (i1LastAffine y n).1
  let b := (i1LastAffine y n).2
  have hC : i1FourPhotonCross y n j = -((a+b*r)*bj) := by
    rw [i1FourPhotonCross_antisym y n j]
    have H := (div_eq_iff hj).mp (i1FourPhotonCross_eval y j n hj).symm
    rw [H, i1FourPhotonAffineValue]
  have hD : i1FourPhotonCross y k n = (a+b*q)*bk := by
    have H := (div_eq_iff hk).mp (i1FourPhotonCross_eval y k n hk).symm
    rw [i1FourPhotonAffineValue] at H
    exact H
  have hS : i1FourCorrectionDoubleRootSimple y n j k =
      -((a+b*r)/(r-q)^2)/(2*bj*bk^2) := by
    unfold i1FourCorrectionDoubleRootSimple
    rw [hC,i1FourPhotonCross_roots y j k hj hk]
    change -((a+b*r)*bj)/(2*(bj*bk*(r-q))^2) = _
    field_simp [show bj ≠ 0 from hj, show bk ≠ 0 from hk, sub_ne_zero.mpr hjk]
  have hT : i1FourCorrectionDouble y n j k =
      ((a+b*q)/(q-r))/(2*bj*bk^2) := by
    unfold i1FourCorrectionDouble
    rw [hD,i1FourPhotonCross_roots y k j hk hj]
    change (a+b*q)*bk/(2*bk^2*(bk*bj*(q-r))) = _
    field_simp [show bj ≠ 0 from hj, show bk ≠ 0 from hk, sub_ne_zero.mpr hjk.symm]
  dsimp only
  rw [i1FourPhotonFactor y j x hj,i1FourPhotonFactor y k x hk,hS,hT,
    i1FourPhotonAffineValue]
  have H := i1MixedPhoton_partialFraction_linear a b hjk hxj hxk
  dsimp only at H
  change (a+b*x)/(2*(bj*(x-r))*(bk*(x-q))^2) = _
  calc
    _ = ((a+b*x)/((x-r)*(x-q)^2))/(2*bj*bk^2) := by
      simp only [div_eq_mul_inv, mul_inv, mul_pow]
      ring
    _ = _ := by
      rw [H]
      simp only [div_eq_mul_inv]
      ring

/-- The four partial-fraction terms of a determinant weight, in the affine table. -/
theorem i1FourDeterminant_partialFraction {y : Fin 8 → ℝ} {n k j l : Fin 14} {x : ℝ}
    (hj : (i1LastAffine y j).2 ≠ 0) (hl : (i1LastAffine y l).2 ≠ 0)
    (hk : (i1LastAffine y k).2 ≠ 0)
    (hjl : i1FourPhotonRoot y j ≠ i1FourPhotonRoot y l)
    (hjk : i1FourPhotonRoot y j ≠ i1FourPhotonRoot y k)
    (hlk : i1FourPhotonRoot y l ≠ i1FourPhotonRoot y k)
    (hxj : x ≠ i1FourPhotonRoot y j) (hxl : x ≠ i1FourPhotonRoot y l)
    (hxk : x ≠ i1FourPhotonRoot y k) :
    let r := i1FourPhotonRoot y j
    let q := i1FourPhotonRoot y l
    let v := i1FourPhotonRoot y k
    let a := i1FourDeterminantSimple y n k j l
    let b := i1FourDeterminantSimple y n k l j
    let c := i1FourDeterminantDouble y n k j l
    (i1LastValue y n x)^2/(2*(i1LastValue y k x)^2*i1LastValue y j x*i1LastValue y l x) =
      a/(x-r)+b/(x-q)-(a+b)/(x-v)+c/(x-v)^2 := by
  let r := i1FourPhotonRoot y j
  let q := i1FourPhotonRoot y l
  let v := i1FourPhotonRoot y k
  let bj := (i1LastAffine y j).2
  let bl := (i1LastAffine y l).2
  let bk := (i1LastAffine y k).2
  let a := (i1LastAffine y n).1
  let b := (i1LastAffine y n).2
  let D := 2*bj*bl*bk^2
  have H (j' : Fin 14) (h : (i1LastAffine y j').2 ≠ 0) :
      i1FourPhotonCross y j' n = (a+b*i1FourPhotonRoot y j')*(i1LastAffine y j').2 := by
    have hf := (div_eq_iff h).mp (i1FourPhotonCross_eval y j' n h).symm
    rw [i1FourPhotonAffineValue] at hf
    exact hf
  have hS : i1FourDeterminantSimple y n k j l = ((a+b*r)^2/((r-q)*(r-v)^2))/D := by
    unfold i1FourDeterminantSimple
    rw [H j hj,i1FourPhotonCross_roots y j k hj hk,i1FourPhotonCross_roots y j l hj hl]
    change ((a+b*r)*bj)^2/(2*(bj*bk*(r-v))^2*(bj*bl*(r-q))) = _
    field_simp [D, show bj ≠ 0 from hj, show bk ≠ 0 from hk, show bl ≠ 0 from hl,
      sub_ne_zero.mpr hjl, sub_ne_zero.mpr hjk]
    dsimp [D]
    ring
  have hT : i1FourDeterminantSimple y n k l j = ((a+b*q)^2/((q-r)*(q-v)^2))/D := by
    unfold i1FourDeterminantSimple
    rw [H l hl,i1FourPhotonCross_roots y l k hl hk,i1FourPhotonCross_roots y l j hl hj]
    change ((a+b*q)*bl)^2/(2*(bl*bk*(q-v))^2*(bl*bj*(q-r))) = _
    field_simp [D, show bj ≠ 0 from hj, show bk ≠ 0 from hk, show bl ≠ 0 from hl,
      sub_ne_zero.mpr hjl.symm, sub_ne_zero.mpr hlk]
    dsimp [D]
    ring
  have hU : i1FourDeterminantDouble y n k j l = ((a+b*v)^2/((v-r)*(v-q)))/D := by
    unfold i1FourDeterminantDouble
    rw [H k hk,i1FourPhotonCross_roots y k j hk hj,i1FourPhotonCross_roots y k l hk hl]
    change ((a+b*v)*bk)^2/(2*bk^2*(bk*bj*(v-r))*(bk*bl*(v-q))) = _
    field_simp [D, show bj ≠ 0 from hj, show bk ≠ 0 from hk, show bl ≠ 0 from hl,
      sub_ne_zero.mpr hjk.symm, sub_ne_zero.mpr hlk.symm]
    dsimp [D]
    ring
  dsimp only
  rw [i1FourPhotonFactor y j x hj,i1FourPhotonFactor y l x hl,
    i1FourPhotonFactor y k x hk,hS,hT,hU,i1FourPhotonAffineValue]
  have h := i1MixedPhoton_partialFraction_square a b hjl hjk hlk hxj hxl hxk
  dsimp only at h
  change (a+b*x)^2/(2*(bk*(x-v))^2*(bj*(x-r))*(bl*(x-q))) = _
  calc
    _ = ((a+b*x)^2/((x-r)*(x-q)*(x-v)^2))/D := by
      simp only [D, div_eq_mul_inv, mul_inv, mul_pow]
      ring
    _ = _ := by
      rw [h]
      simp only [div_eq_mul_inv]
      ring

end QED.ThreeLoopE
