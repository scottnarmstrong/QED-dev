/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.ThreeLoopE.SetEMastersI1SmallOutside
public import QED.ThreeLoopE.SetEMastersI1UpperLaurentMoment

/-!
# Leading outside photon moments at zero radial scale

The constant-slope, reciprocal and direct Laurent formulas give
the leading logarithms without multiplying by the radial scale.
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

/-- Leading model of an outside simple photon moment. -/
@[expose] noncomputable def i1SmallOutsideModel
    (a b c d : ℝ) (r i : Fin 14) (t : ℝ) : ℝ :=
  let U := i1SmallAffineUnit a b c d 0
  let R := (U r).1/(U r).2
  let B := (U i).2
  let S := (U i).1
  let m := ((i1SmallAffineOrder i).2 : ℤ)
  if i = 5 then 0 else if i = 1 then π^2/6 else
    -(i1BoundaryLogModel m B t*i1BoundaryLogModel 1 R t+
      (i1BoundaryLogModel 1 R t)^2/2+i1DilogRatioValue (S/(B*R)))

/-- The error in the outside model tends to zero at zero scale. -/
theorem tendsto_i1SmallOutsideError {a b c d : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hc : DifferentiableAt ℝ c 0) (hd : DifferentiableAt ℝ d 0)
    (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) (hc₀ : 0 < c 0) (hd₀ : 0 < d 0)
    {r i : Fin 14} (hr : 8 < r.val) (hi : i.val < 8) :
    Tendsto (fun t => i1FourPhotonAtPole (i1ScaleAmplitudePoint t
      (a t) (b t) (c t) (d t)) r i 1 0 -
      i1SmallOutsideModel (a 0) (b 0) (c 0) (d 0) r i t) (𝓝[>] 0) (𝓝 0) := by
  let Y (t : ℝ) := i1ScaleAmplitudePoint t (a t) (b t) (c t) (d t)
  let U (j : Fin 14) (t : ℝ) := i1SmallAffineUnit (a t) (b t) (c t) (d t) t j
  let S (j : Fin 14) (t : ℝ) := (U j t).1
  let B (j : Fin 14) (t : ℝ) := (U j t).2
  let R (t : ℝ) := S r t/B r t
  have hr₅ : r ≠ 5 := by intro h; subst r; exact (by decide : ¬8 < (5 : Fin 14).val) hr
  have hr₈ : r ≠ 8 := by intro h; subst r; exact (by decide : ¬8 < (8 : Fin 14).val) hr
  have hi₈ : i ≠ 8 := by intro h; subst i; exact (by decide : ¬(8 : Fin 14).val < 8) hi
  have hS (j : Fin 14) : DifferentiableAt ℝ (S j) 0 :=
    differentiableAt_i1SmallAffineUnit_intercept ha hb hc hd j
  have hB (j : Fin 14) : DifferentiableAt ℝ (B j) 0 :=
    differentiableAt_i1SmallAffineUnit_slope ha hb hc hd j
  have hSp {j : Fin 14} (h : j ≠ 8) : 0 < S j 0 :=
    i1SmallAffineUnit_intercept_pos ha₀ hb₀ hc₀ hd₀ h
  have hBp {j : Fin 14} (h : j ≠ 5) : 0 < B j 0 :=
    i1SmallAffineUnit_slope_pos _ _ ha₀ hc₀ h
  have hR : DifferentiableAt ℝ R 0 := (hS r).div (hB r) (hBp hr₅).ne'
  have hRp : 0 < R 0 := div_pos (hSp hr₈) (hBp hr₅)
  let n := (i1SmallAffineOrder i).1
  let m := (i1SmallAffineOrder i).2
  have hroot : ∀ᶠ t in 𝓝[>] 0, i1FourPhotonRoot (Y t) r = -(t*R t) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
    exact i1SmallAffine_root (show 0 < t from ht).ne' hr.le
  have hpow (t : ℝ) : i1LastAffine (Y t) i = (t^n*S i t,t^m*B i t) :=
    i1SmallAffine_eq _ _ _ _ _ _
  have E (t : ℝ) : i1FourPhotonAtPole (Y t) r i 1 0 =
      i1LastPoleMoment ((i1LastAffine (Y t) i).2) ((i1LastAffine (Y t) i).1)
        (i1FourPhotonRoot (Y t) r) 1 0 := by
    simp only [i1FourPhotonAtPole,hr₈,ite_false]
  by_cases hi₅ : i = 5
  · subst i
    have H := tendsto_i1LaurentConstantMoment 0 1 (hS 5) hR
      (hSp (by decide)) hRp
    refine H.congr' ?_
    filter_upwards [hroot] with t ht
    rw [E, ht, show (i1LastAffine (Y t) 5).1 = t^n*S 5 t from congrArg Prod.fst (hpow t)]
    rw [i1LastAffine_five_slope]
    have hS0 : S 5 0 = 1 := by simp [S,U,i1SmallAffineUnit]
    simp [i1SmallOutsideModel,i1BoundaryLogModel,hS0,n,i1SmallAffineOrder,pow_zero]
  · by_cases hi₁ : i = 1
    · subst i
      have H := tendsto_i1LaurentOutsideReciprocal 0 0 1 1 (hB 1) (hS 1) hR
        (hBp (by decide)) (hSp (by decide)) hRp (by decide) (by decide)
      refine H.congr' ?_
      filter_upwards [hroot] with t ht
      rw [E, ht, hpow]
      have hB0 : B 1 0 = 1 := by rfl
      have hS0 : S 1 0 = 1 := by simp [S,U,i1SmallAffineUnit]
      simp [i1SmallOutsideModel,i1BoundaryLogModel,hB0,hS0,m,n,i1SmallAffineOrder]
    · have hmn : (n : ℤ) = m+1 := by
        fin_cases i <;> first | rfl | exact (hi₁ rfl).elim | exact (hi₅ rfl).elim
      have H := tendsto_i1LaurentOutsideDirect (m : ℤ) (n : ℤ) 1
        (hB i) (hS i) hR (hBp hi₅) (hSp hi₈) hRp hmn
      refine H.congr' ?_
      filter_upwards [hroot] with t ht
      rw [E, ht, hpow]
      simp only [i1SmallOutsideModel,hi₅,hi₁,ite_false,zpow_natCast,zpow_one]
      ring

end QED.ThreeLoopE
