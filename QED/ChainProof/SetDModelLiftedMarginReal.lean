/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedMargin
import Mathlib.Tactic.Linarith

/-!
# Real radial powers from the integer parity certificate

The certificate stores twice the logarithmic margin. The ordinary radial
integration instead gives a signed U power and a natural F power. Their
orders agree because the total centered degree is even.
-/

public section

open QED.ChainProof.SetDWard

namespace QED.ChainProof.SetDModel

/-- Centered factors in the extra closed-denominator choices. -/
@[expose] def sdModelLiftCenter (l : List (Fin 8 × Fin 4)) : List (Fin 8) :=
  l.flatMap fun t =>
    if t.2 = 1 then [t.1, t.1] else if t.2 = 3 then [t.1] else []

/-- Shift factors in the extra closed-denominator choices. -/
@[expose] def sdModelLiftShift (l : List (Fin 8 × Fin 4)) : List (Fin 8) :=
  l.flatMap fun t =>
    if t.2 = 2 then [t.1, t.1] else if t.2 = 3 then [t.1] else []

private theorem order_eq_split (R : SdSoftRay) (l : List (Fin 8 × Fin 4)) :
    (l.map fun t => sdModelClosedLiftOrder R t.1 t.2).sum =
      ((sdModelLiftCenter l).map (sdModelCenterOrder R)).sum +
        ((sdModelLiftShift l).map (sdModelShiftOrder R)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rcases t with ⟨i, s⟩
    rw [List.map_cons, List.sum_cons, ih]
    fin_cases s <;>
      simp [sdModelLiftCenter, sdModelLiftShift, sdModelClosedLiftOrder, List.flatMap_cons,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

private theorem centerEval (R : SdSoftRay) (l : List (Fin 8)) :
    (((l.map (sdModelCenterOrder R)).sum : ℤ) : ℝ) =
      (sdSoftLineOrder l R.h : ℝ) + l.length * ((R.f : ℝ) - 2 * R.u) := by
  induction l with
  | nil => simp [sdSoftLineOrder]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.cast_add, sdSoftLineOrder,
      Nat.cast_add, Nat.cast_one, sdModelCenterOrder, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat] at ih ⊢
    rw [ih]
    ring

private theorem shiftEval (R : SdSoftRay) (l : List (Fin 8)) :
    (((l.map (sdModelShiftOrder R)).sum : ℤ) : ℝ) =
      2 * ((sdSoftLineOrder l R.s : ℝ) - l.length * (R.u : ℝ)) := by
  induction l with
  | nil => simp [sdSoftLineOrder]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.cast_add, sdSoftLineOrder,
      Nat.cast_add, Nat.cast_one, sdModelShiftOrder, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat] at ih ⊢
    rw [ih]
    ring

/-- A certified lifted moment satisfies the signed angular exponent inequality
used for the integrable monomial majorant. -/
theorem sdModel_liftedRay_real_bound (R : SdSoftRay) (hR : sdModelLiftedRayCheck R = true)
    (g : Fin 3) (j : Fin 4) (bump : Bool) (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (hword : sdModelLiftChoice g j bump state = true)
    (l : List (Fin 8 × Fin 4)) (hl : l.map Prod.fst = sdModelLiftExtra g j bump)
    (hpar : ((l.filter fun t => t.2 == 3).length % 2 == 1) =
      ((sdMomentCenter g j bump state open₃ open₄).length % 2 == 1))
    (hk : ((sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l).length) ≤ 14)
    (he : (sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l).length % 2 = 0) :
    let center := sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l
    let shift := sdMomentShift g j bump state ++ sdModelLiftShift l
    let den := sdMomentDenom g j bump ++ sdModelLiftExtra g j bump
    ((center.length : ℝ) + shift.length - 6) * R.u +
      ((8 - center.length / 2 : ℕ) : ℝ) * R.f -
      (sdSoftLineOrder center R.h : ℝ) / 2 - (sdSoftLineOrder shift R.s : ℝ) ≤
      (25 / 26 : ℝ) * (sdSoftLineOrder den R.w : ℝ) := by
  intro center shift den
  let d := sdSoftLineOrder den R.w
  have hh := sdModel_liftedRayCheck_sound R hR g j bump state open₃ open₄ hword l hl hpar
  simp only [order_eq_split] at hh
  have hsum : (d : ℤ) ≤ 13 * (2 * (d : ℤ) + 12 * R.u - 16 * R.f +
      (center.map (sdModelCenterOrder R)).sum + (shift.map (sdModelShiftOrder R)).sum) := by
    simp only [d, den, center, shift, List.map_append, List.sum_append]
    omega
  have hr : (d : ℝ) ≤ 13 * (2 * (d : ℝ) + 12 * R.u - 16 * R.f +
      (((center.map (sdModelCenterOrder R)).sum : ℤ) : ℝ) +
      (((shift.map (sdModelShiftOrder R)).sum : ℤ) : ℝ)) := by exact_mod_cast hsum
  rw [centerEval, shiftEval] at hr
  have hk' : center.length / 2 ≤ 8 := by change center.length ≤ 14 at hk; omega
  have hdiv : ((center.length / 2 : ℕ) : ℝ) = (center.length : ℝ) / 2 := by
    have hh : 2 * (center.length / 2) = center.length := by
      change center.length % 2 = 0 at he
      omega
    have hh' : 2 * ((center.length / 2 : ℕ) : ℝ) = (center.length : ℝ) := by
      exact_mod_cast hh
    linarith
  rw [Nat.cast_sub hk', hdiv]
  change _ ≤ (25 / 26 : ℝ) * d
  linarith only [hr]

end QED.ChainProof.SetDModel
