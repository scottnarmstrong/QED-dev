/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SmallAffine
public import QED.ThreeLoopE.SetEMastersI1SmallMoments
public import QED.ThreeLoopE.SetEMastersI1FourShape

/-!
# Small-scale outside moments on the electron chart

Outside poles have positive magnitudes of order one. In the reciprocal
dilogarithm formula the ratio of slope times pole to intercept has a
nonnegative order, so its dilogarithm stays finite.
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

/-- All six poles are the radial scale times a quotient of normalized coefficients. -/
theorem i1SmallAffine_root {a b c d t : ℝ} (ht : t ≠ 0) {r : Fin 14} (hr : 8 ≤ r.val) :
    i1FourPhotonRoot (i1ScaleAmplitudePoint t a b c d) r =
      -(t*((i1SmallAffineUnit a b c d t r).1/(i1SmallAffineUnit a b c d t r).2)) := by
  have E : (i1SmallAffineOrder r).1 = (i1SmallAffineOrder r).2+1 := by
    fin_cases r
    all_goals first | rfl | exact False.elim ((by decide : ¬8 ≤ 1) hr) |
      exact False.elim ((by decide : ¬8 ≤ 5) hr)
  unfold i1FourPhotonRoot
  rw [i1SmallAffine_eq, neg_div]
  simp only
  rw [E,pow_succ,mul_comm (t^_) t,mul_assoc,mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero _ ht)]

private theorem i1SmallAffine_relativeOrder {i : Fin 14} (hi₅ : i ≠ 5) :
    (i1SmallAffineOrder i).2+1 =
      (i1SmallAffineOrder i).1+(if i=1 then 1 else 0) := by
  fin_cases i <;> first | rfl | exact (hi₅ rfl).elim

private theorem i1SmallAffine_reciprocal {t B S R : ℝ} {m n l : ℕ} (ht : t ≠ 0)
    (h : m+1=n+l) :
    (t^m*B)*(t*R)/(t^n*S) = t^l*(B*R/S) := by
  rw [show (t^m*B)*(t*R) = t^(m+1)*(B*R) by rw [pow_succ]; ring,
    h,pow_add,mul_comm (t^n) (t^l),mul_assoc,mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ ht)]

/-- Scaling by the radial variable suppresses each outside photon moment at zero. -/
theorem tendsto_i1SmallChartOutside {a b c d : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hc : DifferentiableAt ℝ c 0) (hd : DifferentiableAt ℝ d 0)
    (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) (hc₀ : 0 < c 0) (hd₀ : 0 < d 0)
    {r i : Fin 14} (hr : 8 < r.val) (hi : i.val < 8) :
    Tendsto (fun t => t*i1FourPhotonAtPole (i1ScaleAmplitudePoint t
      (a t) (b t) (c t) (d t)) r i 1 0) (𝓝[>] 0) (𝓝 0) := by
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
  · have H := tendsto_i1SmallScale_constant (S := fun t => t^n*S i t)
      (R := fun t => t*R t) (n : ℤ) 1 (hS i) hR (hSp hi₈) hRp
      (Eventually.of_forall fun t => by rw [zpow_natCast])
      (Eventually.of_forall fun t => by rw [zpow_one])
    refine H.congr' ?_
    filter_upwards [hroot] with t ht
    rw [E, ht, show (i1LastAffine (Y t) i).1 = t^n*S i t from congrArg Prod.fst (hpow t)]
    rw [hi₅,i1LastAffine_five_slope]
  · let l : ℕ := if i=1 then 1 else 0
    let V (t : ℝ) := t^l*(B i t*R t/S i t)
    have hV : ContinuousAt V 0 := (continuousAt_id.pow l).mul
      (((hB i).mul hR).continuousAt.div (hS i).continuousAt (hSp hi₈).ne')
    have hV₀ : 0 ≤ V 0 := by
      exact mul_nonneg (pow_nonneg (le_refl 0) _) (div_pos (mul_pos (hBp hi₅) hRp) (hSp hi₈)).le
    have H := hV.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have harg : Tendsto (fun t => (t^m*B i t)*(t*R t)/(t^n*S i t)) (𝓝[>] 0)
        (𝓝 (V 0)) := by
      refine H.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
      exact (i1SmallAffine_reciprocal (show 0 < t from ht).ne'
        (i1SmallAffine_relativeOrder hi₅)).symm
    have H' := tendsto_i1SmallScale_outside (B := fun t => t^m*B i t)
      (S := fun t => t^n*S i t) (R := fun t => t*R t) (m : ℤ) (n : ℤ) 1
      (hB i) (hS i) hR (hBp hi₅) (hSp hi₈) hRp
      (Eventually.of_forall fun _ => by rw [zpow_natCast])
      (Eventually.of_forall fun _ => by rw [zpow_natCast])
      (Eventually.of_forall fun _ => by rw [zpow_one]) hV₀ harg
    refine H'.congr' ?_
    filter_upwards [hroot] with t ht
    rw [E, ht, hpow]

end QED.ThreeLoopE
