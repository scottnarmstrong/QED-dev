/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Möbius normalization of the three scale poles

The ratio of the two affine scale factors sends their zeros to zero
and infinity and their coincidence to one. In adjacent-pair
coordinates the upper scale endpoint is independent of the pair
fraction. Both pushed-forward coefficients are rational derivatives
in that fraction.
-/

public section

open Set

namespace QED.ThreeLoopE

/-- The ratio of the two affine factors in the electron scale. -/
@[expose] noncomputable def i1ScaleMobius (a d α β s : ℝ) : ℝ := (a+α*s)/(d+β*s)

/-- Its inverse coordinate away from the limit of the ratio at infinity. -/
@[expose] noncomputable def i1ScaleMobiusInv (a d α β z : ℝ) : ℝ := (a-z*d)/(z*β-α)

/-- Derivative of the normalized scale. -/
theorem hasDerivAt_i1ScaleMobius {a d α β s : ℝ} (hM : d+β*s ≠ 0) :
    HasDerivAt (i1ScaleMobius a d α β) (-(a*β-d*α)/(d+β*s)^2) s := by
  have ha : HasDerivAt (fun x : ℝ => a+α*x) α s := by
    simpa only [mul_one, zero_add] using
      (hasDerivAt_const s a).fun_add ((hasDerivAt_id' s).const_mul α)
  have hd : HasDerivAt (fun x : ℝ => d+β*x) β s := by
    simpa only [mul_one, zero_add] using
      (hasDerivAt_const s d).fun_add ((hasDerivAt_id' s).const_mul β)
  refine (ha.fun_div hd hM).congr_deriv ?_
  congr 1
  ring

private theorem i1ScaleMobius_gap {a d α β s : ℝ} (hM : d+β*s ≠ 0) :
    i1ScaleMobius a d α β s * β - α = (a*β-d*α)/(d+β*s) := by
  unfold i1ScaleMobius
  apply (eq_div_iff hM).mpr
  rw [sub_mul, mul_right_comm, div_mul_cancel₀ _ hM]
  ring

private theorem i1ScaleMobius_gap_left {a d α β s : ℝ} (hd : d ≠ 0)
    (hM : d+β*s ≠ 0) :
    a/d - i1ScaleMobius a d α β s = (a*β-d*α)*s/(d*(d+β*s)) := by
  unfold i1ScaleMobius
  apply (eq_div_iff (mul_ne_zero hd hM)).mpr
  rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ hd]
  have he : ((a+α*s)/(d+β*s))*(d*(d+β*s)) = (a+α*s)*d := by
    rw [mul_comm d, ← mul_assoc, div_mul_cancel₀ _ hM]
  rw [he]
  ring

/-- The scale ratio is invertible when its affine factors are linearly independent. -/
theorem i1ScaleMobius_leftInverse {a d α β s : ℝ} (hΔ : a*β-d*α ≠ 0)
    (hM : d+β*s ≠ 0) :
    i1ScaleMobiusInv a d α β (i1ScaleMobius a d α β s) = s := by
  unfold i1ScaleMobiusInv
  rw [i1ScaleMobius_gap hM]
  apply (div_eq_iff (div_ne_zero hΔ hM)).mpr
  unfold i1ScaleMobius
  have H : ((a+α*s)/(d+β*s))*d = ((a+α*s)*d)/(d+β*s) := div_mul_eq_mul_div ..
  rw [H, sub_div' hM, ← mul_div_assoc]
  congr 1
  ring

/-- The ratio parametrizes the open interval between its two radial endpoint values. -/
theorem i1ScaleMobius_image {a d α β : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hΔ : a*β-d*α ≠ 0) :
    i1ScaleMobius a d α β '' Ioi (0 : ℝ) = Ioo (min (a/d) (α/β)) (max (a/d) (α/β)) := by
  have hpos (s : ℝ) (hs : 0 < s) : 0 < d+β*s := by positivity
  have hgap (s : ℝ) (hs : 0 < s) :
      i1ScaleMobius a d α β s - α/β = (a*β-d*α)/(β*(d+β*s)) := by
    apply (sub_eq_iff_eq_add).mpr
    have H := i1ScaleMobius_gap (a := a) (α := α) (hpos s hs).ne'
    field_simp [hβ.ne', (hpos s hs).ne'] at H ⊢
    linarith
  have he : a/d - α/β = (a*β-d*α)/(d*β) := by
    field_simp
  rcases lt_or_gt_of_ne hΔ with h | h
  · have hends : a/d < α/β := sub_neg.mp (he.trans_lt (div_neg_of_neg_of_pos h (by positivity)))
    rw [min_eq_left hends.le, max_eq_right hends.le]
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      have hs' : 0 < s := hs
      have H := i1ScaleMobius_gap_left hd.ne' (hpos s hs').ne' (a := a) (α := α)
      exact ⟨sub_neg.mp (H.trans_lt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hs')
        (by positivity))), sub_neg.mp ((hgap s hs').trans_lt
          (div_neg_of_neg_of_pos h (by positivity)))⟩
    · intro hz
      have hN : a-z*d < 0 := sub_neg.mpr ((div_lt_iff₀ hd).mp hz.1)
      have hD : z*β-α < 0 := sub_neg.mpr ((lt_div_iff₀ hβ).mp hz.2)
      let s := i1ScaleMobiusInv a d α β z
      have hs : 0 < s := div_pos_of_neg_of_neg hN hD
      refine ⟨s,hs,?_⟩
      unfold i1ScaleMobius
      apply (div_eq_iff (hpos s hs).ne').mpr
      dsimp [s, i1ScaleMobiusInv]
      field_simp [hD.ne]
      ring
  · have hends : α/β < a/d := sub_pos.mp (he.trans_gt (div_pos h (by positivity)))
    rw [min_eq_right hends.le, max_eq_left hends.le]
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      have hs' : 0 < s := hs
      have H := i1ScaleMobius_gap_left hd.ne' (hpos s hs').ne' (a := a) (α := α)
      exact ⟨sub_pos.mp ((hgap s hs').trans_gt (div_pos h (by positivity))),
        sub_pos.mp (H.trans_gt (div_pos (mul_pos h hs') (by positivity)))⟩
    · intro hz
      have hN : 0 < a-z*d := sub_pos.mpr ((lt_div_iff₀ hd).mp hz.2)
      have hD : 0 < z*β-α := sub_pos.mpr ((div_lt_iff₀ hβ).mp hz.1)
      let s := i1ScaleMobiusInv a d α β z
      have hs : 0 < s := div_pos hN hD
      refine ⟨s,hs,?_⟩
      unfold i1ScaleMobius
      apply (div_eq_iff (hpos s hs).ne').mpr
      dsimp [s, i1ScaleMobiusInv]
      field_simp [hD.ne']
      ring

/-- Pulling the two simple scale forms back by the ratio recovers their original density. -/
theorem i1ScaleMobius_forms {a d α β s : ℝ} (hΔ : a*β-d*α ≠ 0)
    (hL : a+α*s ≠ 0) (hM : d+β*s ≠ 0) (hK : a+α*s-(d+β*s) ≠ 0) :
    let z := i1ScaleMobius a d α β s
    let Δ := a*β-d*α
    let J := -Δ/(d+β*s)^2
    (-(β*z-α)/(2*Δ^2*z^2*(z-1))*J = 1/(2*(a+α*s)^2*(a+α*s-(d+β*s))) ∧
      (β*z-α)/(2*Δ^2*(z-1))*J = -1/(2*(d+β*s)^2*(a+α*s-(d+β*s)))) := by
  let L := a+α*s
  let M := d+β*s
  let Δ := a*β-d*α
  let z := i1ScaleMobius a d α β s
  change -(β*z-α)/(2*Δ^2*z^2*(z-1))*(-Δ/M^2) = 1/(2*L^2*(L-M)) ∧
    (β*z-α)/(2*Δ^2*(z-1))*(-Δ/M^2) = -1/(2*M^2*(L-M))
  have hZ : z-1 = (L-M)/M := by
    change L/M-1 = _
    rw [div_sub' (show M ≠ 0 from hM), mul_one]
  rw [mul_comm β z, i1ScaleMobius_gap hM, hZ]
  change -(Δ/M)/(2*Δ^2*(L/M)^2*((L-M)/M))*(-Δ/M^2) = 1/(2*L^2*(L-M)) ∧
    (Δ/M)/(2*Δ^2*((L-M)/M))*(-Δ/M^2) = -1/(2*M^2*(L-M))
  have hK' : L-M ≠ 0 := hK
  have hL' : L ≠ 0 := hL
  have hM' : M ≠ 0 := hM
  have hΔ' : Δ ≠ 0 := hΔ
  constructor <;> field_simp

/-- In adjacent-pair coordinates the ratio at infinity is independent of the pair fraction. -/
theorem i1ScaleMobius_adjacent_infty {A p q : ℝ}
    (hA₀ : 0 < A) (hA₁ : A < 1) (hp : p < 1) :
    (A*(1-A)*(1-q))/(A*(1-A)*(1-p)) = (1-q)/(1-p) := by
  field_simp [hA₀.ne', (sub_pos.mpr hA₁).ne', (sub_pos.mpr hp).ne']

end QED.ThreeLoopE
