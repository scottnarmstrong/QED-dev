/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWordTransport
public import QED.ThreeLoopE.SetEMastersI4OuterWordVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: differentiation of Chen transport

Each one-letter deletion in the transported word receives the
difference of its neighboring gap derivatives. At the cut adjacent
to the deleted letter, the two terms containing the intermediate
point cancel.
-/

@[expose] public section

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Deletion formula with a separate gap coefficient at the first letter. -/
noncomputable def i4OuterWordStartGapSum (l : α → α → ℝ) (s : α) (M : α → ℝ)
    (F : List α → ℝ → ℝ) : List α → ℝ → ℝ
  | [] => fun _ => 0
  | a :: w => fun x => (M a - l (w.headD s) a) * F w x +
    i4OuterWordGapSum l s a (fun u => F (a :: u)) w x

/-- Correction for deleting the first letter of an already accumulated reversed prefix. -/
noncomputable def i4OuterTransportCorrection (l : α → α → ℝ) (p : α) (M : α → ℝ)
    (G : List α → ℝ → ℝ) (x H : ℝ) : List α → ℝ
  | [] => 0
  | a :: u => (M a - l p a) * G u x * H

private theorem i4_outer_gap_sum_affine (l : α → α → ℝ) (s p : α)
    (c : ℝ → ℝ) (F G : List α → ℝ → ℝ) (u : List α) (x : ℝ) :
    i4OuterWordGapSum l s p (fun w z => c z * F w z - G w z) u x =
      c x * i4OuterWordGapSum l s p F u x - i4OuterWordGapSum l s p G u x := by
  induction u generalizing p F G with
  | nil => simp [i4OuterWordGapSum]
  | cons a u ih =>
    simp only [i4OuterWordGapSum]
    rw [ih a (fun w => F (a :: w)) (fun w => G (a :: w))]
    ring

private theorem i4_outer_gap_sum_zero (l : α → α → ℝ) (s p : α) (u : List α) (x : ℝ) :
    i4OuterWordGapSum l s p (fun _ _ => 0) u x = 0 := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih => simp only [i4OuterWordGapSum, mul_zero, zero_add, ih]

private theorem i4_outer_start_gap_mul_eq (l : α → α → ℝ) (s p : α) (M : α → ℝ)
    (G : List α → ℝ → ℝ) (u : List α) (x H : ℝ) :
    i4OuterWordStartGapSum l s M G u x * H =
      H * i4OuterWordGapSum l s p G u x + i4OuterTransportCorrection l p M G x H u := by
  cases u with
  | nil => simp [i4OuterWordStartGapSum, i4OuterWordGapSum, i4OuterTransportCorrection]
  | cons a u =>
    simp only [i4OuterWordStartGapSum, i4OuterWordGapSum, i4OuterTransportCorrection]
    ring

theorem i4_outer_word_transport_param_hasDerivAt
    {l : α → α → ℝ} {a b : α} {M : α → ℝ} {F G : List α → ℝ → ℝ} {x : ℝ}
    (hF : ∀ w, HasDerivAt (F w) (i4OuterWordStartGapSum l a M F w x) x)
    (hG : ∀ w, HasDerivAt (G w) (i4OuterWordStartGapSum l b M G w x) x)
    (u w : List α) :
    HasDerivAt (i4OuterWordTransport F G u w)
      (i4OuterWordGapSum l b (w.headD a) (fun v => i4OuterWordTransport F G v w) u x +
        i4OuterWordGapSum l a (u.headD b) (i4OuterWordTransport F G u) w x +
        i4OuterTransportCorrection l (w.headD a) M G x (F w x) u) x := by
  induction w generalizing u with
  | nil =>
    have h₀ : HasDerivAt (F []) 0 x := hF []
    refine ((hG u).mul h₀).congr_deriv ?_
    simp only [List.headD_nil, i4OuterWordGapSum, i4OuterWordTransport, mul_zero, add_zero]
    have h := i4_outer_start_gap_mul_eq l b a M G u x (F [] x)
    have h' : i4OuterWordGapSum l b a (fun v z => G v z * F [] z) u x =
        F [] x * i4OuterWordGapSum l b a G u x := by
      simpa only [i4_outer_gap_sum_zero, sub_zero, mul_comm (F [] _)] using
        i4_outer_gap_sum_affine l b a (F []) G (fun _ _ => 0) u x
    rw [h, h']
  | cons c w ih =>
    refine (((hG u).mul (hF (c :: w))).sub (ih (c :: u))).congr_deriv ?_
    have hU : (fun v z => i4OuterWordTransport F G v (c :: w) z) =
        fun v z => F (c :: w) z * G v z - i4OuterWordTransport F G (c :: v) w z := by
      funext v z
      simp only [i4OuterWordTransport, mul_comm (G v z)]
    have hW : (fun v z => i4OuterWordTransport F G u (c :: v) z) =
        fun v z => G u z * F (c :: v) z - i4OuterWordTransport F G (c :: u) v z := rfl
    rw [i4_outer_start_gap_mul_eq l b c M G u x (F (c :: w) x)]
    simp only [List.headD_cons, i4OuterWordGapSum, i4OuterWordStartGapSum,
      i4OuterTransportCorrection, hU, hW, i4_outer_gap_sum_affine]
    ring

theorem i4_outer_word_transport_endpoint_hasDerivAt
    {l : α → α → ℝ} {a b : α} {M : α → ℝ} {F G : List α → ℝ → ℝ} {x : ℝ}
    (hF : ∀ w, HasDerivAt (F w) (i4OuterWordStartGapSum l a M F w x) x)
    (hG : ∀ w, HasDerivAt (G w) (i4OuterWordStartGapSum l b M G w x) x)
    (w : List α) :
    HasDerivAt (i4OuterWordTransport F G [] w)
      (i4OuterWordGapSum l a b (i4OuterWordTransport F G []) w x) x := by
  simpa only [i4OuterWordGapSum, i4OuterTransportCorrection, List.headD_nil, zero_add, add_zero]
    using i4_outer_word_transport_param_hasDerivAt hF hG [] w

end QED.ThreeLoopE

end
