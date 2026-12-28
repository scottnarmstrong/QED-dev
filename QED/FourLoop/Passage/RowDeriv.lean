/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowLegLabelStart
public import QED.FourLoop.Passage.RowStored
public import QED.FourLoop.Passage.RowEndTest
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The derivative of a further row

A further row is a function `H` with `lead * H = ∑ j, X j * G j`, where the functions `G j` satisfy
the system `e i * G i' = ∑ j, M i j * G j`. Its derivative is again a further row.

* `derivTest`: the test that a stored row is the derivative of another one. With polynomials `c`
  and `Y i` such that `Y i * e i = c * X i`, the new row has the coefficient `c * lead` and the
  entries `X' j`, where
  `X' j * lead = c * ((X j)' * lead - X j * lead') + lead * ∑ i, Y i * M i j`;
* `derivTest_sound`: the theorem about the test.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset

noncomputable section

/-- The derivative of a polynomial. -/
def dL (l : List ℤ) : List ℤ := List.rec [] (fun _ l ih => addL l (0 :: ih)) l

theorem polL_dL : ∀ l : List ℤ, polL (dL l) = derivative (polL l)
  | [] => by simp [dL]
  | c :: l => by
    change polL (addL l (0 :: dL l)) = _
    rw [polL_addL, polL_cons, polL_cons, polL_dL l, C_0, derivative_add, derivative_C,
      derivative_mul, derivative_X]
    ring

theorem aeval_polL (x : ℝ) : ∀ l : List ℤ, aeval x (polL l) = evp l x
  | [] => by simp [evp]
  | c :: l => by
    rw [polL_cons, evp_cons, map_add, map_mul, aeval_X, aeval_polL x l]
    simp

/-- All numbers of the list are zero. -/
def zeroL (l : List ℤ) : Bool := List.rec true (fun c _ ih => and (Nat.beq (Int.natAbs c) 0) ih) l

theorem polL_eq_zero : ∀ {l : List ℤ}, zeroL l = true → polL l = 0
  | [], _ => rfl
  | c :: l, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    rw [polL_cons, polL_eq_zero h2, Int.natAbs_eq_zero.1 (Nat.eq_of_beq_eq_true h1)]
    simp

/-- Two lists have the same polynomial. -/
def eqL (l l' : List ℤ) : Bool := zeroL (addL l (smulL (-1) l'))

theorem polL_eq {l l' : List ℤ} (h : eqL l l' = true) : polL l = polL l' := by
  have h1 := polL_eq_zero h
  rw [polL_addL, polL_smulL] at h1
  simp only [map_neg, map_one] at h1
  linear_combination h1

/-- The sum `∑ i, Y i * M i j`, from the column `j` of the system. -/
def colSum (Y : Further) (l : List (ℕ × List (List ℤ))) : List ℤ :=
  List.rec [] (fun p _ ih => addL (mulL (Y.get p.1) (p.2.getD 0 [])) ih) l

/-- The row `X'` is the derivative of the row `X`, for a system with `N` functions. -/
def derivTest (S : List Col) (N : ℕ) (X X' : Further) (c : List ℤ) (Y : List (ℕ × List ℤ)) : Bool :=
  eqL X'.1 (mulL c X.1) &&
  allBelow (fun i => eqL (mulL (Further.get ([], Y) i) (eqLead S i)) (mulL c (X.get i))) N &&
  allBelow (fun j => (S.getD j default).ent.all (fun p => Nat.blt p.1 N) &&
    eqL (mulL (X'.get j) X.1) (addL (mulL c (addL (mulL (dL (X.get j)) X.1)
      (smulL (-1) (mulL (X.get j) (dL X.1)))))
        (mulL X.1 (colSum ([], Y) (S.getD j default).ent)))) N

theorem aeval_colSum {Y : Further} {N : ℕ} (x : ℝ) : ∀ {l : List (ℕ × List (List ℤ))} {n : ℕ},
    incr l n = true → (∀ p ∈ l, p.1 < N) → aeval x (polL (colSum Y l)) =
      ∑ i : Fin N, evp (Y.get i) x * evp (entL i l) x := by
  intro l n hl h
  simp only [← sum_entL _ x hl]
  clear hl
  induction l with
  | nil => simp [colSum]
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    change aeval x (polL (addL (mulL (Y.get p.1) (p.2.getD 0 [])) (colSum Y l))) = _
    rw [polL_addL, polL_mulL, map_add, map_mul, ih h2, aeval_polL, aeval_polL]
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    congr 1
    rw [sum_eq_single (⟨p.1, h1⟩ : Fin N)]
    · simp
    · intro b _ hb
      rw [ite_eq_right fun h3 => hb (Fin.ext h3.symm), mul_zero]
    · simp

/-- **The derivative of a further row.** On an open set `s`, where `lead` does not vanish, let `G`
be a solution of the system and `H` the function of the row `X`. Then the derivative of `H` is the
function of the row `X'`. -/
theorem derivTest_sound {S : List Col} {N : ℕ} {X X' : Further} {c : List ℤ}
    {Y : List (ℕ × List ℤ)} (h : derivTest S N X X' c Y = true) (hS : incrs S = true)
    (hN : N ≤ S.length) {s : Set ℝ} (hs : IsOpen s) (h0 : ∀ x ∈ s, evp X.1 x ≠ 0)
    {G G' : ℝ → Fin N → ℝ} {H : ℝ → ℝ}
    (hG : ∀ x ∈ s, ∀ i, HasDerivAt (fun x => G x i) (G' x i) x)
    (hE : ∀ x ∈ s, ∀ i : Fin N, evp (eqLead S i) x * G' x i =
      ∑ j : Fin N, evp (eqCoef S i j) x * G x j)
    (hH : ∀ x ∈ s, evp X.1 x * H x = ∑ j : Fin N, evp (X.get j) x * G x j) :
    ∀ x ∈ s, DifferentiableAt ℝ H x ∧
      evp X'.1 x * deriv H x = ∑ j : Fin N, evp (X'.get j) x * G x j := by
  intro x hx
  simp only [derivTest, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hd (l : List ℤ) : HasDerivAt (evp l) (evp (dL l) x) x := by
    have h4 := (polL l).hasDerivAt_aeval x
    rw [← polL_dL, aeval_polL] at h4
    exact h4.congr_of_eventuallyEq (.of_forall fun y => (aeval_polL y l).symm)
  have e1 : evp X'.1 x = evp c x * evp X.1 x := by
    simpa only [polL_mulL, map_mul, aeval_polL] using congrArg (aeval x) (polL_eq h1)
  have e2 (i : Fin N) : evp (Further.get ([], Y) i) x * evp (eqLead S i) x =
      evp c x * evp (X.get i) x := by
    simpa only [polL_mulL, map_mul, aeval_polL] using
      congrArg (aeval x) (polL_eq (allBelow_sound h2 i i.2))
  have e3 (j : Fin N) : evp (X'.get j) x * evp X.1 x = evp c x * (evp (dL (X.get j)) x * evp X.1 x -
      evp (X.get j) x * evp (dL X.1) x) + evp X.1 x *
        ∑ i : Fin N, evp (Further.get ([], Y) i) x * evp (eqCoef S i j) x := by
    have h4 := allBelow_sound h3 j j.2
    obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).to_iff.1 h4
    have h7 := congrArg (aeval x) (polL_eq h6)
    simp only [polL_mulL, polL_addL, polL_smulL, map_mul, map_add, aeval_polL] at h7
    have h8 := aeval_colSum (Y := ([], Y)) (N := N) x
      (incrs_sound hS _ (getD_mem default S (j.2.trans_le hN)))
        fun p hp => Nat.blt_eq.mp (List.all_eq_true.1 h5 p hp)
    have h9 : aeval x (Polynomial.C (-1 : ℤ)) = (-1 : ℝ) := by simp
    rw [aeval_polL] at h8
    rw [h7, h8, h9]
    simp only [eqCoef]
    ring
  -- the derivative of `H`
  have hx0 := h0 x hx
  have h4 : H =ᶠ[nhds x] fun y => (∑ j : Fin N, evp (X.get j) y * G y j) / evp X.1 y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    rw [← hH y hy, mul_div_cancel_left₀ _ (h0 y hy)]
  have h5 := ((HasDerivAt.fun_sum (u := univ) fun j (_ : j ∈ univ) =>
    (hd (X.get (j : Fin N))).mul (hG x hx j)).div (hd X.1) hx0).congr_of_eventuallyEq h4
  refine ⟨h5.differentiableAt, ?_⟩
  rw [h5.deriv, e1]
  have h6 : evp c x * ∑ j : Fin N, evp (X.get j) x * G' x j =
      ∑ j : Fin N, (∑ i : Fin N, evp (Further.get ([], Y) i) x * evp (eqCoef S i j) x) * G x j := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← e2, mul_assoc, hE x hx i, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h7 : (∑ j : Fin N, evp (X'.get j) x * G x j) * evp X.1 x =
      evp c x * ((∑ j : Fin N, evp (dL (X.get j)) x * G x j) * evp X.1 x -
        (∑ j : Fin N, evp (X.get j) x * G x j) * evp (dL X.1) x) + evp X.1 x *
          (evp c x * ∑ j : Fin N, evp (X.get j) x * G' x j) := by
    rw [h6]
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := e3 j
    simp only [mul_sum] at this
    simp only [← mul_sum, ← sum_mul] at this ⊢
    linear_combination G x j * this
  refine mul_right_cancel₀ hx0 (Eq.trans ?_ h7.symm)
  simp only [sum_add_distrib, Pi.mul_apply]
  field_simp
  ring

/-! ### An example

For `x * F₀' = -F₀` and `x ^ 2 * F₁' = F₀ - 2 * x * F₁` the derivative of `F₀ + x * F₁` is `-F₁`,
here with the coefficient `x ^ 2`. -/

example : derivTest LabExample.sys 2 ([1], [(0, [1]), (1, [0, 1])])
    ([0, 0, 1], [(0, [0, 0]), (1, [0, 0, -1])]) [0, 0, 1] [(0, [0, 1]), (1, [0, 1])] = true := by
  decide +kernel
example : derivTest LabExample.sys 2 ([1], [(0, [1]), (1, [0, 1])])
    ([0, 0, 1], [(0, [0, 0]), (1, [0, 0, 1])]) [0, 0, 1] [(0, [0, 1]), (1, [0, 1])] = false := by
  decide +kernel
example : derivTest LabExample.sys 2 ([1], [(0, [1]), (1, [0, 1])])
    ([0, 0, 1], [(0, [0, 0]), (1, [0, 0, -1])]) [0, 0, 1] [(0, [0, 1])] = false := by
  decide +kernel

end

end QED.FourLoop.Passage.Leg
