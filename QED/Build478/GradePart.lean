/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradeMask
public import QED.Build478.DivApply
public import QED.Build478.QuickProof
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recovering the two identities for each column with a separate grade
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded

open Polynomial QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB QED.FourLoop.GroupV.LegsB.Ratio
open QED.Quadrature.ComplexPanel (bindN_eq bindZ_eq)

noncomputable section

private theorem intMul (x y : ℤ) : Int.mul x y = x * y := rfl
private theorem intAdd (x y : ℤ) : Int.add x y = x + y := rfl
private theorem intSub (x y : ℤ) : Int.sub x y = x - y := rfl

/-- The digit sum of two masked words fits below the radix minus one. -/
def Room (s : Spec) : Prop := s.n * (2 ^ s.e + 2 ^ s.e) < 2 ^ s.w - 1

/-- The row is divisible and the divided residual satisfies its own sum bound. -/
def Certified (s : Spec) (f p m : ℤ[X]) (bound : ℕ) : Prop :=
  ∃ Z g : ℤ[X], p = Z * f ∧ Divide.Small s.n s.a Z ∧ Graded s.n s.e bound g ∧
    C (s.Q : ℤ) * derivative Z * f + C (s.R : ℤ) * m = g * f

/-- Forgetting the sum bound retains the ordinary division certificate. -/
theorem Certified.good {s : Spec} {f p m : ℤ[X]} {b : ℕ} (h : Certified s f p m b) :
    Good s f p m := by
  obtain ⟨Z, g, hp, hz, hg, he⟩ := h
  exact ⟨Z, g, hp, hz, hg.1, he⟩

/-- The two checked divisions give both polynomial identities with the graded bound. -/
theorem finish_sound {s : Spec} {f p m : ℤ[X]} {P H A D b : ℕ}
    (hw : Width s f P H A D) (hs : Room s) (hp : CfLe p P) (hr : CfLe (raw s.Q s.R p m) H)
    (h : finish s b (p.eval (2 ^ s.w)) ((raw s.Q s.R p m).eval (2 ^ s.w)) = true) :
    Certified s f p m b := by
  rw [finish, Bool.and_eq_true, hw.value, hw.slope] at h
  obtain ⟨Z, hz, hz'⟩ := Divide.sound hp hw.size hw.lead hw.narrow h.1
  let r := raw s.Q s.R p m
  let t := C (s.Q : ℤ) * X * derivative f
  have ht : MulLe t (s.Q * D) := by
    simpa only [Int.natAbs_natCast, mul_one] using
      ((MulLe.C (s.Q : ℤ)).mul MulLe.X).mul hw.der
  have hb : CfLe (r * f - p * t) (H * A + P * (s.Q * D)) := by
    intro k
    rw [coeff_sub, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (hw.size r H hr k) (ht p P hp k))
  have hq : MulLe (X * (f * f)) (A * A) := by
    simpa only [one_mul] using MulLe.X.mul (hw.size.mul hw.size)
  have hk : divide s.w s.n s.e ((X * (f * f)).eval (2 ^ s.w)).natAbs
      ((r * f - p * t).eval (2 ^ s.w)).natAbs b = true := by
    simpa only [r, t, eval_mul, eval_sub, eval_C, eval_X, Int.natAbs_mul, Int.natAbs_pow,
      Int.ofNat_eq_natCast, intMul, intSub, Nat.mul_eq, Nat.pow_eq, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, show (2 : ℤ).natAbs = 2 from rfl] using h.2
  obtain ⟨g, hg, hg'⟩ := divide_sound hb hq hw.residual hw.loose hs hk
  refine ⟨Z, g, hz, hz', hg', ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (X_ne_zero (R := ℤ)) hw.positive)
  dsimp only [r, t, raw] at hg
  rw [hz, derivative_mul] at hg
  linear_combination hg

variable {L : LegData} {U : ITree Vals} {S : List Col} {Y : List ℕ} {b : ℕ → ℕ}

/-- A checked column has the required entry lengths and the computed pair of evaluations. -/
theorem one_sound {s : Spec} {j d : ℕ} {c : Col} (hy : Powers L Y)
    (hpre : Prepared L U) (hv : L.v ≤ L.w) (hT : L.M ≤ 2 ^ L.T)
    (hw : s.w = L.w) (hQ : s.Q = L.Q) (hR : s.R = L.R)
    (h : one s U L.pieces.2 (lowSlope L) Y j c d = true) :
    (first c.e).length ≤ L.D + 1 ∧ (∀ e ∈ c.ent, (first e.2).length ≤ L.D + 1) ∧
    finish s d ((lead L j c).eval (2 ^ s.w))
      ((raw s.Q s.R (lead L j c) (terms L c.ent)).eval (2 ^ s.w)) = true := by
  have hup := values hpre hv hT
  rw [one, bindZ_eq, bindZ_eq, (hup j).1, (hup j).2] at h
  obtain ⟨hl, h⟩ := entry hy h
  obtain ⟨_, h⟩ := entry hy h
  rw [Quick.sum_eq] at h
  obtain ⟨hs, ht⟩ := accum_sound hy (fun i => (hup i).1) h
  refine ⟨hl, hs, ?_⟩
  rw [hw, hQ, hR, raw, Ratio.lead, derivative_mul, mul_add (C (L.Q : ℤ)),
    mul_left_comm (C (L.Q : ℤ)) (L.u j 0 0),
    chart_derivative hl]
  simp only [zero_add, intAdd, intMul, intSub, Nat.mul_eq, Nat.pow_eq,
    Int.ofNat_eq_natCast, eval_add, eval_mul, eval_C, eval_X, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, hw, hQ, hR] at ht ⊢
  rw [← ht]
  congr 1
  ring

/-- Extract the absolute index and grade of a checked column in the slice. -/
theorem of_many {s : Spec} {low lowS : ℕ} :
    ∀ {S : List Col} {j : ℕ}, many s U low lowS Y b S j = true →
      ∀ k < S.length, one s U low lowS Y (j + k) (S.getD k default) (b (j + k)) = true
  | [], _, _, _, hk => by simp at hk
  | c :: cs, j, h, k, hk => by
    change and (one s U low lowS Y j c (b j)) (many s U low lowS Y b cs (j + 1)) = true at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [List.getD_cons_succ, show j + (k + 1) = j + 1 + k by omega]
      exact of_many h.2 k (Nat.lt_of_succ_lt_succ hk)

/-- Every column of the checked range satisfies the two identities and its sum bound. -/
theorem part_sound {f : ℤ[X]} {F F' : ℤ} {A D e a j m₁ m₂ : ℕ}
    (hpre : Prepared L U) (hv : L.v ≤ L.w) (hT : L.M ≤ 2 ^ L.T)
    (hm : sumTest S m₁ m₂ = true)
    (hw : Width (spec L e a F F') f (pBound L m₁) (rBound L m₁ m₂) A D)
    (hs : Room (spec L e a F F')) (h : part U S L e a F F' b j = true)
    (k : ℕ) (hk : k < S.length) :
    Certified (spec L e a F F') f (lead L (j + k) (S.getD k default))
      (terms L (S.getD k default).ent) (b (j + k)) := by
  unfold part at h
  rw [bindZ_eq, bindZ_eq, bindN_eq, withPieces_eq, withMasks_eq, slopeK_eq, withFun_eq] at h
  let g := fun k => Nat.mul (Nat.pow (Nat.add L.C (Nat.mul L.R (Nat.pow 2 L.w))) k)
    (Nat.pow L.Q (Nat.sub L.D k))
  let Y := (List.range' 0 (L.D + 1)).map g
  have hy : Powers L Y := by
    have hn : Y.length = L.D + 1 := by simp [Y]
    refine ⟨hn, fun i hi => ?_⟩
    rw [getD_of_lt 0 _ (by rw [hn]; omega)]
    simp [Y, g, finGeo]
  obtain ⟨hl, ht, he⟩ := one_sound (s := spec L e a F F') hy hpre hv hT
    rfl rfl rfl (of_many h k hk)
  have hj := sumTest_sound hm _ (getD_mem default S hk)
  obtain ⟨hp, hr⟩ := pair_bound (j := j + k) (small_u hpre hv) hj hl ht
  exact finish_sound hw hs hp hr he

/-- A list of the indicated length has the certificates at the given offset. -/
def RangeOk (L : LegData) (s : Spec) (f : ℤ[X]) (b : ℕ → ℕ) (j n : ℕ) (S : List Col) : Prop :=
  S.length = n ∧ ∀ k < S.length, Certified s f (lead L (j + k) (S.getD k default))
    (terms L (S.getD k default).ent) (b (j + k))

/-- Concatenating consecutive checked lists preserves all indices and grades. -/
theorem join {s : Spec} {f : ℤ[X]} {T : List Col} {j n m : ℕ}
    (h₁ : RangeOk L s f b j n S) (h₂ : RangeOk L s f b (j + n) m T) :
    RangeOk L s f b j (n + m) (S ++ T) := by
  refine ⟨by rw [List.length_append, h₁.1, h₂.1], fun k hk => ?_⟩
  rw [List.length_append] at hk
  by_cases h : k < S.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h,
      ← List.getD_eq_getElem?_getD]
    exact h₁.2 k h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      ← List.getD_eq_getElem?_getD]
    have hn := h₁.1
    have h' := h₂.2 (k - S.length) (by omega)
    rwa [show j + n + (k - S.length) = j + k by omega] at h'

end

end QED.FourLoop.GroupV.LegsGraded
