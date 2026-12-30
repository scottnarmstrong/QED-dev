/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.Build478.DivRead
public import QED.Build478.DivReal
import Mathlib.Tactic.Ring

/-!
# Width bounds and soundness for a range of divided columns
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB.Ratio

open Polynomial Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN_eq bindZ_eq)

noncomputable section

variable {L : LegData} {U : ITree Vals} {S : List Col} {m₁ m₂ : ℕ}

/-- Growth factor of the unshifted chart. -/
def growth (L : LegData) : ℕ := max (L.C + L.R) L.Q ^ L.D

/-- A bound for a coefficient of a leading product. -/
def pBound (L : LegData) (m₁ : ℕ) : ℕ := 2 ^ L.v * (m₁ * growth L)

/-- A bound for the original ordinary residual multiplied by X. -/
def rBound (L : LegData) (m₁ m₂ : ℕ) : ℕ :=
  2 ^ L.v * growth L * (m₁ * (L.Q * (L.M + 1) + L.R * (L.D + 1)) + L.R * m₂)

/-- Parameters used by the ordinary test. -/
def spec (L : LegData) (e a : ℕ) (f df : ℤ) : Spec := ⟨L.w, L.n, e, a, L.Q, L.R, f, df⟩

/-- Bound the polynomial of the first order using the sum over all orders. -/
theorem first_le (l : List (List ℤ)) : absSum (first l) ≤ sumAbs l := by
  cases l with
  | nil => exact Nat.le_refl 0
  | cons a l => exact Nat.le_add_right (absSum a) (sumAbs l)

/-- Effect of a column entry on the maximum coefficient of a multiplier. -/
theorem chart_mul {l : List ℤ} (hl : l.length ≤ L.D + 1) :
    MulLe (chart L l) (absSum l * growth L) := by
  have hy : MulLe (C (L.C : ℤ) + C (L.R : ℤ) * X) (L.C + L.R) := by
    simpa using (MulLe.C (L.C : ℤ)).add ((MulLe.C (L.R : ℤ)).mul MulLe.X)
  refine pol_mulLe (D := L.D) (fun k hk => ?_) (by simpa)
  refine ((hy.pow k).mul (MulLe.C ((L.Q : ℤ) ^ (L.D - k)))).mono ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  calc _ ≤ max (L.C + L.R) L.Q ^ k * max (L.C + L.R) L.Q ^ (L.D - k) := by
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = growth L := by rw [← pow_add, Nat.add_sub_cancel' hk]; rfl

/-- A prepared leg bounds all the coefficients of its multipliers. -/
theorem small_u (h : Prepared L U) (hv : L.v ≤ L.w) (i : ℕ) :
    CfLe (L.u i 0 0) (2 ^ L.v) :=
  cfLe_legPol (fits_of_land hv h.1) fun j us hu x hx =>
    fits_of_land hv ((treeK_sound h.2.1).1 j us hu x hx)

/-- The sum of matrix products obeys the bound from the sum of absolute coefficients. -/
theorem terms_bound (hu : ∀ i, CfLe (L.u i 0 0) (2 ^ L.v)) :
    ∀ es, (∀ e ∈ es, (first e.2).length ≤ L.D + 1) →
      CfLe (terms L es) (2 ^ L.v * (entSum es * growth L))
  | [], _ => CfLe.zero _
  | e :: es, h => by
    obtain ⟨hl, ht⟩ := List.forall_mem_cons.mp h
    have hb := (chart_mul hl).mono (Nat.mul_le_mul_right _ (first_le e.2))
    refine ((hb _ _ (hu e.1)).add (terms_bound hu es ht)).mono ?_
    rw [show entSum (e :: es) = sumAbs e.2 + entSum es from rfl]
    exact le_of_eq (by ring)

/-- Bounds for both of the polynomials entering the divisions. -/
theorem pair_bound {j : ℕ} {c : Col} (hu : ∀ i, CfLe (L.u i 0 0) (2 ^ L.v))
    (hm : sumAbs c.e ≤ m₁ ∧ entSum c.ent ≤ m₂) (hl : (first c.e).length ≤ L.D + 1)
    (ht : ∀ e ∈ c.ent, (first e.2).length ≤ L.D + 1) :
    CfLe (lead L j c) (pBound L m₁) ∧
    CfLe (raw L.Q L.R (lead L j c) (terms L c.ent)) (rBound L m₁ m₂) := by
  have hb := (first_le c.e).trans hm.1
  have he := (chart_mul hl).mono (Nat.mul_le_mul_right _ hb)
  refine ⟨he _ _ (hu j), ?_⟩
  have hd := (chart_mul ((length_derL _).trans_le ((Nat.sub_le _ _).trans hl))).mono
    (Nat.mul_le_mul_right _ ((absSum_derL hl).trans (Nat.mul_le_mul_left _ hb)))
  have hk : CfLe (X * derivative (L.u j 0 0)) ((L.M + 1) * 2 ^ L.v) := by
    have h1 := cfLe_slope (M := L.M) (hu j) fun k hk => coeff_upol_eq_zero hk
    have h2 : CfLe (-L.u j 0 0) (2 ^ L.v) := fun k => by simpa using hu j k
    simpa only [add_mul, one_mul, add_right_comm (L.u j 0 0), add_neg_cancel, zero_add] using
      h1.add h2
  have hq : MulLe (C (L.Q : ℤ)) L.Q := by simpa using MulLe.C (L.Q : ℤ)
  have hr : MulLe (C (L.R : ℤ)) L.R := by simpa using MulLe.C (L.R : ℤ)
  have h1 := hq.mul he _ _ hk
  have h2 := (hr.mul MulLe.X).mul hd _ _ (hu j)
  have h3 := hr.mul MulLe.X _ _ ((terms_bound hu c.ent ht).mono
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm.2)))
  have hex : raw L.Q L.R (lead L j c) (terms L c.ent) =
      X * derivative (L.u j 0 0) * (C (L.Q : ℤ) * chart L (first c.e)) +
      L.u j 0 0 * (C (L.R : ℤ) * X * chart L (derL (first c.e))) +
      terms L c.ent * (C (L.R : ℤ) * X) := by
    rw [raw, lead, derivative_mul, mul_add (C (L.Q : ℤ)),
      mul_left_comm (C (L.Q : ℤ)) (L.u j 0 0), chart_derivative hl]
    ring
  rw [hex]
  exact ((h1.add h2).add h3).mono (le_of_eq (by unfold rBound; ring))

/-- Extract the single-column test with the correct absolute index. -/
theorem of_many {s : Spec} {low lowS : ℕ} {Y : List ℕ} :
    ∀ {S : List Col} {j : ℕ}, many s U low lowS Y S j = true →
      ∀ k < S.length, one s U low lowS Y (j + k) (S.getD k default) = true
  | [], _, _, _, hk => by simp at hk
  | c :: cs, j, h, k, hk => by
    change and (one s U low lowS Y j c) (many s U low lowS Y cs (j + 1)) = true at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [List.getD_cons_succ, show j + (k + 1) = j + 1 + k by omega]
      exact of_many h.2 k (Nat.lt_of_succ_lt_succ hk)

/-- Soundness of the divided ordinary test for every column in the given range. -/
theorem part_sound {f : ℤ[X]} {F F' : ℤ} {A D e a j : ℕ}
    (hpre : Prepared L U) (hv : L.v ≤ L.w) (hT : L.M ≤ 2 ^ L.T)
    (hm : sumTest S m₁ m₂ = true)
    (hw : Width (spec L e a F F') f (pBound L m₁) (rBound L m₁ m₂) A D)
    (h : part U S L e a F F' j = true) (k : ℕ) (hk : k < S.length) :
    Good (spec L e a F F') f (lead L (j + k) (S.getD k default))
      (terms L (S.getD k default).ent) := by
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
  exact finish_sound hw hp hr he

end

end QED.FourLoop.GroupV.LegsB.Ratio
