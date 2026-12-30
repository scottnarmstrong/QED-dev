/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.Build478.Division
import Mathlib.Tactic.Ring

/-!
# From checked wide values to the ordinary polynomial products

Only order zero is read from the system and the multipliers.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB.Ratio

open Polynomial Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindN_eq bindZ bindZ_eq)

noncomputable section

private theorem intMul (x y : ℤ) : Int.mul x y = x * y := rfl
private theorem intAdd (x y : ℤ) : Int.add x y = x + y := rfl
private theorem intSub (x y : ℤ) : Int.sub x y = x - y := rfl

/-- The unshifted polynomial of the affine chart. -/
def chart (L : LegData) (l : List ℤ) := pol (finGeo L).g 0 l

/-- The leading product for one column. -/
def lead (L : LegData) (j : ℕ) (c : Col) := L.u j 0 0 * chart L (first c.e)

/-- The polynomial for the sum of matrix products in one column. -/
def terms (L : LegData) (es : List (ℕ × List (List ℤ))) :=
  (es.map fun e => L.u e.1 0 0 * chart L (first e.2)).sum

/-- Multiplying the derivative by Q cancels the denominator in the derivative of the chart. -/
theorem chart_derivative {L : LegData} {l : List ℤ} (hl : l.length ≤ L.D + 1) :
    C (L.Q : ℤ) * derivative (chart L l) = C (L.R : ℤ) * chart L (derL l) := by
  unfold chart pol
  rw [derivative_sum, length_derL, mul_sum, mul_sum]
  rcases Nat.eq_zero_or_pos l.length with h | h
  · simp [h]
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel, sum_range_succ']
  simp only [zero_add, finGeo, pow_zero, one_mul, derivative_mul, derivative_C,
    zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [getD_derL _ (by omega), derivative_pow_succ, derivative_add, derivative_mul,
    derivative_C, derivative_C, derivative_X]
  rw [show L.D - k = L.D - (k + 1) + 1 by omega, pow_succ]
  simp only [map_mul, zero_mul, mul_one, zero_add]
  ring

variable {L : LegData} {U : ITree Vals} {Y : List ℕ}

/-- Slope of the common offset of this leg. -/
def lowSlope (L : LegData) : ℕ :=
  slopeL L.pieces.2 (masks L.w L.M L.T) L.pieces.2

/-- The wide values and their slopes are polynomial evaluations at the same radix. -/
theorem values (h : Prepared L U) (hv : L.v ≤ L.w) (hT : L.M ≤ 2 ^ L.T) (i : ℕ) :
    val U L.pieces.2 i = (L.u i 0 0).eval (2 ^ L.w) ∧
    sl U (lowSlope L) i = (L.u i 0 0 + X * derivative (L.u i 0 0)).eval (2 ^ L.w) := by
  have hl : Fits L.w L.v L.M L.pieces.2 := fits_of_land hv h.1
  have hW : ∀ i, ∀ us ∈ (L.wide.get i).u, ∀ x ∈ us, Fits L.w L.v L.M x :=
    fun i us hu x hx => fits_of_land hv ((treeK_sound h.2.1).1 i us hu x hx)
  have hu : L.wide.map (Fn.map (valsOf (masks L.w L.M L.T))) = U := h.2.2
  have hk (ms l) (z : ℕ) :
      (List.map (fun x => slopeL x ms x) l).getD 0 (slopeL z ms z) =
        slopeL (l.getD 0 z) ms (l.getD 0 z) := by cases l <;> rfl
  rw [← hu, val, sl, ITree.get_map]
  simp only [Fn.map, logOf_valsOf, at'_eq, Int.subNatNat_eq_coe, lowSlope, hk]
  exact ⟨(eval_upol hl (fits_num hl hW)).symm, (eval_upol_slope hT hl (fits_num hl hW)).symm⟩

/-- The table of powers evaluates all the monomials used by the ordinary chart. -/
def Powers (L : LegData) (Y : List ℕ) : Prop :=
  Y.length = L.D + 1 ∧ ∀ k ≤ L.D, ((Y.getD k 0 : ℕ) : ℤ) = ((finGeo L).g k).eval (2 ^ L.w)

/-- A successful single entry evaluation checks the length and passes the exact value. -/
theorem entry {l : List ℤ} {c : ℤ → Bool} {i : ℕ} (hy : Powers L Y)
    (h : evaluate l Y i i c = true) :
    l.length ≤ L.D + 1 ∧ c ((chart L l).eval (2 ^ L.w)) = true := by
  rw [evaluate_eq] at h
  obtain ⟨hl, he⟩ := evK_sound h
  have eq := dot_drop (i := 0) (l := l) hy.1 hy.2 (by simpa)
  rw [List.drop_zero] at eq
  exact ⟨hl.trans_eq hy.1, by simpa only [sub_self, zero_add, eq, chart] using he⟩

/-- The accumulated sum and the length bounds for every term in it. -/
theorem accum_sound (hy : Powers L Y)
    (hv : ∀ i, val U L.pieces.2 i = (L.u i 0 0).eval (2 ^ L.w)) :
    ∀ {es : List (ℕ × List (List ℤ))} {z : ℤ} {c : ℤ → Bool},
      accum U L.pieces.2 Y es z c = true →
        (∀ e ∈ es, (first e.2).length ≤ L.D + 1) ∧
        c (z + (terms L es).eval (2 ^ L.w)) = true
  | [], z, c, h => by
    change c z = true at h
    simp [terms, h]
  | e :: es, z, c, h => by
    change bindZ (val U L.pieces.2 e.1) (fun u => evaluate (first e.2) Y e.1 e.1 fun m =>
      tagged e.1 m fun m => bindZ (Int.add z (Int.mul u m)) fun t =>
        accum U L.pieces.2 Y es t c) = true at h
    rw [bindZ_eq, hv] at h
    obtain ⟨hl, ht⟩ := entry hy h
    have key (r : ℕ) (x : ℤ) (f : ℤ → Bool) : tagged r x f = f x := by
      cases x <;> simp only [tagged, bindN_eq, Nat.sub_eq, Nat.add_eq, Nat.add_sub_cancel]
    rw [key, bindZ_eq] at ht
    obtain ⟨h1, h2⟩ := accum_sound hy hv ht
    refine ⟨List.forall_mem_cons.mpr ⟨hl, h1⟩, ?_⟩
    simpa only [terms, List.map_cons, List.sum_cons, eval_add, eval_mul, intAdd, intMul,
      add_assoc] using h2

/-- A successful column test checks lengths and the two polynomial values. -/
theorem one_sound {s : Spec} {j : ℕ} {c : Col} (hy : Powers L Y)
    (hpre : Prepared L U) (hv : L.v ≤ L.w) (hT : L.M ≤ 2 ^ L.T)
    (hw : s.w = L.w) (hQ : s.Q = L.Q) (hR : s.R = L.R)
    (h : one s U L.pieces.2 (lowSlope L) Y j c = true) :
    (first c.e).length ≤ L.D + 1 ∧ (∀ e ∈ c.ent, (first e.2).length ≤ L.D + 1) ∧
    finish s ((lead L j c).eval (2 ^ s.w))
      ((raw s.Q s.R (lead L j c) (terms L c.ent)).eval (2 ^ s.w)) = true := by
  have hup := values hpre hv hT
  rw [one, bindZ_eq, bindZ_eq, (hup j).1, (hup j).2] at h
  obtain ⟨hl, h⟩ := entry hy h
  obtain ⟨_, h⟩ := entry hy h
  obtain ⟨hs, ht⟩ := accum_sound hy (fun i => (hup i).1) h
  refine ⟨hl, hs, ?_⟩
  rw [hw, hQ, hR, raw, lead, derivative_mul, mul_add (C (L.Q : ℤ)),
    mul_left_comm (C (L.Q : ℤ)) (L.u j 0 0),
    chart_derivative hl]
  simp only [zero_add, intAdd, intMul, intSub, Nat.mul_eq, Nat.pow_eq,
    Int.ofNat_eq_natCast, eval_add, eval_mul, eval_C, eval_X, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, hw, hQ, hR] at ht ⊢
  rw [← ht]
  congr 1
  ring

end

end QED.FourLoop.GroupV.LegsB.Ratio
