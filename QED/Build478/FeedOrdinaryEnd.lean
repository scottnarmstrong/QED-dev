/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradeTransport
public import QED.FourLoop.Passage.RowJoint

/-! # Checking endpoint digits of a divided ordinary chart -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Polynomial Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB.Ratio

/-- The original leading polynomial, evaluated after the affine substitution. -/
def chartAtInt (L : LegData) (z : ℤ) (p : List ℤ) : ℤ :=
  ∑ k ∈ range p.length, p.getD k 0 * ((L.C : ℤ) + L.R * z) ^ k * (L.Q : ℤ) ^ (L.D - k)

private theorem chartAtInt_eval (L : LegData) (z : ℤ) (p : List ℤ) :
    aeval (z : ℝ) (chart L p) = (chartAtInt L z p : ℝ) := by
  rw [chartAtInt, chart, pol, map_sum, Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [zero_add, finGeo, map_add, map_mul, map_pow, aeval_X, Int.cast_mul,
    Int.cast_add, Int.cast_pow, eq_intCast, map_intCast]
  ring

/-- Check each stored endpoint digit against the undivided row and the divisor value. -/
noncomputable def ordinaryEndTest (L : LegData) (P X Y n : ℕ) (s : Side) (columns : List Col)
    (F : ℤ) (digits : ℕ → ℤ) (den : ℕ) : Bool :=
  withEnd P X Y s ⟨L, P, 0, 0⟩ fun g =>
    (List.range n).all fun i =>
      (digits i * F * (2 ^ P * (L.Q : ℤ) ^ L.D)) ==
        (((g.V.get i).u.getD 0 g.low : ℤ) - g.low) *
          chartAtInt L s.z (eqLead columns i) * den

/-- A successful check identifies each normalized quotient value at the endpoint. -/
theorem ordinaryEndTest_sound {L : LegData} {P X Y n a e den : ℕ} {s : Side} {S : List Col}
    {f : ℤ[X]} {F F' d : ℤ} {b : ℕ → ℕ} {digits : ℕ → ℤ} {t : ℝ}
    (hQ : 0 < L.Q) (hD : 0 < den) (hf : f ≠ 0)
    (hZ : L.z t = (s.z : ℝ)) (hd : f.eval s.z = d) (hNZ : d ≠ 0)
    (hR : RangeOk L (spec L e a F F') f b 0 n S)
    (h : ordinaryEndTest L P X Y n s S d digits den = true) (j : Fin n) :
    aeval (L.z t) (quotient f (products L S j)) / (2 ^ P * L.Q ^ L.D) =
      (digits j : ℝ) / den := by
  obtain ⟨g, hg, h⟩ := withEnd_sound h
  have hj : (j : ℕ) ∈ List.range n := List.mem_range.mpr j.isLt
  have hword := beq_iff_eq.mp (List.all_eq_true.mp h j hj)
  have hm := hg.val j 0
  have hj' : (j : ℕ) < S.length := by rw [hR.1]; exact j.isLt
  have hcert : Good (spec L e a F F') f (products L S j) (sums L S j) := by
    simpa only [products, sums, Nat.zero_add] using (hR.2 j hj').good
  have heval (p : ℤ[X]) : aeval (s.z : ℝ) p = ((Polynomial.eval s.z p : ℤ) : ℝ) := by
    simpa using Polynomial.aeval_algebraMap_apply ℝ s.z p
  have hfd : aeval (s.z : ℝ) f = (d : ℝ) := (heval f).trans (by rw [hd])
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hNZ
  have hden : (den : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hq : (L.Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [hZ, endpoint hf hcert (hfd.symm ▸ hdn), hfd]
  have hlead :
      aeval (s.z : ℝ) (products L S j) =
        ((Polynomial.eval s.z (L.u j 0 0) : ℤ) : ℝ) * (chartAtInt L s.z (eqLead S j) : ℝ) := by
    unfold products QED.FourLoop.GroupV.LegsB.Ratio.lead
    rw [map_mul, heval, chartAtInt_eval]
    simp only [eqLead, first, at'_eq]
  rw [hlead, ← hm]
  have hx := congrArg (fun z : ℤ => (z : ℝ)) hword
  push_cast at hx ⊢
  field_simp
  linear_combination -hx

/-- Identifying the normalized digits identifies the scalar pairing at the endpoint. -/
theorem product_eq_endpointSum {n P den : ℕ} {L : LegData} {S : List Col} {f : ℤ[X]}
    {G : ℝ → Fin n → ℝ} {t : ℝ} {digits : ℕ → ℤ}
    (h : ∀ j : Fin n, aeval (L.z t) (quotient f (products L S j)) /
      (2 ^ P * L.Q ^ L.D) = (digits j : ℝ) / den) :
    product f (products L S) L.z G (2 ^ P * L.Q ^ L.D) t =
      ∑ j : Fin n, (digits j : ℝ) / den * G t j := by
  unfold product
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_right_comm, h j]

end QED.FourLoop.GroupV.LegsGraded.Feed478
