/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FeedOrdinaryEnd

/-! # Ordinary endpoint digits on consecutive columns -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Polynomial Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB.Ratio

/-- The leading polynomial evaluated in the local variable as an integer. -/
private theorem chartAtInt_eval (L : LegData) (z : ℤ) (p : List ℤ) :
    aeval (z : ℝ) (chart L p) = (chartAtInt L z p : ℝ) := by
  rw [chartAtInt, chart, pol, map_sum, Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [zero_add, finGeo, map_add, map_mul, map_pow, aeval_X, Int.cast_mul,
    Int.cast_add, Int.cast_pow, eq_intCast, map_intCast]
  ring

/-- The packed multiplier at one index, with the same chart parameters. -/
noncomputable def ordinaryColumn (L : LegData) (j : ℕ) : LegData :=
  {L with U := .leaf (L.U.get j)}

/-- Isolating a packed multiplier preserves its polynomial. -/
theorem ordinaryColumn_u (L : LegData) (j : ℕ) :
    (ordinaryColumn L j).u 0 0 0 = L.u j 0 0 := by
  unfold LegData.u legPol
  rw [wide_get, wide_get]
  rfl

/-- Check a digit by reducing the packed polynomial for just that column. -/
noncomputable def ordinaryColumnDigit (L : LegData) (P X Y : ℕ) (s : Side) (S : List Col)
    (F : ℤ) (digits : ℕ → ℤ) (den j : ℕ) : Bool :=
  withEnd P X Y s ⟨ordinaryColumn L j, P, 0, 0⟩ fun g =>
    (digits j * F * (2 ^ P * (L.Q : ℤ) ^ L.D)) ==
      (((g.V.get 0).u.getD 0 g.low : ℤ) - g.low) * chartAtInt L s.z (eqLead S j) * den

/-- Check the endpoint digits in a consecutive range of column positions. -/
noncomputable def ordinaryEndRange (L : LegData) (P X Y : ℕ) (s : Side) (S : List Col)
    (F : ℤ) (digits : ℕ → ℤ) (den a n : ℕ) : Bool :=
  (List.range' a n).all (ordinaryColumnDigit L P X Y s S F digits den)

/-- Passing checks on adjacent ranges give a passing check on their union. -/
theorem ordinaryEndRange_append {L : LegData} {P X Y : ℕ} {s : Side} {S : List Col}
    {F : ℤ} {digits : ℕ → ℤ} {den a n m : ℕ}
    (h : ordinaryEndRange L P X Y s S F digits den a n = true)
    (k : ordinaryEndRange L P X Y s S F digits den (a + n) m = true) :
    ordinaryEndRange L P X Y s S F digits den a (n + m) = true := by
  unfold ordinaryEndRange at *
  rw [← List.range'_append_1, List.all_append, h, k]
  rfl

/-- Passing the range check identifies each normalized quotient value. -/
theorem ordinaryEndRange_sound {L : LegData} {P X Y n a e den : ℕ} {s : Side} {S : List Col}
    {f : ℤ[X]} {F F' d : ℤ} {b : ℕ → ℕ} {digits : ℕ → ℤ} {t : ℝ}
    (hQ : 0 < L.Q) (hD : 0 < den) (hf : f ≠ 0)
    (hZ : L.z t = (s.z : ℝ)) (hd : f.eval s.z = d) (hNZ : d ≠ 0)
    (hR : RangeOk L (spec L e a F F') f b 0 n S)
    (h : ordinaryEndRange L P X Y s S d digits den 0 n = true) (j : Fin n) :
    aeval (L.z t) (quotient f (products L S j)) / (2 ^ P * L.Q ^ L.D) =
      (digits j : ℝ) / den := by
  rw [ordinaryEndRange, ← List.range_eq_range'] at h
  have hp := List.all_eq_true.mp h j (List.mem_range.mpr j.isLt)
  unfold ordinaryColumnDigit at hp
  obtain ⟨g, hg, he⟩ := withEnd_sound hp
  have hm := hg.val 0 0
  change _ = ((ordinaryColumn L j).u 0 0 0).eval s.z at hm
  rw [ordinaryColumn_u] at hm
  have hword := beq_iff_eq.mp he
  have hj : (j : ℕ) < S.length := by rw [hR.1]; exact j.isLt
  have hcert : Good (spec L e a F F') f (products L S j) (sums L S j) := by
    simpa only [products, sums, Nat.zero_add] using (hR.2 j hj).good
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

end QED.FourLoop.GroupV.LegsGraded.Feed478
