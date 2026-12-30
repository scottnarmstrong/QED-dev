/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixSparse
public import QED.Algebra.RatCert.LimitRowInverse

/-! # Read the limit numerator from the packed row used in the system checks -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.MatrixCheck

open Polynomial QED.Algebra.RatCert.Replay
open QED.Algebra.RatCert (ofDigits)

noncomputable section

/-- Read the same signed digits as the entry, in degree zero in the dimension shift. -/
def packedEntry (r : LimitRow) (p : ℕ) : Num :=
  let w := r.width p
  let s := r.places p
  .box ⟨w, s, Nat.log2 s + 1, 0, bitField r.x (r.start p) (w * s)⟩ 0 1

/-- A block holding the zero polynomial. -/
def zeroNum : Num := .box ⟨1, 1, 0, 0, 1⟩ 0 1

/-- The degree-zero polynomial of the block is the packed entry. -/
theorem packedEntry_coeff (r : LimitRow) (p : ℕ) :
    (packedEntry r p).pol.coeff 0 = r.entry p := by
  simp only [packedEntry, Num.pol, DigitBlock.pol, ofDigits, Finset.sum_range_one,
    coeff_monomial, ite_true, mul_zero, zero_add, DigitBlock.dig, LimitRow.entry,
    C_mul_X_pow_eq_monomial]
  refine Finset.sum_congr rfl fun b hb => ?_
  congr 2
  have hw : r.width p * b + r.width p ≤ r.width p * r.places p := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Finset.mem_range.mp hb)
  rw [← bitField_bitField _ _ _ _ _ hw]
  simp only [bitField, twoPow]
  exact congrArg (fun n : ℕ => ((n % 2 ^ r.width p : ℕ) : ℤ))
    (Nat.shiftRight_eq_div_pow _ _).symm

/-- The degree-zero polynomial of the zero block is zero. -/
theorem zeroNum_coeff : zeroNum.pol.coeff 0 = 0 := by
  simp [zeroNum, Num.pol, DigitBlock.pol, ofDigits, DigitBlock.dig]

/-- Use bisection to read the numerator in column `k`. -/
def packedNum (r : LimitRow) (D k : ℕ) : Num :=
  let p := firstEntry r k D
  if p < r.n && r.column p == k then packedEntry r p else zeroNum

/-- Bisection reads the specified column and gives zero for an absent column. -/
theorem packedNum_coeff {r : LimitRow} {D k N : ℕ} (hD : r.n < 2 ^ D)
    (hr : checkRowColumns N r = true) :
    (packedNum r D k).pol.coeff 0 = r.numerator k := by
  let p := firstEntry r k D
  have hinc : Increasing r := fun j hj => column_lt_column hr (Nat.lt_succ_self j) hj
  by_cases h : p < r.n ∧ r.column p = k
  · simpa only [packedNum, p, h.1, decide_true, h.2, beq_self_eq_true, Bool.and_self,
      ite_true, packedEntry_coeff] using (numerator_column hr h.1).symm
  · have he (j : ℕ) (hj : j < r.n) (hk : r.column j = k) : False := by
      have hpj : p ≤ j := (le_column_iff hinc k hD hj).mp (ge_of_eq hk)
      rcases hpj.lt_or_eq with hh | hh
      · have hp : p < r.n := hh.trans hj
        have hkp : k ≤ r.column p := by
          rcases (firstEntry_eq k D hD).2.2 with he | he
          · omega
          · exact he
        exact (not_lt_of_ge hkp) (hk ▸ hinc.lt hh hj)
      · exact h ⟨hh ▸ hj, hh ▸ hk⟩
    rw [numerator_eq_zero (fun j hj hk => he j hj hk)]
    change ¬ (firstEntry r k D < r.n ∧ r.column (firstEntry r k D) = k) at h
    simpa only [packedNum, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, h, ite_false]
      using zeroNum_coeff

end

end QED.FourLoop.GroupV.Path.FormC.MatrixCheck

end
