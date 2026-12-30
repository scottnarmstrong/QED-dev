/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixLink

/-! # Link the packed system entries to the reduced numerator rows -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open Polynomial
open QED.Algebra.RowCert (Pol2 py co)
open QED.Algebra.RatCert.Replay (DigitBlock LimitRow)

noncomputable section

def slotNum (b : DigitBlock) (q i : Nat) : Num :=
  if i < q then .box b i 1 else MatrixCheck.zeroNum

theorem slotNum_coeff (b : DigitBlock) (q i : Nat) :
    (slotNum b q i).pol.coeff 0 = (b.pol 0 q).coeff i := by
  by_cases h : i < q
  · rw [slotNum, ite_eq_left h]
    ext z
    change co (b.pol i 1) z 0 = co (b.pol 0 q) z i
    simp [DigitBlock.pol, QED.Algebra.RatCert.co_ofDigits, h]
  · rw [slotNum, ite_eq_right h, MatrixCheck.zeroNum_coeff]
    ext z
    rw [coeff_zero]
    change 0 = co (b.pol 0 q) z i
    simp [DigitBlock.pol, QED.Algebra.RatCert.co_ofDigits, h]

def scaleLink (w z : Nat) (u : Num) (b : DigitBlock) (q i : Nat)
    (y : LimitRow) (k : Nat) : Bool :=
  let g : Grid := ⟨w,z,1⟩
  g.equal ((slotNum b q i).read g) (Code.mul g (u.read g) ((MatrixCheck.packedNum y 10 k).read g))

theorem coeff_equal {a b : Code} {x y : Pol2} {w n : Nat}
    (ha : Reads ⟨w,n,1⟩ a x) (hb : Reads ⟨w,n,1⟩ b y)
    (he : (Grid.mk w n 1).equal a b = true) : x.coeff 0 = y.coeff 0 := by
  have h := library.equal_sound ha hb he
  rw [py, X_pow_dvd_iff] at h
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using h 0 Nat.one_pos)

/-- A packed coefficient is the normalization quotient times the same stored numerator. -/
theorem scaleLink_sound {w z q i k N : Nat} {u : Num} {b : DigitBlock} {y : LimitRow}
    (hd : y.n < 2^10) (hy : checkRowColumns N y = true)
    (h : scaleLink w z u b q i y k = true) :
    (b.pol 0 q).coeff i = u.pol.coeff 0 * y.numerator k := by
  rw [← slotNum_coeff b q i]
  have hp := coeff_equal (library.num_reads ⟨w,z,1⟩ (slotNum b q i))
    (library.mul_reads (library.num_reads ⟨w,z,1⟩ u)
      (library.num_reads ⟨w,z,1⟩ (MatrixCheck.packedNum y 10 k))) h
  change _ = Polynomial.constantCoeff (_ * _) at hp
  rw [map_mul] at hp
  change _ = u.pol.coeff 0 * ((MatrixCheck.packedNum y 10 k).pol).coeff 0 at hp
  rw [MatrixCheck.packedNum_coeff hd hy] at hp
  exact hp

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
