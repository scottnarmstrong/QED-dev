/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Arithmetic
public import QED.FourLoop.GroupV.Path.FormC.Records
import QED.Algebra.RatCert.ReplaySound

/-! # Exact checks of the represented numerators -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.PathSeam

open Polynomial QED.FourLoop.GroupV.Path
open QED.Algebra.RatCert.Replay
open QED.Algebra.RowCert (Pol2 co py)

noncomputable section

/-- The number of dimension strips in the represented numerator. -/
def numRows : Num → Nat
  | .one => 1
  | .slot v i => shortField v.x i 480
  | .box _ _ rows => rows

private theorem block_co_zero (b : DigitBlock) (o a i j : Nat) (h : a ≤ j) :
    co (b.pol o a) i j = 0 := by
  rw [DigitBlock.pol, QED.Algebra.RatCert.co_ofDigits]
  simp [Nat.not_lt_of_ge h]

private theorem num_co_zero (n : Num) (i j : Nat) (h : numRows n ≤ j) :
    co n.pol i j = 0 := by
  cases n with
  | one =>
    have hn : j ≠ 0 := by
      intro e
      subst j
      simp [numRows] at h
    simp [Num.pol, co, coeff_one, hn]
  | slot v p =>
    change shortField v.x p 480 ≤ j at h
    unfold Num.pol StoredValue.num
    rw [withBlock_map (fun b => b.pol (shortField v.x p 464) (shortField v.x p 480))
      (0 : Pol2) (fun p => co p i j)]
    have hb (b : DigitBlock) :
        co (b.pol (shortField v.x p 464) (shortField v.x p 480)) i j = 0 :=
      block_co_zero b _ _ _ _ h
    generalize hv : v.B = blocks
    generalize shortField v.x p 448 = k
    clear hv
    induction blocks generalizing k with
    | z => simp [withBlock, co]
    | c b bs ih =>
      cases k with
      | zero => exact hb b
      | succ k => exact ih k
  | box b o a => exact block_co_zero b o a i j h

def negativeFactor : Factor := ⟨.z, .c 1 0 0 .z, 0, 0⟩

def signBank (A : Bank) : Bank :=
  ⟨fun i => if i = 20 then A.f i else negativeFactor, by simpa using A.dim⟩

/-- Read a numerator with the indicated sign without changing its strip count. -/
def signedRead (A : Bank) (g : Grid) (flip : Bool) (n : Num) : Code :=
  if flip then scale g (signBank A) ⟨1, [0]⟩ (n.read g) else n.read g

/-- A full-depth residue comparison determines the entire signed numerator. -/
theorem exactNumerator {A : Bank} {g : Grid} {a b : Num} {flip : Bool}
    (ha : numRows a ≤ g.q) (hb : numRows b ≤ g.q)
    (test : g.equal (signedRead A g flip a) (b.read g) = true) :
    (if flip then -a.pol else a.pol) = b.pol := by
  have reads : Reads g (signedRead A g flip a) (if flip then -a.pol else a.pol) := by
    cases flip
    · exact P1.num_reads g a
    · have h := P3.scale_reads (signBank A) ⟨1, [0]⟩ (P1.num_reads g a)
      have hn : (⟨1, [0]⟩ : Den).pol (signBank A) = (0 : Pol2) - 1 := by
        simp [Den.pol, signBank, negativeFactor, Factor.pol, ShortPoly.pol]
      rw [hn, sub_mul, zero_mul, one_mul, zero_sub] at h
      exact h
  have hd := X_pow_dvd_iff.mp (P4.equal_sound reads (P1.num_reads g b) test)
  apply Polynomial.ext fun j => Polynomial.ext fun i => ?_
  change co (if flip then -a.pol else a.pol) i j = co b.pol i j
  by_cases hj : j < g.q
  · have hh := hd j hj
    rw [coeff_sub, sub_eq_zero] at hh
    exact congrArg (fun t : ℤ[X] => t.coeff i) hh
  · rw [num_co_zero _ _ _ (hb.trans (Nat.le_of_not_gt hj))]
    have hz := num_co_zero a i j (ha.trans (Nat.le_of_not_gt hj))
    cases flip <;> simp [co] at hz ⊢ <;> simp [hz]

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
