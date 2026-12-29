/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.BlockValues
public import QED.Algebra.RatCert.CofactorValues
public import QED.Algebra.RatCert.LowestTerm
public import Mathlib.Algebra.Order.Ring.GeomSum
import all QED.Algebra.RatCert.StoredBlock

/-!
# The coefficients of a row over a common denominator

An entry of a stored row is a numerator over an integer and powers of factors. Over the common
denominator it is the numerator times a cofactor, a polynomial in `z` and `e`. `coefficientResidue`
is its value at `z = 2 ^ B` and `e = 2 ^ F`, modulo a power of `e` (`coefficientResidue_modEq`), and
`entrySize` is a bound of its coefficients (`sizeAt_numerator_le`).
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 ev)

/-- The rows `o, …, o + a - 1` of the digits. -/
private theorem digitRows_eq (y r o a : ℕ) :
    digitRows y r o a = y / 2 ^ (r * o) % 2 ^ (r * a) := by
  change (y >>> (r * 64 * (o / 64))) >>> (r * (o % 64)) % 2 ^ (r * a) = _
  rw [← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow, Nat.mul_assoc, ← Nat.mul_add,
    Nat.div_add_mod]

/-- The first rows of a stored numerator. -/
private theorem coeff_pol (b : DigitBlock) (o : ℕ) {a a' j : ℕ} (ha : a' ≤ a) (hj : j < a') :
    (b.pol o a).coeff j = digitRow b.b b.z (digitRows b.x (b.b * b.z) o a') j := by
  rw [DigitBlock.pol, ofDigits, finsetSum_coeff, Finset.sum_eq_single j, coeff_monomial_same,
    digitRow]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← C_mul_X_pow_eq_monomial]
    have h1 : b.z * j + i < b.z * a' := by
      have h2 := Nat.mul_le_mul_left b.z hj
      have h3 := mem_range.1 hi
      rw [Nat.mul_succ] at h2
      omega
    have h2 := readDigit_window b.b b.x (b.z * o) (b.z * a') (b.z * j + i) h1
    rw [digitRows_eq, Nat.mul_assoc, Nat.mul_assoc]
    change _ = Polynomial.C ((readDigit b.b _ _ : ℤ) - _) * _
    rw [h2, ← Nat.add_assoc, ← Nat.mul_add]
    rfl
  · exact fun i _ hi => coeff_monomial_of_ne _ hi.symm
  · exact fun h => absurd (mem_range.2 (hj.trans_le ha)) h

/-- The number `x ^ (n - 1) + ⋯ + 1`. -/
noncomputable def pointSum (x n : Nat) : Nat := Bool.rec
  (Nat.div (Nat.pred (Nat.pow x n)) (Nat.pred x)) n (Nat.ble x (nat_lit 1))

/-- It is a bound of the sum. -/
private theorem sum_pow_le_pointSum (x n : ℕ) : ∑ i ∈ range n, x ^ i ≤ pointSum x n := by
  rcases h : Nat.ble x 1 with _ | _
  · have h1 : 2 ≤ x := Nat.lt_of_not_le fun h2 => by
      rw [Nat.ble_eq_true_of_le h2] at h
      exact Bool.noConfusion h
    simp only [pointSum, h]
    exact (Nat.geomSum_eq h1 n).le
  · simp only [pointSum, h]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    exact (Nat.pow_le_pow_left (Nat.le_of_ble_eq_true h) i).trans (one_pow i).le

/-- It grows with the number of terms. -/
theorem pointSum_mono (x : ℕ) {m n : ℕ} (h : m ≤ n) : pointSum x m ≤ pointSum x n := by
  rcases h1 : Nat.ble x 1 with _ | _
  · simp only [pointSum, h1]
    have h2 : 1 ≤ x := Nat.le_of_not_lt fun h2 => by
      rw [Nat.ble_eq_true_of_le h2.le] at h1
      exact Bool.noConfusion h1
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right h2 h) 1)
  · simp only [pointSum, h1]
    exact h

/-- The size of a row of digits, if each digit without its offset is at most `h`. -/
theorem sizeAt_digitRow_le {x b z y r h : ℕ}
    (hd : ∀ i < z, ((packedLane b y (z * r + i) : ℤ) - 2 ^ (b - 1)).natAbs ≤ h) :
    sizeAt x (digitRow b z y r) ≤ h * pointSum x z := by
  have hν := isSize_sizeAt x
  refine le_trans ?_ (Nat.mul_le_mul_left h (sum_pow_le_pointSum x z))
  rw [digitRow, Finset.mul_sum]
  refine (hν.sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [sizeAt_eq_sum (s := {i}) (support_C_mul_X_pow_subset i _), Finset.sum_singleton,
    coeff_C_mul_X_pow, ite_eq_left rfl]
  exact Nat.mul_le_mul_right _ (hd i (mem_range.1 hi))

/-- A digit without its offset. -/
theorem natAbs_digit_le {b d : ℕ} (hb : 1 ≤ b) (hd : d < 2 ^ b) :
    ((d : ℤ) - 2 ^ (b - 1)).natAbs ≤ 2 ^ (b - 1) := by
  have h3 : 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1) := by
    rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hb]
  have h4 : ((2 : ℤ) ^ (b - 1)) = ((2 ^ (b - 1) : ℕ) : ℤ) := by push_cast; rfl
  rw [h4]
  omega

/-- A test of the block with a number, false if there is none, gives this block. -/
private theorem withBlock_of_test {l : DigitBlocks} {i : ℕ} {t : DigitBlock → Bool}
    (h : withBlock l i t false = true) :
    ∃ b, t b = true ∧ ∀ {α : Type} (f : DigitBlock → α) (r : α), withBlock l i f r = f b := by
  induction l generalizing i with
  | z => exact absurd h Bool.false_ne_true
  | c b l ih =>
    cases i with
    | zero => exact ⟨b, h, fun _ _ => rfl⟩
    | succ i => exact ih h

/-! ### The entries of a row -/

/-- The depth of the node of the entry `p` in the tree of the cofactors. -/
noncomputable def ProductRow.depth (R : ProductRow) (p : ℕ) : ℕ := nodeField R.C p / 65536
/-- The number of the node of the entry `p` in the tree of the cofactors. -/
noncomputable def ProductRow.node (R : ProductRow) (p : ℕ) : ℕ := nodeField R.C p % 65536

/-- **The cofactor of the entry `p`**, a polynomial. -/
noncomputable def ProductRow.cofactor (Fs : ℕ → Factor) (R : ProductRow) (p : ℕ) : Pol2 :=
  ((R.K / functionInteger R.V.x p : ℕ) : Pol2) *
    codeProduct (fun i => (Fs i).pol) (nodeCodes R.T (R.depth p) (R.node p))

/-- **The numerator of the entry `p` over the common denominator.** -/
noncomputable def ProductRow.numerator (Fs : ℕ → Factor) (R : ProductRow) (p : ℕ) : Pol2 :=
  R.V.num p * R.cofactor Fs p

/-- A bound of the size of the numerator of the entry `p` at `x`. -/
noncomputable def entrySize (Fs : Nat → Factor) (x : Nat) (R : ProductRow) (p : Nat) : Nat :=
  ProductRow.rec (fun V K _ T C _ => StoredValue.rec (fun _ B v =>
    withBlock B (shortField v p (nat_lit 448)) (fun b => DigitBlock.rec (fun b z _ _ _ =>
      Nat.mul (Nat.mul (twoPow (Nat.pred b)) (pointSum x z))
        (Nat.mul (Nat.div K (functionInteger v p)) (evalFirst (nodeField C p) fun c =>
          evalFirst (Nat.mod c (nat_lit 65536)) (nodeSize Fs x T (Nat.div c (nat_lit 65536))))))
      b) (nat_lit 0)) V) R

/-- **The test of the places** for the entry `p` of a row, for the powers of `e` below `n1`. -/
noncomputable def checkEntryPlaces (B nz n1 : Nat) (R : ProductRow) (p : Nat) : Bool :=
  ProductRow.rec (fun V _ _ _ _ _ => StoredValue.rec (fun _ D v =>
    withBlock D (shortField v p (nat_lit 448)) (fun b => DigitBlock.rec (fun b z _ _ _ =>
      lazyAnd (Nat.ble (nat_lit 1) b) (lazyAnd (Nat.ble b B) (lazyAnd (Nat.ble (nat_lit 1) z)
        (lazyAnd (Nat.ble z nz) (evalFirst (shortField v p (nat_lit 480)) fun a =>
          Nat.ble (Nat.mul z (Bool.rec n1 a (Nat.ble a n1))) (nat_lit 1048576)))))) b) false) V) R

/-- The smaller one of two numbers. -/
theorem rec_ble_eq_min (a n : ℕ) : (Bool.rec n a (Nat.ble a n) : ℕ) = min a n := by
  rcases h : Nat.ble a n with _ | _
  · refine (Nat.min_eq_right (Nat.le_of_not_le fun h1 => ?_)).symm
    rw [Nat.ble_eq_true_of_le h1] at h
    exact Bool.noConfusion h
  · exact (Nat.min_eq_left (Nat.le_of_ble_eq_true h)).symm

/-- The block of an entry with a passed test. -/
private theorem entry_block {B nz n1 p : ℕ} {R : ProductRow}
    (h : checkEntryPlaces B nz n1 R p = true) : ∃ b : DigitBlock,
      (∀ {α : Type} (f : DigitBlock → α) (r : α),
        withBlock R.V.B (shortField R.V.x p 448) f r = f b) ∧
      1 ≤ b.b ∧ b.b ≤ B ∧ 1 ≤ b.z ∧ b.z ≤ nz ∧ b.z * min (shortField R.V.x p 480) n1 ≤ 2 ^ 20 := by
  obtain ⟨⟨N, D, v⟩, K, E, T, C, m⟩ := R
  obtain ⟨b, h1, h2⟩ := withBlock_of_test h
  refine ⟨b, h2, ?_⟩
  obtain ⟨b, z, l1, l2, y⟩ := b
  simp only [evalFirst_eq, lazyAnd_eq, Bool.and_eq_true, rec_ble_eq_min] at h1
  obtain ⟨h3, h4, h5, h6, h7⟩ := h1
  exact ⟨Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5,
    Nat.le_of_ble_eq_true h6, Nat.le_of_ble_eq_true h7⟩

/-- The size of the rows of a block. -/
private theorem sizeAt_coeff_pol_le (x : ℕ) (b : DigitBlock) (hb : 1 ≤ b.b) (o a i : ℕ) :
    sizeAt x ((b.pol o a).coeff i) ≤ 2 ^ (b.b - 1) * pointSum x b.z := by
  rcases Nat.lt_or_ge i a with hi | hi
  · rw [coeff_pol b o le_rfl hi]
    exact sizeAt_digitRow_le fun _ _ => natAbs_digit_le hb (Nat.mod_lt _ (Nat.two_pow_pos _))
  · rw [DigitBlock.pol, ofDigits, finsetSum_coeff, Finset.sum_eq_zero fun k hk =>
      coeff_monomial_of_ne _ ((mem_range.1 hk).trans_le hi).ne', (isSize_sizeAt x).zero]
    exact Nat.zero_le _

/-- The size of the numerator. -/
theorem sizeAt_numerator_le {Fs : ℕ → Factor} {x B nz n1 p : ℕ} {R : ProductRow}
    (h : checkEntryPlaces B nz n1 R p = true) (j : ℕ) :
    sizeAt x ((R.numerator Fs p).coeff j) ≤ entrySize Fs x R p := by
  obtain ⟨b, h2, h3, -⟩ := entry_block h
  have hν := isSize_totalSize x
  have h4 : entrySize Fs x R p = 2 ^ (b.b - 1) * pointSum x b.z *
      (R.K / functionInteger R.V.x p * nodeSize Fs x R.T (R.depth p) (R.node p)) := by
    obtain ⟨⟨N, D, v⟩, K, E, T, C, m⟩ := R
    simp only [entrySize, evalFirst_eq]
    rw [h2]
    rfl
  have h5 : R.V.num p = b.pol (shortField R.V.x p 464) (shortField R.V.x p 480) := h2 _ _
  rw [h4, ProductRow.numerator]
  refine (sizeAt_coeff_mul_le (A := 2 ^ (b.b - 1) * pointSum x b.z) (fun i => ?_) _ j).trans
    (Nat.mul_le_mul_left _ ?_)
  · rw [h5]
    exact sizeAt_coeff_pol_le x b h3 _ _ i
  · refine (hν.mul_le _ _).trans (Nat.mul_le_mul ?_ (totalSize_node Fs x _ _ _))
    have h6 : ∀ n : ℕ, totalSize x (n : Pol2) ≤ n := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, hν.zero]
      | succ n ih =>
        rw [Nat.cast_succ]
        refine (hν.add_le _ _).trans ?_
        rw [hν.one]
        exact Nat.add_le_add_right ih _
    exact h6 _

/-- The first rows of a numerator determine its value modulo a power of `e`. -/
private theorem ev_pol_modEq (b : DigitBlock) (o a n : ℕ) (x y : ℤ) :
    ∑ r ∈ range (min a n), (digitRow b.b b.z (digitRows b.x (b.b * b.z) o (min a n)) r).eval x *
      y ^ r ≡ ev x y (b.pol o a) [ZMOD y ^ n] := by
  refine Int.modEq_iff_dvd.2 ?_
  have h1 : ∑ r ∈ range n, ((b.pol o a).coeff r).eval x * y ^ r =
      ∑ r ∈ range (min a n), (digitRow b.b b.z (digitRows b.x (b.b * b.z) o (min a n)) r).eval x *
        y ^ r := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.min_le_right a n)) fun r hr h2 => ?_]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [coeff_pol b o (Nat.min_le_left a n) (mem_range.1 hr)]
    · have h3 : a ≤ r := by
        have := mem_range.1 hr
        have := mt mem_range.2 h2
        omega
      rw [DigitBlock.pol, ofDigits, finsetSum_coeff, Finset.sum_eq_zero fun k hk =>
        coeff_monomial_of_ne _ ((mem_range.1 hk).trans_le h3).ne', eval_zero, zero_mul]
  rw [← h1]
  exact pow_dvd_ev_sub _ x y n

/-- **The value of a coefficient** modulo a power of `e`. -/
theorem coefficientResidue_modEq {Fs : ℕ → Factor} {B nz n1 p : ℕ} {R : ProductRow}
    (h : checkEntryPlaces B nz n1 R p = true) (ho : factorsOrdered Fs (2 ^ B) (B * nz) = true)
    (hd : ∀ d ∈ nodeCodes R.T (R.depth p) (R.node p), d / 32 < 64) :
    (coefficientResidue Fs B nz (B * nz) R.K R.T R.C n1 R.V.B R.V.x p : ℤ) ≡
      ev ((2 ^ B : ℕ) : ℤ) (2 ^ (B * nz)) (R.numerator Fs p) [ZMOD 2 ^ (B * nz * n1)] := by
  obtain ⟨b, h1, h2, h3, h4, h5, h6⟩ := entry_block h
  set F := B * nz with hF
  set o := shortField R.V.x p 464 with hoo
  set a := min (shortField R.V.x p 480) n1 with ha
  set y := digitRows b.x (b.b * b.z) o a with hy
  have h7 : coefficientResidue Fs B nz F R.K R.T R.C n1 R.V.B R.V.x p =
      (blockValue B nz b.b b.z a y p + 2 ^ (F * n1) - (blockBias ⟨B, nz⟩ b.b b.z a + p)) *
        (nodeValue Fs (2 ^ B) F (2 ^ (F * n1)) R.T (R.depth p) (R.node p) *
          (R.K / functionInteger R.V.x p)) % 2 ^ (F * n1) := by
    rw [coefficientResidue, h1]
    simp only [evalFirst_eq, rec_ble_eq_min]
    rfl
  have h8 : y < 2 ^ (b.b * (b.z * a)) := by
    rw [hy, digitRows_eq, Nat.mul_assoc b.b b.z a]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have h9 : blockBias ⟨B, nz⟩ b.b b.z a + p ≤ blockValue B nz b.b b.z a y p + 2 ^ (F * n1) := by
    have h10 := blockBias_lt B nz b.b b.z a
    have h11 : 2 ^ (B * nz * a) ≤ 2 ^ (F * n1) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
    have h12 : p ≤ blockValue B nz b.b b.z a y p := Nat.le_add_left _ _
    omega
  have h10 := blockValue_sub_bias h2 h3 h4 h5 h6 h8 p
  have h11 := ev_pol_modEq b o (shortField R.V.x p 480) n1 ((2 ^ B : ℕ) : ℤ) (2 ^ F)
  have h12 := nodeValue_modEq ho (2 ^ (F * n1)) R.T hd
  have h13 : R.V.num p = b.pol o (shortField R.V.x p 480) := h1 _ _
  rw [h7, ProductRow.numerator, h13, ProductRow.cofactor, map_mul, map_mul, map_natCast]
  push_cast [Nat.cast_sub h9] at h12 ⊢
  refine (Int.mod_modEq _ _).trans (Int.ModEq.mul ?_ ?_)
  · simp only [← pow_mul] at h11
    rw [add_sub_right_comm, h10]
    push_cast at h11 ⊢
    simpa using h11.add_right (2 ^ (F * n1))
  · rw [mul_comm (nodeValue _ _ _ _ _ _ _ : ℤ)]
    exact h12.mul_left _

end QED.Algebra.RatCert.Replay

end
