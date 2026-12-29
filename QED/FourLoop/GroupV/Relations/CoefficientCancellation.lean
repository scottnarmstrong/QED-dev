/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateTree

/-!
# Coefficient Cancellation

Why the checked table cancels every Laurent coefficient at each label.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations
open Finset
noncomputable section
/-! ### the 17 orders -/
/-- sign times coefficient of a term -/
def Pl.sc (T : Tr) (p : Pl) : Int := (if p.neg T then -1 else 1) * (p.co T : Int)
/-- the coefficient of order `k` in `d-4` of a multiplier (`e = false`) or of `-(d-4)` times the
multiplier (`e = true`) -/
def zE (e : Bool) (v k : Nat) : Int := bif e then (if k = 0 then 0 else - zd v (k - 1)) else zd v k
/-- the coefficient of order `k` of the multiplier which belongs to the term `p` -/
def Pl.z (T : Tr) (p : Pl) (k : Nat) : Int := zE (segE T p.c p.g) ((dat T p.c).v.sel p.r) k
/-- For a multiplier without the extra factor the coefficient of order `k` is `zd v k`. -/
theorem zE_f (v k : Nat) : zE false v k = zd v k := by unfold zE; rw [Bool.cond_false]
/-- For a multiplier times `-(d - 4)` the coefficient of order zero vanishes. -/
theorem zE_0 (v : Nat) : zE true v 0 = 0 := by unfold zE; rw [Bool.cond_true, ite_eq_left rfl]
/-- For a multiplier times `-(d - 4)` the coefficient of order `k + 1` is `-zd v k`. -/
theorem zE_s (v k : Nat) : zE true v (k+1) = - zd v k := by
  unfold zE
  rw [Bool.cond_true, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
/-- The coefficients of a multiplier, with or without the factor `-(d - 4)`, stay at most `2 ^
670` in absolute value. -/
theorem zE_le (e : Bool) (v : Nat) (h1 : ∀ k, k < 16 → |zd v k| ≤ 2 ^ 670) (k : Nat) (hk : k < 16) :
    |zE e v k| ≤ 2 ^ 670 := by
  cases e
  · rw [zE_f]; exact h1 k hk
  · cases k with
    | zero => rw [zE_0, abs_zero]; positivity
    | succ k => rw [zE_s, abs_neg]; exact h1 k (by omega)
/-- The coefficients of every term of a checked chunk are at most `2 ^ 670` in absolute value. -/
theorem z_le {T : Tr} {p : Pl} (h : GoodD (dat T p.c)) (hr : p.r < 32) (k : Nat) (hk : k < 16) :
    |p.z T k| ≤ 2 ^ 670 :=
  zE_le _ _ (h.2 p.r hr).2 k hk
/-- The coefficients `zE e v k` reproduce the high part of the multiplier, or of the multiplier
times `-(d - 4)`, modulo `2 ^ 11008`. -/
theorem zE_sum (v : Nat) (h0 : TaggedVal v) (e : Bool) :
    (2 ^ 11008 : Int) ∣ (((bif e then neg4 v else v) /
    2 ^ 64 : Nat) : Int) - ∑ k ∈ range 16, zE e v k * 2 ^ (688 * k) := by
  have hs := zd_sum v
  cases e
  · rw [Bool.cond_false, sum_congr rfl fun k _ => by rw [zE_f]]; exact hs
  · rw [Bool.cond_true]
    obtain ⟨e1, e2⟩ := neg4_eq h0
    have e3 : neg4 v / 2 ^ 64 = 2 ^ 688 * (2 ^ 11009 - v / 2 ^ 64) := by
      rw [e1, show (2 : Nat) ^ 752 = 2 ^ 64 * 2 ^ 688 by rw [← pow_add], Nat.mul_assoc]
      rw [Nat.mul_add_div (Nat.two_pow_pos 64), Nat.div_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.add_zero]
    clear e1
    rw [e3, sum_range_succ', zE_0, zero_mul, add_zero, Nat.cast_mul, Nat.cast_sub e2, Nat.cast_pow,
        Nat.cast_pow, Nat.cast_ofNat]
    clear e3 e2
    rw [sum_range_succ] at hs
    obtain ⟨q, hq⟩ := hs
    have e4 : ∑ k ∈ range 15, zE true v (k + 1) * (2 : Int) ^ (688 * (k + 1)) = - 2 ^ 688 * ∑ k ∈
        range 15, zd v k * 2 ^ (688 * k) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      rw [zE_s, Nat.mul_succ, pow_add]
      generalize (2 : Int) ^ 688 = b
      ring
    rw [e4]
    generalize ((v / 2 ^ 64 : Nat) : Int) = w at *
    generalize ∑ k ∈ range 15, zd v k * 2 ^ (688 * k) = S at *
    generalize zd v 15 = z at *
    refine ⟨2 ^ 689 - 2 ^ 688 * q - z, ?_⟩
    have e5 : (2 : Int) ^ 688 * 2 ^ 11009 = 2 ^ 11008 * 2 ^ 689 := by rw [← pow_add, ← pow_add]
    have e6 : (2 : Int) ^ 688 * 2 ^ (688 * 15) = 2 ^ 11008 := by rw [← pow_add]
    generalize (2 : Int) ^ 688 = A at *
    generalize (2 : Int) ^ 11009 = B at *
    generalize (2 : Int) ^ 11008 = C at *
    generalize (2 : Int) ^ 689 = D at *
    generalize (2 : Int) ^ (688 * 15) = E at *
    linear_combination e5 - A * hq - z * e6
/-- The coefficients of a term reproduce the high part of its multiplier modulo `2 ^ 11008`. -/
theorem z_sum {T : Tr} {p : Pl} (h : GoodD (dat T p.c)) (hr : p.r < 32) :
    (2 ^ 11008 : Int) ∣ ((vOf T p.c p.g p.r / 2 ^ 64 : Nat) : Int) - ∑ k ∈ range 16, p.z T k * 2 ^
        (688 * k) :=
  zE_sum _ (h.2 p.r hr).1 _
/-- If `2 ^ (688 * n)` divides a positional sum of `n` numbers below `2 ^ 687` in absolute value,
then all of them are zero. -/
theorem digits_zero (n : Nat) (S : Nat → Int) (h : ∀ k, k < n → |S k| < 2 ^ 687) (hd : (2 ^ (688 *
    n) : Int) ∣ ∑ k ∈ range n, S k * 2 ^ (688 * k)) : ∀ k, k < n → S k = 0 := by
  induction n generalizing S with
  | zero => intro k hk; omega
  | succ n ih =>
    have hsplit (k : ℕ) :
        S (k+1) * (2 : Int) ^ (688 * (k + 1)) = 2 ^ 688 * (S (k+1) * 2 ^ (688 * k)) := by
      rw [Nat.mul_succ, pow_add]
      generalize (2 : Int) ^ 688 = b
      ring
    rw [sum_range_succ', sum_congr rfl (fun k _ => hsplit k),
      ← mul_sum, Nat.mul_zero, pow_zero, mul_one, show 688 * (n + 1) = 688 + 688 * n by ring,
      pow_add] at hd
    have h0 : S 0 = 0 := by
      have h1 : (2 ^ 688 : Int) ∣ S 0 := (dvd_add_right (Dvd.intro _ rfl)).1 ((Dvd.intro _
          rfl).trans hd)
      refine Int.eq_zero_of_abs_lt_dvd h1 (lt_trans (h 0 (by omega)) (pow_lt_pow_right₀ (by
          norm_num) (by norm_num)))
    rw [h0, add_zero] at hd
    have h2 := ih (fun k => S (k+1)) (fun k hk => h (k+1) (by omega)) ((mul_dvd_mul_iff_left (by
        positivity)).1 hd)
    intro k hk
    cases k with
    | zero => exact h0
    | succ k => exact h2 k (by omega)
/-- **The certificate is right.** `T` is the table, `Ch` the chain of the checked groups of labels,
`Tw` the total weight of the table: if both end with the same number `s`, then for every label `L`
and every order `k < 16` the sum over ALL terms of the table with the label `L` of coefficient times
multiplier is zero, as an integer. -/
theorem final {T : Tr} {F s : Nat} (h : Ch T F s) (hw : Tw lev T s) (L k : Nat) (hk : k < 16) :
    ∑ p ∈ (allPl T).filter (fun p => p.lab T = L), p.sc T * p.z T k = 0 := by
  obtain ⟨h1, h2⟩ := all_used h hw L
  generalize hP : (allPl T).filter (fun p => p.lab T = L) = P at *
  have hg : ∀ p ∈ P, GoodD (dat T p.c) ∧ p.r < 32 := fun p hp => by
    rw [← hP] at hp
    exact ⟨hw.good _, (mem_allPl.1 (Finset.mem_filter.1 hp).1).2.2.1⟩
  refine digits_zero 16 (fun k => ∑ p ∈ P, p.sc T * p.z T k) (fun k hk => ?_) ?_ k hk
  · refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    have h3 : ∑ p ∈ P, |p.sc T * p.z T k| ≤ ∑ p ∈ P, (p.co T : Int) * 2 ^ 670 := by
      refine sum_le_sum fun p hp => ?_
      rw [abs_mul]
      refine mul_le_mul ?_ (z_le (hg p hp).1 (hg p hp).2 k hk) (abs_nonneg _) (Int.natCast_nonneg _)
      unfold Pl.sc; split_ifs <;> simp
    refine lt_of_le_of_lt h3 ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    have h4 : ((∑ p ∈ P, p.co T : Nat) : Int) < 2 ^ 17 := by exact_mod_cast h2
    calc _ < (2 : Int) ^ 17 * 2 ^ 670 := mul_lt_mul_of_pos_right h4 (by positivity)
      _ = 2 ^ 687 := by rw [← pow_add]
  · show (2 ^ 11008 : Int) ∣ _
    have h5 : (2 ^ 11008 : Int) ∣ ∑ p ∈ P, (p.val T - p.sc T * ∑ k ∈ range 16, p.z T k * 2 ^ (688 *
        k)) := by
      refine Finset.dvd_sum fun p hp => ?_
      have : p.val T - p.sc T * ∑ k ∈ range 16, p.z T k * 2 ^ (688 * k) = p.sc T * (((vOf T p.c p.g
          p.r / 2 ^ 64 : Nat) : Int) - ∑ k ∈ range 16, p.z T k * 2 ^ (688 * k)) := by
        unfold Pl.val Pl.sc; ring
      rw [this]; exact Dvd.dvd.mul_left (z_sum (hg p hp).1 (hg p hp).2) _
    rw [sum_sub_distrib] at h5
    have h6 := (dvd_sub_right h1).1 h5
    have e : ∑ k ∈ range 16, (∑ p ∈ P, p.sc T * p.z T k) * 2 ^ (688 * k) = ∑ p ∈ P, p.sc T * ∑ k ∈
        range 16, p.z T k * 2 ^ (688 * k) := by
      simp only [mul_sum, Finset.sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
    rw [e]; exact h6
/-- for every label and every order the sum of coefficient times multiplier over all terms of the
table is zero -/
def Right (T : Tr) : Prop := ∀ L k : Nat, k < 16 → ∑ p ∈ (allPl T).filter (fun p => p.lab T = L),
    p.sc T * p.z T k = 0
/-- Certifies coefficient cancellation from the complete sequence of label checks. -/
theorem right {T : Tr} {F s : Nat} (h : Ch T F s) (hw : Tw lev T s) : Right T := fun L k hk => final
    h hw L k hk
end
end QED.FourLoop.GroupV.Relations
