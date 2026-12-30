/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.Passage.RowLegPoly
import Mathlib.Tactic.Ring

/-!
# Exact polynomial division with a bound on the quotient

The signed mask supplies a polynomial candidate. Checking the product at one radix suffices
under a strict coefficient bound for the difference. The construction of the candidate is
factored out of the proof of Residual.test_sound.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB.Divide

open Polynomial Finset QED.FourLoop.Passage.Leg QED.Quadrature.Residual
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

noncomputable section

/-- A successful mask supplies a bounded polynomial supported on the indicated interval. -/
theorem witness {w q n e p p' : ℕ} (hew : e + 1 ≤ w)
    (h : test w q n e p p' = true) :
    ∃ G : ℤ[X], (p : ℤ) - p' = G.eval (2 ^ w) ∧ CfLe G (2 ^ e) ∧
      ∀ k, k < q ∨ q + n ≤ k → G.coeff k = 0 := by
  have hw : 0 < w := by omega
  set O := ∑ k ∈ range n, (2 ^ w) ^ k with hO
  have hE : Nat.shiftLeft (ones w n) (Nat.mul w q) = O * 2 ^ (w * q) := by
    rw [ones_eq hw, hO, ← Nat.shiftLeft_eq]; rfl
  have hF : Nat.shiftLeft (Nat.mul (Nat.sub (Nat.pow 2 (Nat.add e 1)) 1) (ones w n))
      (Nat.mul w q) = ((2 ^ (e + 1) - 1) * O) * 2 ^ (w * q) := by
    rw [ones_eq hw, hO, ← Nat.shiftLeft_eq]; rfl
  simp only [test, hE, hF, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  replace h1 : p' ≤ p + 2 ^ e * (O * 2 ^ (w * q)) := Nat.le_of_ble_eq_true h1
  replace h2 := Nat.eq_of_beq_eq_true h2
  obtain ⟨g, hg, hY⟩ := digits_of_land (Y := p + 2 ^ e * (O * 2 ^ (w * q)) - p') hew h2
  let G : ℤ[X] := ∑ k ∈ range n, C ((g k : ℤ) - 2 ^ e) * X ^ (q + k)
  have hc : ∀ k, G.coeff k = if q ≤ k ∧ k < q + n then (g (k - q) : ℤ) - 2 ^ e else 0 := by
    intro k
    simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    split_ifs with hk
    · rw [sum_eq_single (k - q)]
      · rw [ite_eq_left (by omega), mul_one]
      · intro j _ hj; rw [ite_eq_right (by omega), mul_zero]
      · intro hj; exact absurd (mem_range.mpr (by omega)) hj
    · refine sum_eq_zero fun j hj => ?_
      rw [ite_eq_right (by have := mem_range.mp hj; omega), mul_zero]
  have hG : ∀ k, |G.coeff k| ≤ 2 ^ e := by
    intro k
    rw [hc]
    split_ifs
    · have h3 : (g (k - q) : ℤ) < 2 ^ (e + 1) := by exact_mod_cast hg _
      rw [pow_succ] at h3
      rw [abs_le]; constructor <;> omega
    · simp
  have hv : (p : ℤ) - p' = G.eval (2 ^ w) := by
    have h3 : ((p + 2 ^ e * (O * 2 ^ (w * q)) - p' : ℕ) : ℤ) =
        p + 2 ^ e * (O * 2 ^ (w * q)) - p' := by
      rw [Nat.cast_sub h1]; push_cast; ring
    have h4 : (O : ℤ) * 2 ^ (w * q) = ∑ k ∈ range n, (2 ^ w) ^ (q + k) := by
      rw [hO]; push_cast; rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add, ← pow_mul]; ring
    have h5 : ((p + 2 ^ e * (O * 2 ^ (w * q)) - p' : ℕ) : ℤ) =
        ∑ k ∈ range n, (g k : ℤ) * (2 ^ w) ^ (q + k) := by
      rw [hY]; push_cast; rfl
    have h6 : G.eval (2 ^ w) = ∑ k ∈ range n, (g k : ℤ) * (2 ^ w) ^ (q + k) -
        2 ^ e * ∑ k ∈ range n, (2 ^ w) ^ (q + k) := by
      simp only [G, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [h6, ← h5, h3, h4]; ring
  refine ⟨G, hv, fun k => ?_, fun k hk => ?_⟩
  · simpa using hG k
  · rw [hc, ite_eq_right (by omega)]

/-- Check divisibility and a mask on the magnitude of the quotient. -/
def check (w n e d p : ℕ) : Bool :=
  bindN (Nat.div p d) fun k =>
    and (Nat.beq (Nat.mul k d) p) (test w 0 n e k 0)

/-- The coefficients of the polynomial are bounded and all indices past the window vanish. -/
def Small (n e : ℕ) (G : ℤ[X]) : Prop :=
  CfLe G (2 ^ e) ∧ ∀ k, n ≤ k → G.coeff k = 0

/-- The packed division proves exact polynomial division and a small signed quotient. -/
theorem sound {w n e a m : ℕ} {r f : ℤ[X]} (hr : CfLe r m) (hf : MulLe f a)
    (hb : m + 2 ^ e * a < 2 ^ w) (he : e + 1 ≤ w)
    (h : check w n e (f.eval (2 ^ w)).natAbs (r.eval (2 ^ w)).natAbs = true) :
    ∃ G, r = G * f ∧ Small n e G := by
  simp only [check, bindN_eq, Bool.and_eq_true] at h
  obtain ⟨hd, ht⟩ := h
  obtain ⟨G, hv, hc, hz⟩ := witness he ht
  have hG : Small n e G := ⟨hc, fun k hk => hz k (Or.inr (by simpa))⟩
  have hh : (G.eval (2 ^ w) * f.eval (2 ^ w)).natAbs = (r.eval (2 ^ w)).natAbs := by
    rw [Int.natAbs_mul, ← hv, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
    exact Nat.eq_of_beq_eq_true hd
  have aux (g : ℤ[X]) (hg : Small n e g) (hv : (g * f).eval (2 ^ w) = r.eval (2 ^ w)) :
      r = g * f := by
    refine sub_eq_zero.mp (eq_zero_of_eval (b := 2 ^ w) (fun k => ?_)
      (by rw [eval_sub, hv, sub_self]))
    rw [coeff_sub]
    refine (abs_sub _ _).trans_lt ((add_le_add (hr k) (hf g _ hg.1 k)).trans_lt ?_)
    exact_mod_cast hb
  rcases Int.natAbs_eq_natAbs_iff.mp hh with ha | ha
  · exact ⟨G, aux G hG (by rw [eval_mul, ha]), hG⟩
  · have hn : Small n e (-G) :=
      ⟨fun k => by simpa using hc k, fun k hk => by simp [hG.2 k hk]⟩
    exact ⟨-G, aux _ hn (by rw [eval_mul, eval_neg, neg_mul, ha, neg_neg]), hn⟩

end

end QED.FourLoop.GroupV.LegsB.Divide
