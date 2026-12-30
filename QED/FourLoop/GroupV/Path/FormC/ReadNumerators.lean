/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Packed
import QED.Algebra.RatCert.BlockValues
import QED.Algebra.RatCert.CutDigitsSound
import QED.Algebra.RatCert.StoredSound
import Mathlib.Algebra.Polynomial.Div

/-!
# Soundness of numerator reads

The constant, stored slot and digit block cases satisfy the same congruence.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.P1

open Polynomial
open QED.Algebra.RowCert (Pol2 co ev py)
open QED.Algebra.RatCert (Bd Fac)
open QED.Algebra.RatCert.Replay

private theorem p1_window_dvd (b : DigitBlock) (o a q : ℕ) :
    py ^ q ∣ b.pol o a - b.pol o (min a q) := by
  by_cases ha : a ≤ q
  · simp [Nat.min_eq_left ha]
  · rw [Nat.min_eq_right (by omega : q ≤ a), py, X_pow_dvd_iff]
    intro j hj
    ext i
    simp only [coeff_sub, coeff_zero]
    change co (b.pol o a) i j - co (b.pol o q) i j = 0
    simp [DigitBlock.pol, Algebra.RatCert.co_ofDigits, hj, show j < a by omega]

private theorem p1_block_bd (b : DigitBlock) (o t : ℕ) (hb : 1 ≤ b.b) :
    Bd (b.pol o t) (2 ^ (b.b - 1)) b.z t := by
  apply Bd.ofDigits
  intro i _ j _
  let d := b.x / 2 ^ (b.b * (b.z * (o + j) + i)) % 2 ^ b.b
  have hd : d < 2 ^ b.b := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp : (2 : ℕ) ^ b.b = 2 ^ (b.b - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [hp] at hd
  have hd' : (d : ℤ) < 2 ^ (b.b - 1) * 2 := by exact_mod_cast hd
  change |(d : ℤ) - 2 ^ (b.b - 1)| ≤ ((2 ^ (b.b - 1) : ℕ) : ℤ)
  rw [Nat.cast_pow, Nat.cast_ofNat, abs_le]
  omega

/-- The three fields of a synthetic one-slot value for the cut window. -/
private theorem p1_slot_fields (o t : ℕ) (ho : o < 65536) (ht : t < 65536) :
    let x := o * 2 ^ 464 + t * 2 ^ 480
    shortField x 0 448 = 0 ∧ shortField x 0 464 = o ∧ shortField x 0 480 = t := by
  intro x
  have hfield (k : ℕ) : shortField x 0 k = x / 2 ^ k % 65536 := by
    change (x >>> 0) >>> k % 65536 = _
    rw [Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
  have hword : x = (o + 65536 * t) * 2 ^ 464 := by
    change o * 2 ^ 464 + t * 2 ^ 480 = _
    rw [show (2 : ℕ) ^ 480 = 65536 * 2 ^ 464 by decide +kernel,
      ← mul_assoc, mul_comm t 65536, ← add_mul]
  have hquot (k : ℕ) (hk : k ≤ 464) : x / 2 ^ k = (o + 65536 * t) * 2 ^ (464 - k) := by
    have hp : (2 : ℕ) ^ 464 = 2 ^ (464 - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hword, hp, ← mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hquot464 : x / 2 ^ 464 = o + 65536 * t := by
    simpa only [Nat.sub_self, pow_zero, mul_one] using hquot 464 le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hfield, hquot 448 (by decide)]
    exact Nat.mul_mod_left _ _
  · rw [hfield, hquot464, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho]
  · rw [hfield, show (2 : ℕ) ^ 480 = 2 ^ 464 * 65536 by decide +kernel,
      ← Nat.div_div_eq_div_mul, hquot464, Nat.add_mul_div_left o t (by decide : 0 < 65536),
      Nat.div_eq_of_lt ho, zero_add, Nat.mod_eq_of_lt ht]

private theorem p1_cut_value (g : Grid) (b : DigitBlock) (o t : ℕ)
    (hb : checkBlock b = true) (hw : b.b ≤ g.w) (hz : b.z ≤ g.n)
    (ho : o < 65536) (ht : t < 65536) :
    g.eval (b.pol o t) = (cutDigits g.cls b o t : ℤ) - blockDigitsBias g.cls b t := by
  let V : StoredValue := ⟨1, .c b .z, o * 2 ^ 464 + t * 2 ^ 480⟩
  have hf : shortField V.x 0 448 = 0 ∧ shortField V.x 0 464 = o ∧
      shortField V.x 0 480 = t := p1_slot_fields o t ho ht
  obtain ⟨hblock, hoffset, hcount⟩ := hf
  have hval := blockSound g.cls V 0
    (by change lazyAnd (checkBlock b) true = true; rw [lazyAnd_eq, hb]; rfl)
    (by
      intro S
      rw [hblock]
      intro hs
      change some b = some S at hs
      cases hs
      exact ⟨hw, hz⟩)
  change
    ((withBlock V.B (shortField V.x 0 448)
      (fun S => blockDigits g.cls S (shortField V.x 0 464) (shortField V.x 0 480)) 0 : ℕ) : ℤ) -
        ((withBlock V.B (shortField V.x 0 448)
          (fun S => blockDigitsBias g.cls S (shortField V.x 0 480)) 0 : ℕ) : ℤ) =
      g.eval (withBlock V.B (shortField V.x 0 448)
        (fun S => S.pol (shortField V.x 0 464) (shortField V.x 0 480)) 0) at hval
  rw [hblock, hoffset, hcount] at hval
  rw [cutDigits_eq hb]
  exact hval.symm

private theorem p1_bias_eq (g : Grid) (b : DigitBlock) (t : ℕ) :
    blockDigitsBias g.cls b t = blockBias g.cls b.b b.z t := by
  cases b
  cases t <;> rfl

private theorem p1_box_reads (g : Grid) (b : DigitBlock) (o a : ℕ) :
    Reads g (readBlock g b o a) (b.pol o a) := by
  intro _ hok
  simp only [readBlock, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hb, hw⟩, _⟩, hz⟩, ho⟩, ha⟩, _⟩ := hok
  have hb0 : 1 ≤ b.b := by
    cases b
    simp only [checkBlock, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hb
    exact hb.1.1
  let t := min a g.q
  have ht : t ≤ g.q := min_le_right _ _
  have ht16 : t < 65536 := (min_le_left a g.q).trans_lt ha
  refine ⟨b.pol o t, p1_window_dvd b o a g.q, (p1_block_bd b o t hb0).mono le_rfl le_rfl ht, ?_⟩
  let x := cutDigits g.cls b o t
  let bias := blockDigitsBias g.cls b t
  have hbias : bias < g.modulus := by
    change blockDigitsBias g.cls b t < g.modulus
    rw [p1_bias_eq, Grid.modulus,
      show Nat.shiftLeft 1 g.size = 2 ^ g.size from Nat.one_shiftLeft _, Grid.size]
    exact (blockBias_lt g.w g.n b.b b.z t).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ ht))
  have hlow : g.low bias = bias := by rw [g.low_eq, Nat.mod_eq_of_lt hbias]
  have hle : bias ≤ g.modulus + x := hbias.le.trans (Nat.le_add_right _ _)
  change (g.modulus : ℤ) ∣ g.eval (b.pol o t) - (g.low (g.modulus + x - g.low bias) : ℤ)
  rw [hlow, p1_cut_value g b o t hb hw hz ho ht16]
  have hmod := g.low_dvd (g.modulus + x - bias)
  rw [Nat.cast_sub hle, Nat.cast_add] at hmod
  convert dvd_sub hmod (dvd_refl (g.modulus : ℤ)) using 1
  ring

private theorem p1_one_bd (q : ℕ) (hq : 0 < q) : Bd 1 1 1 q := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp [co, coeff_one]
  · intro i j hi
    have hi' : i ≠ 0 := by omega
    cases j <;> simp [co, coeff_one, hi']
  · intro i j hj
    have hj' : j ≠ 0 := by omega
    simp [co, coeff_one, hj']

theorem num_reads (g : Grid) (v : Num) : Reads g (v.read g) v.pol := by
  cases v with
  | one =>
    intro hq _
    refine ⟨1, by simp [Num.pol], p1_one_bd g.q hq, ?_⟩
    simp [Num.read, Grid.eval]
  | box b o a => exact p1_box_reads g b o a
  | slot V i =>
    simp only [Num.read, Num.pol, StoredValue.num]
    rw [withBlock_eq_option (α := Code), withBlock_eq_option (α := Pol2)]
    cases withBlock V.B (shortField V.x i 448) some none with
    | none =>
      intro _ h
      cases h
    | some b =>
      exact p1_box_reads g b (shortField V.x i 464) (shortField V.x i 480)

end QED.FourLoop.GroupV.Path.FormC.P1

end
