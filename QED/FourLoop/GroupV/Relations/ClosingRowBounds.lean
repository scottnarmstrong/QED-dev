/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.PowerUnpacking

/-!
# Closing Row Bounds

Extracts bounds on the exponents and family labels of packed closing rows.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations.RowProof

open RelationRowProof

/-- Selects the guard bits and the final reserved byte of a closing row. -/
private def guardMask (i : ℕ) : ℕ := if i = 15 then 255 else 128
/-- Selects the high bit in each exponent byte. -/
private def powerMask (i : ℕ) : ℕ := if i < 14 then 128 else 0
/-- Selects the high bit in the exponent and family bytes. -/
private def upperMask (i : ℕ) : ℕ := if i < 15 then 128 else 0
/-- Returns the offset for the lower bound on the exponent bytes. -/
private def lowerBias (i : ℕ) : ℕ := if i < 14 then 125 else 0
/-- Returns the offset for the upper bound on each field, including the family byte. -/
private def upperBias (F i : ℕ) : ℕ :=
  if i < 11 then 111 else if i < 14 then 119 else if i = 14 then 128 - F else 0

private theorem guard_word : (0xff808080808080808080808080808080 : ℕ) = pack 8 16 guardMask := by
  decide +kernel
private theorem power_word : (0x8080808080808080808080808080 : ℕ) = pack 8 16 powerMask := by
  decide +kernel
private theorem upper_word : (0x808080808080808080808080808080 : ℕ) = pack 8 16 upperMask := by
  decide +kernel
private theorem lower_word : (0x7d7d7d7d7d7d7d7d7d7d7d7d7d7d : ℕ) = pack 8 16 lowerBias := by
  decide +kernel
private theorem upper_bias_word (F : ℕ) (hF : F ≤ 32) :
    0x807777776f6f6f6f6f6f6f6f6f6f6f - F * 2 ^ 112 = pack 8 16 (upperBias F) := by
  have hp : (0x807777776f6f6f6f6f6f6f6f6f6f6f : ℕ) =
      pack 8 14 (fun i => if i < 11 then 111 else 119) + 128 * 2 ^ 112 := by decide +kernel
  have hc : pack 8 14 (upperBias F) = pack 8 14 (fun i => if i < 11 then 111 else 119) :=
    pack_congr fun i hi => by simp only [upperBias, ite_eq_left hi]
  have htail : pack 8 2 (fun i => upperBias F (14 + i)) = 128 - F := by
    rw [pack_two]
    change (128 - F) + 0 * 2 ^ 8 = _
    rw [zero_mul, add_zero]
  change _ = pack 8 (14 + 2) _
  rw [pack_append, hc, htail, hp, Nat.sub_mul,
    Nat.add_sub_assoc (Nat.mul_le_mul_right _ (by omega : F ≤ 128))]

private theorem high_bit {x : ℕ} (hx : x < 256) :
    x &&& 128 = if x < 128 then 0 else 128 := by
  have hsplit : x % 128 + x / 128 * 2 ^ 7 = x := by
    rw [mul_comm (x / 128)]
    exact Nat.mod_add_div x 128
  have hland : x &&& 128 = (x / 128 &&& 1) * 128 := by
    conv_lhs => rw [← hsplit]
    change (x % 128 + x / 128 * 2 ^ 7) &&& (0 + 1 * 2 ^ 7) = _
    rw [land_lane 7 (x % 128) (x / 128) 0 1 (Nat.mod_lt _ (by decide)) (by decide), Nat.and_zero,
      zero_add]
    rfl
  rw [hland, Nat.and_one_is_mod]
  split <;> omega

private theorem digit_pack_land {W k x i : ℕ} {p q : ℕ → ℕ}
    (hp : ∀ j < k, p j < 2 ^ W) (hq : ∀ j < k, q j < 2 ^ W) (hi : i < k)
    (h : x &&& pack W k p = pack W k q) :
    digit W x i &&& p i = q i := by
  have he := congrArg (fun z => digit W z i) h
  rw [digit_and, digit_pack hp hi, digit_pack hq hi] at he
  exact he

private theorem byte_add (x : ℕ) (bias : ℕ → ℕ) {i : ℕ} (hi : i < 16)
    (hx : x < 2 ^ 128) (hb : ∀ j < 16, digit 8 x j + bias j < 256) :
    digit 8 (x + pack 8 16 bias) i = digit 8 x i + bias i := by
  have he : pack 8 16 (digit 8 x) = x := by
    rw [pack_digit, Nat.mod_eq_of_lt hx]
  nth_rw 1 [← he]
  rw [← pack_add, digit_pack hb hi]

private theorem guard_bytes {x : ℕ} (hg : x &&& pack 8 16 guardMask = 0) :
    (∀ i < 15, digit 8 x i < 128) ∧ digit 8 x 15 = 0 := by
  have hg' (i : ℕ) (hi : i < 16) : digit 8 x i &&& guardMask i = 0 := by
    rw [← pack_zero 8 16] at hg
    exact digit_pack_land (fun j _ => by dsimp [guardMask]; split <;> decide)
      (fun _ _ => by decide) hi hg
  have hsmall (i : ℕ) (hi : i < 15) : digit 8 x i < 128 := by
    have h := hg' i (by omega)
    rw [guardMask, ite_eq_right (by omega), high_bit (digit_lt 8 x i)] at h
    split at h
    · assumption
    · omega
  have hlast : digit 8 x 15 = 0 := by
    have h := hg' 15 (by decide)
    change digit 8 x 15 &&& (2 ^ 8 - 1) = 0 at h
    rwa [Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt 8 x 15)] at h
  exact ⟨hsmall, hlast⟩

private theorem checked_row {F x : ℕ} (hF : F ≤ 32) (hx : x < 2 ^ 128)
    (hg : x &&& pack 8 16 guardMask = 0)
    (hl : (x + pack 8 16 lowerBias) &&& pack 8 16 powerMask = pack 8 16 powerMask)
    (hu : (x + pack 8 16 (upperBias F)) &&& pack 8 16 upperMask = 0) :
    x < 2 ^ 117 ∧ x / 2 ^ 112 < F ∧
      ∀ i < 14, 3 ≤ digit 8 x i ∧ digit 8 x i ≤ if i < 11 then 16 else 8 := by
  obtain ⟨hsmall, hlast⟩ := guard_bytes hg
  have hlow (i : ℕ) (hi : i < 14) : 3 ≤ digit 8 x i := by
    have hb (j : ℕ) (hj : j < 16) : digit 8 x j + lowerBias j < 256 := by
      by_cases h : j < 14
      · have := hsmall j (by omega)
        simp only [lowerBias, ite_eq_left h]
        omega
      · rw [lowerBias, ite_eq_right h, add_zero]
        exact digit_lt 8 x j
    have hm (j : ℕ) (_ : j < 16) : powerMask j < 2 ^ 8 := by
      dsimp [powerMask]; split <;> decide
    have h := digit_pack_land hm hm (show i < 16 by omega) hl
    rw [byte_add _ _ (by omega) hx hb, powerMask, ite_eq_left hi, high_bit (hb i (by omega)),
      lowerBias, ite_eq_left hi] at h
    split at h <;> omega
  have hb (j : ℕ) (hj : j < 16) : digit 8 x j + upperBias F j < 256 := by
    by_cases h : j < 15
    · have hh := hsmall j h
      dsimp [upperBias]
      split <;> try omega
      split <;> try omega
      split <;> omega
    · have hj' : j = 15 := by omega
      subst j
      rw [hlast]; change (0 : ℕ) + 0 < 256; decide
  have hhigh (i : ℕ) (hi : i < 15) : digit 8 x i + upperBias F i < 128 := by
    rw [← pack_zero 8 16] at hu
    have h := digit_pack_land
      (fun j _ => by dsimp [upperMask]; split <;> decide)
      (fun _ _ => by decide) (show i < 16 by omega) hu
    rw [byte_add _ _ (by omega) hx hb, upperMask, ite_eq_left hi, high_bit (hb i (by omega))] at h
    split at h
    · assumption
    · omega
  have hf : digit 8 x 14 < F := by
    have h := hhigh 14 (by decide)
    change digit 8 x 14 + (128 - F) < 128 at h
    omega
  have hdiv : x / 2 ^ 112 = digit 8 x 14 := by
    have he : pack 8 16 (digit 8 x) = x := by rw [pack_digit, Nat.mod_eq_of_lt hx]
    calc
      x / 2 ^ 112 = pack 8 (14 + 2) (digit 8 x) / 2 ^ 112 := congrArg (· / 2 ^ 112) he.symm
      _ = digit 8 x 14 := by
        rw [pack_append, pack_two]
        change (pack 8 14 (digit 8 x) + (digit 8 x 14 + digit 8 x 15 * 2 ^ 8) * 2 ^ 112)
        / 2 ^ 112 = _
        rw [Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (pack_lt fun j _ => digit_lt 8 x j), hlast, zero_mul, add_zero, zero_add]
  have ht : x / 2 ^ 112 < 32 := hdiv ▸ hf.trans_le hF
  have hx' : x < 2 ^ 117 := by
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : ℕ) ^ 112)).mp ht
    simpa only [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add] using h
  refine ⟨hx', hdiv ▸ hf, fun i hi => ⟨hlow i hi, ?_⟩⟩
  have hz := hhigh i (by omega)
  by_cases h : i < 11
  · simp only [upperBias, ite_eq_left h] at hz
    simp only [h, ite_true]
    omega
  · simp only [upperBias, ite_eq_right h, ite_eq_left hi] at hz
    simp only [h, ite_false]
    omega

/-- The number `o128` is the packing of `32` ones in fields of `128` bits. -/
theorem o128_pack : o128 = pack 128 32 (fun _ => 1) :=
  (show o128 = ones 128 32 by decide +kernel).trans (ones_pack (by decide) 32)

/-- The product of `o128` with `z` is the packing of `32` copies of `z` in fields of `128` bits. -/
theorem repeated128 (z : ℕ) : o128 * z = pack 128 32 (fun _ => z) := by
  rw [o128_pack, ← pack_mul]
  simp only [one_mul]

private theorem active128 {n : ℕ} (hn : n ≤ 32) (z : ℕ) :
    o128 % 2 ^ (128 * n) * z = pack 128 32 (fun r => if r < n then z else 0) := by
  rw [o128_pack, pack_cut hn _ (fun _ _ => by decide), ← pack_mul, ← pack_extend hn]
  simp only [one_mul]

private theorem closeU_tests {F n u : ℕ} (h : closeU F n u = true) :
    F ≤ 32 ∧ n ≤ 32 ∧
      u &&& (o128 * 0xff808080808080808080808080808080) = 0 ∧
      (u + o128 % 2 ^ (128 * n) * 0x7d7d7d7d7d7d7d7d7d7d7d7d7d7d) &&&
        (o128 * 0x8080808080808080808080808080) =
          o128 % 2 ^ (128 * n) * 0x8080808080808080808080808080 ∧
      (u + o128 % 2 ^ (128 * n) * (0x807777776f6f6f6f6f6f6f6f6f6f6f - F * 2 ^ 112)) &&&
        (o128 * 0x808080808080808080808080808080) = 0 := by
  unfold closeU at h
  obtain ⟨hF, h⟩ := brec2 h
  obtain ⟨hn, h⟩ := brec2 h
  obtain ⟨hg, h⟩ := brec2 h
  obtain ⟨hl, hh⟩ := brec2 h
  change Nat.beq ((u + o128 % 2 ^ (128 * n) *
      (0x807777776f6f6f6f6f6f6f6f6f6f6f - (F <<< 112))) &&&
        (o128 * 0x808080808080808080808080808080)) 0 = true at hh
  rw [Nat.shiftLeft_eq] at hh
  exact ⟨Nat.le_of_ble_eq_true hF, Nat.le_of_ble_eq_true hn, Nat.eq_of_beq_eq_true hg,
    Nat.eq_of_beq_eq_true hl, Nat.eq_of_beq_eq_true hh⟩

/-- Reconstructs a packed word when the available fields cover all its digits. -/
theorem pack_covered {width n k u : ℕ} (hn : n ≤ k) (hu : u < 2 ^ (width * n)) :
    u = pack width k (digit width u) := by
  have hk : u < 2 ^ (width * k) :=
    hu.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left width hn))
  exact (Nat.mod_eq_of_lt hk).symm.trans (pack_digit width k u).symm

/-- Bounds the exponent bytes and family field of every checked closing row. -/
theorem closeBounds {F n u : ℕ} (h : closeU F n u = true) (hu : u < 2 ^ (128 * n)) :
    n ≤ 32 ∧ ∀ r < n, uRow u r < 2 ^ 117 ∧ uRow u r / 2 ^ 112 < F ∧
      ∀ i < 14, 3 ≤ digit 8 (uRow u r) i ∧
        digit 8 (uRow u r) i ≤ if i < 11 then 16 else 8 := by
  obtain ⟨hF, hn, hg, hl, hh⟩ := closeU_tests h
  let x := digit 128 u
  have hp : u = pack 128 32 x := pack_covered hn hu
  have hrow (r : ℕ) (hr : r < n) : x r &&& pack 8 16 guardMask = 0 := by
    rw [repeated128, ← pack_zero 128 32] at hg
    have h := digit_pack_land (fun _ _ => by decide) (fun _ _ => by decide)
      (hr.trans_le hn) hg
    rw [← guard_word]
    exact h
  have hadd {bias mask result : ℕ} (hb' : ∀ j < 32, x j + (if j < n then bias else 0) < 2 ^ 128)
      (hm : mask < 2 ^ 128) (he : result < 2 ^ 128)
      (h : (u + o128 % 2 ^ (128 * n) * bias) &&& (o128 * mask) =
        o128 % 2 ^ (128 * n) * result) (r : ℕ) (hr : r < n) :
      (x r + bias) &&& mask = result := by
    rw [active128 hn, repeated128, active128 hn, hp, ← pack_add] at h
    have he' (j : ℕ) (_ : j < 32) : (if j < n then result else 0) < 2 ^ 128 := by
      split
      · exact he
      · positivity
    have hl := digit_pack_land (fun _ _ => hm) he' (hr.trans_le hn) h
    rw [digit_pack hb' (hr.trans_le hn), ite_eq_left hr, ite_eq_left hr] at hl
    exact hl
  have hadd_bound {b : ℕ → ℕ} (hb : ∀ i < 16, b i ≤ 128) (r : ℕ) (hr : r < n) :
      x r + pack 8 16 b < 2 ^ 128 := by
    have hx : x r < 2 ^ 128 := digit_lt _ _ _
    obtain ⟨hsmall, hlast⟩ := guard_bytes (hrow r hr)
    have hh (i : ℕ) (hi : i < 16) : digit 8 (x r) i < 128 := by
      by_cases hi' : i < 15
      · exact hsmall i hi'
      · have he : i = 15 := by omega
        rw [he, hlast]
        decide
    have hx' : pack 8 16 (digit 8 (x r)) = x r := by rw [pack_digit, Nat.mod_eq_of_lt hx]
    nth_rw 1 [← hx']
    rw [← pack_add]
    exact pack_lt fun i hi => by
      have h₁ := hh i hi
      have h₂ := hb i hi
      change digit 8 (x r) i + b i < 256
      omega
  have hover {b : ℕ → ℕ} (hb : ∀ i < 16, b i ≤ 128) (j : ℕ) (_ : j < 32) :
      x j + (if j < n then pack 8 16 b else 0) < 2 ^ 128 := by
    split
    · exact hadd_bound hb j (by assumption)
    · simpa only [add_zero] using digit_lt 128 u j
  have hb₁ (i : ℕ) (_ : i < 16) : lowerBias i ≤ 128 := by
    dsimp [lowerBias]; split <;> decide
  have hb₂ (i : ℕ) (_ : i < 16) : upperBias F i ≤ 128 := by
    dsimp [upperBias]; split <;> try decide
    split <;> try decide
    split
    · exact Nat.sub_le _ _
    · decide
  refine ⟨hn, fun r hr => checked_row hF (digit_lt 128 u r) (hrow r hr) ?_ ?_⟩
  · rw [lower_word, power_word] at hl
    exact hadd (hover hb₁)
      (by rw [← power_word]; decide) (by rw [← power_word]; decide) hl r hr
  · rw [upper_bias_word F hF, upper_word, ← Nat.mul_zero (o128 % 2 ^ (128 * n))] at hh
    exact hadd (hover hb₂)
      (by rw [← upper_word]; decide) (by decide) hh r hr

end QED.FourLoop.GroupV.Relations.RowProof
