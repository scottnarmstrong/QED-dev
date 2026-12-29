/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationSeeds

/-!
# Relation Labels

How to read the labels and shifted exponents of integration-by-parts terms.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations.RelationRowProof


/-- A host index followed by the 14 four-bit digits of an integral label. -/
def packed (k : ℕ) (v : ℕ → ℕ) := k * 16 ^ 14 + pack 4 14 v

/-- The part above the 14 digits of a packed label is the host index. -/
theorem packed_div {k : ℕ} {v : ℕ → ℕ} (hv : ∀ i < 14, v i < 16) :
    packed k v / 16 ^ 14 = k := by
  have h : pack 4 14 v < 16 ^ 14 := pack_lt (w := 4) hv
  rw [packed, add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]

/-- The digit `j` of a packed label is `v j`. -/
theorem packed_digit {k : ℕ} {v : ℕ → ℕ} (hv : ∀ i < 14, v i < 16) {j : ℕ} (hj : j < 14) :
    dgt (packed k v) j = v j := by
  unfold packed dgt
  obtain ⟨a, ha⟩ : ∃ a, 14 = j + a + 1 := ⟨14 - j - 1, by omega⟩
  conv_lhs => lhs; lhs; lhs; rw [ha, pow_succ, pow_add]
  rw [show k * (16 ^ j * 16 ^ a * 16) = (k * 16 ^ a * 16) * 16 ^ j by ring, add_comm,
    Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
  have he : (16 : ℕ) ^ j = 2 ^ (4 * j) := by rw [pow_mul]; rfl
  rw [he]
  exact digit_pack hv hj

private theorem packed_ext {x y : ℕ} (hh : x / 16 ^ 14 = y / 16 ^ 14)
    (hd : ∀ j < 14, dgt x j = dgt y j) : x = y := by
  have he (v : ℕ) : dgt v = digit 4 v := by
    funext i
    unfold dgt digit
    rw [pow_mul]; rfl
  have hm := pack_congr (w := 4) (n := 14) hd
  rw [he, he, pack_digit, pack_digit] at hm
  have h64 : (2 : ℕ) ^ (4 * 14) = 16 ^ 14 := by rw [pow_mul]; rfl
  rw [h64] at hm
  have hx := Nat.div_add_mod x (16 ^ 14)
  have hy := Nat.div_add_mod y (16 ^ 14)
  rw [hh, hm, hy] at hx
  exact hx.symm

/-- A family index followed by the 14 eight-bit digits of a table label. -/
def label8 (f : ℕ) (v : ℕ → ℕ) := pack 8 14 v + f * 2 ^ 112

private theorem label8_div {f : ℕ} {v : ℕ → ℕ} (hv : ∀ j < 14, v j < 256) :
    label8 f v / 2 ^ 112 = f := by
  rw [label8, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (pack_lt hv), zero_add]

/-- A table label with a family below `32` and bytes below `256` is below `2 ^ 117`. -/
theorem label8_lt {f : ℕ} (hf : f < 32) {v : ℕ → ℕ} (hv : ∀ j < 14, v j < 256) :
    label8 f v < 2 ^ 117 := by
  have h := pack_lt (w := 8) hv
  unfold label8
  omega

private theorem label8_digit {f : ℕ} {v : ℕ → ℕ} (hv : ∀ j < 14, v j < 256) {j : ℕ} (hj : j < 14) :
    label8 f v / 2 ^ (8 * j) % 256 = v j := by
  obtain ⟨a, ha⟩ : ∃ a, 112 = 8 * j + a + 8 := ⟨8 * (14 - j - 1), by omega⟩
  rw [label8, ha, pow_add, pow_add,
    show f * (2 ^ (8 * j) * 2 ^ a * 2 ^ 8) = (f * 2 ^ a * 256) * 2 ^ (8 * j) by
      rw [← show (2 : ℕ) ^ 8 = 256 by rfl]; ring,
    Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
  exact digit_pack hv hj

/-- Unpacking a table label gives the packed label of the host of the family, with each digit
reduced by `2`. -/
theorem unp_label8 (fam : List ℕ) {f : ℕ} {v : ℕ → ℕ} (hv : ∀ j < 14, v j < 256) :
    unp fam (label8 f v) = packed (fam.getD f 0) (fun j => v j - 2) := by
  rw [unp, label8_div hv, packed, pack]
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [label8_digit hv (mem_range.mp hj), pow_mul]
    rfl

/-- The list of exponent shifts encoded by a template word. -/
def shift (up : ℕ) := (List.range 14).map (upAt up)

/-- The four-bit label digit obtained from the two parts of a seed exponent. -/
def base (U D : ℕ → ℕ) (j : ℕ) := 6 + U j - D j

/-- The eight-bit label digits after adding the encoded shift to the seed. -/
def shiftBytes (U D : ℕ → ℕ) (up : ℕ) (j : ℕ) := base U D j + digit 8 up j

/-- The packed host label of the unshifted seed. -/
def seedLabel (k : ℕ) (U D : ℕ → ℕ) := packed k (base U D)

/-- The label of a seed with bounded exponents that vanish beyond the lines is admissible. -/
theorem seedLabel_valid {P : Prob} {k : ℕ} {U D : ℕ → ℕ}
    (hU : ∀ j < 14, U j ≤ 7) (hD : ∀ j < 14, D j ≤ 5)
    (hOff : ∀ j < 14, (P.sec k).N ≤ j → U j = 0) :
    P.Seed 14 k (seedLabel k U D) := by
  have hlt (j : ℕ) (hj : j < 14) : base U D j < 16 := by
    unfold base; have := hU j hj; omega
  refine ⟨packed_div hlt, ?_, ?_⟩
  · intro j hj
    rw [seedLabel, packed_digit hlt hj, base]
    have := hU j hj
    have := hD j hj
    omega
  · intro j hj hOff'
    rw [seedLabel, packed_digit hlt hj, base, hOff j hj hOff']
    omega

/-- Decoding the shifted byte label agrees with shifting the packed host label. -/
theorem unp_shift {fam : List ℕ} {f k : ℕ} (hf : fam.getD f 0 = k)
    {U D : ℕ → ℕ} (hU : ∀ j < 14, U j ≤ 7) (hD : ∀ j < 14, D j ≤ 5)
    {up : ℕ} (hs : ∀ j < 14, -1 ≤ upAt up j ∧ upAt up j ≤ 1) :
    unp fam (label8 f (shiftBytes U D up)) =
      seedLabel k U D + shNum 14 (shift up) - 16 ^ 14 := by
  have hb (j : ℕ) (hj : j < 14) : 1 ≤ base U D j ∧ base U D j ≤ 13 := by
    have := hU j hj
    have := hD j hj
    unfold base
    omega
  have hf' (j : ℕ) (hj : j < 14) : 1 ≤ digit 8 up j ∧ digit 8 up j ≤ 3 := by
    have := hs j hj
    change -1 ≤ (digit 8 up j : ℤ) - 2 ∧ (digit 8 up j : ℤ) - 2 ≤ 1 at this
    omega
  have hsh (j : ℕ) (hj : j < 14) : (shift up).getD j 0 = upAt up j := by
    simp [shift, List.getD_eq_getElem?_getD, hj]
  have hlt (j : ℕ) (hj : j < 14) : base U D j < 16 := by have := hb j hj; omega
  have hlt' (j : ℕ) (hj : j < 14) : shiftBytes U D up j - 2 < 16 := by
    have := hb j hj
    have := hf' j hj
    unfold shiftBytes
    omega
  rw [unp_label8 fam (fun j hj => by unfold shiftBytes; have := hb j hj; have := hf' j hj; omega),
      hf]
  have hshift := label_shift (κ := seedLabel k U D) (sh := shift up) (N := 14) (by simp [shift]) (by
    intro j hj
    rw [seedLabel, packed_digit hlt hj, hsh _ hj]
    have := hb j hj
    have := hs j hj
    omega)
  apply packed_ext
  · rw [packed_div hlt', hshift.1, seedLabel, packed_div hlt]
  · intro j hj
    have he := congrFun hshift.2 ⟨j,hj⟩
    simp only [Pi.add_apply, idx, vec] at he
    rw [seedLabel, packed_digit hlt hj, hsh j hj] at he
    rw [packed_digit hlt' hj]
    change _ = _
    have := hb j hj
    have := hf' j hj
    unfold shiftBytes
    change (dgt (seedLabel k U D + shNum 14 (shift up) - 16 ^ 14) j : ℤ) - 6 =
      (base U D j : ℤ) - 6 + ((digit 8 up j : ℤ) - 2) at he
    omega

/-- A template word with all shift digits `2` encodes the zero shift. -/
theorem shift_zero (up : ℕ) (h : ∀ j < 14, digit 8 up j = 2) :
    shift up = List.replicate 14 0 := by
  apply List.ext_getElem
  · simp [shift]
  · intro j hj hj'
    have hj14 : j < 14 := by simpa using hj'
    simp only [shift, List.getElem_map, List.getElem_range, List.getElem_replicate]
    change (digit 8 up j : ℤ) - 2 = 0
    rw [h j hj14]
    rfl

/-- Encodes the unsigned coefficient, label, identifier and sign of a lane. -/
def code (C L J : ℕ) (neg : Bool) :=
  C + L * 2 ^ 16 + J * 2 ^ 133 + (if neg then 2 ^ 190 else 0)

/-- The coefficient, label and sign of an encoded lane can be read back, and the lane is below `2
^ 191`. -/
theorem fields {C L J : ℕ} {neg : Bool} (hC : C < 2 ^ 16) (hL : L < 2 ^ 117)
    (hJ : J < 2 ^ 57) :
    code C L J neg < 2 ^ 191 ∧ code C L J neg % 2 ^ 16 = C ∧
    code C L J neg / 2 ^ 16 % 2 ^ 117 = L ∧ (code C L J neg).testBit 190 = neg := by
  unfold code
  cases neg
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    have he : C + L * 2 ^ 16 + J * 2 ^ 133 < 2 ^ 190 := by omega
    refine ⟨he.trans (by omega), ?_, ?_, Nat.testBit_lt_two_pow he⟩
    · have : J * 2 ^ 133 = (J * 2 ^ 117) * 2 ^ 16 := by rw [mul_assoc, ← pow_add]
      rw [this, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hC]
    · have : J * 2 ^ 133 = (J * 2 ^ 117) * 2 ^ 16 := by rw [mul_assoc, ← pow_add]
      rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by
          positivity),
        Nat.div_eq_of_lt hC, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hL]
  · simp only [ite_true]
    have he : C + L * 2 ^ 16 + J * 2 ^ 133 < 2 ^ 190 := by omega
    have hh : 2 ^ 190 ≤ C + L * 2 ^ 16 + J * 2 ^ 133 + 2 ^ 190 := by omega
    have hb := and_bit 190 _ (show C + L * 2 ^ 16 + J * 2 ^ 133 + 2 ^ 190 < 2 ^ (190 + 1) by omega)
    have hz : (C + L * 2 ^ 16 + J * 2 ^ 133 + 2 ^ 190).testBit 190 = true := by
      rw [Nat.and_two_pow, ite_eq_left hh] at hb
      by_contra hf
      have hfalse := Bool.eq_false_of_not_eq_true hf
      simp only [hfalse, Bool.toNat_false, zero_mul] at hb
      omega
    have h₁ : J * 2 ^ 133 = (J * 2 ^ 117) * 2 ^ 16 := by rw [mul_assoc, ← pow_add]
    have h₂ : (2 : ℕ) ^ 190 = 2 ^ 174 * 2 ^ 16 := by rw [← pow_add]
    refine ⟨by omega, ?_, ?_, hz⟩
    · rw [h₁, h₂, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hC]
    · rw [h₁, h₂, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_div_right _ _ (by
        positivity),
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hC, zero_add,
        show (2 : ℕ) ^ 174 = 2 ^ 57 * 2 ^ 117 by rw [← pow_add],
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hL]

end QED.FourLoop.GroupV.Relations.RelationRowProof
