/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveTestParts

/-!
# Move Power Input

Extracts the exponents and family labels used by the packed momentum-move test.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

open MoveRowProof (pack pack_add pack_congr pack_lt pack_range digit_pack digit_land
  pack_unique land_pack repeated pack_mul mod_pack)

/-- Packs fourteen exponent bytes and a family number into a row word. -/
def inputWord (v : ℕ → ℕ) (family : ℕ) : ℕ := pack 8 14 v + family * 2 ^ 112

private theorem inputWord_lt {v : ℕ → ℕ} {f : ℕ} (hv : ∀ i < 14, v i < 256) (hf : f < 2 ^ 16) :
    inputWord v f < 2 ^ 128 := by
  have hb := pack_lt 8 14 v hv
  change pack 8 14 v < 2 ^ 112 at hb
  calc
    _ < 2 ^ 112 + f * 2 ^ 112 := Nat.add_lt_add_right hb _
    _ = (f + 1) * 2 ^ 112 := by rw [add_mul, one_mul, add_comm]
    _ ≤ 2 ^ 16 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_add]

private theorem inputWord_add (v w : ℕ → ℕ) (f g : ℕ) :
    inputWord v f + inputWord w g = inputWord (fun i => v i + w i) (f + g) := by
  simp only [inputWord, pack_add, add_mul]
  ac_rfl

private theorem inputWord_and {v w : ℕ → ℕ} {f g : ℕ}
    (hv : ∀ i < 14, v i < 256) (hw : ∀ i < 14, w i < 256) :
    inputWord v f &&& inputWord w g = inputWord (fun i => v i &&& w i) (f &&& g) := by
  unfold inputWord
  rw [land_lane 112 _ _ _ _ (pack_lt _ _ _ hv) (pack_lt _ _ _ hw), land_pack _ _ _ _ hw]
  congr 1
  exact pack_congr _ _ fun i hi => by rw [digit_pack _ _ _ hv, ite_eq_left hi]

private theorem inputWord_parts {v w : ℕ → ℕ} {f g : ℕ}
    (hv : ∀ i < 14, v i < 256) (hw : ∀ i < 14, w i < 256)
    (h : inputWord v f = inputWord w g) :
    f = g ∧ ∀ i < 14, v i = w i := by
  have hb := pack_lt 8 14 v hv
  have hb' := pack_lt 8 14 w hw
  have hf : f = g := by
    have hh := congrArg (fun x : ℕ => x / 2 ^ 112) h
    rw [inputWord, inputWord, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb',
      zero_add, zero_add] at hh
    exact hh
  refine ⟨hf, fun i hi => ?_⟩
  have he : pack 8 14 v = pack 8 14 w := by
    simp only [inputWord, hf, Nat.add_right_cancel_iff] at h
    exact h
  have hh := congrArg (fun x => MoveRowProof.digit 8 x i) he
  simpa only [digit_pack 8 14 v hv, digit_pack 8 14 w hw, ite_eq_left hi] using hh

/-- Reads an exponent byte from one packed row. -/
def inByte (u r i : ℕ) : ℕ := MoveRowProof.digit 8 (uRow u r % 2 ^ 112) i

private theorem inByte_lt (u r i : ℕ) : inByte u r i < 256 := Nat.mod_lt _ (by decide)

private theorem inputRow_split (u r : ℕ) :
    uRow u r = inputWord (inByte u r) (uRow u r / 2 ^ 112) := by
  change uRow u r = pack 8 14 (MoveRowProof.digit 8 (uRow u r % 2 ^ 112)) +
    uRow u r / 2 ^ 112 * 2 ^ 112
  rw [pack_unique 8 14 (uRow u r % 2 ^ 112) (Nat.mod_lt _ (Nat.two_pow_pos 112))]
  exact (Nat.div_add_mod (uRow u r) (2 ^ 112)).symm.trans (by ac_rfl)

private theorem o128_eq_ones : o128 = ones 128 32 := by
  decide +kernel

private theorem on_eq_ones {n : ℕ} (hn : n ≤ 32) : o128 % 2 ^ (128 * n) = ones 128 n := by
  rw [o128_eq_ones, MoveRowProof.ones_pack _ _ (by decide : 0 < 128),
    mod_pack _ _ _ _ (fun _ _ => by decide) hn, MoveRowProof.ones_pack _ _ (by decide)]

private theorem all1 : (0x0101010101010101010101010101 : ℕ) = pack 8 14 (fun _ => 1) := by
  exact (show (0x0101010101010101010101010101 : ℕ) =
    ((List.range 14).map (fun i => 1 * 2 ^ (8 * i))).sum by decide +kernel).trans (pack_range ..)

private theorem all255 : (0xffffffffffffffffffffffffffffffff : ℕ) =
    inputWord (fun _ => 255) 65535 := by
  have h : ((List.range 14).map (fun i => 255 * 2 ^ (8 * i))).sum + 65535 * 2 ^ 112 =
      (0xffffffffffffffffffffffffffffffff : ℕ) := by decide +kernel
  exact h.symm.trans (congrArg (· + 65535 * 2 ^ 112) (pack_range ..))

private theorem l1_mul {M : Mv} (h : M.l1 = pack 8 14 (lm M.m 1)) (x : ℕ) :
    M.l1 * x = inputWord (lm M.m x) 0 := by
  rw [h, ← pack_mul, inputWord, zero_mul, add_zero]
  exact pack_congr _ _ fun i _ => by
    cases hi : line M.m i <;> simp [lm, hi]

/-- Selects the reserved bits for a line and all bits for other exponents. -/
private def rawMask (m : Chg) (i : ℕ) := if line m i then 240 else 255
/-- Gives the fixed exponent digit outside the lines of a move. -/
private def rawFixed (m : Chg) (is : List ℕ) (i : ℕ) := if line m i then 0 else 6 - is.count i

private theorem submask {M : Mv} (h : M.l1 = pack 8 14 (lm M.m 1)) :
    0xffffffffffffffffffffffffffffffff - M.l1 * 15 = inputWord (rawMask M.m) 65535 := by
  apply Nat.sub_eq_of_eq_add
  rw [all255, l1_mul h, inputWord_add, add_zero]
  refine congrArg (fun v : ℕ → ℕ => inputWord v 65535) (funext fun i => ?_)
  cases hi : line M.m i <;> simp [lm, rawMask, hi]

private theorem subfixed {M : Mv} {is : List ℕ} {f : ℕ}
    (h : M.l1 = pack 8 14 (lm M.m 1)) (hi : ∀ i ∈ is, i < 14)
    (hs : is.length ≤ 6) (hn : ∀ i ∈ is, line M.m i = false) :
    (0x0101010101010101010101010101 - M.l1) * 6 - isB is + (f <<< 112) =
      inputWord (rawFixed M.m is) f := by
  have h1 : 0x0101010101010101010101010101 - M.l1 = pack 8 14 (nm M.m 1) := by
    apply Nat.sub_eq_of_eq_add
    rw [all1, h, ← pack_add]
    exact pack_congr _ _ fun i _ => by cases hi : line M.m i <;> simp [lm, nm, hi]
  rw [h1, ← pack_mul, isB_pack hi, Nat.shiftLeft_eq, inputWord]
  refine congrArg (fun x : ℕ => x + f * 2 ^ 112) ?_
  apply Nat.sub_eq_of_eq_add
  rw [← pack_add]
  apply pack_congr
  intro i _
  cases hil : line M.m i
  · have hh : is.count i ≤ 6 := List.count_le_length.trans hs
    simp only [nm, rawFixed, hil, Bool.false_eq_true, ite_false, one_mul]
    omega
  · have hz : is.count i = 0 := List.count_eq_zero_of_not_mem (fun hin => by
      have := hn i hin
      rw [hil] at this
      contradiction)
    simp [nm, rawFixed, hil, hz]

/-- Extracts the input conditions on exponents and families from the packed test. -/
theorem read_input {M : Mv} {f0 st f1 n : ℕ} {is : List ℕ} {u : ℕ} (hm : M.ok f0 = true)
    (h : movTBounded M st f1 n is u = true) :
    n ≤ 32 ∧ f1 < 32 ∧ is.length ≤ 6 ∧ (∀ i ∈ is, i < 14) ∧
    (∀ r < n, uRow u r = inputWord (inByte u r) f1) ∧
    (∀ r < n, ∀ i < 14, inByte u r i < 16) ∧
    (∀ r < n, ∀ i < 14, line M.m i = true → is.length ≤ inByte u r i) ∧
    (∀ r < n, ∀ i < 14, line M.m i = false → inByte u r i = 6 - is.count i) := by
  simp only [movTBounded, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hf, hs, ht, _, _, _, hmask, hlow⟩ := checks h.1
  have hi (a : ℕ) (ha : a ∈ is) := (isT_spec ht a ha).1
  have h1 := ok_l1 hm
  have hmf (i : ℕ) : rawMask M.m i < 256 := by unfold rawMask; split <;> decide
  have hff (i : ℕ) : rawFixed M.m is i < 256 := by
    unfold rawFixed
    split <;> omega
  rw [submask h1, subfixed h1 hi hs (fun _ ha => is_not_line h1 ht ha), on_eq_ones hn,
    o128_eq_ones, repeated _ _ _ (by decide), repeated _ _ _ (by decide)] at hmask
  have hrm (r : ℕ) (hr : r < n) :
      uRow u r / 2 ^ 112 = f1 ∧ ∀ i < 14, inByte u r i &&& rawMask M.m i = rawFixed M.m is i := by
    have he := congrArg (fun x => MoveRowProof.digit 128 x r) hmask
    rw [digit_land, digit_pack _ _ _ (fun _ _ => inputWord_lt (fun i _ => hmf i) (by decide)),
      digit_pack _ _ _ (fun _ _ => inputWord_lt (fun i _ => hff i) (hf.trans (by decide))),
      ite_eq_left (hr.trans_le hn), ite_eq_left hr] at he
    change uRow u r &&& _ = _ at he
    rw [inputRow_split, inputWord_and (fun i _ => inByte_lt u r i) (fun i _ => hmf i)] at he
    have hh := inputWord_parts (fun i _ => Nat.and_le_left.trans_lt (inByte_lt u r i))
      (fun i _ => hff i) he
    have hfamily : uRow u r / 2 ^ 112 < 2 ^ 16 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [← pow_add]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.and_two_pow_sub_one_of_lt_two_pow hfamily] at hh
    exact hh
  have hrw (r : ℕ) (hr : r < n) : uRow u r = inputWord (inByte u r) f1 := by
    conv_lhs => rw [inputRow_split]
    rw [(hrm r hr).1]
  have hnum (r : ℕ) (hr : r < n) (i : ℕ) (hi' : i < 14) (hl : line M.m i = false) :
      inByte u r i = 6 - is.count i := by
    have hh := (hrm r hr).2 i hi'
    simp only [rawMask, rawFixed, hl, Bool.false_eq_true, ite_false] at hh
    rw [Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) (inByte_lt u r i)] at hh
    exact hh
  have hb (r : ℕ) (hr : r < n) (i : ℕ) (hi' : i < 14) : inByte u r i < 16 := by
    cases hl : line M.m i
    · rw [hnum r hr i hi' hl]
      omega
    · have hh := (hrm r hr).2 i hi'
      simp only [rawMask, rawFixed, hl, ite_true] at hh
      have hh' := congrArg (fun x : ℕ => x / 2 ^ 4) hh
      rw [Nat.and_div_two_pow] at hh'
      change (inByte u r i / 16) &&& 15 = 0 at hh'
      have hd : inByte u r i / 16 < 16 := by have := inByte_lt u r i; omega
      rw [Nat.and_two_pow_sub_one_of_lt_two_pow (n := 4) hd] at hh'
      omega
  have hu : u = pack 128 n (fun r => inputWord (inByte u r) f1) := by
    calc
      _ = pack 128 n (uRow u) := (pack_unique _ _ _ h.2).symm
      _ = _ := pack_congr _ _ hrw
  generalize hz : 16 - is.length = z at hlow
  have hz' : z ≤ 16 := hz ▸ Nat.sub_le _ _
  rw [on_eq_ones hn, o128_eq_ones, l1_mul h1 z, l1_mul h1 16,
    repeated _ _ _ (by decide), repeated _ _ _ (by decide), repeated _ _ _ (by decide),
    hu, ← pack_add] at hlow
  let b (r i : ℕ) := inByte u r i + lm M.m z i
  have hbb (r : ℕ) (hr : r < n) (i : ℕ) (hi : i < 14) : b r i < 256 := by
    have h₁ := hb r hr i hi
    have h₂ := lm_le M.m z i
    dsimp [b]
    omega
  have hbw : pack 128 n (fun r => inputWord (inByte u r) f1 + inputWord (lm M.m z) 0) =
      pack 128 n (fun r => inputWord (b r) f1) := by
    exact pack_congr _ _ fun r _ => by rw [inputWord_add, add_zero]
  rw [hbw] at hlow
  refine ⟨hn, hf, hs, hi, hrw, hb, fun r hr i hi' hl => ?_, hnum⟩
  have hh := congrArg (fun x => MoveRowProof.digit 128 x r) hlow
  have hm16 (a : ℕ) : lm M.m 16 a < 256 := (lm_le ..).trans_lt (by decide)
  have hm16w : inputWord (lm M.m 16) 0 < 2 ^ 128 := inputWord_lt (fun a _ => hm16 a) (by decide)
  rw [digit_land, digit_pack _ _ _ (fun r hr => inputWord_lt (hbb r hr) (hf.trans (by decide))),
    digit_pack _ _ _ (fun _ _ => hm16w), digit_pack _ _ _ (fun _ _ => hm16w),
    ite_eq_left hr, ite_eq_left hr, ite_eq_left (hr.trans_le hn),
    inputWord_and (hbb r hr) (fun a _ => hm16 a)] at hh
  have hiEq := (inputWord_parts (fun a ha => Nat.and_le_left.trans_lt (hbb r hr a ha))
    (fun a _ => hm16 a) hh).2 i hi'
  simp only [b, lm, hl, ite_true] at hiEq
  have hle : 16 ≤ inByte u r i + z := hiEq ▸ Nat.and_le_left
  omega

end QED.FourLoop.GroupV.Relations.MoveTestProof
