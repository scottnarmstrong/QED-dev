/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ClosingRowBounds
public import QED.FourLoop.GroupV.Relations.ClosingRows
public import QED.FourLoop.GroupV.Relations.RecordKinds
public import QED.FourLoop.GroupV.RemainingRows.ZeroLabels

/-!
# Closing rows of vanishing sectors

The integral of a label in a vanishing sector is zero, so its closing row does not have to be
repeated in a table of closing rows. The kernel tests such labels in the form of the tables, with
8 bits for each power. `isVanishingRecord` is one test for all labels of a record, which must belong
to the same vanishing sector. `KT.vanishesFrom` is the test for all closing records of a file from a
given record on.

`linesOutside` has for each host and each of its largest vanishing sectors the bits `8 a` of the
lines `a` outside the sector. The kernel compares the table with `zeros`, so nothing has to be known
about its origin.
-/

open QED.Algebra.CompactCert (dgt)
open QED.FourLoop.GroupV.RemainingRows (avoidsOne entryAt exists_mem_of_avoidsOne)

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Next

open RowProof RelationRowProof

/-- For a label, the bit `8 a` is set exactly if the power of the line `a` is positive, that is, if
its byte is more than `8`; the bytes are at most `16`. For a record, the labels are fields of `128`
bits. -/
def positiveBits (L : ℕ) : ℕ :=
  Nat.lor (Nat.shiftRight L 4) (Nat.land (Nat.shiftRight L 3)
    (Nat.lor (Nat.shiftRight L 2) (Nat.lor (Nat.shiftRight L 1) L)))

/-- For each host and each of its largest vanishing sectors: the bits `8 a` of the lines outside the
sector. -/
def linesOutside : List (List ℕ) := [
  [0x101000000000000000000, 0x100010100000001000000, 0x100010100000000010000,
   0x100010001010001010000, 0x100010001010001000100, 0x100010001010000010100,
   0x100010001000101010100, 0x100010001000101010001, 0x100010001000101000101,
   0x100010001000100010101, 0x1010100000000000000, 0x1010001010000010000, 0x1010001010000000100,
   0x1010001000100010100, 0x1010001000100010001, 0x1010001000100000101, 0x101010000000000,
   0x101000100000100, 0x101000100000001, 0x10100000000],
  [0x101010000000000000000, 0x100010001010001010000, 0x100010001010001000100,
   0x100010001010000010100, 0x100010001000101010100, 0x100010001000101010001,
   0x100010001000101000101, 0x100010001000100010101, 0x100000100000001000000,
   0x100000100000000010000, 0x1010100000000000000, 0x1000001010000010000, 0x1000001010000000100,
   0x1000001000100010100, 0x1000001000100010001, 0x1000001000100000101, 0x10101010000000000,
   0x10101000100000100, 0x10101000100000001, 0x10100000000],
  [0x101000001010000010000, 0x101000001010000000100, 0x101000001000100010100,
   0x101000001000100010001, 0x101000001000100000101, 0x100010001010001010000,
   0x100010001010001000100, 0x100010001010000010100, 0x100010001000101010100,
   0x100010001000101010001, 0x100010001000101000101, 0x100010001000100010101,
   0x100000100000001000000, 0x100000100000000010000, 0x1010000000000000000, 0x1000101010001000000,
   0x1000101010000000100, 0x1000101000101000100, 0x1000101000101000001, 0x1000101000100000101,
   0x10101010000000000, 0x10101000100000100, 0x10101000100000001, 0x10100000000],
  [0x101010000000000000000, 0x101000100000001000000, 0x101000100000000010000,
   0x100010001010001010000, 0x100010001010001000100, 0x100010001010000010100,
   0x100010001000101010100, 0x100010001000101010001, 0x100010001000101000101,
   0x100010001000100010101, 0x100000101010001000000, 0x100000101010000000100,
   0x100000101000101000100, 0x100000101000101000001, 0x100000101000100000101,
   0x1000001010000010000, 0x1000001010000000100, 0x1000001000100010100, 0x1000001000100010001,
   0x1000001000100000101, 0x10100000000000000, 0x10100000000],
  [0x101010000000000000000, 0x101000100000101000100, 0x101000100000101000001,
   0x101000100000100000101, 0x100010001000101010100, 0x100010001000101010001,
   0x100010001000101000101, 0x100010001000100010101, 0x100010000010001010000,
   0x100010000010001000100, 0x100010000010000010100, 0x100000101000001000000,
   0x100000101000000010000, 0x100000100010101010000, 0x100000100010101000001,
   0x100000100010100010001, 0x1010101000000000000, 0x1000001000100010100, 0x1000001000100010001,
   0x1000001000100000101, 0x1000000010000010000, 0x1000000010000000100, 0x10101010000000000,
   0x10100000100000100, 0x10100000100000001, 0x1010100000000],
  [0x101000001000100010100, 0x101000001000100010001, 0x101000001000100000101,
   0x101000000010000010000, 0x101000000010000000100, 0x100010001000101010100,
   0x100010001000101010001, 0x100010001000101000101, 0x100010001000100010101,
   0x100010000010001010000, 0x100010000010001000100, 0x100010000010000010100,
   0x100000101000001000000, 0x100000101000000010000, 0x100000100010101010000,
   0x100000100010101000001, 0x100000100010100010001, 0x1010000000000000000, 0x1000101010001000000,
   0x1000101010000000100, 0x1000100000101000100, 0x1000100000101000001, 0x1000100000100000101,
   0x10101010000000000, 0x10100000100000100, 0x10100000100000001, 0x1010100000000],
  [0x101010000000000000000, 0x101000101000001000000, 0x101000101000000010000,
   0x100010001000101010100, 0x100010001000101010001, 0x100010001000101000101,
   0x100010001000100010101, 0x100010000010001010000, 0x100010000010001000100,
   0x100010000010000010100, 0x100000101010001000000, 0x100000101010000000100,
   0x100000100000101000100, 0x100000100000101000001, 0x100000100000100000101,
   0x1010100000100000100, 0x1010100000100000001, 0x1000001000100010100, 0x1000001000100010001,
   0x1000001000100000101, 0x1000000010000010000, 0x1000000010000000100, 0x10101000000000000,
   0x10100010100010000, 0x10100010100000001, 0x1010100000000],
  [0x101000001000100010100, 0x101000001000100010001, 0x101000001000100000101,
   0x101000000010000010000, 0x101000000010000000100, 0x100010001000101010100,
   0x100010001000101010001, 0x100010001000101000101, 0x100010001000100010101,
   0x100010000010001010000, 0x100010000010001000100, 0x100010000010000010100,
   0x100000101010001000000, 0x100000101010000000100, 0x100000100000101000100,
   0x100000100000101000001, 0x100000100000100000101, 0x1010000000000000000, 0x1000101000001000000,
   0x1000101000000010000, 0x1000100010101010000, 0x1000100010101000001, 0x1000100010100010001,
   0x10101000000000000, 0x10100010100010000, 0x10100010100000001, 0x1010100000000],
  [0x101010100000000000000, 0x101000100000101000100, 0x101000100000101000001,
   0x101000100000100000101, 0x100010100010001010000, 0x100010100010001000100,
   0x100010100010000010100, 0x100000100010101010000, 0x100000100010101000001,
   0x100000100010100010001, 0x100000001000001000000, 0x100000001000000010000,
   0x1010101000000000000, 0x1000101000100010100, 0x1000101000100010001, 0x1000101000100000101,
   0x1000000010000010000, 0x1000000010000000100, 0x10101010000000000, 0x10000000100000100,
   0x10000000100000001, 0x101010100000000],
  [0x101000000010000010000, 0x101000000010000000100, 0x100010100010001010000,
   0x100010100010001000100, 0x100010100010000010100, 0x100000100010101010000,
   0x100000100010101000001, 0x100000100010100010001, 0x100000001000001000000,
   0x100000001000000010000, 0x1010100000000000000, 0x1000100000101000100, 0x1000100000101000001,
   0x1000100000100000101, 0x1000001010001000000, 0x1000001010000000100, 0x10101010000000000,
   0x10000000100000100, 0x10000000100000001, 0x101010100000000],
  [0x101010100000000000000, 0x101000001000001000000, 0x101000001000000010000,
   0x100010100010001010000, 0x100010100010001000100, 0x100010100010000010100,
   0x100010001000101010100, 0x100010001000101010001, 0x100010001000101000101,
   0x100010001000100010101, 0x100000100000101000100, 0x100000100000101000001,
   0x100000100000100000101, 0x100000001010001000000, 0x100000001010000000100,
   0x1010000000100000100, 0x1010000000100000001, 0x1000101000100010100, 0x1000101000100010001,
   0x1000101000100000101, 0x1000000010000010000, 0x1000000010000000100, 0x10101000000000000,
   0x10000010100010000, 0x10000010100000001, 0x101010100000000],
  [0x101000001000001000000, 0x101000001000000010000, 0x100010001000101010100,
   0x100010001000101010001, 0x100010001000101000101, 0x100010001000100010101,
   0x100000101000100010100, 0x100000101000100010001, 0x100000101000100000101,
   0x100000000010000010000, 0x100000000010000000100, 0x1010000000100000100, 0x1010000000100000001,
   0x1000100000101000100, 0x1000100000101000001, 0x1000100000100000101, 0x1000001010001000000,
   0x1000001010000000100, 0x10100000000000000, 0x10001010101000000, 0x10001010100000001,
   0x101010100000000],
  [0x101010000000100000100, 0x101010000000100000001, 0x101000000010000010000,
   0x101000000010000000100, 0x100010100010001010000, 0x100010100010001000100,
   0x100010100010000010100, 0x100010001000101010100, 0x100010001000101010001,
   0x100010001000101000101, 0x100010001000100010101, 0x100000100000101000100,
   0x100000100000101000001, 0x100000100000100000101, 0x100000001010001000000,
   0x100000001010000000100, 0x1010100000000000000, 0x1000100010101010000, 0x1000100010101000001,
   0x1000100010100010001, 0x1000001000001000000, 0x1000001000000010000, 0x10101000000000000,
   0x10000010100010000, 0x10000010100000001, 0x101010100000000],
  [0x101010000000100000100, 0x101010000000100000001, 0x101000100000101000100,
   0x101000100000101000001, 0x101000100000100000101, 0x100010001000101010100,
   0x100010001000101010001, 0x100010001000101000101, 0x100010001000100010101,
   0x100000101000100010100, 0x100000101000100010001, 0x100000101000100000101,
   0x100000000010000010000, 0x100000000010000000100, 0x1010000010100010000, 0x1010000010100000001,
   0x1000100010101010000, 0x1000100010101000001, 0x1000100010100010001, 0x1000001000001000000,
   0x1000001000000010000, 0x10100000000000000, 0x10001010101000000, 0x10001010100000001,
   0x101010100000000],
  [0x101000001000100010100, 0x101000001000100010001, 0x101000001000100000101,
   0x101000000010100010000, 0x101000000010100000001, 0x100010001000101010100,
   0x100010001000101010001, 0x100010001000101000101, 0x100010001000100010101,
   0x100010000010101010000, 0x100010000010101000001, 0x100010000010100010001,
   0x100000101000001000000, 0x100000101000000010000, 0x100000100010001010000,
   0x100000100010001000100, 0x100000100010000010100, 0x1010000000000000000, 0x1000100000101000100,
   0x1000100000101000001, 0x1000100000100000101, 0x10100000100000100, 0x10100000100000001,
   0x1010000000000],
  [0x101010000010000010000, 0x101010000010000000100, 0x101000000010100010000,
   0x101000000010100000001, 0x100000100010001010000, 0x100000100010001000100,
   0x100000100010000010100, 0x100000001000001000000, 0x100000001000000010000,
   0x1010100000000000000, 0x1010001010001000000, 0x1010001010000000100, 0x1000100000101000100,
   0x1000100000101000001, 0x1000100000100000101, 0x1000001010101000000, 0x1000001010100000001,
   0x10000000100000100, 0x10000000100000001, 0x101010000000000],
  [0x101010000010000010000, 0x101010000010000000100, 0x101000000000100000100,
   0x101000000000100000001, 0x100010100000101000100, 0x100010100000101000001,
   0x100010100000100000101, 0x100010001000101010100, 0x100010001000101010001,
   0x100010001000101000101, 0x100010001000100010101, 0x100000100010001010000,
   0x100000100010001000100, 0x100000100010000010100, 0x100000001010001000000,
   0x100000001010000000100, 0x1010100000000000000, 0x1010001000001000000, 0x1010001000000010000,
   0x1000100010101010000, 0x1000100010101000001, 0x1000100010100010001, 0x1000001010101000000,
   0x1000001010100000001, 0x10000010100010000, 0x10000010100000001, 0x101000000000000]]

/-- **The test that the `n` labels of the record `u` belong to one vanishing sector.** All of them
have the family `f` of the first one, and for one of the sectors of its host no line outside the
sector has a positive power. -/
def isVanishingRecord (fam : List ℕ) (n u : ℕ) : Bool :=
  (fun f => bif Nat.ble n 32 then
    bif Nat.beq (Nat.land u (Nat.mul o128 0xffff0000000000000000000000000000))
      (Nat.mul (Nat.mod o128 (Nat.pow 2 (Nat.mul 128 n))) (Nat.mul f (Nat.pow 2 112)))
    then avoidsOne (positiveBits u) ((entryAt linesOutside (fam.getD f 0)).map (Nat.mul o128))
    else false else false) (Nat.mod (Nat.div u (Nat.pow 2 112)) (Nat.pow 2 16))

/-- The test for the closing records from the number `z` on; `p` is the number of the node. -/
noncomputable def _root_.QED.FourLoop.GroupV.Relations.KT.vanishesFrom (fam : List ℕ) (z : ℕ)
    (K : KT) : ℕ → Bool :=
  KT.rec (fun _ => true) (fun _ => true)
    (fun n u p => bif Nat.ble z p then isVanishingRecord fam n u else true)
    (fun _ _ left right p =>
      bif left (Nat.mul 2 p) then right (Nat.succ (Nat.mul 2 p)) else false) K

/-- The table is right: each entry belongs to a vanishing sector of the host, and each line is in
the sector or has its bit in the entry. -/
private theorem exists_sector_of_mem_linesOutside :
    ∀ k : Fin 17, ∀ w ∈ entryAt linesOutside k, ∃ z ∈ zeros k, ∀ a < 11,
      z.1.testBit a = true ∨ w.testBit (8 * a) = true := by decide +kernel

private theorem lt_of_mem_linesOutside :
    ∀ k : Fin 17, ∀ w ∈ entryAt linesOutside k, w < 2 ^ 128 := by decide +kernel

/-- A bit of a label is a bit of the record. -/
private theorem testBit_uRow (u r : ℕ) {j : ℕ} (hj : j < 128) :
    (uRow u r).testBit j = u.testBit (128 * r + j) := by
  rw [uRow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm j]
  simp [hj]

/-- The marks of the positive powers of a label are those of the record. -/
private theorem testBit_positiveBits (u r : ℕ) {a : ℕ} (ha : a < 14) :
    (positiveBits u).testBit (128 * r + 8 * a) = (positiveBits (uRow u r)).testBit (8 * a) := by
  have e (L i : ℕ) : (positiveBits L).testBit i = (L.testBit (4 + i) ||
      (L.testBit (3 + i) && (L.testBit (2 + i) || (L.testBit (1 + i) || L.testBit i)))) := by
    change (L >>> 4 ||| L >>> 3 &&& (L >>> 2 ||| (L >>> 1 ||| L))).testBit i = _
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight]
  have h (j : ℕ) (hj : j < 8) : u.testBit (j + (128 * r + 8 * a)) =
      (uRow u r).testBit (j + 8 * a) := by
    rw [testBit_uRow u r (by omega)]
    congr 1
    omega
  have h0 := h 0 (by norm_num)
  rw [zero_add, zero_add] at h0
  rw [e, e, h0, h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)]

/-- If the bit `8 a` is not set, the power of the line `a` is not positive. -/
private theorem byte_le_eight {L a : ℕ} (hd : L / 2 ^ (8 * a) % 256 ≤ 16)
    (h : (positiveBits L).testBit (8 * a) = false) : L / 2 ^ (8 * a) % 256 ≤ 8 := by
  have bit (j : ℕ) (hj : j < 8) : (L / 2 ^ (8 * a) % 256).testBit j = L.testBit (8 * a + j) := by
    rw [show 256 = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [hj, add_comm]
  have h : (L >>> 4 ||| L >>> 3 &&& (L >>> 2 ||| (L >>> 1 ||| L))).testBit (8 * a) = false := h
  have h0 := bit 0 (by norm_num)
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight, add_comm 4, add_comm 3,
    add_comm 2, add_comm 1, ← bit 1 (by norm_num), ← bit 2 (by norm_num), ← bit 3 (by norm_num),
    ← bit 4 (by norm_num)] at h
  rw [add_zero] at h0
  rw [← h0] at h
  have hd' : L / 2 ^ (8 * a) % 256 < 17 := Nat.lt_succ_of_le hd
  generalize L / 2 ^ (8 * a) % 256 = d at h hd'
  clear hd bit h0
  revert h
  revert d
  decide

/-- A label without positive powers outside a vanishing sector belongs to this sector. -/
private theorem zeroLab_of_testBit {fam : List ℕ} {L w : ℕ} (hL : labIn 11 fam L = true)
    (hk : unp fam L / 16 ^ 14 < 17) (hw : w ∈ entryAt linesOutside (unp fam L / 16 ^ 14))
    (h : ∀ a < 11, w.testBit (8 * a) = true → (positiveBits L).testBit (8 * a) = false) :
    zeroLab (unp fam L) = true := by
  obtain ⟨_, hd⟩ := labIn_reads hL
  simp only [labIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hL
  obtain ⟨z, hz, h2⟩ := exists_sector_of_mem_linesOutside ⟨_, hk⟩ w hw
  have power (a : ℕ) (ha : a < 14) (hb : L / 2 ^ (8 * a) % 256 ≤ 8) : dgt (unp fam L) a ≤ 6 := by
    have := hd a ha
    omega
  rw [zeroLab, dite_eq_left hk, Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun a ha => ?_,
    List.any_eq_true.2 ⟨z, hz, List.all_eq_true.2 fun a ha => ?_⟩⟩
  · have ha := List.mem_range.1 ha
    by_cases h11 : a < 11
    · simp [h11]
    · have hb := (hL.2 a ha).2
      rw [ite_eq_right h11] at hb
      simp [power a ha hb]
  · have ha := List.mem_range.1 ha
    rcases h2 a ha with h3 | h3
    · simp [h3]
    · have hb := (hL.2 a (by omega)).2
      rw [ite_eq_left ha] at hb
      simp [power a (by omega) (byte_le_eight hb (h a ha h3))]

/-- The field `r` of the first `n` copies of a number. -/
private theorem uRow_copies {n r z : ℕ} (hn : n ≤ 32) (hr : r < n) (hz : z < 2 ^ 128) :
    uRow (o128 % 2 ^ (128 * n) * z) r = z := by
  rw [o128_pack, pack_cut hn _ (fun _ _ => by decide), ← pack_mul]
  simp only [one_mul]
  exact digit_pack (fun _ _ => hz) hr

/-- **The labels of a record that passes the test belong to vanishing sectors.** -/
theorem zeroLab_of_isVanishingRecord {fam : List ℕ} (hf : ∀ k ∈ fam, k < 17) {n u : ℕ}
    (hL : ∀ L ∈ labsU n u, labIn 11 fam L = true) (h : isVanishingRecord fam n u = true) :
    ∀ L ∈ labsU n u, zeroLab (unp fam L) = true := by
  intro L hm
  have hin := hL L hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
  have hr := List.mem_range.1 hr
  let f := Nat.mod (Nat.div u (Nat.pow 2 112)) (Nat.pow 2 16)
  have hf16 : f < 2 ^ 16 := Nat.mod_lt _ (show 0 < 2 ^ 16 by norm_num)
  have h : (bif Nat.ble n 32 then
    bif Nat.beq (Nat.land u (Nat.mul o128 0xffff0000000000000000000000000000))
      (Nat.mul (Nat.mod o128 (Nat.pow 2 (Nat.mul 128 n))) (Nat.mul f (Nat.pow 2 112)))
    then avoidsOne (positiveBits u) ((entryAt linesOutside (fam.getD f 0)).map (Nat.mul o128))
    else false else false) = true := h
  simp only [Bool.cond_false_right, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hn, h1, h2⟩ := h
  have h1 : u &&& (o128 * 0xffff0000000000000000000000000000) =
      o128 % 2 ^ (128 * n) * (f * 2 ^ 112) := Nat.eq_of_beq_eq_true h1
  have hfam : uRow u r / 2 ^ 112 = f := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_div_two_pow]
    by_cases hi : i < 16
    · have h3 := congrArg (·.testBit (128 * r + (i + 112))) h1
      simp only [Nat.testBit_and] at h3
      rw [← testBit_uRow _ r (by omega), ← testBit_uRow _ r (by omega),
        ← testBit_uRow _ r (by omega), uRow_copies hn hr (by omega), repeated128] at h3
      have h4 : uRow (pack 128 32 fun _ => 0xffff0000000000000000000000000000) r =
          0xffff0000000000000000000000000000 := digit_pack (fun _ _ => by decide) (hr.trans_le hn)
      rw [h4, show (0xffff0000000000000000000000000000 : ℕ) = (2 ^ 16 - 1) * 2 ^ 112 by norm_num,
        Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one] at h3
      simpa [hi] using h3
    · have h3 : f < 2 ^ i := hf16.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow h3]
      refine Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by positivity)).trans_le ?_)
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hk, _⟩ := labIn_reads hin
  rw [hfam] at hk
  have e : fam.getD f 0 = unp fam (uRow u r) / 16 ^ 14 := by
    rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
  rw [e] at h2
  obtain ⟨w', hw', h3⟩ := exists_mem_of_avoidsOne _ h2
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
  refine zeroLab_of_testBit hin (hf _ (List.mem_of_getElem? hk)) hw fun a ha hb => ?_
  have h4 : (positiveBits u &&& o128 * w).testBit (128 * r + 8 * a) = false := by
    rw [show positiveBits u &&& o128 * w = 0 from h3, Nat.zero_testBit]
  rw [Nat.testBit_and, testBit_positiveBits u r (by omega), repeated128,
    ← testBit_uRow _ r (by omega)] at h4
  have hw128 : w < 2 ^ 128 := lt_of_mem_linesOutside ⟨_, hf _ (List.mem_of_getElem? hk)⟩ w hw
  rw [show uRow (pack 128 32 fun _ => w) r = w from
    digit_pack (fun _ _ => hw128) (hr.trans_le hn), hb, Bool.and_true] at h4
  exact h4

end QED.FourLoop.GroupV.Relations.Next
