/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.PowerUnpacking
public import QED.FourLoop.GroupV.Relations.MoveTestParts
public import QED.FourLoop.GroupV.Relations.MovePowerInput

/-!
# Move Power Seeds

Shows that unpacked momentum-move rows have the exponent and label bounds needed by the checker.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

open MoveRowProof (pack pack_add pack_congr pack_lt pack_range digit_pack digit_land
  pack_unique land_pack repeated rowWord rowWord_add rowWord_land rowWord_lt rowWord_zero
  rowNo_eq digs_eq rowWord_congr)

/-- Provides the row and label bounds from the conditions on a move seed. -/
theorem seed_complete {m : Chg} {w f c : ℕ} {a : Dat} (hs : 2 ≤ a.st)
    (hc : c < NC) (hn : a.n ≤ 32) (hf : f < 32) (h6 : a.c6 = 0) (hD : a.D = 0)
    {v : ℕ → ℕ → ℕ}
    (hu : a.U = pack (192 * a.st) a.n (fun r => rowWord (v r) f (32 * c + r)))
    (hv : ∀ r < a.n, ∀ i < 14, v r i < 16)
    (hline : ∀ r < a.n, ∀ i < 14, line m i = true → digSum 14 w ≤ v r i)
    (hnum : ∀ r < a.n, ∀ i < 14, line m i = false → v r i = 6 - dgt w i) :
    seedM m w f c a = true := by
  let Y := 192 * a.st
  let q (r i : ℕ) := if line m i then v r i else 0
  let p (r i : ℕ) := q r i + lm m (16 - digSum 14 w) i
  let v₀ (i : ℕ) := if line m i then 0 else 6 - dgt w i
  have hY : 192 ≤ Y := by dsimp [Y]; omega
  have hY' : 18 ≤ Y - 146 := by omega
  have hrb {r : ℕ} (hr : r < a.n) : rowWord (v r) f (32 * c + r) < 2 ^ Y :=
    rowWord_lt (fun i hi => (hv r hr i hi).trans (by decide)) (hf.trans (by decide)) (by omega)
      ((MoveRowProof.rowId_lt _ _ hc (hr.trans_le hn)).trans_le
        (Nat.pow_le_pow_right (by decide) hY'))
  have hp {r i : ℕ} (hr : r < a.n) (hi : i < 14) : p r i < 256 := by
    have h := hv r hr i hi
    have hm := lm_le m (16 - digSum 14 w) i
    unfold p q
    split <;> omega
  have hpb {r : ℕ} (hr : r < a.n) : rowWord (p r) 0 0 < 2 ^ Y :=
    rowWord_lt (fun _ hi => hp hr hi) (by decide) (by omega) (Nat.two_pow_pos _)
  have hb (z : ℕ) (hz : z < 256) (i : ℕ) : lm m z i < 256 := (lm_le ..).trans_lt hz
  have hmask (z : ℕ) (hz : z < 256) : rowWord (lm m z) 0 0 < 2 ^ Y :=
    rowWord_lt (fun i _ => hb z hz i) (by decide) (by omega) (Nat.two_pow_pos _)
  have hdigs (z : ℕ) : digs (lsMask m) z = rowWord (lm m z) 0 0 := by
    rw [digs_eq]
    exact rowWord_congr fun i _ => by rw [lsMask_line]; rfl
  have hrep (z : ℕ) : ones Y a.n * digs (lsMask m) z = pack Y a.n (fun _ => rowWord (lm m z) 0 0)
    := by
    rw [hdigs, repeated _ _ _ (by omega)]
  have hq : a.U &&& (ones Y a.n * digs (lsMask m) 15) = pack Y a.n (fun r => rowWord (q r) 0 0)
    := by
    rw [hrep, land_pack _ _ _ _ (fun _ _ => hmask 15 (by decide))]
    apply pack_congr
    intro r hr
    rw [hu, digit_pack _ _ _ (fun _ ht => hrb ht), ite_eq_left hr,
      rowWord_land (fun i hi => (hv r hr i hi).trans (by decide))
        (fun i _ => hb 15 (by decide) i) (hf.trans (by decide)) (by decide),
      Nat.and_zero, Nat.and_zero]
    apply rowWord_congr
    intro i hi
    by_cases hl : line m i = true
    · simp only [lm, q, hl, ite_true]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 4) (hv r hr i hi)
    · simp [lm, q, hl]
  have hconst :
      (((List.range 14).map fun i => if (lsMask m).testBit i then 0 else
        (6 - dgt w i) * 2 ^ (16 + 8 * i)).sum + f * 2 ^ 128 + 32 * c * 2 ^ 146) =
      rowWord v₀ f (32 * c) := by
    simp only [rowWord, ← List.sum_map_mul_right, ← pack_range]
    apply congrArg (fun x : ℕ => x + f * 2 ^ 128 + 32 * c * 2 ^ 146)
    apply congrArg List.sum
    exact List.map_congr_left fun i _ => by
      rw [lsMask_line, pow_add]
      by_cases hi : line m i = true
      · simp [v₀, hi]
      · simp [v₀, hi]
        ac_rfl
  unfold seedM
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨hn, hf, h6, hD, ?_, ?_⟩
  · change a.U = (a.U &&& (ones Y a.n * digs (lsMask m) 15)) + _
    rw [hq, hconst, rowNo_eq, ← pack_add, hu]
    apply pack_congr
    intro r hr
    rw [rowWord_add, zero_add, zero_add]
    apply rowWord_congr
    intro i hi
    cases hl : line m i
    · simp [q, v₀, hl, hnum r hr i hi hl]
    · simp [q, v₀, hl]
  · let z := 16 - digSum 14 w
    change ((a.U &&& (ones Y a.n * digs (lsMask m) 15)) + ones Y a.n * digs (lsMask m) z) &&&
      (ones Y a.n * digs (lsMask m) 16) = _
    rw [hq, hrep z, hrep 16, ← pack_add]
    have he : (pack Y a.n (fun r => rowWord (q r) 0 0 + rowWord (lm m z) 0 0)) =
        pack Y a.n (fun r => rowWord (p r) 0 0) :=
      pack_congr _ _ fun _ _ => by rw [rowWord_add]
    rw [he, land_pack _ _ _ _ (fun _ _ => hmask 16 (by decide))]
    apply pack_congr
    intro r hr
    rw [digit_pack _ _ _ (fun _ ht => hpb ht), ite_eq_left hr,
      rowWord_land (fun _ hi => hp hr hi) (fun i _ => hb 16 (by decide) i) (by decide) (by decide)]
    apply rowWord_congr
    intro i hi
    cases hl : line m i
    · simp [lm, hl]
    · simp only [p, q, lm, hl, ite_true]
      have h1 := hline r hr i hi hl
      have h2 := hv r hr i hi
      have hh : 16 ≤ v r i + (16 - digSum 14 w) ∧ v r i + (16 - digSum 14 w) < 32 := by omega
      have hbit : (v r i + (16 - digSum 14 w)).testBit 4 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, show (2 : ℕ) ^ 4 = 16 by rfl,
          show (v r i + (16 - digSum 14 w)) / 16 = 1 by omega]
      apply Nat.eq_of_testBit_eq
      intro b
      by_cases hb : b = 4
      · subst b
        simp [hbit]
      · have h16 : (16 : ℕ).testBit b = false := by
          change (2 ^ 4 : ℕ).testBit b = false
          simpa only [Nat.testBit_two_pow, decide_eq_false_iff_not] using Ne.symm hb
        simp [h16]

/-- A chunk that passes the spacing test has at least two lanes in a row, and its words of ones
and of row numbers are the expected packings. -/
theorem spacing_checks {S : StC} (h : S.ok = true) :
    2 ≤ S.st ∧ S.o = ones (192 * S.st) 32 ∧
    S.j = pack (192 * S.st) 32 (fun r => r * 2 ^ 146) := by
  simp only [StC.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2.1, ← pack_range]
  apply congrArg List.sum
  exact List.map_congr_left fun r _ => by rw [pow_add]; ac_rfl

private theorem shift_word (v : ℕ → ℕ) (f : ℕ) : inputWord v f * 2 ^ 16 = rowWord v f 0 := by
  simp only [inputWord, rowWord, add_mul, zero_mul, add_zero, mul_assoc, ← pow_add]

private theorem move_mask : (0x1fffffffffffffffffffffffffffff0000 : ℕ) = rowWord (fun _ => 255)
  31 0 := by
  rw [rowWord, ← pack_range]
  rfl

private theorem uRow_past {u n r : ℕ} (hu : u < 2 ^ (128 * n)) (hr : n ≤ r) : uRow u r = 0 := by
  rw [uRow, Nat.div_eq_of_lt (hu.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ hr))),
    Nat.zero_mod]

private theorem pack_truncate {W n k : ℕ} {f : ℕ → ℕ} (h : n ≤ k)
    (hf : ∀ i < k, n ≤ i → f i = 0) :
    pack W k f = pack W n f := by
  unfold pack
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro i hi hin
  rw [hf i (mem_range.mp hi) (by simpa only [mem_range, not_lt] using hin), zero_mul]

/-- Uses the packed input bounds to certify the unpacked move seeds. -/
theorem seedM_bounded {S : StC} (hS : S.ok = true)
    {M : Mv} {f0 : ℕ} (hM : M.ok f0 = true) {f1 c n u : ℕ} {is : List ℕ} {v : VR}
    (hu : u < 2 ^ 4096) (hc : c < NC) (h : movTBounded M S.st f1 n is u = true) :
    seedM M.m (wOf is) f1 c (movD S M is c n u v) = true := by
  obtain ⟨hn, hf, hs, hi, hrows, hbyte, hline, hnum⟩ := read_input hM h
  obtain ⟨hst, ho, hj⟩ := spacing_checks hS
  have hcut : u < 2 ^ (128 * n) := by
    simp only [movTBounded, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  let Y := 192 * S.st
  let a := movD S M is c n u v
  have hY : 192 ≤ Y := by dsimp [Y]; omega
  have hY' : 18 ≤ Y - 146 := by omega
  have hrlt {r : ℕ} (hr : r < n) : rowWord (inByte u r) f1 0 < 2 ^ Y :=
    rowWord_lt (fun i hi => (hbyte r hr i hi).trans (by decide)) (hf.trans (by decide))
      (by omega) (Nat.two_pow_pos _)
  have hmlt : rowWord (fun _ => 255) 31 0 < 2 ^ Y :=
    rowWord_lt (fun _ _ => by decide) (by decide) (by omega) (Nat.two_pow_pos _)
  have hpack : S.x u = pack Y n (fun r => rowWord (inByte u r) f1 0) := by
    rw [StC.x_eq hS hu]
    have he : (∑ r ∈ range 32, uRow u r * 2 ^ (192 * S.st * r + 16)) =
        pack Y 32 (fun r => uRow u r * 2 ^ 16) := by
      rw [pack]
      exact sum_congr rfl fun r _ => by dsimp only [Y]; rw [pow_add]; ac_rfl
    rw [he, pack_truncate hn (fun r _ hr => by rw [uRow_past hcut hr, zero_mul])]
    exact pack_congr _ _ fun r hr => by rw [hrows r hr, shift_word]
  have hlabel : S.x u &&& (S.o * 0x1fffffffffffffffffffffffffffff0000) =
      pack Y n (fun r => rowWord (inByte u r) f1 0) := by
    rw [hpack, ho, move_mask, repeated _ _ _ (by omega : 0 < Y), Nat.and_comm,
      land_pack _ _ _ _ (fun _ hr => hrlt hr)]
    apply pack_congr
    intro r hr
    rw [digit_pack _ _ _ (fun _ _ => hmlt), ite_eq_left (hr.trans_le hn), Nat.and_comm,
      rowWord_land (fun i hi => (hbyte r hr i hi).trans (by decide)) (fun _ _ => by decide)
        (hf.trans (by decide)) (by decide), Nat.and_zero]
    have hfamily := Nat.and_two_pow_sub_one_of_lt_two_pow (n := 5) hf
    change f1 &&& 31 = f1 at hfamily
    rw [hfamily]
    exact rowWord_congr fun i hi => Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8)
      ((hbyte r hr i hi).trans (by decide))
  have hhead : (S.j + S.o * (c <<< 151)) % 2 ^ (Y * n) =
      pack Y n (fun r => rowWord (fun _ => 0) 0 (32 * c + r)) := by
    have hshift : c <<< 151 = 32 * c * 2 ^ 146 := by
      rw [Nat.shiftLeft_eq, show (151 : ℕ) = 5 + 146 by rfl, pow_add, ← mul_assoc, mul_comm c]
      rfl
    rw [hj, ho, hshift, repeated _ _ _ (by omega : 0 < Y), ← pack_add]
    have he : (fun r : ℕ => r * 2 ^ 146 + 32 * c * 2 ^ 146) =
        fun r => rowWord (fun _ => 0) 0 (32 * c + r) := by
      funext r
      simp only [rowWord, MoveRowProof.pack_zero, zero_mul, zero_add, add_mul]
      ac_rfl
    rw [he, MoveRowProof.mod_pack _ _ _ _ (fun r hr =>
      rowWord_lt (fun _ _ => by decide) (by decide) (by omega)
        ((MoveRowProof.rowId_lt _ _ hc hr).trans_le (Nat.pow_le_pow_right (by decide) hY'))) hn]
  have hU : a.U = pack Y n (fun r => rowWord (inByte u r) f1 (32 * c + r)) := by
    change (S.x u &&& (S.o * 0x1fffffffffffffffffffffffffffff0000)) +
      (S.j + S.o * (c <<< 151)) % 2 ^ (Y * n) = _
    rw [hlabel, hhead, ← pack_add]
    refine pack_congr _ _ fun r _ => ?_
    rw [rowWord_add, add_zero, zero_add]
    exact rowWord_congr fun i _ => Nat.add_zero _
  have h6 : a.c6 = 0 := by change S.o * 0 % 2 ^ (Y * n) = 0; rw [mul_zero, Nat.zero_mod]
  have hD : a.D = 0 := Nat.and_zero _
  apply seed_complete (a := a) (v := inByte u) hst hc hn hf h6 hD hU hbyte
  · change ∀ r < n, ∀ i < 14, line M.m i = true → digSum 14 (wOf is) ≤ inByte u r i
    simpa only [digSum_wOf hi hs] using hline
  · change ∀ r < n, ∀ i < 14, line M.m i = false → inByte u r i = 6 - dgt (wOf is) i
    simpa only [wOf_digit hi hs] using hnum

end QED.FourLoop.GroupV.Relations.MoveTestProof
