/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastClosingRows
public import QED.FourLoop.GroupV.Relations.RelationPowerLanes

/-!
# Fast Relation Powers

Shows that the packed exponent test validates the rows encoded by a relation template.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations

open RelationRowProof

open RowProof in
/-- Uses the packed exponent test to certify the rows encoded by a relation template. -/
theorem relU_ok {S : StC} (hS : S.ok = true) {R : RN} {s f c n u : ℕ} {v : VR}
    (hs : s < 2 ^ 11) (hu : u < 2 ^ (128 * n)) (hc : c < NC)
    (h : relU (notS s) f n u = true) :
    seedOk s f c (relD S R s (notS s) c n u v) = true := by
  obtain ⟨hn, hf, hb⟩ := relBounds hu h
  let Y := 192 * S.st
  let a := relD S R s (notS s) c n u v
  let d (r i : ℕ) := digit 8 (uRow u r) i
  let up (r i : ℕ) := insideByte s (d r i) i
  let dn (r i : ℕ) := outsideByte s (d r i) i
  let p := 0xfffffffffffffffffffffffffffffffff0000 - notS s * 0xff0000
  let q := notS s * 0xff0000
  have hp_eq : p = bytes (insideByte s 255) + (2 ^ 20 - 1) * 2 ^ 128 := p_eq s
  have hq_eq : q = bytes (outsideByte s 255) := q_eq s
  have hok := hS
  simp only [StC.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hst, ho, hj, _⟩ := hok
  change S.o = ones Y 32 at ho
  change S.j = ((List.range 32).map fun r => r * 2 ^ (146 + Y * r)).sum at hj
  have hY : 384 ≤ Y := by dsimp [Y]; omega
  have hYpos : 0 < Y := by omega
  have grow {w : ℕ} (hw : w ≤ 384) : (2 : ℕ) ^ w ≤ 2 ^ Y :=
    Nat.pow_le_pow_right (by decide) (hw.trans hY)
  have hbits : 128 * n ≤ 4096 := Nat.mul_le_mul_left 128 hn
  have hlarge := hu.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) hbits)
  have hx : S.x u = pack Y n (fun r => uRow u r * 2 ^ 16) := by
    rw [pack_shifted_rows hS hlarge, ← pack_extend hn]
    apply pack_congr
    intro r _
    by_cases hr : r < n
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr, row_zero hu (by omega), zero_mul]
  have hxBound (r : ℕ) : uRow u r * 2 ^ 16 < 2 ^ Y := by
    have hl := Nat.mul_lt_mul_of_pos_right (digit_lt 128 u r) (by positivity : 0 < (2 : ℕ) ^ 16)
    rw [← pow_add] at hl
    exact hl.trans_le (grow (by decide : 128 + 16 ≤ 384))
  have hDigs (t k : ℕ) (hk : k < 256) : digs t k < 2 ^ Y := by
    rw [bytes_digs]
    exact (bytes_lt fun i _ => by split <;> first | exact hk | decide).trans_le
      (grow (by decide : 128 ≤ 384))
  have hq : q < 2 ^ Y := by
    rw [hq_eq]
    exact (bytes_lt fun i _ => by unfold outsideByte; split <;> decide).trans_le
      (grow (by decide : 128 ≤ 384))
  have hp : p < 2 ^ Y :=
    (Nat.sub_le ..).trans_lt
      ((show (0xfffffffffffffffffffffffffffffffff0000 : ℕ) < 2 ^ 148 by decide +kernel).trans_le
        (grow (by decide : 148 ≤ 384)))
  have hword (r : ℕ) (hr : r < n) : uRow u r * 2 ^ 16 = bytes (d r) + f * 2 ^ 128 := by
    nth_rw 1 [(hb r hr).1]
    rw [add_mul, mul_assoc f, ← pow_add]
    rfl
  have hpLane (r : ℕ) (hr : r < n) :
      (uRow u r * 2 ^ 16) &&& p = bytes (up r) + f * 2 ^ 128 := by
    rw [hword r hr, hp_eq,
      lane_and (a := d r) (b := insideByte s 255) f (2 ^ 20 - 1)
        (fun i _ => digit_lt 8 (uRow u r) i)
        (fun i _ => by unfold insideByte; split <;> decide),
      Nat.and_two_pow_sub_one_of_lt_two_pow (hf.trans_le (by decide : 32 ≤ 2 ^ 20))]
    exact congrArg (· + f * 2 ^ 128) (bytes_congr fun i _ => bits_inside_full s i _
      (digit_lt 8 _ i))
  have hqLane (r : ℕ) (hr : r < n) :
      (uRow u r * 2 ^ 16) &&& q = bytes (dn r) := by
    rw [hword r hr, hq_eq]
    have hz : bytes (outsideByte s 255) + 0 * 2 ^ 128 = bytes (outsideByte s 255) := by
      rw [zero_mul, add_zero]
    rw [← hz, lane_and (a := d r) (b := outsideByte s 255) f 0
      (fun i _ => digit_lt 8 (uRow u r) i)
      (fun i _ => by unfold outsideByte; split <;> decide), Nat.and_zero, zero_mul, add_zero]
    exact bytes_congr fun i _ => bits_outside_full s i _ (digit_lt 8 _ i)
  have hid (r : ℕ) (hr : r < 32) : 32 * c + r < 2 ^ 18 := by
    rw [NC_eq] at hc
    change 32 * c + r < 262144
    omega
  have hrowId (r : ℕ) (hr : r < 32) : (32 * c + r) * 2 ^ 146 < 2 ^ Y := by
    have hz := Nat.mul_lt_mul_of_pos_right (hid r hr) (by positivity : 0 < (2 : ℕ) ^ 146)
    rw [← pow_add] at hz
    exact hz.trans_le (grow (by decide : 18 + 146 ≤ 384))
  have hheadPack : (S.j + S.o * (c <<< 151)) % 2 ^ (Y * n) =
      pack Y n (fun r => (32 * c + r) * 2 ^ 146) := by
    have hj' : S.j = pack Y 32 (fun r => r * 2 ^ 146) := by
      rw [hj, list_range_sum, pack]
      simp only [pow_add, mul_assoc]
    rw [hj', ho, Nat.shiftLeft_eq,
      show c * 2 ^ 151 = 32 * c * 2 ^ 146 by
        rw [show (151 : ℕ) = 5 + 146 by rfl, pow_add, ← mul_assoc, mul_comm c]; rfl,
      ones_mul_pack hYpos, ← pack_add]
    have he : pack Y 32 (fun r => r * 2 ^ 146 + 32 * c * 2 ^ 146) =
        pack Y 32 (fun r => (32 * c + r) * 2 ^ 146) :=
      pack_congr fun r _ => by rw [add_mul, add_comm (32 * c * 2 ^ 146)]
    rw [he, pack_cut hn _ (fun r hr => hrowId r (hr.trans_le hn))]
  have hU : a.U = pack Y n (fun r => bytes (up r) + rowHead f c r) := by
    change ((S.x u) &&& (S.o * p)) + (S.j + S.o * (c <<< 151)) % 2 ^ (Y * n) = _
    rw [hheadPack, hx, ho, ones_mul_pack hYpos, land_repeated hn (fun r _ => hxBound r) hp,
      ← pack_add]
    exact pack_congr fun r hr => by rw [hpLane r hr, rowHead, add_assoc]
  have hD : a.D = pack Y n (fun r => bytes (dn r)) := by
    change (S.x u &&& (S.o * q)) = _
    rw [hx, ho, ones_mul_pack hYpos, land_repeated hn (fun r _ => hxBound r) hq]
    exact pack_congr hqLane
  have huBound (r : ℕ) (hr : r < n) : bytes (up r) + rowHead f c r < 2 ^ Y := by
    rw [rowHead_eq]
    have hb₁ : bytes (up r) < 2 ^ 128 :=
      bytes_lt fun i _ => by unfold up insideByte; split <;> first | exact digit_lt 8 _ _ | decide
    have hb₂ : f + (32 * c + r) * 2 ^ 18 < 2 ^ (18 + 18) :=
      append_lt (hf.trans_le (by decide : 32 ≤ 2 ^ 18)) (hid r (hr.trans_le hn))
    exact (append_lt hb₁ hb₂).trans_le (grow (by decide : 128 + (18 + 18) ≤ 384))
  have hdBound (r : ℕ) : bytes (dn r) < 2 ^ Y := by
    apply Nat.lt_of_lt_of_le _ (grow (by decide : 128 ≤ 384))
    apply bytes_lt
    intro i _
    unfold dn outsideByte
    split
    · decide
    · exact digit_lt 8 _ _
  have hdBias (r : ℕ) (hr : r < n) : bytes (dn r) + digs (2 ^ 14 - 1) 2 < 2 ^ Y := by
    rw [full_digs, ← bytes_add]
    apply Nat.lt_of_lt_of_le _ (grow (by decide : 128 ≤ 384))
    apply bytes_lt
    intro i hi
    have hd : d r i ≤ 7 := ((hb r hr).2 i hi).1
    unfold dn outsideByte
    split
    · decide
    · exact (Nat.add_le_add_right hd 2).trans_lt (by decide : 7 + 2 < 256)
  change seedOk s f c a = true
  simp only [seedOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  change n ≤ 32 ∧ f < 32 ∧ a.c6 = ones Y n * digs (2 ^ 14 - 1) 6 ∧
      a.U = (a.U &&& (ones Y n * digs s 7)) + rowNo Y n (f * 2 ^ 128 + 32 * c * 2 ^ 146) ∧
      a.D = a.D &&& (ones Y n * digs (2 ^ 14 - 1 - s) 7) ∧
      (a.D + ones Y n * digs (2 ^ 14 - 1) 2) &&& (ones Y n * digs (2 ^ 14 - 1) 8) = 0
  refine ⟨hn, hf, ?_, ?_, ?_, ?_⟩
  · change (S.o * 0x6060606060606060606060606060000) % 2 ^ (Y * n) = _
    have h6 : (0x6060606060606060606060606060000 : ℕ) = digs (2 ^ 14 - 1) 6 := by
      rw [full_digs]
      decide +kernel
    rw [h6, ho, ones_mul_pack hYpos, ones_mul_pack hYpos,
      pack_cut hn _ (fun _ _ => hDigs _ 6 (by decide))]
  · rw [hU, ones_mul_pack hYpos, land_repeated le_rfl huBound (hDigs s 7 (by decide)), rowNo_pack]
    rw [← pack_add]
    apply pack_congr
    intro r hr
    rw [rowHead_eq, masked_inside s (d r) _ (fun i hi => ((hb r hr).2 i hi).1)]
  · rw [hD, ones_mul_pack hYpos,
      land_repeated le_rfl (fun r _ => hdBound r) (hDigs (2 ^ 14 - 1 - s) 7 (by decide))]
    apply pack_congr
    intro r hr
    rw [complement_digs hs, bytes_and (fun i _ => by unfold dn outsideByte; split <;> first
      | decide | exact digit_lt 8 _ _) (fun i _ => by unfold outsideByte; split <;> decide)]
    apply bytes_congr
    intro i hi
    unfold dn outsideByte
    split
    · exact (Nat.and_zero _).symm
    · exact (Nat.and_two_pow_sub_one_of_lt_two_pow
        (show d r i < 2 ^ 3 from Nat.lt_succ_of_le (((hb r hr).2 i hi).1))).symm
  · rw [hD, ones_mul_pack hYpos, ones_mul_pack hYpos, ← pack_add,
      land_repeated le_rfl hdBias (hDigs (2 ^ 14 - 1) 8 (by decide)), ← pack_zero Y n]
    exact pack_congr fun r hr => outside_check s (d r) (fun i hi => ((hb r hr).2 i hi).2)

end QED.FourLoop.GroupV.Relations
