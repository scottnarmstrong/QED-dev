/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastRowTests
public import QED.FourLoop.GroupV.Relations.UnpackingBlocks

/-!
# Power Unpacking

Proves that successive bit masks spread packed rows to their positions in the unpacked record.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations

open RelationRowProof

namespace RowProof

/-- Packs the rows into blocks with the specified spacing. -/
def spread (Y h k : ℕ) (v : ℕ → ℕ) : ℕ :=
    pack (h * Y) k (fun j => pack 128 h (fun i => v (j * h + i)))

private theorem spread_sum (Y h k : ℕ) (hh : 0 < h) (v : ℕ → ℕ) :
    spread Y h k v =
      ∑ r ∈ range (k * h), v r * 2 ^ (128 * (r % h) + h * Y * (r / h)) :=
  (group_sum 128 (h * Y) h k hh v).symm

private theorem spread_mask (Y h k : ℕ) (hh : 0 < h) (hk : k * h = 32) :
    stM Y h = spread Y h k (fun _ => 2 ^ 128 - 1) := by
  rw [spread_sum Y h k hh, hk, stM]
  exact list_range_sum _ 32

private theorem spread_pair (Y h k : ℕ) (v : ℕ → ℕ) :
    spread Y h (k * 2) v = pack ((2 * h) * Y) k (fun j =>
      pack 128 h (fun i => v (j * (2 * h) + i)) +
        pack 128 h (fun i => v (j * (2 * h) + h + i)) * 2 ^ (h * Y)) := by
  rw [spread, pack_group (h * Y) 2 k (by decide),
    show h * Y * 2 = 2 * h * Y by ring]
  refine pack_congr fun j _ => ?_
  rw [pack_two]
  congr 1
  · simp only [add_zero, mul_assoc]
  · congr 1
    apply pack_congr
    intro i _
    congr 1
    ring

private theorem spread_join (Y h k : ℕ) (v : ℕ → ℕ) :
    spread Y (2 * h) k v = pack ((2 * h) * Y) k (fun j =>
      pack 128 h (fun i => v (j * (2 * h) + i)) +
        pack 128 h (fun i => v (j * (2 * h) + h + i)) * 2 ^ (128 * h)) := by
  unfold spread
  refine pack_congr fun j _ => ?_
  have hp := congrArg (fun n => pack 128 n (fun i => v (j * (2 * h) + i)))
    (show 2 * h = h + h by omega)
  rw [hp, pack_append]
  simp only [Nat.add_assoc]

private theorem sp_pack {A B k : ℕ} (hab : 2 * A ≤ B) (l t : ℕ → ℕ)
    (hl : ∀ j < k, l j < 2 ^ A) (ht : ∀ j < k, t j < 2 ^ A) :
    let W := 2 * (A + B)
    sp (pack W k (fun j => l j + t j * 2 ^ A)) B
      (pack W k (fun _ => (2 ^ A - 1) + (2 ^ A - 1) * 2 ^ (A + B))) =
        pack W k (fun j => l j + t j * 2 ^ (A + B)) := by
  dsimp only
  let W := 2 * (A + B)
  let x (j : ℕ) := l j + t j * 2 ^ A
  let m : ℕ := (2 ^ A - 1) + (2 ^ A - 1) * 2 ^ (A + B)
  change (pack W k x + (pack W k x <<< B)) &&& pack W k (fun _ => m) = _
  rw [Nat.shiftLeft_eq, ← pack_mul, ← pack_add]
  have hb (j : ℕ) (hj : j < k) := spread_block hab (hl j hj) (ht j hj)
  have hm : ∀ j < k, m < 2 ^ W := fun j hj => (hb j hj).2.1
  rw [RelationRowProof.land_pack (hv := hm)]
  refine pack_congr fun j hj => ?_
  rw [digit_pack (fun i hi => (hb i hi).1) hj]
  exact (hb j hj).2.2

private theorem spread_step (Y h k : ℕ) (hY : 384 ≤ Y) (hh : 0 < h)
    (hk : (k * 2) * h = 32) (v : ℕ → ℕ) (hv : ∀ r, v r < 2 ^ 128) :
    sp (spread Y (2 * h) k v) (h * (Y - 128)) (stM Y h) =
      spread Y h (k * 2) v := by
  rw [spread_mask Y h (k * 2) hh hk, spread_join, spread_pair, spread_pair, full_pack]
  let A := 128 * h
  let B := h * (Y - 128)
  have hab : 2 * A ≤ B := by
    change 2 * (128 * h) ≤ h * (Y - 128)
    rw [show 2 * (128 * h) = h * 256 by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hs : A + B = h * Y := by
    dsimp [A, B]
    rw [mul_comm 128 h, ← Nat.mul_add, Nat.add_sub_cancel' (show 128 ≤ Y by omega)]
  have hw : (2 * h) * Y = 2 * (h * Y) := by ring
  rw [hw, ← hs]
  exact sp_pack hab _ _ (fun _ _ => pack_lt (fun i _ => hv _))
    (fun _ _ => pack_lt (fun i _ => hv _))

private theorem pack_one_block (w : ℕ) (v : ℕ → ℕ) : pack w 1 v = v 0 := by
  rw [pack_last _ 0]
  simp only [pack, range_zero, sum_empty, mul_zero, pow_zero, mul_one, zero_add]

private theorem spread_one (Y h : ℕ) (v : ℕ → ℕ) :
    spread Y h 1 v = pack 128 h v := by
  simp only [spread, pack_one_block, zero_mul, zero_add]

private theorem pack_of_lt {w n u : ℕ} (hu : u < 2 ^ (w * n)) :
    pack w n (digit w u) = u :=
  (pack_digit w n u).trans (Nat.mod_eq_of_lt hu)

end RowProof

/-- Identifies the spread word with the sum of its rows shifted to the specified positions. -/
theorem StC.x_eq {S : StC} (h : S.ok = true) {u : ℕ} (hu : u < 2 ^ 4096) :
    S.x u = ∑ r ∈ range 32, uRow u r * 2 ^ (192 * S.st * r + 16) := by
  let Y := 192 * S.st
  change S.x u = ∑ r ∈ range 32, uRow u r * 2 ^ (Y * r + 16)
  simp only [StC.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hst, _, _, hs1, hm1, hs2, hm2, hs3, hm3, hs4, hm4, hs5, hm5⟩ := h
  have hY : 384 ≤ Y := by dsimp [Y]; omega
  change S.s1 = 16 * (Y - 128) at hs1
  change S.s2 = 8 * (Y - 128) at hs2
  change S.s3 = 4 * (Y - 128) at hs3
  change S.s4 = 2 * (Y - 128) at hs4
  change S.s5 = Y - 128 at hs5
  change S.m1 = stM Y 16 at hm1
  change S.m2 = stM Y 8 at hm2
  change S.m3 = stM Y 4 at hm3
  change S.m4 = stM Y 2 at hm4
  change S.m5 = stM Y 1 at hm5
  have hv (r : ℕ) : uRow u r < 2 ^ 128 := digit_lt 128 u r
  have hpacked : pack 128 32 (digit 128 u) = u :=
    RowProof.pack_of_lt (w := 128) (n := 32) (by
      rw [show (128 : ℕ) * 32 = 4096 by decide]
      exact hu)
  have hstart : RowProof.spread Y 32 1 (uRow u) = u :=
    (RowProof.spread_one Y 32 (digit 128 u)).trans hpacked
  have hstep (h k : ℕ) (hh : 0 < h) (hk : k * 2 * h = 32) :=
    RowProof.spread_step Y h k hY hh hk (uRow u) hv
  unfold StC.x
  rw [hs1, hs2, hs3, hs4, hs5, hm1, hm2, hm3, hm4, hm5]
  nth_rw 1 [← hstart]
  rw [hstep 16 1 (by decide) (by decide), hstep 8 2 (by decide) (by decide),
    hstep 4 4 (by decide) (by decide), hstep 2 8 (by decide) (by decide),
    ← one_mul (Y - 128), hstep 1 16 (by decide) (by decide),
    RowProof.spread_sum Y 1 32 (by decide)]
  change (∑ r ∈ range (32 * 1), uRow u r * 2 ^ (128 * (r % 1) + 1 * Y * (r / 1))) <<< 16 = _
  rw [Nat.shiftLeft_eq, Finset.sum_mul]
  simp only [mul_one, Nat.mod_one, mul_zero, zero_add, one_mul, Nat.div_one, mul_assoc, ← pow_add]

end QED.FourLoop.GroupV.Relations
