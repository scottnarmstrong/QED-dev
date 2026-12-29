/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationBitPacking

/-!
# Relation Seeds

How to read the exponents and row numbers used in integration-by-parts rows.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations.RelationRowProof


/-- A sum over `List.range n` is the sum over `range n`. -/
theorem list_range_sum {R : Type*} [AddCommMonoid R] (g : ℕ → R) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, sum_range_succ, ih]; simp

/-- Packs the 14 exponent bytes above the coefficient field. -/
def bytes (a : ℕ → ℕ) := pack 8 14 a * 2 ^ 16

/-- The bytes word is additive. -/
theorem bytes_add (a b : ℕ → ℕ) :
    bytes (fun j => a j + b j) = bytes a + bytes b := by
  rw [bytes, pack_add, add_mul]; rfl

/-- A bytes word with bytes below `256` is below `2 ^ 128`. -/
theorem bytes_lt {a : ℕ → ℕ} (h : ∀ j < 14, a j < 256) : bytes a < 2 ^ 128 := by
  rw [bytes, show (2 : ℕ) ^ 128 = 2 ^ (8 * 14) * 2 ^ 16 by rw [← pow_add]]
  exact Nat.mul_lt_mul_of_pos_right (pack_lt h) (by positivity)

/-- The word `digs s x` is the bytes word with `x` at the places of the set `s`. -/
theorem bytes_digs (s x : ℕ) :
    digs s x = bytes (fun j => if s.testBit j then x else 0) := by
  rw [digs, list_range_sum, bytes, pack, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show 16 + 8 * i = 8 * i + 16 by omega, pow_add]
  split <;> simp_all [mul_assoc]

/-- The word `digs` of all 14 places is the bytes word with all bytes `x`. -/
theorem full_digs (x : ℕ) : digs (2 ^ 14 - 1) x = bytes (fun _ => x) := by
  rw [bytes_digs, bytes, bytes]
  congr 1

private theorem land_bytes (x : ℕ) (v : ℕ → ℕ) (h : ∀ j < 14, v j < 256) :
    x &&& bytes v = bytes (fun j => digit 8 (x / 2 ^ 16) j &&& v j) := by
  conv_lhs =>
    rw [show x = x % 2 ^ 16 + (x / 2 ^ 16) * 2 ^ 16 by
      rw [add_comm, mul_comm (x / 2 ^ 16)]; exact (Nat.div_add_mod _ _).symm]
  rw [bytes, show pack 8 14 v * 2 ^ 16 = 0 + pack 8 14 v * 2 ^ 16 by simp,
    land_lane _ _ _ _ _ (Nat.mod_lt _ (by positivity)) (by positivity), Nat.and_zero,
    zero_add, land_pack _ _ _ _ h]
  rfl

private theorem masked_bytes (x Y n s : ℕ) (hY : 128 ≤ Y) :
    x &&& (ones Y n * digs s 7) =
      pack Y n (fun r => bytes (fun j =>
        if s.testBit j then digit 8 (digit Y x r / 2 ^ 16) j &&& 7 else 0)) := by
  rw [ones_mul_pack (by omega)]
  have hd : digs s 7 < 2 ^ Y := by
    rw [bytes_digs]
    exact (bytes_lt fun i _ => by split <;> decide).trans_le (Nat.pow_le_pow_right (by decide) hY)
  rw [land_pack _ _ _ _ (fun _ _ => hd)]
  apply pack_congr
  intro r hr
  rw [bytes_digs, land_bytes _ _ (fun _ _ => by split <;> decide), bytes, bytes]
  congr 1
  apply pack_congr
  intro j hj
  split <;> simp

/-- The family and row identifiers in a packed seed. -/
def rowHead (f c r : ℕ) := f * 2 ^ 128 + (32 * c + r) * 2 ^ 146
/-- The encoded nonnegative part of exponent `j` in row `r`. -/
def seedU (Y s U r j : ℕ) :=
  if s.testBit j then digit 8 (digit Y U r / 2 ^ 16) j &&& 7 else 0
/-- The encoded negative part of exponent `j` in row `r`. -/
def seedD (Y s D r j : ℕ) := seedU Y (2 ^ 14 - 1 - s) D r j

/-- The positive exponent data of a seed are at most `7`. -/
theorem seedU_le (Y s U r j : ℕ) : seedU Y s U r j ≤ 7 := by
  unfold seedU
  split
  · exact Nat.and_le_right
  · decide

/-- The negative exponent data of a seed are at most `7`. -/
theorem seedD_le (Y s D r j : ℕ) : seedD Y s D r j ≤ 7 := seedU_le ..

/-- The negative exponent data vanish on the set `s`. -/
theorem seedD_zero {Y s D r j : ℕ} (hs : s < 2 ^ 14) (hj : j < 14)
    (hb : s.testBit j = true) : seedD Y s D r j = 0 := by
  unfold seedD seedU
  rw [show 2 ^ 14 - 1 - s = 2 ^ 14 - (s + 1) by omega,
    Nat.testBit_two_pow_sub_succ hs, hb]
  simp [hj]

/-- Adding the row numbers to the family and row identifiers gives the packing of `rowHead` over
the rows. -/
theorem rowNo_pack (Y n f c : ℕ) :
    rowNo Y n (f * 2 ^ 128 + 32 * c * 2 ^ 146) = pack Y n (rowHead f c) := by
  rw [rowNo, list_range_sum, pack]
  exact sum_congr rfl fun _ _ => by unfold rowHead; ring

private theorem seedD_five {Y n s D : ℕ} (hY : 128 ≤ Y)
    (he : D = pack Y n (fun r => bytes (seedD Y s D r)))
    (h : (D + ones Y n * digs (2 ^ 14 - 1) 2) &&& (ones Y n * digs (2 ^ 14 - 1) 8) = 0)
    {r j : ℕ} (hr : r < n) (hj : j < 14) : seedD Y s D r j ≤ 5 := by
  conv at h => lhs; lhs; lhs; rw [he]
  have hp : ∀ u : ℕ → ℕ, (∀ i < 14, u i < 256) → bytes u < 2 ^ Y := by
    intro u hu
    exact (bytes_lt hu).trans_le (Nat.pow_le_pow_right (by decide) hY)
  have hd : ∀ r j, seedD Y s D r j + 2 < 256 := fun r j => by
    have := seedD_le Y s D r j
    omega
  rw [ones_mul_pack (by omega), ones_mul_pack (by omega), ← pack_add, full_digs, full_digs] at h
  have hV : (fun i => bytes (seedD Y s D i) + bytes (fun _ => 2)) =
      fun i => bytes (fun j => seedD Y s D i j + 2) := by
    funext i
    rw [bytes_add]
  rw [hV] at h
  have hrow := congrArg (fun x => digit Y x r) h
  simp only [digit_and] at hrow
  rw [digit_pack (fun i _ => hp _ fun j _ => hd i j) hr,
    digit_pack (fun _ _ => hp _ fun _ _ => by decide) hr] at hrow
  have hz : digit Y 0 r = 0 := by simp [digit]
  rw [hz, land_bytes _ _ (fun _ _ => by decide)] at hrow
  have hdiv (v : ℕ → ℕ) : bytes v / 2 ^ 16 = pack 8 14 v :=
    Nat.mul_div_cancel _ (by positivity)
  rw [hdiv] at hrow
  have hbyte := congrArg (fun x => digit 8 (x / 2 ^ 16) j) hrow
  change digit 8 (bytes _ / 2 ^ 16) j = digit 8 (0 / 2 ^ 16) j at hbyte
  rw [hdiv, digit_pack (fun i _ => (Nat.and_le_right.trans_lt (by decide : 8 < 2 ^ 8))) hj,
    digit_pack (fun i _ => hd r i) hj] at hbyte
  simp only [digit, Nat.zero_div, Nat.zero_mod] at hbyte
  have := seedD_le Y s D r j
  generalize seedD Y s D r j = z at *
  interval_cases z <;> first | decide | contradiction

/-- The exponent and packed row bounds supplied by the relation seed check. -/
structure Seeds (a : Dat) (s f c : ℕ) where
  n_le : a.n ≤ 32
  fam_lt : f < 32
  u_eq : a.U = pack (192 * a.st) a.n
    (fun r => bytes (seedU (192 * a.st) s a.U r) + rowHead f c r)
  d_eq : a.D = pack (192 * a.st) a.n (fun r => bytes (seedD (192 * a.st) s a.D r))
  k_eq : a.U + a.c6 - a.D = pack (192 * a.st) a.n
    (fun r => bytes (fun j => 6 + seedU (192 * a.st) s a.U r j - seedD (192 * a.st) s a.D r j)
      + rowHead f c r)
  d_five : ∀ r < a.n, ∀ j < 14, seedD (192 * a.st) s a.D r j ≤ 5

/-- A successful seed check exposes the positive and negative exponent digits. -/
theorem seeds {a : Dat} {s f c : ℕ} (hst : 2 ≤ a.st)
    (h : seedOk s f c a = true) : Seeds a s f c := by
  simp only [seedOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hf⟩, h6⟩, hu⟩, hd⟩, h5⟩ := h
  have hY : 128 ≤ 192 * a.st := by omega
  change a.U = (a.U &&& (ones _ _ * digs _ _)) + _ at hu
  change _ = a.D &&& (ones _ _ * digs _ _) at hd
  rw [masked_bytes _ _ _ _ hY, rowNo_pack, ← pack_add] at hu
  rw [masked_bytes _ _ _ _ hY] at hd
  have hv : ∀ r < a.n, ∀ j < 14, seedD (192 * a.st) s a.D r j ≤ 5 :=
    fun r hr j hj => seedD_five hY hd h5 hr hj
  refine ⟨hn, hf, hu, hd, ?_, hv⟩
  refine Nat.sub_eq_of_eq_add ?_
  conv_lhs => lhs; rw [hu]
  rw [h6, ones_mul_pack (by omega), full_digs, ← pack_add]
  conv_rhs => rhs; rw [hd]
  rw [← pack_add]
  apply pack_congr
  intro r hr
  let u := seedU (192 * a.st) s a.U r
  let v := seedD (192 * a.st) s a.D r
  let H := rowHead f c r
  change bytes u + H + bytes (fun _ => 6) =
    bytes (fun j => 6 + u j - v j) + H + bytes v
  calc
    _ = bytes (fun j => u j + 6) + H := by rw [add_right_comm (bytes u) H, ← bytes_add]
    _ = bytes (fun j => (6 + u j - v j) + v j) + H := by
      apply congrArg (· + H)
      exact congrArg (· * 2 ^ 16) (pack_congr fun j hj => by
        have hz : v j ≤ 5 := hv r hr j hj
        omega)
    _ = _ := by rw [bytes_add, add_right_comm (bytes (fun j => 6 + u j - v j))]

end QED.FourLoop.GroupV.Relations.RelationRowProof
