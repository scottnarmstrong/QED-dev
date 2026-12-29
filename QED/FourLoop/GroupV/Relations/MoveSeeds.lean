/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveBitPacking

/-!
# Move Seeds

How to recover the exponents and row numbers for a change of variables.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveRowProof

/-- Packs exponent bytes, a family index and a row identifier. -/
def rowWord (v : ℕ → ℕ) (f j : ℕ) : ℕ :=
  pack 8 14 v * 2 ^ 16 + f * 2 ^ 128 + j * 2 ^ 146

/-- Reads an exponent byte from the packed seed word. -/
def rawByte (x i : ℕ) : ℕ := digit 8 (x / 2 ^ 16 % 2 ^ 112) i

/-- The row word depends only on the first 14 exponent bytes. -/
theorem rowWord_congr {v v' : ℕ → ℕ} {f j : ℕ} (h : ∀ i < 14, v i = v' i) :
    rowWord v f j = rowWord v' f j := by rw [rowWord, rowWord, pack_congr _ _ h]

/-- The row word of zero data is zero. -/
theorem rowWord_zero : rowWord (fun _ => 0) 0 0 = 0 := by simp [rowWord, pack_zero]

private theorem add_three_pairs (a b c d e f : ℕ) :
    a + b + c + (d + e + f) = a + d + (b + e) + (c + f) := by
  ac_rfl

/-- Row words add componentwise. -/
theorem rowWord_add (v v' : ℕ → ℕ) (f f' j j' : ℕ) :
    rowWord v f j + rowWord v' f' j' = rowWord (fun i => v i + v' i) (f + f') (j + j') := by
  unfold rowWord
  rw [pack_add]
  simp only [add_mul]
  exact add_three_pairs _ _ _ _ _ _

/-- A row word with bytes below `256`, a family below `2 ^ 18` and a row number below `2 ^ (B -
146)` is below `2 ^ B`. -/
theorem rowWord_lt {v : ℕ → ℕ} {f j B : ℕ} (hv : ∀ i < 14, v i < 256)
    (hf : f < 2 ^ 18) (hB : 146 ≤ B) (hj : j < 2 ^ (B - 146)) :
    rowWord v f j < 2 ^ B := by
  have hv' : pack 8 14 v < 2 ^ 112 := pack_lt _ _ _ hv
  have hsplit : 2 ^ B = 2 ^ (B - 146) * 2 ^ 146 := by
    rw [← pow_add, Nat.sub_add_cancel hB]
  have hp : pack 8 14 v * 2 ^ 16 + f * 2 ^ 128 < 2 ^ 146 := by
    norm_num at hv' hf ⊢
    omega
  rw [hsplit]
  calc
    _ < 2 ^ 146 + j * 2 ^ 146 := Nat.add_lt_add_right hp _
    _ = (j + 1) * 2 ^ 146 := by rw [add_mul, one_mul, add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hj

/-- The exponent byte `i` of a word is the byte at bit `16 + 8 * i`. -/
theorem rawByte_eq (x i : ℕ) (hi : i < 14) :
    rawByte x i = x / 2 ^ (16 + 8 * i) % 256 := by
  rw [rawByte, digit]
  have h : 112 = 8 * i + (112 - 8 * i) := by omega
  rw [h, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)),
    Nat.div_div_eq_div_mul, ← pow_add]
  rfl

private theorem rawByte_rowWord {v : ℕ → ℕ} {f j : ℕ} (hv : ∀ i < 14, v i < 256)
    {i : ℕ} (hi : i < 14) : rawByte (rowWord v f j) i = v i := by
  have h : rowWord v f j =
      (pack 8 14 v + (f + j * 2 ^ 18) * 2 ^ 112) * 2 ^ 16 := by
    unfold rowWord
    ring
  rw [rawByte, h, Nat.mul_div_cancel _ (by positivity), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (pack_lt 8 14 v hv), digit_pack _ _ _ hv, ite_eq_left hi]

/-- The bitwise "and" of two row words is the row word of the "and" of their parts. -/
theorem rowWord_land {v v' : ℕ → ℕ} {f f' j j' : ℕ}
    (hv : ∀ i < 14, v i < 256) (hv' : ∀ i < 14, v' i < 256)
    (hf : f < 2 ^ 18) (hf' : f' < 2 ^ 18) :
    rowWord v f j &&& rowWord v' f' j' =
      rowWord (fun i => v i &&& v' i) (f &&& f') (j &&& j') := by
  have form (v : ℕ → ℕ) (f j : ℕ) :
      rowWord v f j = 0 + (pack 8 14 v + (f + j * 2 ^ 18) * 2 ^ 112) * 2 ^ 16 := by
    unfold rowWord
    ring
  rw [form v, form v', land_lane _ _ _ _ _ (by norm_num) (by norm_num),
    land_lane _ _ _ _ _ (pack_lt 8 14 v hv) (pack_lt 8 14 v' hv'),
    land_lane _ _ _ _ _ hf hf', land_pack _ _ _ _ hv']
  have hd (i : ℕ) (hi : i < 14) : digit 8 (pack 8 14 v) i = v i := by
    rw [digit_pack _ _ _ hv, ite_eq_left hi]
  rw [pack_congr 8 14 (fun i hi => congrArg (fun d => d &&& v' i) (hd i hi))]
  symm
  exact form _ _ _

/-- A number is its lowest 16 bits plus the row word of its exponent bytes, family and row
number. -/
theorem rowWord_split (x : ℕ) :
    x = x % 2 ^ 16 + rowWord (rawByte x) (x / 2 ^ 128 % 2 ^ 18) (x / 2 ^ 146) := by
  unfold rowWord rawByte
  rw [pack_unique _ _ _ (Nat.mod_lt _ (by positivity))]
  have decomp (n d : ℕ) := Nat.mod_add_div n d
  have h1 := decomp x (2 ^ 16)
  have h2 := decomp (x / 2 ^ 16) (2 ^ 112)
  have h3 := decomp (x / 2 ^ 128) (2 ^ 18)
  rw [Nat.div_div_eq_div_mul, ← pow_add] at h2 h3
  norm_num at h1 h2 h3 ⊢
  omega

private theorem land_rowWord (x : ℕ) {v : ℕ → ℕ} {f j : ℕ}
    (hv : ∀ i < 14, v i < 256) (hf : f < 2 ^ 18) :
    x &&& rowWord v f j =
      rowWord (fun i => rawByte x i &&& v i) (x / 2 ^ 128 % 2 ^ 18 &&& f)
        (x / 2 ^ 146 &&& j) := by
  let tail (v : ℕ → ℕ) (f j : ℕ) := pack 8 14 v + (f + j * 2 ^ 18) * 2 ^ 112
  have form (v : ℕ → ℕ) (f j : ℕ) : rowWord v f j = tail v f j * 2 ^ 16 := by
    unfold rowWord tail
    ring
  have hh := rowWord_land (v := rawByte x) (v' := v)
    (f := x / 2 ^ 128 % 2 ^ 18) (j := x / 2 ^ 146) (f' := f) (j' := j)
    (fun _ _ => Nat.mod_lt _ (by decide)) hv (Nat.mod_lt _ (by positivity)) hf
  rw [form (rawByte x), form v] at hh
  conv_lhs => rw [rowWord_split x, form (rawByte x), form v,
    ← zero_add (tail v f j * 2 ^ 16),
    land_lane _ _ _ _ _ (Nat.mod_lt _ (by positivity)) (by positivity), Nat.and_zero, zero_add]
  refine Eq.trans ?_ hh
  symm
  simpa only [zero_add, Nat.zero_and] using
    land_lane 16 0 (tail (rawByte x) _ _) 0 (tail v f j) (by decide) (by decide)

/-- The word `digs s x` is the row word with the byte `x` at the places of the set `s`. -/
theorem digs_eq (s x : ℕ) :
    digs s x = rowWord (fun i => if s.testBit i then x else 0) 0 0 := by
  simp only [digs, rowWord, zero_mul, add_zero, ← List.sum_map_mul_right, ← pack_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [pow_add]
  split <;> simp [*]
  ac_rfl

/-- The word `digs` of all 14 places is the row word with all bytes `x`. -/
theorem all_digs (x : ℕ) : digs (2 ^ 14 - 1) x = rowWord (fun _ => x) 0 0 := by
  rw [digs_eq]
  exact rowWord_congr fun i hi => by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi, ite_eq_left rfl]

/-- Adding the row numbers to a row word gives the packing over the rows of the row words with
successive numbers. -/
theorem rowNo_eq (Y n : ℕ) (v : ℕ → ℕ) (f c : ℕ) :
    rowNo Y n (rowWord v f (32 * c)) =
      pack Y n (fun r => rowWord v f (32 * c + r)) := by
  rw [rowNo, ← pack_range]
  apply congrArg List.sum
  exact List.map_congr_left fun i _ => by simp only [rowWord, add_mul, add_assoc]

private theorem list_sum_bits (l : List ℕ) (hl : l.Nodup) (i : ℕ) :
    ((l.map fun a => 2 ^ a).sum).testBit i = decide (i ∈ l) := by
  let n := l.sum + i + 1
  have hb (a : ℕ) (ha : a ∈ l) : a < n := by
    have := List.le_sum_of_mem ha
    dsimp [n]
    omega
  let p (a : ℕ) := decide (a ∈ l)
  have hp : l.Perm ((List.range n).filter p) :=
    (List.perm_ext_iff_of_nodup hl ((List.nodup_range (n := n)).filter p)).2 fun a => by
      simp only [List.mem_filter, List.mem_range, p, decide_eq_true_eq]
      exact ⟨fun ha => ⟨hb a ha, ha⟩, And.right⟩
  have hsum : ∀ s : List ℕ, (((s.filter p).map fun a => 2 ^ a).sum) =
      (s.map fun a => (if p a then 1 else 0) * 2 ^ (1 * a)).sum := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih => cases ha : p a <;> simp [ha, ih]
  rw [(hp.map (fun a => 2 ^ a)).sum_eq, hsum, pack_range]
  let v (a : ℕ) := if p a then 1 else 0
  have hd := digit_pack 1 n v (fun a _ => by dsimp [v]; split <;> decide) i
  rw [ite_eq_left (show i < n by dsimp [n]; omega)] at hd
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hh : (pack 1 n v) / 2 ^ i % 2 = v i := by simpa only [digit, one_mul, pow_one] using hd
  rw [hh]
  by_cases hi : i ∈ l <;> simp [v, p, hi]

/-- The bit `i` of the line mask is set if and only if `i` is a line of the change. -/
theorem lsMask_bit (m : Chg) (i : ℕ) :
    (lsMask m).testBit i = decide (i ∈ m.ls.map Prod.fst) := by
  rw [lsMask, list_sum_bits _ (List.nodup_dedup _) i]
  simp

/-- A digit is at most the digit sum. -/
theorem w_digit_le (n w i : ℕ) (hi : i < n) : dgt w i ≤ digSum n w := by
  rw [digSum_eq]
  exact Finset.single_le_sum (fun j : Fin n => fun _ => Nat.zero_le (dgt w j)) (Finset.mem_univ ⟨i,
      hi⟩)

/-- The row identifier `32 * c + r` of a row of the certificate is below `2 ^ 18`. -/
theorem rowId_lt (c r : ℕ) (hc : c < NC) (hr : r < 32) : 32 * c + r < 2 ^ 18 := by
  rw [NC_eq] at hc
  norm_num at *
  omega

/-- The bounds and row data supplied by the change-of-variables seed check. -/
structure Seed (m : Chg) (w f c : ℕ) (a : Dat) where
  n_le : a.n ≤ 32
  f_lt : f < 32
  c6_zero : a.c6 = 0
  d_zero : a.D = 0
  value : ℕ → ℕ → ℕ
  u_eq : a.U = pack (192 * a.st) a.n (fun r => rowWord (value r) f (32 * c + r))
  value_lt : ∀ r, ∀ i < 14, value r i < 16
  line_lower : ∀ r < a.n, ∀ i < 14, i ∈ m.ls.map Prod.fst → digSum 14 w ≤ value r i
  nonline : ∀ r, ∀ i < 14, i ∉ m.ls.map Prod.fst → value r i = 6 - dgt w i

/-- A successful seed check provides bounded exponents and packed row data. -/
theorem seed_sound {m : Chg} {w f c : ℕ} {a : Dat}
    (hst : 0 < a.st) (hw : digSum 14 w ≤ 6) (h : seedM m w f c a = true) :
    Nonempty (Seed m w f c a) := by
  simp only [seedM, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hn, hf, hc6, hD, hU, hlow⟩ := h
  let Y := 192 * a.st
  have hY : 192 ≤ Y := by dsimp [Y]; omega
  let L := m.ls.map Prod.fst
  let mask (z i : ℕ) := if i ∈ L then z else 0
  let q (r i : ℕ) := rawByte (digit Y a.U r) i &&& mask 15 i
  let v (r i : ℕ) := q r i + if i ∈ L then 0 else 6 - dgt w i
  have hm_digs (z : ℕ) : digs (lsMask m) z = rowWord (mask z) 0 0 := by
    rw [digs_eq]
    exact rowWord_congr fun i _ => by rw [lsMask_bit]; simp only [mask, L, decide_eq_true_eq]
  have hrep (z : ℕ) :
      ones Y a.n * digs (lsMask m) z = pack Y a.n (fun _ => rowWord (mask z) 0 0) := by
    rw [hm_digs, repeated _ _ _ (by omega)]
  have hmask_lt {z : ℕ} (hz : z < 256) (i : ℕ) : mask z i < 256 := by
    dsimp [mask]
    split <;> omega
  have hrow_lt {z : ℕ} (hz : z < 256) : rowWord (mask z) 0 0 < 2 ^ Y :=
    rowWord_lt (fun i _ => hmask_lt hz i) (by decide) (by omega) (by positivity)
  have hq : Nat.land a.U (ones Y a.n * digs (lsMask m) 15) =
      pack Y a.n (fun r => rowWord (q r) 0 0) := by
    change a.U &&& (ones Y a.n * digs (lsMask m) 15) = _
    rw [hrep, land_pack Y a.n a.U (fun _ => rowWord (mask 15) 0 0) (fun _ _ => hrow_lt (z := 15) (by
        decide))]
    apply pack_congr
    intro r _
    rw [land_rowWord _ (fun i _ => hmask_lt (by decide) i) (by decide), Nat.and_zero, Nat.and_zero]
  have hq_bound (r i : ℕ) : q r i ≤ mask 15 i := Nat.and_le_right
  have hq_non (r i : ℕ) (hi : i ∉ L) : q r i = 0 := by simp [q, mask, hi]
  have hu : a.U = pack Y a.n (fun r => rowWord (v r) f (32 * c + r)) := by
    change a.U = Nat.land a.U (ones Y a.n * digs (lsMask m) 15) + _ at hU
    have he : (((List.range 14).map fun x =>
        if (lsMask m).testBit x then 0 else (6 - dgt w x) * 2 ^ (16 + 8 * x)).sum
        + f * 2 ^ 128 + 32 * c * 2 ^ 146) =
        rowWord (fun i => if i ∈ L then 0 else 6 - dgt w i) f (32 * c) := by
      simp only [rowWord, ← List.sum_map_mul_right, ← pack_range]
      apply congrArg (fun x : ℕ => x + f * 2 ^ 128 + 32 * c * 2 ^ 146)
      apply congrArg List.sum
      exact List.map_congr_left fun i _ => by
        rw [lsMask_bit, pow_add]
        by_cases hi : i ∈ L <;> simp [L, hi]
        ac_rfl
    rw [hq, he, rowNo_eq, ← pack_add] at hU
    rw [hU]
    exact pack_congr _ _ fun r _ => by rw [rowWord_add, zero_add, zero_add]
  have hv (r i : ℕ) : v r i < 16 := by
    by_cases hi : i ∈ L
    · have hb := hq_bound r i
      simp [mask, hi] at hb
      simpa [v, hi] using (show q r i < 16 by omega)
    · simp [v, hi, hq_non r i hi]
      omega
  set z := 16 - digSum 14 w
  have hz : z ≤ 16 := Nat.sub_le _ _
  let p (r i : ℕ) := q r i + mask z i
  have hp (r i : ℕ) : p r i < 256 := by
    have hb := hq_bound r i
    by_cases hi : i ∈ L <;> simp [p, mask, hi] at hb ⊢ <;> omega
  change Nat.land (Nat.land a.U (ones Y a.n * digs (lsMask m) 15) +
    ones Y a.n * digs (lsMask m) z) (ones Y a.n * digs (lsMask m) 16) =
    ones Y a.n * digs (lsMask m) 16 at hlow
  rw [hq, hrep z, hrep 16, ← pack_add] at hlow
  have he : (pack Y a.n (fun i => rowWord (q i) 0 0 + rowWord (mask z) 0 0)) =
      pack Y a.n (fun i => rowWord (p i) 0 0) :=
    pack_congr _ _ fun i _ => by rw [rowWord_add]
  rw [he] at hlow
  change (pack Y a.n (fun r => rowWord (p r) 0 0)) &&&
    (pack Y a.n (fun _ => rowWord (mask 16) 0 0)) = _ at hlow
  rw [land_pack Y a.n _ (fun _ => rowWord (mask 16) 0 0) (fun _ _ => hrow_lt (z := 16) (by decide))]
      at hlow
  refine ⟨⟨hn, hf, hc6, hD, v, hu, fun r i _ => hv r i, ?_, ?_⟩⟩
  · intro r hr i hi hil
    change i ∈ L at hil
    have hrow (r : ℕ) : rowWord (p r) 0 0 < 2 ^ Y :=
      rowWord_lt (fun i _ => hp r i) (by decide) (by omega) (by positivity)
    have hE (r : ℕ) :
        digit Y (pack Y a.n (fun j => rowWord (p j) 0 0)) r &&& rowWord (mask 16) 0 0 < 2 ^ Y :=
      Nat.lt_of_le_of_lt Nat.and_le_right (hrow_lt (by decide))
    have heq := congrArg (fun a => digit Y a r) hlow
    rw [digit_pack _ _ _ (fun i _ => hE i), digit_pack _ _ _ (fun _ _ => hrow_lt (by decide)),
      ite_eq_left hr, ite_eq_left hr, digit_pack _ _ _ (fun j _ => hrow j), ite_eq_left hr,
      rowWord_land (v := p r) (v' := mask 16) (f := 0) (j := 0) (f' := 0) (j' := 0)
        (fun i _ => hp r i) (fun i _ => hmask_lt (z := 16) (by decide) i) (by decide) (by decide)]
            at heq
    have := congrArg (fun x => rawByte x i) heq
    rw [rawByte_rowWord (fun i _ => Nat.lt_of_le_of_lt Nat.and_le_left (hp r i)) hi,
      rawByte_rowWord (fun i _ => hmask_lt (by decide) i) hi] at this
    have hh : p r i &&& 16 = 16 := by simpa [mask, hil] using this
    have hh' : 16 ≤ p r i := hh ▸ (Nat.and_le_left : p r i &&& 16 ≤ p r i)
    simp [p, mask, hil] at hh'
    simp [v, hil]
    omega
  · intro r i _ hi
    change i ∉ L at hi
    simp [v, hi, hq_non r i hi]

end QED.FourLoop.GroupV.Relations.MoveRowProof
