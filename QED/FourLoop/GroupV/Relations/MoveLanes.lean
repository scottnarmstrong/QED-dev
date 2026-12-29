/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveLabels

/-!
# Move Lanes

How the packed lanes of a change of variables encode its individual terms.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveRowProof

/-- Below the length of the list `getD` is the entry. -/
theorem getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Below the length of the list `nth` applies `f` to the entry. -/
theorem nth_eq_getElem {α β : Type} (d : β) (f : α → β) (l : List α) (g : ℕ)
    (hg : g < l.length) : nth d f l g = f l[g] := by
  induction g generalizing l with
  | zero => cases l with
    | nil => simp at hg
    | cons => rfl
  | succ g ih => cases l with
    | nil => simp at hg
    | cons a l => exact ih l (by simpa using hg)

/-- A sum over the entries of a list with their indices is a sum over the indices. -/
theorem zipIdx_sum {α : Type*} {R : Type*} [AddCommMonoid R]
    (l : List α) (d : α) (f : α × ℕ → R) :
    (l.zipIdx.map f).sum = ∑ i ∈ range l.length, f (l.getD i d, i) := by
  rw [← list_range_sum]
  have hzip (l : List α) (j : ℕ) : l.zipIdx j =
      (List.range l.length).map (fun i => (l.getD i d, j + i)) := by
    induction l generalizing j with
    | nil => rfl
    | cons a l ih =>
      rw [List.zipIdx_cons, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
          ih]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 i]
  rw [hzip, List.map_map]
  simp only [zero_add]
  rfl

private theorem shB_eq (sh : List ℤ) :
    shB sh = ∑ i ∈ range sh.length, sh.getD i 0 * (2 : ℤ) ^ (8 * i) := by
  induction sh with
  | nil => simp [shB]
  | cons a sh ih =>
    change a + 256 * shB sh = ∑ i ∈ range (sh.length + 1), (a :: sh).getD i 0 * (2 : ℤ) ^ (8 * i)
    rw [ih, sum_range_succ', Finset.mul_sum, add_comm]
    simp only [List.getD_cons_zero, mul_zero, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun i _ => by rw [List.getD_cons_succ, Nat.mul_succ, pow_add]; ring

private theorem shB_nonpos (sh : List ℤ) (h : ∀ z ∈ sh, z ≤ 0) : shB sh ≤ 0 := by
  rw [shB_eq]
  apply sum_nonpos
  intro i hi
  rw [getD_eq_getElem _ _ _ (mem_range.1 hi)]
  exact mul_nonpos_of_nonpos_of_nonneg (h _ (List.getElem_mem _)) (by positivity)

private theorem list_sum_nonpos (l : List ℤ) (h : ∀ z ∈ l, z ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.sum_cons]
    omega

/-- The shifts of an admissible lane are between minus the digit sum of the numerator word and
zero. -/
theorem shift_bounds {w : ℕ} {u : LnM} (h : LaneOk w u) (i : ℕ) :
    -(digSum 14 w : ℤ) ≤ u.sh.getD i 0 ∧ u.sh.getD i 0 ≤ 0 := by
  by_cases hi : i < u.sh.length
  · rw [getD_eq_getElem _ _ _ hi]
    have hmem := List.getElem_mem (l := u.sh) (n := i) hi
    have hle : u.sh.sum ≤ u.sh[i] := by
      obtain ⟨l, r, he⟩ := List.append_of_mem hmem
      have h0 : l.sum ≤ 0 := by
        apply list_sum_nonpos
        intro z hz
        apply h.nonpos z
        rw [he]
        exact List.mem_append_left _ hz
      have h1 : r.sum ≤ 0 := by
        apply list_sum_nonpos
        intro z hz
        apply h.nonpos z
        rw [he]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)
      have hs := congrArg List.sum he
      rw [List.sum_append, List.sum_cons] at hs
      omega
    exact ⟨by have := h.sum; omega, h.nonpos _ hmem⟩
  · have hh : u.sh.getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [hh]
    omega

/-- The natural number encoding the fixed fields of one move lane. -/
def laneConst (J t : ℕ) (u : LnM) : ℕ :=
  (laneZ J t u + (u.c : ℤ) + if u.neg then (2 : ℤ) ^ 190 else 0).toNat

private theorem laneConst_cast {J t : ℕ} {u : LnM} (h : 0 ≤ laneZ J t u) :
    (laneConst J t u : ℤ) = laneZ J t u + u.c + if u.neg then (2 : ℤ) ^ 190 else 0 := by
  rw [laneConst, Int.toNat_of_nonneg]
  have h' : 0 ≤ (if u.neg then (2 : ℤ) ^ 190 else 0) := by split <;> positivity
  omega

/-- The fixed fields of an admissible lane with a nonnegative label word are below `2 ^ 191`. -/
theorem laneConst_bound {J t w : ℕ} {u : LnM} (h : LaneOk w u) (hj : J + t < 2 ^ 11)
    (hz : 0 ≤ laneZ J t u) : laneConst J t u < 2 ^ 191 := by
  have hs := shB_nonpos u.sh h.nonpos
  have hs' := mul_nonpos_of_nonpos_of_nonneg hs (by positivity : 0 ≤ (2 : ℤ) ^ 16)
  have hd : digs (2 ^ 14 - 1) 2 < 2 ^ 128 := by
    rw [all_digs, rowWord, zero_mul, zero_mul, add_zero, add_zero,
      show (128 : ℕ) = 112 + 16 by decide, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (pack_lt 8 14 _ (fun _ _ => by decide)) (by positivity)
  have hc := h.coeff
  have he := laneConst_cast hz
  unfold laneZ at he
  push_cast at he
  have hsg : (if u.neg then (2 : ℤ) ^ 190 else 0) ≤ 2 ^ 190 := by split <;> norm_num
  norm_num at hj hd hc he hs' hsg ⊢
  omega

/-- Selects a lane when it refers to the original integral. -/
def ownMask (l : List LnM) (i : ℕ) : ℕ := if (l.getD i default).own then 1 else 0
/-- Selects a lane when it refers to an image integral. -/
def imMask (l : List LnM) (i : ℕ) : ℕ := if (l.getD i default).own then 0 else 1

private theorem encM_pack (st J : ℕ) (l : List LnM)
    (hz : ∀ i < l.length, 0 ≤ laneZ J i (l.getD i default)) :
    encM st J l =
      .M (pack 192 l.length (imMask l))
        (ones (192 * st) 32 * pack 192 l.length (fun i => laneConst J i (l.getD i default)))
        (pack 192 l.length (ownMask l)) := by
  unfold encM
  simp only [zipIdx_sum l default]
  congr 1
  · apply sum_congr rfl
    intro i _
    cases h : (l.getD i default).own <;> simp only [imMask, h, Bool.false_eq_true, ite_false,
        ite_true, zero_mul, one_mul]
  · congr 1
    have hc : (↑(pack 192 l.length (fun i => laneConst J i (l.getD i default))) : ℤ) =
        ∑ i ∈ range l.length, (((digs (2 ^ 14 - 1) 2 + (J + i) * 2 ^ 133 +
          (l.getD i default).c + (if (l.getD i default).neg then 2 ^ 190 else 0) : ℕ) : ℤ) +
          shB (l.getD i default).sh * 2 ^ 16) * 2 ^ (192 * i) := by
      simp only [pack, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      apply sum_congr rfl
      intro i hi
      rw [laneConst_cast (hz i (mem_range.1 hi)), laneZ]
      split <;> push_cast <;> ring
    rw [← hc, Int.toNat_natCast]
  · apply sum_congr rfl
    intro i _
    cases h : (l.getD i default).own <;> simp only [ownMask, h, Bool.false_eq_true, ite_false,
        ite_true, zero_mul, one_mul]

/-- The packed content of a move lane after inserting the row data. -/
def laneValue (J n : ℕ) (l : List LnM) (X I : ℕ → ℕ) (r t : ℕ) : ℕ :=
  (if (l.getD t default).own then X r else I r) +
    (if r < n then laneConst J t (l.getD t default) else 0)

/-- The cells of a move segment are the packing over the rows of the packings of the lane values. -/
theorem cells_pack {a : Dat} {J g : ℕ} {l : List LnM} {X I : ℕ → ℕ}
    (hg : g < a.s.length) (hs : a.s[g] = encM a.st J l)
    (hst : 0 < a.st) (hn : a.n ≤ 32)
    (hzero : a.c6 = 0 ∧ a.D = 0)
    (hX : a.U = pack (192 * a.st) 32 X)
    (hI : a.im a.U = pack (192 * a.st) 32 I)
    (hz : ∀ i < l.length, 0 ≤ laneZ J i (l.getD i default))
    (hl : l.length ≤ a.st)
    (hconst : ∀ i < l.length, laneConst J i (l.getD i default) < 2 ^ 192) :
    cells a g = pack (192 * a.st) 32 (fun r =>
      pack 192 l.length (laneValue J a.n l X I r)) := by
  let Y := 192 * a.st
  have hY : 0 < Y := by dsimp [Y]; omega
  let C := pack 192 l.length (fun i => laneConst J i (l.getD i default))
  have hc : C < 2 ^ Y :=
    (pack_lt 192 l.length _ hconst).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hcells : cells a g = cellsS (2 ^ (Y * a.n)) a.im (a.U + a.c6 - a.D) a.U a.D a.s[g] := by
    cases a
    exact nth_eq_getElem _ _ _ _ hg
  rw [hcells, hs, encM_pack _ _ _ hz, hzero.1, hzero.2, add_zero, Nat.sub_zero]
  change a.im a.U * pack 192 l.length (imMask l) +
    (ones Y 32 * C) % 2 ^ (Y * a.n) + a.U * pack 192 l.length (ownMask l) = _
  rw [hI, hX, repeated Y 32 C hY, mod_pack _ _ _ _ (fun _ _ => hc) hn, pack_pad _ _ 32 _ hn,
    ← pack_mul, ← pack_mul, ← pack_add, ← pack_add]
  apply pack_congr
  intro r _
  have he : (if r < a.n then C else 0) =
      pack 192 l.length (fun i => if r < a.n then laneConst J i (l.getD i default) else 0) := by
    split <;> simp [C, *, pack_zero]
  rw [he, mul_comm (I r), mul_comm (X r), ← pack_mul, ← pack_mul, ← pack_add, ← pack_add]
  exact pack_congr _ _ fun i _ => by
    cases hi : (l.getD i default).own <;>
      simp only [laneValue, imMask, ownMask, hi, Bool.false_eq_true, ite_false, ite_true,
        zero_mul, one_mul, zero_add, add_comm]

/-- The lane of a term in a move segment is its lane value, and zero beyond the list. -/
theorem place_value {T : Tr} {c g r t J : ℕ} {l : List LnM} {X I : ℕ → ℕ}
    (hcells : cells (dat T c) g = pack (192 * stOf T c) 32
      (fun r => pack 192 l.length (laneValue J (dat T c).n l X I r)))
    (ht : t < stOf T c) (hl : l.length ≤ stOf T c) (hr : r < 32)
    (hb : ∀ r < 32, ∀ t < l.length, laneValue J (dat T c).n l X I r t < 2 ^ 191) :
    (Pl.mk c g r t).x T = if t < l.length then laneValue J (dat T c).n l X I r t else 0 := by
  change rowOf T c g r / 2 ^ (192 * t) % 2 ^ 191 = _
  change digit (192 * stOf T c) (cells (dat T c) g) r / 2 ^ (192 * t) % 2 ^ 191 = _
  have hp (r) (hr : r < 32) : pack 192 l.length (laneValue J (dat T c).n l X I r) < 2 ^ (192 * stOf
      T c) :=
    (pack_lt 192 l.length _ (fun t ht =>
      (hb r hr t ht).trans_le (Nat.pow_le_pow_right (by decide) (by decide)))).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [hcells, digit_pack _ _ _ hp, ite_eq_left hr]
  have he (x : ℕ) : x % 2 ^ 191 = (x % 2 ^ 192) % 2 ^ 191 :=
    (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 191 ≤ 192))).symm
  rw [he]
  change digit 192 (pack 192 l.length (laneValue J (dat T c).n l X I r)) t % 2 ^ 191 = _
  rw [pack_pad _ _ _ _ hl]
  have hpadded (i : ℕ) (_ : i < stOf T c) :
      (if i < l.length then laneValue J (dat T c).n l X I r i else 0) < 2 ^ 192 := by
    split
    · exact (hb r hr i ‹_›).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
    · exact Nat.two_pow_pos _
  rw [digit_pack _ _ _ hpadded, ite_eq_left ht]
  split
  · exact Nat.mod_eq_of_lt (hb r hr t ‹_›)
  · exact Nat.zero_mod _

/-- The exponent digits after adding the shift stored in the lane. -/
def shifted (v : ℕ → ℕ) (sh : List ℤ) (i : ℕ) : ℕ :=
  ((v i : ℤ) + 2 + sh.getD i 0).toNat

/-- The shifted digits of a lane are between `2` and `17`, if the shift does not lower a digit
below zero. -/
theorem shifted_bounds {w : ℕ} {u : LnM} {v : ℕ → ℕ}
    (h : LaneOk w u) (hv : ∀ i < 14, v i < 16)
    (hl : ∀ i < 14, -(v i : ℤ) ≤ u.sh.getD i 0) (i : ℕ) (hi : i < 14) :
    2 ≤ shifted v u.sh i ∧ shifted v u.sh i < 18 := by
  have h₁ := hv i hi
  have h₂ := hl i hi
  have h₃ := (shift_bounds h i).2
  unfold shifted
  omega

/-- A lane at the own label has no shifts. -/
theorem ownShift_zero {w : ℕ} {u : LnM} (h : LaneOk w u) (ho : u.own = true) (i : ℕ) :
    u.sh.getD i 0 = 0 := by
  rw [h.own ho]
  by_cases hi : i < 14
  · exact List.getD_replicate _ hi
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa only [List.length_replicate] using Nat.le_of_not_gt hi)]
    rfl

/-- The shifted digits of a lane at the own label are the digits plus `2`. -/
theorem shifted_own {w : ℕ} {u : LnM} (h : LaneOk w u) (ho : u.own = true) (v : ℕ → ℕ) (i : ℕ) :
    shifted v u.sh i = v i + 2 := by
  rw [shifted, ownShift_zero h ho, add_zero]
  omega

/-- Decodes the coefficient, shifted label and sign of an active lane. -/
theorem active_lane {w J t f j : ℕ} {u : LnM} {v : ℕ → ℕ}
    (h : LaneOk w u) (hv : ∀ i < 14, v i < 16)
    (hl : ∀ i < 14, -(v i : ℤ) ≤ u.sh.getD i 0)
    (hf : f < 32) (hj : j < 2 ^ 18) (ht : J + t < 2 ^ 11) (hz : 0 ≤ laneZ J t u) :
    let x := rowWord v f j + laneConst J t u
    x < 2 ^ 191 ∧ x % 2 ^ 16 = u.c ∧
      x / 2 ^ 16 % 2 ^ 117 = labelWord (shifted v u.sh) f ∧ x.testBit 190 = u.neg := by
  dsimp only
  let L := labelWord (shifted v u.sh) f
  let sign : ℕ := u.neg.toNat
  let core := u.c + L * 2 ^ 16 + (J + t) * 2 ^ 133 + j * 2 ^ 146
  have hb (i : ℕ) (hi : i < 14) := shifted_bounds h hv hl i hi
  have hL : L < 2 ^ 117 := labelWord_lt (fun i hi => (hb i hi).2.trans (by decide)) hf
  have hc := h.coeff
  have hcore : core < 2 ^ 190 := by
    dsimp [core]
    norm_num at hc hL ht hj ⊢
    omega
  have he : rowWord v f j + laneConst J t u = core + sign * 2 ^ 190 := by
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [laneConst_cast hz, laneZ, all_digs 2, shB_eq, h.len]
    have hpack : ((pack 8 14 (shifted v u.sh) : ℕ) : ℤ) =
      (pack 8 14 v : ℤ) + (pack 8 14 (fun _ => 2) : ℤ) +
      ∑ i ∈ range 14, u.sh.getD i 0 * (2 : ℤ) ^ (8 * i) := by
      simp only [pack, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have hnon : 0 ≤ (v i : ℤ) + 2 + u.sh.getD i 0 := by
        have := hl i (mem_range.1 hi)
        omega
      rw [shifted, Int.toNat_of_nonneg hnon]
      ring
    simp only [core, L, rowWord, labelWord, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, zero_mul, add_zero, hpack]
    cases hu : u.neg <;> simp [sign, hu] <;> ring
  rw [he]
  have hsg : sign < 2 := by cases hu : u.neg <;> simp [sign, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (191 : ℕ) = 1 + 190 by decide, pow_add, pow_one]
    calc
      _ < 2 ^ 190 + sign * 2 ^ 190 := Nat.add_lt_add_right hcore _
      _ = (sign + 1) * 2 ^ 190 := by rw [add_mul, one_mul, add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ hsg
  · change (u.c + L * 2 ^ 16 + (J + t) * 2 ^ 133 + j * 2 ^ 146 + sign * 2 ^ 190) % 2 ^ 16 = _
    have hs : u.c + L * 2 ^ 16 + (J + t) * 2 ^ 133 + j * 2 ^ 146 + sign * 2 ^ 190 =
        u.c + (L + ((J + t) + j * 2 ^ 13 + sign * 2 ^ 57) * 2 ^ 117) * 2 ^ 16 := by ring
    rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · change (u.c + L * 2 ^ 16 + (J + t) * 2 ^ 133 + j * 2 ^ 146 + sign * 2 ^ 190) / 2 ^ 16 % 2 ^ 117
      = _
    have hs : u.c + L * 2 ^ 16 + (J + t) * 2 ^ 133 + j * 2 ^ 146 + sign * 2 ^ 190 =
        u.c + (L + ((J + t) + j * 2 ^ 13 + sign * 2 ^ 57) * 2 ^ 117) * 2 ^ 16 := by ring
    rw [hs, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hL]
  · rw [add_comm, mul_comm sign, Nat.testBit_two_pow_mul_add _ hcore,
      ite_eq_right (Nat.lt_irrefl _),
      Nat.sub_self]
    cases hu : u.neg <;> simp [sign, hu]

/-- A row word without family and row number is below `2 ^ 191` and has its lowest 16 bits zero. -/
theorem inactive_lane {v : ℕ → ℕ} {f : ℕ} (hv : ∀ i < 14, v i < 256) (hf : f < 32) :
    rowWord v f 0 < 2 ^ 191 ∧ rowWord v f 0 % 2 ^ 16 = 0 := by
  refine ⟨rowWord_lt hv (hf.trans (by decide)) (by decide) (by positivity), ?_⟩
  have he : rowWord v f 0 = labelWord v f * 2 ^ 16 := by unfold rowWord labelWord; ring
  rw [he, Nat.mul_mod_left]

end QED.FourLoop.GroupV.Relations.MoveRowProof
