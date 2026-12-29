/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.KernelSteps
public import QED.FourLoop.LineTrace.Rename
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The sums over an index in the program

* `staV_closem`: the product with the matrix of an open index, summed;
* `staV_diag`, `staV_cutG`: the sum over an index around the state, and the limit on the factors;
* `staV_lin`, `staV_subk`: factors;
* `staV_ren`: another name for an index;
* `normE_eq`, `staV_normS`: the reduced numbers.
-/

@[expose] public section

open Finset QED.FourLoop.LineTrace
open QED.FourLoop.TraceKernel (Pol El Dot force two bit step)
open QED.FourLoop.TraceModel (State)

namespace QED.FourLoop.LineTrace.Kernel

noncomputable section

variable {M : ℕ} {O O' : Finset ℕ} {l : ℕ} {a : El}

/-! ### Filters -/

/-- The codes with a property, changed by a function. -/
def filE (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) : El → El
  | .nil => .nil
  | .cons c p t => if P c then .cons (f c) p (filE P f t) else filE P f t

/-- The value of the filtered and changed list is the linear extension of the same operation on the
codes. -/
theorem staV_filE (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) (a : El) :
    staV M (filE P f a) = lift (fun c => if P c then .single (f c) 1 else 0) (staV M a) := by
  induction a with
  | nil => exact (map_zero _).symm
  | cons c p t ih =>
    rw [filE, staV, map_add, lift_single, ← ih]
    split_ifs
    · rw [staV, Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [smul_zero, zero_add]

/-- The filtered and changed list has the open indices `O'`, if the change of a code that passes the
test does so. -/
theorem okE_filE {q : ℕ → Prop} {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℕ}
    (h : ∀ c, Good O c → P c → Good O' (f c)) (ha : OkE O q l a) : OkE O' q l (filE P f a) := by
  induction a with
  | nil => trivial
  | cons c p t ih =>
    rw [filE]
    split_ifs with h1
    · exact ⟨h c ha.1 h1, ha.2.1, ih ha.2.2⟩
    · exact ih ha.2.2

/-- The lowest four bits of a number are the number modulo `16`. -/
theorem land_fifteen (x : ℕ) : Nat.land x 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4

/-- The four bits at the place of the index `q` are its digit. -/
theorem dig_shift (q c : ℕ) : Nat.land (Nat.shiftRight c (11 + 4 * q)) 15 = dig q c := by
  rw [land_fifteen, show Nat.shiftRight c (11 + 4 * q) = c >>> (11 + 4 * q) from rfl,
    Nat.shiftRight_eq_div_pow, dig]

/-- The function `tagA` at the place of an index keeps the codes with the digit `t` and subtracts
`y`. -/
theorem tagA_eq (q t y : ℕ) (a : El) :
    tagA (11 + 4 * q) t y a = filE (fun c => dig q c = t) (fun c => c - y) a := by
  induction a with
  | nil => rfl
  | cons c p s ih =>
    have e : tagA (11 + 4 * q) t y (.cons c p s) = Bool.rec (motive := fun _ => El)
        (tagA (11 + 4 * q) t y s) (.cons (c - y) p (tagA (11 + 4 * q) t y s))
        (Nat.beq (Nat.land (Nat.shiftRight c (11 + 4 * q)) 15) t) := rfl
    rw [e, dig_shift, cif_beq, filE, ih]

/-- The function `tagM` at the place of an index keeps the codes with the digit `t` and changes them
by `c + x - y`. -/
theorem tagM_eq (q t x y : ℕ) (a : El) :
    tagM (11 + 4 * q) t x y a = filE (fun c => dig q c = t) (fun c => c + x - y) a := by
  induction a with
  | nil => rfl
  | cons c p s ih =>
    have e : tagM (11 + 4 * q) t x y (.cons c p s) = Bool.rec (motive := fun _ => El)
        (tagM (11 + 4 * q) t x y s) (.cons (c + x - y) p (tagM (11 + 4 * q) t x y s))
        (Nat.beq (Nat.land (Nat.shiftRight c (11 + 4 * q)) 15) t) := rfl
    rw [e, dig_shift, cif_beq, filE, ih]

/-- The function `hasE` keeps the codes with the bit `i` and changes them by `c + x - y`. -/
theorem hasE_eq (i x y : ℕ) (a : El) :
    hasE i x y a = filE (fun c => c.testBit i = true) (fun c => c + x - y) a := by
  induction a with
  | nil => rfl
  | cons c p s ih =>
    have e : hasE i x y (.cons c p s) = Bool.rec (motive := fun _ => El)
        (hasE i x y s) (.cons (c + x - y) p (hasE i x y s)) (Nat.beq (bit c i) 1) := rfl
    have h : bit c i = (c.testBit i).toNat := and_one_eq c i
    rw [e, h, cif_beq, filE, ih]
    simp only [toNat_one]

/-- The function `valE` hands the state itself to its argument. -/
theorem valE_eq {α : Type} (e : El) (f : El → α) : valE e f = f e := by
  induction e generalizing f with
  | nil => rfl
  | cons s p t ih =>
    have e : valE (.cons s p t) f = valE t fun t => f (.cons s p t) := rfl
    rw [e, ih]

/-! ### The product with an open index -/

/-- The list without the index `r` has the entries with the other indices. -/
theorem list_without (op : Comp) (r : ℕ) :
    (without op r).list = op.list.filter (fun e => e.1 ≠ r) := by
  induction op with
  | nil => rfl
  | cons s n t ih =>
    have e : without (.cons s n t) r = Bool.rec (motive := fun _ => Comp)
        (.cons s n (without t r)) (without t r) (Nat.beq s r) := rfl
    rw [e, cif_beq, Comp.list, List.filter_cons]
    by_cases h : s = r
    · rw [ite_eq_left h, ih, ite_eq_right (by simp [h])]
    · rw [ite_eq_right h, Comp.list, ih, ite_eq_left (by simp [h])]

/-- Removing the index `r` from a list of the indices `O` gives a list of the indices of `O` without
`r`. -/
theorem Lists.without {op : Comp} (h : Lists op O) (r : ℕ) : Lists (without op r) (O.erase r) where
  nodup := by
    rw [list_without]
    exact h.nodup.sublist (List.filter_sublist.map _)
  mem q := by
    rw [mem_erase, h.mem, list_without, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨h1, e, he, rfl⟩
      exact ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true h1⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨h1, h2⟩ := List.mem_filter.mp he
      exact ⟨of_decide_eq_true h2, e, h1, rfl⟩
  lt q hq := h.lt q (mem_of_mem_erase hq)

/-- The function `basis` gives the generators, with the scalar products `x`. -/
def Basis (M : ℕ) (basis : ℕ → V) (x : ℕ → ℕ → Lau M) : Prop :=
  ∀ i < 5, ∃ d, basis i = .mk (compOf [(i, 1)]) d ∧ OkDots d ∧ ∀ j < 5, dotsV M d j = x i j

/-- The product with a vector depends only on the scalar products with the five generators. -/
theorem vecT_congr {C : Type*} [CommRing C] (s : Bool) (v : List (ℕ × ℤ)) {x y : ℕ → C}
    (h : ∀ j < 5, x j = y j) : vecT s v x = vecT s v y := by
  funext c
  rw [vecT, vecT, sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]]

/-- The codes whose blade contains the index `q`, with their coefficients in the sum. -/
def dimE (M W s g q : ℕ) (a : El) : El :=
  El.rec (motive := fun _ => El) .nil (fun c p _ ih =>
    Bool.rec (motive := fun _ => El) ih
      (.cons (Nat.sub c (two (5 + q))) (sdim M W (Nat.land (Nat.shiftRight
        (row parityTable (5 + q + 11 * s)) (bl c)) 1) (Nat.pred (gradeK gradeList c)) p) ih)
      (Nat.beq (Nat.land (Nat.shiftRight (Nat.land (row gradeTable (Nat.succ g))
        (row bitTable (5 + q + 11))) (bl c)) 1) 1)) a

/-- On a state with a first entry, the part for the blade keeps this entry if its blade contains
the index `q` and has at most `g + 1` factors. It removes the index from the code and
multiplies the polynomial by a sign and by the dimension minus the number of the other
factors. -/
theorem dimE_cons {s g q : ℕ} (hs : s < 2) (hg : g < 15) (hq : q < 6) (W c : ℕ) (p : Pol) (t : El) :
    dimE M W s g q (.cons c p t) = if c.testBit (5 + q) = true ∧ grade c ≤ g + 1 then
      .cons (c - 2 ^ (5 + q)) (sdim M W (pas (s == 1) c (5 + q) % 2) (grade c - 1) p)
        (dimE M W s g q t) else dimE M W s g q t := by
  have e : dimE M W s g q (.cons c p t) = Bool.rec (motive := fun _ => El) (dimE M W s g q t)
      (.cons (c - two (5 + q)) (sdim M W (Nat.land (Nat.shiftRight
        (row parityTable (5 + q + 11 * s)) (bl c)) 1) (gradeK gradeList c - 1) p)
          (dimE M W s g q t))
      (Nat.beq (Nat.land (Nat.shiftRight (Nat.land (row gradeTable (g + 1))
        (row bitTable (5 + q + 11 * 1))) (bl c)) 1) 1) := rfl
  have h2 : two (5 + q) = 2 ^ (5 + q) := Nat.one_shiftLeft _
  rw [e, ok_eq (by omega) (by omega) (by omega), parity_eq (by omega) hs, gradeK_eq, h2]
  simp only [toNat_one]
  split_ifs with h
  · rw [decide_eq_true h]
  · rw [decide_eq_false h]

/-- The product with an open index is the sum of three parts: the codes with the tag of a generator,
the codes with a pair of tags, and the codes whose blade contains the index. -/
theorem closem_eq (W : ℕ) (basis : ℕ → V) (s g q : ℕ) (op : Comp) :
    closem M W bitTable gradeTable parityTable gradeList basis s g q op a = mergeE (mergeE
      (sum5 fun i => vecm M bitTable gradeTable parityTable s g (basis i) op
        (filE (fun c => dig q c = i + 1) (fun c => c - (i + 1) * 2 ^ (11 + 4 * q)) a))
      (sumC (fun r _ => openm M bitTable gradeTable parityTable s g r (without op r)
        (filE (fun c => dig q c = 8 + r) (fun c => c - ((8 + r) * 2 ^ (11 + 4 * q) +
          (8 + q) * 2 ^ (11 + 4 * r))) a)) op)) (dimE M W s g q a) := by
  have e : closem M W bitTable gradeTable parityTable gradeList basis s g q op a = mergeE (mergeE
      (sum5 fun i => valE (tagA (11 + 4 * q) (i + 1) (Nat.shiftLeft (i + 1) (11 + 4 * q))
          a) fun e =>
        vecm M bitTable gradeTable parityTable s g (basis i) op e)
      (sumC (fun r _ => valE (tagA (11 + 4 * q) (8 + r) (Nat.shiftLeft (8 + r) (11 + 4 * q) +
        Nat.shiftLeft (8 + q) (11 + 4 * r)) a) fun e =>
          openm M bitTable gradeTable parityTable s g r (without op r) e) op))
      (dimE M W s g q a) := rfl
  rw [e]
  simp only [valE_eq, tagA_eq, shift_eq]

/-- The formal product with an open index, in the three parts of the program. -/
theorem closeT_eq {C : Type*} [CommRing C] (dim : C) (x : ℕ → ℕ → C) (s : Bool) {q : ℕ} (hq : q < 6)
    (h0 : q ∈ O) {c : ℕ} (hc : Good O c) : closeT dim x s q c =
      ∑ i ∈ range 5, (if dig q c = i + 1 then
        vecT s [(i, 1)] (x i) (c - (i + 1) * 2 ^ (11 + 4 * q)) else 0) +
      ∑ r ∈ O.erase q, (if dig q c = 8 + r then
        openT s r (c - ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r))) else 0) +
      (if c.testBit (5 + q) = true then .single (c - 2 ^ (5 + q))
        ((-1) ^ pas s c (5 + q) * (dim - (grade c - 1 : ℕ))) else 0) := by
  obtain ⟨b, t, hf, rfl⟩ := hc
  rw [closeT]
  have hb := testBit_enc (j := 5 + q) hf.lt (t := t) (by omega)
  have hd := dig_enc hf.lt hf.dig_lt hq
  rcases hf.cases hq h0 with ⟨h1, h2⟩ | ⟨h1, ⟨i, hi, h2⟩ | ⟨r, hr, hrq, hrO, h2, h3⟩⟩
  · rw [hb, h1, ite_eq_left rfl, ite_eq_left rfl, hd, h2,
      sum_eq_zero fun i _ => ite_eq_right (Nat.succ_ne_zero i).symm,
      sum_eq_zero fun r _ => ite_eq_right (by omega), zero_add, zero_add]
  · rw [hb, h1, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hd, h2,
      ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (by omega : i + 1 ≤ 5), add_zero,
      sum_eq_zero (s := O.erase q) fun r _ => ite_eq_right (by omega), add_zero,
      sum_eq_single_of_mem i (mem_range.mpr hi) fun j _ hj => ite_eq_right (by omega),
      ite_eq_left rfl, Nat.add_sub_cancel]
  · rw [hb, h1, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hd, h2,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
      sum_eq_zero (s := range 5) fun j hj => ite_eq_right (by have := mem_range.mp hj; omega),
      zero_add, sum_eq_single_of_mem r (mem_erase.mpr ⟨hrq, hrO⟩) fun j _ hj =>
        ite_eq_right (by omega), ite_eq_left rfl, Nat.add_sub_cancel_left]

/-- A tag of a generator is removed. -/
theorem _root_.QED.FourLoop.LineTrace.Good.closeGen {c q i : ℕ} (h : Good O c) (hq : q < 6)
    (hi : i < 5) (hd : dig q c = i + 1) :
    Good (O.erase q) (c - (i + 1) * 2 ^ (11 + 4 * q)) := by
  obtain ⟨b, t, hf, rfl⟩ := h
  rw [dig_enc hf.lt hf.dig_lt hq] at hd
  have h5 : enc b t = enc b (Function.update t q 0) + (i + 1) * 2 ^ (11 + 4 * q) := by
    rw [← enc_update hq (Function.update_self q 0 t), Function.update_idem, ← hd,
      Function.update_eq_self]
  rw [h5, Nat.add_sub_cancel]
  exact (hf.close_gen hq hi hd).good

/-- The tags of a pair are removed. -/
theorem _root_.QED.FourLoop.LineTrace.Good.closePair {c q r : ℕ} (h : Good O c) (hq : q < 6)
    (h0 : q ∈ O) (hr : r ∈ O.erase q) (hd : dig q c = 8 + r) :
    Good ((O.erase q).erase r) (c - ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r))) := by
  obtain ⟨b, t, hf, rfl⟩ := h
  rw [dig_enc hf.lt hf.dig_lt hq] at hd
  rcases hf.cases hq h0 with ⟨_, h2⟩ | ⟨_, ⟨i, hi, h2⟩ | ⟨r', hr6, hrq, _, h2, h3⟩⟩
  · omega
  · omega
  obtain rfl : r' = r := by omega
  have h9 : Function.update (Function.update t q 0) r' 0 q = 0 := by
    rw [Function.update_of_ne hrq.symm, Function.update_self]
  have h10 : t = Function.update (Function.update (Function.update (Function.update t q 0) r' 0) q
      (8 + r')) r' (8 + q) := by
    funext p
    by_cases e1 : p = r'
    · rw [e1, Function.update_self, h3]
    · by_cases e2 : p = q
      · rw [e2, Function.update_of_ne hrq.symm, Function.update_self, h2]
      · simp only [Function.update_of_ne e1, Function.update_of_ne e2]
  have h11 : Function.update (Function.update (Function.update t q 0) r' 0) q (8 + r') r' = 0 := by
    rw [Function.update_of_ne hrq, Function.update_self]
  have h5 : enc b t = enc b (Function.update (Function.update t q 0) r' 0) +
      ((8 + r') * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r')) := by
    conv_lhs => rw [h10]
    rw [enc_update hr6 h11, enc_update hq h9, add_assoc]
  rw [h5, Nat.add_sub_cancel]
  exact (hf.close_pair hq hr6 hd).good

/-- An index of the blade is removed. -/
theorem _root_.QED.FourLoop.LineTrace.Good.closeBit {c q : ℕ} (h : Good O c) (hq : q < 6)
    (hc : c.testBit (5 + q) = true) :
    Good (O.erase q) (c - 2 ^ (5 + q)) ∧ grade (c - 2 ^ (5 + q)) + 1 = grade c := by
  obtain ⟨b, t, hf, rfl⟩ := h
  rw [testBit_enc hf.lt (by omega)] at hc
  have h1 := hf.close_bit hq hc
  rw [← enc_sub (two_pow_le hc)]
  exact ⟨h1.good, by rw [grade_enc h1.lt, grade_enc hf.lt, grade_sub (by omega) hc]⟩

/-- The sign with the exponent `n` modulo `2` is the sign with the exponent `n`. -/
theorem neg_pow_mod (n : ℕ) : (-1 : Lau M) ^ (n % 2) = (-1) ^ n :=
  (neg_one_pow_eq_pow_mod_two n).symm

/-- The value of the part for the blade is the contraction of the index with the factor of the
dimension, restricted to at most `g` factors. -/
theorem staV_dimE {s g q : ℕ} (hs : s < 2) (hg : g < 15) (hq : q < 6) (W : ℕ)
    (ha : OkE O (· ≤ M) l a) : staV M (dimE M W s g q a) = cutS g (lift (fun c =>
      if c.testBit (5 + q) = true then .single (c - 2 ^ (5 + q))
        ((-1) ^ pas (s == 1) c (5 + q) * (dimV M W - (grade c - 1 : ℕ))) else 0) (staV M a)) := by
  induction a with
  | nil =>
    rw [staV, map_zero, map_zero]
    rfl
  | cons c p t ih =>
    obtain ⟨hc, hp, ht⟩ := ha
    rw [dimE_cons hs hg hq, staV, map_add, map_add, ← ih ht, lift_single]
    by_cases h : c.testBit (5 + q) = true
    · have h1 := (hc.closeBit hq h).2
      rw [ite_eq_left h, Finsupp.smul_single, cutS_single, smul_eq_mul]
      by_cases h2 : grade c ≤ g + 1
      · rw [ite_eq_left ⟨h, h2⟩, ite_eq_left (by omega), staV,
          polV_sdim (Nat.mod_lt _ (by norm_num)) hp, neg_pow_mod, mul_comm]
      · rw [ite_eq_right fun e => h2 e.2, ite_eq_right (by omega), zero_add]
    · rw [ite_eq_right fun e => h e.1, ite_eq_right h, smul_zero, map_zero, zero_add]

/-- The part for the blade removes the index `q` from the open indices. -/
theorem okE_dimE {s g q : ℕ} (hs : s < 2) (hg : g < 15) (hq : q < 6) (W : ℕ)
    (ha : OkE O (· ≤ M) l a) : OkE (O.erase q) (fun _ => True) l (dimE M W s g q a) := by
  induction a with
  | nil => trivial
  | cons c p t ih =>
    rw [dimE_cons hs hg hq]
    split_ifs with h
    · exact ⟨(ha.1.closeBit hq h.1).1, okP_sdim (fun _ => trivial) _ _ _ ha.2.1, ih ha.2.2⟩
    · exact ih ha.2.2

/-- The list with the generator `i` once is a unit vector. -/
theorem unit_one {i : ℕ} (hi : i < 5) : UnitVec [(i, 1)] := fun e he => by
  obtain rfl := List.mem_singleton.mp he
  exact ⟨hi, .inl rfl⟩

variable {W : ℕ} {basis : ℕ → V} {x : ℕ → ℕ → Lau M}

/-- **The product with the matrix of an open index, summed over the index.** -/
theorem staV_closem (hb : Basis M basis x) {s g q : ℕ} (hs : s < 2) (hg : g < 15) (hq : q < 6)
    (h0 : q ∈ O) {op : Comp} (hop : Lists op (O.erase q)) (ha : OkE O (· ≤ M) l a) :
    staV M (closem M W bitTable gradeTable parityTable gradeList basis s g q op a) =
      cutS g (lift (closeT (dimV M W) x (s == 1) q) (staV M a)) := by
  rw [closem_eq, staV_mergeE, staV_mergeE, lift_congr ha.mem fun c hc => closeT_eq _ _ _ hq h0 hc,
    lift_add, lift_add, map_add, map_add, lift_sum, lift_sum, cut_sum, cut_sum, staV_sum5,
    staV_sumC,
    staV_dimE hs hg hq W ha]
  congr 1
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    obtain ⟨d, h1, h2, h3⟩ := hb i hi
    rw [h1, staV_vecm hs hg (unit_one hi) h2 hop
      (okE_filE (fun c hc hd => hc.closeGen hq hi hd) ha), staV_filE, lift_lift,
      vecT_congr _ _ h3]
    congr 3
    funext c
    split_ifs
    · rw [lift_single, one_smul]
    · rw [map_zero]
  · rw [← hop.sum fun r => cutS g (lift (fun c => if dig q c = 8 + r then
      openT (s == 1) r (c - ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r))) else 0)
        (staV M a))]
    refine congrArg _ (List.map_congr_left fun e he => ?_)
    have hr : e.1 ∈ O.erase q := (hop.mem e.1).mpr (List.mem_map_of_mem he)
    rw [staV_openm hs hg (hop.lt _ hr) (notMem_erase _ _) (hop.without _)
      (okE_filE (fun c hc hd => hc.closePair hq h0 hr hd) ha), staV_filE, lift_lift]
    congr 3
    funext c
    split_ifs
    · rw [lift_single, one_smul]
    · rw [map_zero]

/-- The product with an open index, summed, removes this index from the open indices. -/
theorem okE_closem (hb : Basis M basis x) {s g q : ℕ} (hs : s < 2) (hg : g < 15) (hq : q < 6)
    (h0 : q ∈ O) {op : Comp} (hop : Lists op (O.erase q)) (ha : OkE O (· ≤ M) l a) :
    OkE (O.erase q) (fun _ => True) l
      (closem M W bitTable gradeTable parityTable gradeList basis s g q op a) := by
  rw [closem_eq]
  refine okE_mergeE (fun _ => trivial) (okE_mergeE (fun _ => trivial)
    (okE_sum5 (fun _ => trivial) fun i hi => ?_) (okE_sumC (fun _ => trivial) fun e he => ?_))
    (okE_dimE hs hg hq W ha)
  · obtain ⟨d, h1, h2, _⟩ := hb i hi
    rw [h1]
    exact okE_vecm hs hg (unit_one hi) h2 hop (okE_filE (fun c hc hd => hc.closeGen hq hi hd) ha)
  · have hr : e.1 ∈ O.erase q := (hop.mem e.1).mpr (List.mem_map_of_mem he)
    have h1 := okE_openm hs hg (hop.lt _ hr) (notMem_erase _ _) (hop.without e.1)
      (okE_filE (fun c hc hd => hc.closePair hq h0 hr hd) ha)
    rwa [insert_erase hr] at h1

/-! ### Factors -/

/-- On a state with a first entry, the sum around keeps this entry, multiplied with a sign and with
the dimension minus twice the number of factors, if it has at most `g` factors. -/
theorem diag_cons (g c : ℕ) (p : Pol) (t : El) : diag M W gradeList g (.cons c p t) =
    if grade c ≤ g then .cons c (sdim M W (grade c % 2) (2 * grade c) p) (diag M W gradeList g t)
      else diag M W gradeList g t := by
  have e : diag M W gradeList g (.cons c p t) = Bool.rec (motive := fun _ => El)
      (diag M W gradeList g t) (.cons c (sdim M W (Nat.land (gradeK gradeList c) 1)
        (2 * gradeK gradeList c) p) (diag M W gradeList g t))
      (Nat.ble (gradeK gradeList c) g) := rfl
  rw [e, gradeK_eq, cif_ble, show Nat.land (grade c) 1 = grade c % 2 from Nat.and_one_is_mod _]

/-- The sum over an index around the state. -/
theorem staV_diag (g : ℕ) (ha : OkE O (· ≤ M) l a) : staV M (diag M W gradeList g a) =
    cutS g (lift (aroundT (dimV M W)) (staV M a)) := by
  induction a with
  | nil =>
    rw [staV, map_zero, map_zero]
    rfl
  | cons c p t ih =>
    obtain ⟨_, hp, ht⟩ := ha
    rw [diag_cons, staV, map_add, map_add, ← ih ht, lift_single, aroundT, Finsupp.smul_single,
      cutS_single, smul_eq_mul]
    split_ifs
    · rw [staV, polV_sdim (Nat.mod_lt _ (by norm_num)) hp, neg_pow_mod, mul_comm (polV M p)]
    · rw [zero_add]

/-- The sum around a state keeps the open indices. -/
theorem okE_diag (g : ℕ) (ha : OkE O (· ≤ M) l a) :
    OkE O (fun _ => True) l (diag M W gradeList g a) := by
  induction a with
  | nil => trivial
  | cons c p t ih =>
    rw [diag_cons]
    split_ifs
    · exact ⟨ha.1, okP_sdim (fun _ => trivial) _ _ _ ha.2.1, ih ha.2.2⟩
    · exact ih ha.2.2

/-- The function `cutG` keeps the codes with at most `g` factors. -/
theorem cutG_eq {g : ℕ} (hg : g < 16) (a : El) :
    cutG gradeTable g a = filE (fun c => grade c ≤ g) (fun c => c) a := by
  induction a with
  | nil => rfl
  | cons c p t ih =>
    have e : cutG gradeTable g (.cons c p t) = Bool.rec (motive := fun _ => El)
        (cutG gradeTable g t) (.cons c p (cutG gradeTable g t))
        (Nat.beq (Nat.land (Nat.shiftRight (row gradeTable g) (bl c)) 1) 1) := rfl
    rw [e, grade_eq hg, ih, filE]
    split_ifs with h
    · rw [decide_eq_true h]
    · rw [decide_eq_false h]

/-- The value of `cutG` is the restriction of the value to at most `g` factors. -/
theorem staV_cutG {g : ℕ} (hg : g < 16) (a : El) :
    staV M (cutG gradeTable g a) = cutS g (staV M a) := by
  rw [cutG_eq hg, staV_filE, cutS_eq]

/-- The function `cutG` keeps the conditions on codes, keys and numbers. -/
theorem okE_cutG {q : ℕ → Prop} {g : ℕ} (hg : g < 16) (ha : OkE O q l a) :
    OkE O q l (cutG gradeTable g a) := by
  rw [cutG_eq hg]
  exact okE_filE (fun _ hc _ => hc) ha

/-- If `f` multiplies the value of every polynomial by `d`, then applying it to all coefficients
multiplies the value of the state by `d`. -/
theorem staV_mapE {f : Pol → Pol} {d : Lau M}
    (h : ∀ p, OkP (· ≤ M) l p → polV M (f p) = d * polV M p) (ha : OkE O (· ≤ M) l a) :
    staV M (mapE f a) = d • staV M a := by
  induction a with
  | nil => exact (smul_zero _).symm
  | cons c p t ih =>
    have e : mapE f (.cons c p t) = .cons c (f p) (mapE f t) := rfl
    rw [e, staV, staV, ih ha.2.2, h p ha.2.1, smul_add, Finsupp.smul_single, smul_eq_mul]

/-- Applying `f` to all coefficients keeps the codes, and the polynomials satisfy what `f` gives. -/
theorem okE_mapE {q : ℕ → Prop} {l' : ℕ} {f : Pol → Pol}
    (h : ∀ p, OkP (· ≤ M) l p → OkP q l' (f p)) (ha : OkE O (· ≤ M) l a) :
    OkE O q l' (mapE f a) := by
  induction a with
  | nil => trivial
  | cons c p t ih => exact ⟨ha.1, h p ha.2.1, ih ha.2.2⟩

/-- The product with a number applies the product `smulF` to all coefficients. -/
theorem lin_eq (n c h : ℕ) (a : El) : lin M n c h a = mapE (smulF M n 0 c h) a := by
  have e : lin M n c h a = smulK M n 0 c h fun f => mapE f a := rfl
  rw [e, smulK_eq]

/-- The product with a number. -/
theorem staV_lin {n : ℕ} (hn : n < 2) (c h : ℕ) (ha : OkE O (· ≤ M) l a) :
    staV M (lin M n c h a) = termV M n 0 c h • staV M a := by
  rw [lin_eq]
  exact staV_mapE (fun p hp => polV_smulF hn hp) ha

/-- The product with a number keeps the open indices. -/
theorem okE_lin (n c h : ℕ) (ha : OkE O (· ≤ M) l a) :
    OkE O (fun _ => True) l (lin M n c h a) := by
  rw [lin_eq]
  exact okE_mapE (fun p hp => okP_smulF (fun _ => trivial) _ _ _ _ hp) ha

/-- The key `k` is subtracted. -/
def subF (M k h : ℕ) : Pol → Pol
  | .nil => .nil
  | .cons k' x t => .cons (k' - k) (scF M 0 1 h x) (subF M k h t)

/-- The function `subk` applies `subF` to all coefficients. -/
theorem subk_eq (k h : ℕ) (a : El) : subk M k h a = mapE (subF M k h) a := by
  have e : subk M k h a = scK M 0 1 h fun g => mapE (fun p => Pol.rec (motive := fun _ => Pol) .nil
    (fun k' x _ ih => .cons (k' - k) (g x) ih) p) a := rfl
  rw [e, scK_eq]
  congr 1
  funext p
  induction p with
  | nil => rfl
  | cons k' x t ih => rw [subF, ← ih]

/-- The inverse of a label with the key `k`. -/
def invV (M k h : ℕ) : Lau M := .single (-(k : ℤ)) (2 ^ h)

/-- The division by a label. -/
theorem staV_subk {k : ℕ} (h : ℕ) (hk : k ≤ l) (ha : OkE O (· ≤ M) l a) :
    staV M (subk M k h a) = invV M k h • staV M a := by
  rw [subk_eq]
  refine staV_mapE (fun p hp => ?_) ha
  induction p with
  | nil => exact (mul_zero _).symm
  | cons k' x t ih =>
    rw [subF, polV, polV, ih hp.2.2, mul_add, invV, AddMonoidAlgebra.single_mul_single,
      scF_val (by norm_num) hp.2.1, Nat.cast_sub (hk.trans hp.1), pow_zero, one_mul, Nat.cast_one,
      one_mul, sub_eq_neg_add]

/-- The division by a label keeps the open indices and lowers the bound of the keys by `k`. -/
theorem okE_subk (k h : ℕ) (ha : OkE O (· ≤ M) l a) :
    OkE O (fun _ => True) (l - k) (subk M k h a) := by
  rw [subk_eq]
  refine okE_mapE (fun p hp => ?_) ha
  induction p with
  | nil => trivial
  | cons k' x t ih => exact ⟨Nat.sub_le_sub_right hp.1 k, trivial, ih hp.2.2⟩

/-! ### Another name -/

/-- Renaming an index is the sum of three parts: the codes whose blade contains the index, the codes
with the tag of a generator, and the codes with a pair of tags. -/
theorem ren_eq (p q : ℕ) (op : Comp) (a : El) : ren p q op a = mergeE (mergeE
    (filE (fun c => c.testBit (5 + p) = true) (fun c => c + 2 ^ (5 + q) - 2 ^ (5 + p)) a)
    (sum5 fun i => filE (fun c => dig p c = i + 1)
      (fun c => c + (i + 1) * 2 ^ (11 + 4 * q) - (i + 1) * 2 ^ (11 + 4 * p)) a))
    (sumC (fun r _ => filE (fun c => dig p c = 8 + r)
      (fun c => c + ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) -
        ((8 + r) * 2 ^ (11 + 4 * p) + (8 + p) * 2 ^ (11 + 4 * r))) a) op) := by
  have e : ren p q op a = mergeE (mergeE (hasE (5 + p) (two (5 + q)) (two (5 + p)) a)
    (sum5 fun i => tagM (11 + 4 * p) (i + 1) (Nat.shiftLeft (i + 1) (11 + 4 * q))
      (Nat.shiftLeft (i + 1) (11 + 4 * p)) a))
    (sumC (fun r _ => tagM (11 + 4 * p) (8 + r)
      (Nat.shiftLeft (8 + r) (11 + 4 * q) + Nat.shiftLeft (8 + q) (11 + 4 * r))
      (Nat.shiftLeft (8 + r) (11 + 4 * p) + Nat.shiftLeft (8 + p) (11 + 4 * r)) a) op) := rfl
  have h2 (i : ℕ) : two i = 2 ^ i := Nat.one_shiftLeft i
  rw [e]
  simp only [hasE_eq, tagM_eq, shift_eq, h2]

/-- The two names that are exchanged are below `6`. -/
theorem names_lt {p q : ℕ} (h : Names p q) : p < 6 ∧ q < 6 := by
  rcases h with h | h <;> omega

/-- The new code, in the three parts of the program. -/
theorem moveT_eq {C : Type*} [CommRing C] {p q : ℕ} (hpq : Names p q) (h0 : p ∈ O) {c : ℕ}
    (hc : Good O c) : (moveT p q c : State C) =
      (if c.testBit (5 + p) = true then .single (c + 2 ^ (5 + q) - 2 ^ (5 + p)) 1 else 0) +
      ∑ i ∈ range 5, (if dig p c = i + 1 then
        .single (c + (i + 1) * 2 ^ (11 + 4 * q) - (i + 1) * 2 ^ (11 + 4 * p)) 1 else 0) +
      ∑ r ∈ O.erase p, (if dig p c = 8 + r then
        .single (c + ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) -
        ((8 + r) * 2 ^ (11 + 4 * p) + (8 + p) * 2 ^ (11 + 4 * r))) 1 else 0) := by
  obtain ⟨b, t, hf, rfl⟩ := hc
  rw [moveT, moveC]
  have hp := (names_lt hpq).1
  have hb := testBit_enc (j := 5 + p) hf.lt (t := t) (by omega)
  have hd := dig_enc hf.lt hf.dig_lt hp
  rcases hf.cases hp h0 with ⟨h1, h2⟩ | ⟨h1, ⟨i, hi, h2⟩ | ⟨r, hr, hrq, hrO, h2, h3⟩⟩
  · rw [hb, h1, ite_eq_left rfl, ite_eq_left rfl, hd, h2,
      sum_eq_zero fun i _ => ite_eq_right (Nat.succ_ne_zero i).symm,
      sum_eq_zero fun r _ => ite_eq_right (by omega), add_zero, add_zero]
  · rw [hb, h1, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hd, h2,
      ite_eq_left (by omega : i + 1 ≤ 5), zero_add,
      sum_eq_zero (s := O.erase p) fun r _ => ite_eq_right (by omega), add_zero,
      sum_eq_single_of_mem i (mem_range.mpr hi) fun j _ hj => ite_eq_right (by omega),
      ite_eq_left rfl]
  · rw [hb, h1, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, hd, h2,
      ite_eq_right (by omega), zero_add,
      sum_eq_zero (s := range 5) fun j hj => ite_eq_right (by have := mem_range.mp hj; omega),
      zero_add, sum_eq_single_of_mem r (mem_erase.mpr ⟨hrq, hrO⟩) fun j _ hj =>
        ite_eq_right (by omega), ite_eq_left rfl, Nat.add_sub_cancel_left]

/-- **The new name.** -/
theorem staV_ren {p q : ℕ} (hpq : Names p q) (h0 : p ∈ O) {op : Comp} (hop : Lists op (O.erase p))
    {k : ℕ → Prop} (ha : OkE O k l a) :
    staV M (ren p q op a) = lift (moveT p q) (staV M a) := by
  rw [ren_eq, staV_mergeE, staV_mergeE, lift_congr ha.mem fun c hc => moveT_eq hpq h0 hc,
    lift_add, lift_add, lift_sum, lift_sum, staV_sum5, staV_sumC, staV_filE,
    ← hop.sum fun r => lift (fun c => if dig p c = 8 + r then
        .single (c + ((8 + r) * 2 ^ (11 + 4 * q) + (8 + q) * 2 ^ (11 + 4 * r)) -
        ((8 + r) * 2 ^ (11 + 4 * p) + (8 + p) * 2 ^ (11 + 4 * r))) 1 else 0) (staV M a)]
  simp only [staV_filE]

/-- Renaming the open index `p` to `q` puts `q` in the place of `p` among the open indices. -/
theorem okE_ren {p q : ℕ} (hpq : Names p q) (h0 : p ∈ O) (hq : q ∉ O) (op : Comp)
    {k : ℕ → Prop} (hk : ∀ c, k c) (ha : OkE O k l a) :
    OkE (insert q (O.erase p)) k l (ren p q op a) := by
  have key {c c' : ℕ} (hc : Good O c) (h : moveC p q c = c') :
      Good (insert q (O.erase p)) c' := by
    obtain ⟨b, t, hf, rfl⟩ := hc
    exact h ▸ hf.good_move hpq h0 hq
  have h5 (c : ℕ) (hc : Good O c) (h : dig p c ≠ 0) : c.testBit (5 + p) = false := by
    obtain ⟨b, t, hf, rfl⟩ := hc
    have hp := (names_lt hpq).1
    rw [testBit_enc hf.lt (by omega)]
    rw [dig_enc hf.lt hf.dig_lt hp] at h
    exact Bool.eq_false_of_not_eq_true fun e => h (hf.of_bit hp e).2
  rw [ren_eq]
  refine okE_mergeE hk (okE_mergeE hk (okE_filE (fun c hc h => key hc ?_) ha)
    (okE_sum5 hk fun i hi => okE_filE (fun c hc h => key hc ?_) ha))
    (okE_sumC hk fun e he => okE_filE (fun c hc h => key hc ?_) ha)
  · rw [moveC, ite_eq_left h]
  · rw [moveC, h5 c hc (by omega), ite_eq_right Bool.false_ne_true, h, ite_eq_left (by omega)]
  · rw [moveC, h5 c hc (by omega), ite_eq_right Bool.false_ne_true, h, ite_eq_right (by omega),
      Nat.add_sub_cancel_left]

/-! ### Reduced numbers -/

/-- The state with reduced numbers. -/
def normS (N M : ℕ) : El → El
  | .nil => .nil
  | .cons s p t => match normF N M p with
    | .nil => normS N M t
    | .cons k c r => .cons s (.cons k c r) (normS N M t)

/-- The function `normE` hands the state with reduced numbers to its argument. -/
theorem normE_eq {α : Type} (N : ℕ) (e : El) (f : El → α) : normE N M e f = f (normS N M e) := by
  induction e generalizing f with
  | nil => rfl
  | cons s p t ih =>
    have h : normE N M (.cons s p t) f = normP N M p fun p => Pol.rec (motive := fun _ => α)
        (normE N M t f) (fun k c r _ => normE N M t fun e => f (.cons s (.cons k c r) e)) p := rfl
    rw [h, normP_eq, normS]
    cases normF N M p with
    | nil => exact ih f
    | cons k c r => exact ih _

/-- Reducing the numbers does not change the value of a state. -/
theorem staV_normS {N : ℕ} (hM : M = 2 ^ N - 1) (a : El) : staV M (normS N M a) = staV M a := by
  induction a with
  | nil => rfl
  | cons s p t ih =>
    rw [normS, staV, ← polV_normF hM p]
    cases normF N M p with
    | nil => rw [ih, polV, Finsupp.single_zero, zero_add]
    | cons k c r => rw [staV, ih]

/-- Reducing the numbers keeps the codes and the keys, and the new numbers are at most `M`. -/
theorem okE_normS {q : ℕ → Prop} (hM : 0 < M) (N : ℕ) (ha : OkE O q l a) :
    OkE O (· ≤ M) l (normS N M a) := by
  induction a with
  | nil => trivial
  | cons s p t ih =>
    rw [normS]
    have h := okP_normF hM N ha.2.1
    cases h1 : normF N M p with
    | nil => exact ih ha.2.2
    | cons k c r =>
      rw [h1] at h
      exact ⟨ha.1, h, ih ha.2.2⟩

end

end QED.FourLoop.LineTrace.Kernel

end
