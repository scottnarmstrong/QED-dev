/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedTables
public import QED.FourLoop.LineTrace.PackedSteps
public import QED.FourLoop.LineTrace.Matrix

/-! # The sum over the jobs, without the tables

* `insT g i k`: the instruction `i` up to the grade `g` on the key `k`, as a sum over the eleven
  letters;
* `insT_jobs`: it is the signed sum over the jobs, if the lists of letters and digits in the program
  are right. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace (pas)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL DL Tab TL KN)

/-! ### The number of letters -/

theorem gradeP_mod (c : ℕ) : PackedTest.grade c = PackedTest.grade (c &&& 2047) := by
  change ((c &&& 2047) * 35185445863425 &&& 76861433640456465) % 15 =
    ((c &&& 2047 &&& 2047) * 35185445863425 &&& 76861433640456465) % 15
  rw [Nat.and_assoc, Nat.and_self]
theorem gradeP_sum : ∀ c < 2048, PackedTest.grade c = c % 2 + c / 2 % 2 + c / 4 % 2 + c / 8 % 2 +
    c / 16 % 2 + c / 32 % 2 +
    c / 64 % 2 + c / 128 % 2 + c / 256 % 2 + c / 512 % 2 + c / 1024 % 2 := by decide +kernel
/-- The number of letters of `c`. -/
theorem gradeP_low (c : ℕ) (h : c < 2048) : PackedTest.grade c = ∑ j ∈ range 11, if c.testBit j =
    true then 1 else 0 := by
  have h1 (j : ℕ) : (if c.testBit j = true then 1 else 0) = c / 2 ^ j % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ j) with h | h <;> rw [h] <;> rfl
  rw [gradeP_sum c h]
  simp only [h1, sum_range_succ, range_zero, sum_empty]
  norm_num

attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

theorem low_bit (c : ℕ) {j : ℕ} (hj : j < 11) : (c &&& 2047).testBit j = c.testBit j := by
  rw [Nat.testBit_and, show 2047 =
      2 ^ 11 - 1 by norm_num, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]
theorem low_lt (c : ℕ) : c &&& 2047 < 2048 := Nat.and_lt_two_pow (n := 11) c (by norm_num)
/-- The number of letters is that of LineTrace. -/
theorem gradeP (c : ℕ) : PackedTest.grade c = QED.FourLoop.LineTrace.grade c := by
  have h (n : ℕ) : ((List.range n).filter fun j => c.testBit j).length = ∑ j ∈ range n,
      if c.testBit j = true then 1 else 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, sum_range_succ]
      cases hb : c.testBit n <;> simp [hb]
  rw [gradeP_mod, gradeP_low _ (low_lt c), QED.FourLoop.LineTrace.grade,
      QED.FourLoop.LineTrace.bits, h]
  exact sum_congr rfl fun j hj => by rw [low_bit c (mem_range.mp hj)]

theorem others_lt (ls : NL) : PackedTest.others ls < 2 ^ 11 := by
  refine Nat.lt_succ_of_le (m := 2047) ?_
  induction ls with
  | nil => exact le_rfl
  | cons m tl ih => exact (Nat.sub_le _ _).trans ih
theorem mask_lt {ls : NL} {m : ℕ} (h : Falls (nlist ls) 11) (hm : m ∈ nlist ls) : PackedTest.mask m
    ls < 2 ^ 11 := by
  have h1 : (PackedTest.others ls).testBit m = false := by rw [others_spec le_rfl h]; simp [hm]
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  change (PackedTest.others ls + 1 <<< m).testBit j = _
  rw [Nat.one_shiftLeft, QED.FourLoop.LineTrace.testBit_add h1,
      ite_eq_right (by have := h.lt m hm; omega)]
  exact Nat.testBit_lt_two_pow ((others_lt ls).trans_le (Nat.pow_le_pow_right two_pos hj))

/-- The factor of an instruction beside that of its term: `d - (grade - 1)` for a closed letter in
the blade. -/
noncomputable def kfac (c : ℕ) : PackedTest.Ins → ℤ[X]
  | .cls q _ _ => if c.testBit (5 + q) = true then X + C (4 - ((PackedTest.grade c - 1 : ℕ) :
        ℤ)) else 1
  | _ => 1

/-! ### The instructions on a key -/

/-- The letter `m` goes and the key `key` comes. -/
noncomputable def cutK (g m key k : ℕ) : St :=
  if (k / 2 ^ PackedTest.E).testBit m = true ∧ PackedTest.grade (k / 2 ^ PackedTest.E) ≤ g + 1 then
    .single (k + key - 2 ^ (PackedTest.E + m)) ((-1) ^ pas false (k / 2 ^ PackedTest.E) m) else 0
/-- The letter `m` is new. -/
noncomputable def newK (g m k : ℕ) : St :=
  if (k / 2 ^ PackedTest.E).testBit m = false ∧ PackedTest.grade (k / 2 ^ PackedTest.E) + 1 ≤ g then
    .single (k + 2 ^ (PackedTest.E + m)) ((-1) ^ pas false (k / 2 ^ PackedTest.E) m) else 0
/-- The key itself. -/
noncomputable def oneK (g k : ℕ) : St := if PackedTest.grade (k / 2 ^ PackedTest.E) ≤
    g then .single k 1 else 0
/-- The product with the sum of the generators in `v`. -/
noncomputable def vecK (g : ℕ) (v : List ℕ) (k : ℕ) : St :=
  ∑ m ∈ range 11, ((v.map fun e => cutK g m (PackedTest.kv e m) k).sum + if m ∈ v then newK g m k
      else 0)
/-- The product with the matrix of the new index `q`. -/
noncomputable def opnK (g q k : ℕ) : St :=
  ∑ m ∈ range 11, (cutK g m (PackedTest.ko q m) k + if m = 5 + q then newK g m k else 0)
/-- The product with the matrix of the open index `q`, summed. -/
noncomputable def clsK (g q k : ℕ) : St :=
  if (k / 2 ^ PackedTest.E).testBit (5 + q) = true then
    if PackedTest.grade (k / 2 ^ PackedTest.E) ≤ g +
        1 then .single (k - 2 ^ (PackedTest.E + (5 + q)))
      ((X + C (4 - ((PackedTest.grade (k / 2 ^ PackedTest.E) - 1 : ℕ) : ℤ))) *
          (-1) ^ pas false (k / 2 ^ PackedTest.E) (5 + q)) else 0
  else if PackedTest.dig q (k / 2 ^ PackedTest.E) = 0 then 0
  else if PackedTest.dig q (k / 2 ^ PackedTest.E) ≤ 5 then
    vecK g [PackedTest.dig q (k / 2 ^ PackedTest.E) - 1]
        (k - PackedTest.rem q (PackedTest.dig q (k / 2 ^ PackedTest.E)) * 2 ^ PackedTest.E)
  else opnK g (PackedTest.dig q (k / 2 ^ PackedTest.E) - 8)
      (k - PackedTest.rem q (PackedTest.dig q (k / 2 ^ PackedTest.E)) * 2 ^ PackedTest.E)

/-- **An instruction on one key.** -/
noncomputable def insT (g : ℕ) (i : PackedTest.Ins) (k : ℕ) : St := match i with
  | .one => oneK g k
  | .vec v _ => oneK g k + vecK g (nlist v) k
  | .opn q _ => opnK g q k
  | .cls q _ _ => clsK g q k
  | .mon mask val dn up => if k / 2 ^ PackedTest.E &&& mask = val then .single (k - dn *
        2 ^ PackedTest.E + up) 1 else 0

/-! ### Signs -/

/-- The number of letters of `c` between `m` and `n`. -/
def cnt (c m n : ℕ) : ℕ := ∑ j ∈ range n, if m < j ∧ c.testBit j = true then 1 else 0

theorem pas_cnt {c m : ℕ} (hm : m < 11) : pas false c m = cnt c m 11 := by
  have h (k : ℕ) : ((List.range' (m + 1) k).filter fun j => c.testBit j).length =
      cnt c m (m + 1 + k) := by
    induction k with
    | zero =>
      rw [cnt, Nat.add_zero, List.range'_zero, List.filter_nil, List.length_nil]
      exact (sum_eq_zero fun j hj => ite_eq_right fun h => by have := mem_range.mp hj; omega).symm
    | succ k ih =>
      rw [List.range'_concat, List.filter_append, List.length_append, ih, cnt, cnt, ← Nat.add_assoc,
          sum_range_succ,
        Nat.one_mul]
      congr 1
      cases hb : c.testBit (m + 1 + k) with
      | true => rw [ite_eq_left ⟨by omega, rfl⟩]; simp [hb]
      | false => rw [ite_eq_right fun h => Bool.false_ne_true h.2]; simp [hb]
  have h1 := h (10 - m)
  rw [show m + 1 + (10 - m) = 11 by omega] at h1
  exact h1

theorem own_sign {q : ℕ} (hq : q < 6) (c : ℕ) :
    sgn (decide (PackedTest.grade ((c &&& 2047) >>> (6 + q)) % 2 = 0)) =
        (-1) ^ pas false c (5 + q) := by
  have h1 : pas false c (5 + q) = PackedTest.grade ((c &&& 2047) >>> (6 + q)) := by
    have hc := low_lt c
    have h2 (j : ℕ) (hj : 11 ≤ j) : (c &&& 2047).testBit j = false :=
      Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right two_pos hj : 2 ^ 11 ≤ 2 ^ j))
    have h3 : ∑ j ∈ range (6 + q), (if 5 + q < j ∧ c.testBit j = true then 1 else 0) = 0 :=
      sum_eq_zero fun j hj => ite_eq_right fun h => by have := mem_range.mp hj; omega
    have h4 : ∑ j ∈ range (6 + q), (if (c &&& 2047).testBit (6 + q + (5 - q + j)) =
        true then 1 else 0) = 0 :=
      sum_eq_zero fun j _ => by rw [h2 _ (by omega)]; rfl
    rw [pas_cnt (by omega), gradeP_low _ ((Nat.shiftRight_le _ _).trans_lt hc), cnt,
      show 11 = (6 + q) + (5 - q) by omega, sum_range_add, h3, zero_add,
      show range (6 + q + (5 - q)) = range ((5 - q) + (6 + q)) by rw [Nat.add_comm], sum_range_add]
    simp only [Nat.testBit_shiftRight]
    rw [h4, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [low_bit c (by have := mem_range.mp hj; omega)]
    exact if_congr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩ rfl rfl
  rw [h1]
  generalize PackedTest.grade _ = n
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, decide_eq_true (Nat.even_iff.mp h), sgn, ite_eq_left rfl]
  · rw [h.neg_one_pow, decide_eq_false (by rw [Nat.odd_iff.mp h]; norm_num), sgn,
        ite_eq_right Bool.false_ne_true]

theorem cnt_step {c m m0 n : ℕ} (hm : m < m0) (h0 : m0 < n) (h : ∀ j, m0 < j → j < n → c.testBit j =
    false) :
    cnt c m n = cnt c m m0 + if c.testBit m0 = true then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h0
  rw [cnt, cnt, show m0 + k + 1 = (m0 + 1) + k by omega, sum_range_add, sum_range_succ,
    sum_eq_zero (s := range k) fun j hj => ite_eq_right fun h' => ?_, add_zero]
  · congr 1
    exact if_congr ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩ rfl rfl
  · have := h (m0 + 1 + j) (by omega) (by have := mem_range.mp hj; omega)
    exact Bool.false_ne_true (this.symm.trans h'.2)

/-! ### Sums over jobs -/

/-- The signed sum of the jobs, at keys above `e`. -/
noncomputable def jsum (J : List Job) (e : ℕ) : St :=
    (J.map fun j => Finsupp.single (e + j.2) (sgn j.1)).sum
theorem jsum_nil (e : ℕ) : jsum [] e = 0 := rfl
theorem jsum_cons (j : Job) (J : List Job) (e : ℕ) : jsum (j :: J) e = .single (e + j.2) (sgn j.1) +
    jsum J e := by
  rw [jsum, List.map_cons, List.sum_cons]; rfl

/-- The changes of a list, with the sign plus. -/
noncomputable def dsum (a e : ℕ) : DL → St
  | .nil => 0
  | .up d tl => .single (e + (a + d / 2 ^ PackedTest.V)) 1 + dsum a e tl
  | .dn d tl => .single (e + (a - d / 2 ^ PackedTest.V)) 1 + dsum a e tl

theorem cjobs_sum (a e : ℕ) (b : Bool) (l : DL) (J : List Job) : jsum (cjobs a b l J) e =
    sgn b • dsum a e l + jsum J e := by
  induction l generalizing J with
  | nil => rw [cjobs, dsum, smul_zero, zero_add]
  | up d tl ih => rw [cjobs, ih, jsum_cons, dsum, smul_add, Finsupp.smul_single, smul_eq_mul,
        mul_one]; abel
  | dn d tl ih => rw [cjobs, ih, jsum_cons, dsum, smul_add, Finsupp.smul_single, smul_eq_mul,
        mul_one]; abel

/-- A table from two functions. -/
def mkTab (cu nw : ℕ → DL) : List ℕ → Tab
  | [] => .nil
  | m :: tl => .cons (1 <<< m) (cu m) (nw m) (mkTab cu nw tl)

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-- An alternating sum over the letters below `n`, if `m0` is the last one that counts. -/
theorem alt_sum {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {c m0 n : ℕ} (hm0 : m0 < n)
    (h0 : ∀ j, m0 < j → j < n → c.testBit j = false) (G : ℕ → M) (hG : ∀ j, m0 < j → j < n → G j =
        0) :
    ∑ m ∈ range n, ((-1) ^ cnt c m n : A) • G m =
      (if c.testBit m0 = true then -1 else 1 : A) • ∑ m ∈ range m0, ((-1) ^ cnt c m m0 : A) • G m +
          G m0 := by
  have hc0 : cnt c m0 n = 0 := sum_eq_zero fun j hj => ite_eq_right fun h' =>
    Bool.false_ne_true ((h0 j h'.1 (mem_range.mp hj)).symm.trans h'.2)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm0
  have hz : ∑ j ∈ range k, ((-1) ^ cnt c (m0 + 1 + j) (m0 + k + 1) : A) • G (m0 + 1 + j) = 0 :=
    sum_eq_zero fun j hj => by
      rw [hG (m0 + 1 + j) (by omega) (by have := mem_range.mp hj; omega), smul_zero]
  rw [show range (m0 + k + 1) = range ((m0 + 1) + k)
      by congr 1; omega, sum_range_add, sum_range_succ, hz, add_zero, hc0,
    pow_zero, one_smul, smul_sum]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [cnt_step (mem_range.mp hm) hm0 h0, smul_smul]
  congr 1
  split_ifs
  · rw [pow_succ, mul_comm]
  · rw [add_zero, one_mul]

/-- What a table gives for one letter. -/
noncomputable def letter (a c e : ℕ) (nw : Bool) (cu nn : ℕ → DL) (m : ℕ) : St :=
  if c.testBit m = true then dsum a e (cu m) else if nw = true then dsum a e (nn m) else 0

/-- **The sum of a table is a sum over all letters.** -/
theorem sjobs_sum {a c e : ℕ} {nw : Bool} {cu nn : ℕ → DL} {ls : List ℕ} {n : ℕ} (hl : Falls ls n)
    (h : ∀ m < n, m ∉ ls → c.testBit m = false ∧ nn m = .nil) (b : Bool) (J : List Job) :
    jsum (sjobs a c nw (mkTab cu nn ls) b J) e =
      sgn b • ∑ m ∈ range n, ((-1) ^ cnt c m n : ℤ[X]) • letter a c e nw cu nn m + jsum J e := by
  have hz {m : ℕ} (h : c.testBit m = false ∧ nn m = .nil) : letter a c e nw cu nn m = 0 := by
    rw [letter, h.1, h.2, ite_eq_right Bool.false_ne_true, dsum, ite_self]
  induction ls generalizing n b J with
  | nil =>
    rw [mkTab, sjobs, sum_eq_zero fun m hm => ?_, smul_zero, zero_add]
    rw [hz (h m (mem_range.mp hm) List.not_mem_nil), smul_zero]
  | cons m0 tl ih =>
    obtain ⟨hm0, hl⟩ := hl
    have h0 (j : ℕ) (h1 : m0 < j) (h2 : j < n) : c.testBit j = false ∧ nn j = .nil :=
      h j h2 fun hj => by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact lt_irrefl _ h1
        · exact lt_asymm h1 (hl.lt j hj)
    have ih := @ih m0 hl fun m hm hn => h m (hm.trans hm0) fun hj => by
      rcases List.mem_cons.mp hj with rfl | hj
      · exact lt_irrefl _ hm
      · exact hn hj
    have hbit : (c &&& 1 <<< m0 = 0) ↔ ¬ c.testBit m0 = true := by rw [← land_bit, not_not]
    rw [alt_sum hm0 (fun j h1 h2 => (h0 j h1 h2).1) _ fun j h1 h2 => hz (h0 j h1 h2), mkTab, sjobs,
        letter]
    by_cases hb : c.testBit m0 = true
    · rw [ite_eq_right (fun h => hbit.mp h hb), ih, cjobs_sum, sgn_not, ite_eq_left hb,
          ite_eq_left hb, smul_add, neg_smul,
        neg_smul, one_smul, smul_neg, add_assoc]
    · rw [ite_eq_left (hbit.mpr hb), ih, ite_eq_right hb, ite_eq_right hb, one_smul, smul_add,
          add_assoc]
      cases nw with
      | true => rw [ite_eq_left rfl, ite_eq_left rfl, cjobs_sum]
      | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, smul_zero,
            zero_add]

/-! ### The tables of the program -/

theorem tabVp_eq (v ls : NL) : tabVp v ls =
    mkTab (fun m => cutsV m v) (fun m => if m ∈ nlist v then PackedTest.newD m else .nil)
        (nlist ls) := by
  induction ls with
  | nil => rfl
  | cons m tl ih => rw [tabVp, nlist, mkTab, ih]; simp only [mem_iff]
theorem tabOp_eq (q : ℕ) (ls : NL) : tabOp q ls =
    mkTab (fun m => PackedTest.cutD m (PackedTest.ko q m) .nil) (fun m => if m = 5 +
        q then PackedTest.newD m else .nil) (nlist ls) := by
  induction ls with
  | nil => rfl
  | cons m tl ih => rw [tabOp, nlist, mkTab, ih]

theorem cutD_sum {a e m key : ℕ} {l : DL} (h : 2 ^ (PackedTest.E + m) ≤ a) :
    dsum a e (PackedTest.cutD m key l) = .single (a + e + key - 2 ^ (PackedTest.E + m)) 1 +
        dsum a e l := by
  change dsum a e (PackedTest.cif (Nat.ble (1 <<< (PackedTest.E + m)) key)
      (.up ((key - 1 <<< (PackedTest.E + m)) <<< PackedTest.V) l)
    (.dn ((1 <<< (PackedTest.E + m) - key) <<< PackedTest.V) l)) = _
  have h1 (x : ℕ) : x <<< PackedTest.V / 2 ^ PackedTest.V = x := by
    rw [Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity)]
  rw [cif_eq, Nat.one_shiftLeft]
  generalize 2 ^ (PackedTest.E + m) = B at h ⊢
  split_ifs with h2
  · rw [Nat.ble_eq] at h2
    rw [dsum, h1, show e + (a + (key - B)) = a + e + key - B by omega]
  · rw [Nat.ble_eq] at h2
    rw [dsum, h1, show e + (a - (B - key)) = a + e + key - B by omega]
theorem newD_sum (a e m : ℕ) : dsum a e (PackedTest.newD m) =
    .single (a + e + 2 ^ (PackedTest.E + m)) 1 := by
  change Finsupp.single (e + (a + 1 <<< (PackedTest.V + (PackedTest.E + m)) / 2 ^ PackedTest.V)) 1 +
      0 = _
  rw [Nat.one_shiftLeft, pow_add 2 PackedTest.V, Nat.mul_div_cancel_left _ (by positivity),
      add_zero, ← Nat.add_assoc,
    Nat.add_comm e]
theorem cutsV_sum {a e m : ℕ} {v : NL} (h : 2 ^ (PackedTest.E + m) ≤ a) : dsum a e (cutsV m v) =
    ((nlist v).map fun x => Finsupp.single (a + e + PackedTest.kv x m - 2 ^ (PackedTest.E + m))
        (1 : ℤ[X])).sum := by
  induction v with
  | nil => rfl
  | cons x tl ih => rw [cutsV, cutD_sum h, nlist, List.map_cons, List.sum_cons, ih]

section Key
variable {c e : ℕ} (he : e < 2 ^ PackedTest.E)
include he
theorem key_code : (c * 2 ^ PackedTest.E + e) / 2 ^ PackedTest.E = c := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt he, Nat.zero_add]

omit he in
theorem bit_head {m : ℕ} (h : c.testBit m = true) : 2 ^ (PackedTest.E + m) ≤ c * 2 ^ PackedTest.E :=
    by
  rw [pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.ge_two_pow_of_testBit h)

theorem mjobs_sum {g : ℕ} {one : Bool} {cu nn : ℕ → DL} {ls : List ℕ} (hl : Falls ls 11)
    (h : ∀ m < 11, m ∉ ls → c.testBit m = false ∧ nn m = .nil) :
    jsum (mjobs g (PackedTest.grade c) c one (mkTab cu nn ls)) e =
      (if one = true then oneK g (c * 2 ^ PackedTest.E + e) else 0) + ∑ m ∈ range 11, (
        (if c.testBit m = true ∧ PackedTest.grade c ≤ g + 1 then ((-1) ^ pas false c m : ℤ[X]) •
            dsum (c * 2 ^ PackedTest.E) e (cu m) else 0) +
        if c.testBit m = false ∧ PackedTest.grade c + 1 ≤ g then ((-1) ^ pas false c m : ℤ[X]) •
            dsum (c * 2 ^ PackedTest.E) e (nn m) else 0) := by
  have h1 := sjobs_sum (a := c * 2 ^ PackedTest.E) (e := e) (nw := Nat.ble (PackedTest.grade c + 1)
      g) (cu := cu) hl h true []
  rw [jsum_nil, add_zero, sgn, ite_eq_left rfl, one_smul] at h1
  rw [mjobs, oneK, key_code he]
  by_cases hg : PackedTest.grade c ≤ g + 1
  · have h2 : ∑ m ∈ range 11, ((-1) ^ cnt c m 11 : ℤ[X]) •
        letter (c * 2 ^ PackedTest.E) c e (Nat.ble (PackedTest.grade c + 1) g) cu nn m =
            ∑ m ∈ range 11, (
        (if c.testBit m = true ∧ PackedTest.grade c ≤ g + 1 then ((-1) ^ pas false c m : ℤ[X]) •
            dsum (c * 2 ^ PackedTest.E) e (cu m) else 0) +
        if c.testBit m = false ∧ PackedTest.grade c + 1 ≤ g then ((-1) ^ pas false c m : ℤ[X]) •
            dsum (c * 2 ^ PackedTest.E) e (nn m) else 0) := by
      refine sum_congr rfl fun m hm => ?_
      rw [pas_cnt (mem_range.mp hm), letter]
      cases c.testBit m with
      | true => rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hg⟩,
            ite_eq_right (fun h => Bool.false_ne_true h.1.symm), add_zero]
      | false =>
        rw [ite_eq_right (c := false = true) Bool.false_ne_true,
          ite_eq_right (c := false = true ∧ PackedTest.grade c ≤ g + 1)
              (fun h => Bool.false_ne_true h.1), zero_add]
        by_cases h3 : PackedTest.grade c + 1 ≤ g
        · rw [ite_eq_left (Nat.ble_eq.mpr h3), ite_eq_left ⟨rfl, h3⟩]
        · rw [ite_eq_right (fun h => h3 (Nat.ble_eq.mp h)), ite_eq_right fun h => h3 h.2, smul_zero]
    rw [ite_eq_left hg, ← h2, ← h1]
    cases one with
    | true =>
      by_cases h3 : PackedTest.grade c ≤ g
      · rw [ite_eq_left ⟨rfl, h3⟩, ite_eq_left rfl, ite_eq_left h3, jsum_cons, sgn, ite_eq_left rfl,
            Nat.add_comm e]
      · rw [ite_eq_right fun h => h3 h.2, ite_eq_left rfl, ite_eq_right h3, zero_add]
    | false =>
      rw [ite_eq_right fun h => Bool.false_ne_true h.1, ite_eq_right Bool.false_ne_true, zero_add]
  · rw [ite_eq_right hg, ite_eq_right (fun h : PackedTest.grade c ≤ g => hg (by omega)), ite_self,
        jsum_nil, zero_add]
    refine (sum_eq_zero fun m _ => ?_).symm
    rw [ite_eq_right fun h => hg h.2, ite_eq_right fun h => hg (by have := h.2; omega), add_zero]

theorem new_letter {g m : ℕ} (P : Prop) [Decidable P] :
    (if c.testBit m = false ∧ PackedTest.grade c + 1 ≤ g then ((-1) ^ pas false c m : ℤ[X]) •
      dsum (c * 2 ^ PackedTest.E) e (if P then PackedTest.newD m else .nil) else 0) =
          if P then newK g m (c * 2 ^ PackedTest.E + e) else 0 := by
  rw [newK, key_code he]
  by_cases h : c.testBit m = false ∧ PackedTest.grade c + 1 ≤ g
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases h1 : P
    · rw [ite_eq_left h1, ite_eq_left h1, newD_sum, Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [ite_eq_right h1, ite_eq_right h1, dsum, smul_zero]
  · rw [ite_eq_right h, ite_eq_right h, ite_self]

omit he in
theorem smul_singles (x : ℤ[X]) (l : List ℕ) (f : ℕ → ℕ) :
    x • (l.map fun a => Finsupp.single (f a) (1 : ℤ[X])).sum =
        (l.map fun a => Finsupp.single (f a) x).sum := by
  induction l with
  | nil => exact smul_zero x
  | cons a l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, smul_add, ih,
        Finsupp.smul_single,
      smul_eq_mul, mul_one]

theorem cut_letters {g m : ℕ} {v : NL} :
    (if c.testBit m = true ∧ PackedTest.grade c ≤ g + 1 then ((-1) ^ pas false c m : ℤ[X]) •
      dsum (c * 2 ^ PackedTest.E) e (cutsV m v) else 0) =
      ((nlist v).map fun x => cutK g m (PackedTest.kv x m) (c * 2 ^ PackedTest.E + e)).sum := by
  by_cases h : c.testBit m = true ∧ PackedTest.grade c ≤ g + 1
  · rw [ite_eq_left h, cutsV_sum (bit_head h.1), smul_singles]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [cutK, key_code he, ite_eq_left h]
  · rw [ite_eq_right h]
    refine (List.sum_eq_zero fun y hy => ?_).symm
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    rw [cutK, key_code he, ite_eq_right h]

theorem vecK_jobs {g : ℕ} {one : Bool} {v ls : NL} (hF : PackedTest.fine v ls = true)
    (hc : c &&& PackedTest.others ls = 0) :
    jsum (mjobs g (PackedTest.grade c) c one (tabVp v ls)) e =
      (if one = true then oneK g (c * 2 ^ PackedTest.E + e) else 0) + vecK g (nlist v)
          (c * 2 ^ PackedTest.E + e) := by
  obtain ⟨hl, hv⟩ := fine_spec hF
  have h0 := others_free hl hc
  rw [tabVp_eq, mjobs_sum he hl fun m hm hn => ⟨by_contra fun h => hn (h0 m hm (by simpa using h)),
    ite_eq_right fun h => hn (hv m h)⟩, vecK]
  refine congrArg _ (sum_congr rfl fun m _ => ?_)
  exact congrArg₂ _ (cut_letters he) (new_letter he _)

theorem opnK_jobs {g q : ℕ} {ls : NL} (hF : PackedTest.fine (.cons (5 + q) .nil) ls = true)
    (hc : c &&& PackedTest.mask (5 + q) ls = 0) :
    jsum (mjobs g (PackedTest.grade c) c false (tabOp q ls)) e = opnK g q (c * 2 ^ PackedTest.E +
        e) := by
  obtain ⟨hl, hv⟩ := fine_spec hF
  have hq := hv _ List.mem_cons_self
  have h0 := (mask_free hl hq hc).2
  rw [tabOp_eq, mjobs_sum he hl fun m hm hn => ⟨by_contra fun h => hn (h0 m hm (by simpa using h)),
    ite_eq_right fun h => hn (by rw [h]; exact hq)⟩, opnK, ite_eq_right Bool.false_ne_true,
        zero_add]
  refine sum_congr rfl fun m _ => ?_
  congr 1
  · rw [cutK, key_code he]
    split_ifs with h
    · rw [cutD_sum (bit_head h.1), dsum, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
    · rfl
  · exact new_letter he _

theorem clsK_jobs {g q : ℕ} {ts ls : NL} (hi : InsOk (.cls q ts ls)) (hO : HeadOk c (.cls q ts ls))
    :
    kfac c (.cls q ts ls) • jsum (jobs g c (.cls q ts ls)) e = clsK g q (c * 2 ^ PackedTest.E +
        e) := by
  rw [clsK, key_code he, kfac, jobs]
  by_cases hb : c.testBit (5 + q) = true
  · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb]
    by_cases hg : PackedTest.grade c ≤ g + 1
    · have hq : 5 + q < 11 := by have := hi.1; omega
      have hs : sgn (decide (PackedTest.grade ((c &&& 2047) >>> (6 + q)) % 2 = 0)) =
          (-1) ^ pas false c (5 + q) := own_sign hi.1 c
      have h1 : 2 ^ (5 + q) ≤ c := Nat.ge_two_pow_of_testBit hb
      have h2 : e + (c - 2 ^ (5 + q)) * 2 ^ PackedTest.E = c * 2 ^ PackedTest.E +
          e - 2 ^ (PackedTest.E + (5 + q)) := by
        have h3 := bit_head (m := 5 + q) hb
        rw [Nat.sub_mul, pow_add 2 PackedTest.E, Nat.mul_comm (2 ^ PackedTest.E)] at *
        omega
      rw [ite_eq_left hg, ite_eq_left hg, jsum_cons, jsum_nil, add_zero, hs, h2,
          Finsupp.smul_single, smul_eq_mul]
    · rw [ite_eq_right hg, ite_eq_right hg, jsum_nil, smul_zero]
  · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb, one_smul]
    have hO := hO (by simpa using hb)
    by_cases h0 : PackedTest.dig q c = 0
    · rw [ite_eq_left h0, ite_eq_left h0, jsum_nil]
    · obtain ⟨a1, a2, a3, a4⟩ := hO.resolve_left h0
      generalize PackedTest.dig q c = t at *
      rw [ite_eq_right h0, ite_eq_right h0]
      obtain ⟨s, hs⟩ := rem_mul q t
      have hd : (c - PackedTest.rem q t) * 2 ^ PackedTest.E + e = c * 2 ^ PackedTest.E +
          e - PackedTest.rem q t * 2 ^ PackedTest.E := by
        have := Nat.mul_le_mul_right (2 ^ PackedTest.E) a3
        rw [Nat.sub_mul]; omega
      have hm (M : ℕ) (hM : c &&& M = 0) (hM' : M < 2 ^ 11) : (c - PackedTest.rem q t) &&& M = 0 :=
          by
        rw [← Nat.and_two_pow_sub_one_of_lt_two_pow hM', Nat.and_comm M, ← Nat.and_assoc,
            Nat.and_two_pow_sub_one_eq_mod,
          hs, Nat.sub_mul_mod (hs ▸ a3), ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
              Nat.and_comm _ M,
          Nat.and_two_pow_sub_one_of_lt_two_pow hM', hM]
      have hg : PackedTest.grade c = PackedTest.grade (c - PackedTest.rem q t) := by
        rw [gradeP_mod c, gradeP_mod (c - PackedTest.rem q t)]
        congr 1
        change c &&& (2 ^ 11 - 1) = (c - PackedTest.rem q t) &&& (2 ^ 11 - 1)
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, hs,
            Nat.sub_mul_mod (hs ▸ a3)]
      rw [← hd, hg, tabT]
      rw [fineT] at a2
      rw [maskT] at a4
      have ht := hi.2 t a1
      split_ifs at a2 a4 ⊢ with h5
      · have := vecK_jobs he (g := g) (one := false) a2 (hm _ a4 (others_lt ls))
        rwa [ite_eq_right Bool.false_ne_true, zero_add] at this
      · have h3 : t - 3 = 5 + (t - 8) := by omega
        rw [h3] at a4
        exact opnK_jobs he a2 (hm _ a4 (mask_lt (fine_spec a2).1
            ((fine_spec a2).2 _ List.mem_cons_self)))

/-- **The sum over the jobs** is the instruction on the key. -/
theorem insT_jobs {g : ℕ} {i : PackedTest.Ins} (hi : InsOk i) (hO : HeadOk c i) :
    kfac c i • jsum (jobs g c i) e = insT g i (c * 2 ^ PackedTest.E + e) := by
  cases i with
  | one =>
    rw [show kfac c .one = 1 from rfl, one_smul, jobs, insT]
    rw [mjobs, oneK, key_code he, sjobs]
    by_cases h : PackedTest.grade c ≤ g
    · rw [ite_eq_left (by omega), ite_eq_left ⟨rfl, h⟩, ite_eq_left h, jsum_cons, jsum_nil,
          add_zero, sgn, ite_eq_left rfl,
        Nat.add_comm e]
    · rw [ite_eq_right h, ite_eq_right (c := true = true ∧ _) fun h' => h h'.2, ite_self, jsum_nil]
  | vec v ls => rw [show kfac c (.vec v ls) = 1 from rfl, one_smul, jobs, insT,
        vecK_jobs he hO.1 hO.2, ite_eq_left rfl]
  | opn q ls => rw [show kfac c (.opn q ls) = 1 from rfl, one_smul, jobs, insT,
        opnK_jobs he hO.1 hO.2]
  | cls q ts ls => rw [clsK_jobs he hi hO, insT]
  | mon mask val dn up =>
    rw [show kfac c (.mon mask val dn up) = 1 from rfl, one_smul, jobs, insT, key_code he]
    split_ifs with h
    · have h1 := Nat.mul_le_mul_right (2 ^ PackedTest.E) (hO.2 h)
      rw [jsum_cons, jsum_nil, add_zero, sgn, ite_eq_left rfl, Nat.sub_mul,
        show e + (c * 2 ^ PackedTest.E - dn * 2 ^ PackedTest.E + up) = c * 2 ^ PackedTest.E +
            e - dn * 2 ^ PackedTest.E + up by omega]
    · rfl

end Key

end QED.FourLoop.LineTrace.PackedSound
