/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelUses

/-! # The change from scalar products to labels: the changes of the layout

* `lab5_enc`: the fields of five bits;
* `fin_spec`: the inverse labels in the last step;
* `lay_spec`, `layC_spec`, `lay5_spec`: **each change of the layout keeps the value of a claim**. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace (Data Gram linOf dataAt)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Mv)
open PackedTest.Lab
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high
variable {K : Type*} [CommRing K] {δ : K} {two : Kˣ} {u : ℕ → Kˣ} {P : Par}

/-! ### Fields of five bits -/

/-- Numbers at the places of the labels. -/
def encF (f : ℕ → ℕ) : ℕ := ∑ i ∈ range 14, f i * 2 ^ pos i
theorem pos_step (i : ℕ) : pos i + 5 ≤ pos (i + 1) := by rw [pos, pos]; split_ifs <;> omega
theorem pos_far {i j : ℕ} (h : i < j) : pos i + 5 ≤ pos j := by
  induction j, h using Nat.le_induction with
  | base => exact pos_step i
  | succ j _ ih => exact (ih.trans (Nat.le_add_right _ _)).trans (pos_step j)
theorem below {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 32) : ∑ i ∈ range n, f i * 2 ^ pos i <
    2 ^ pos n := by
  induction n with
  | zero => rw [sum_range_zero]; positivity
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 : f n * 2 ^ pos n ≤ 31 * 2 ^ pos n := Nat.mul_le_mul_right _
        (Nat.le_of_lt_succ (h n (Nat.lt_succ_self n)))
    have h3 : 2 ^ pos n * 32 ≤ 2 ^ pos (n + 1) := by
      rw [show 32 = 2 ^ 5 from rfl, ← pow_add]; exact Nat.pow_le_pow_right two_pos (pos_step n)
    omega
theorem field_encF {f : ℕ → ℕ} (h : ∀ i < 14, f i < 32) {i : ℕ} (hi : i < 14) : encF f / 2 ^ pos i %
    32 = f i := by
  obtain ⟨B, hB⟩ : 2 ^ (pos i + 5) ∣ ∑ j ∈ Ico (i + 1) 14, f j * 2 ^ pos j := dvd_sum fun j hj =>
    (Nat.pow_dvd_pow 2 (pos_far (Finset.mem_Ico.mp hj).1)).mul_left _
  have h1 := below fun j (hj : j < i) => h j (hj.trans hi)
  have h2 : encF f = (∑ j ∈ range i, f j * 2 ^ pos j) + 2 ^ pos i * (f i + 32 * B) := by
    rw [encF, ← sum_range_add_sum_Ico _ hi, sum_range_succ, hB, pow_add]; ring
  rw [h2, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add,
      Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (h i hi)]
theorem lab5_encF (z : ℕ → Kˣ) {f : ℕ → ℕ} (h : ∀ i < 14, f i < 32) : lab5 z (encF f) =
    ∏ i ∈ range 14, (z (i + 1) : K) ^ f i :=
  prod_congr rfl fun i hi => by rw [field_encF h (mem_range.mp hi)]
theorem upL_eq {l : List ℕ} (h : l.Nodup) (hl : ∀ i ∈ l, i < 14) : upL l = encF fun i =>
    if i ∈ l then 1 else 0 := by
  have h1 : upL l = ∑ i ∈ l.toFinset, 2 ^ pos i := by
    rw [List.sum_toFinset _ h]; clear h hl
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  rw [h1, encF]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  rw [List.mem_toFinset, mem_filter, mem_range]
  exact ⟨fun h => ⟨hl i h, h⟩, fun h => h.2⟩
/-- The exponents of a monomial and of some lines. -/
theorem lab5_add (z : ℕ → Kˣ) {e : ℕ} (he : Expo e) {l : List ℕ} (h : l.Nodup) (hl : ∀ i ∈ l, i <
    14) :
    lab5 z (enc5 e + upL l) = lab5 z (enc5 e) * ((l.map fun i => z (i + 1)).prod : Kˣ) := by
  have h1 (i : ℕ) (hi : i < 14) : e / 8 ^ i % 8 ≤ 6 := (digit_le hi).trans he.2
  have h2 : enc5 e + upL l = encF fun i => e / 8 ^ i % 8 + if i ∈ l then 1 else 0 := by
    rw [upL_eq h hl, enc5, encF, encF, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (add_mul _ _ _).symm
  rw [h2, lab5_encF z fun i hi => by
    have := h1 i hi; split_ifs <;> omega, show enc5 e = encF fun i => e / 8 ^ i % 8 from rfl,
    lab5_encF z fun i hi => by have := h1 i hi; omega, prod_congr rfl fun i _ => pow_add _ _ _,
        prod_mul_distrib]
  congr 1
  simp only [pow_ite, pow_one, pow_zero]
  rw [← prod_filter, ← List.prod_toFinset _ h, Units.coe_prod]
  refine prod_congr ?_ fun _ _ => rfl
  ext i
  rw [List.mem_toFinset, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hl i h, h⟩⟩

/-! ### The last step -/

theorem takes_all {up c : ℕ} {x : ℤ} {j k : ℕ} : Takes ⟨x, 0, 0, c, up, j⟩ k := Nat.and_zero _
theorem move_up' {up k : ℕ} {x : ℤ} {j : ℕ} : moveTo ⟨x, 0, 0, 0, up, j⟩ k = k + up := by
  rw [moveTo, Nat.zero_mul, Nat.sub_zero]
theorem all_spec {j : ℕ} (c : Cl) : Right δ two u P c c .dead [⟨1, 0, 0, 0, 0, j⟩] := by
  intro k hk
  refine ⟨trivial, ?_, fun t' ht' _ => ?_⟩
  · rw [List.map_singleton, List.sum_singleton, ite_eq_left takes_all, move_up', add_zero, val,
        zero_add, Int.cast_one, one_mul]
  · obtain rfl := List.mem_singleton.mp ht'
    rw [move_up']; exact hk
theorem lines_ok {l : List ℕ} (h : (l.all (· < 14)) = true) : ∀ i ∈ l, i < 14 := fun i hi =>
  of_decide_eq_true (List.all_eq_true.mp h i hi)
theorem fin_one {j : ℕ} (h : P.ls.Nodup) (hl : P.ls.all (· < 14) = true) :
    Right δ two u P .fin (.five .one) .dead [⟨1, 0, 0, 0, upL P.ls, j⟩] := by
  rintro k ⟨e, he, rfl⟩
  refine ⟨trivial, ?_, fun _ _ _ => trivial⟩
  rw [List.map_singleton, List.sum_singleton, ite_eq_left takes_all, move_up', val, val, val,
      zero_add, Int.cast_one, one_mul,
    lab5_add _ he h (lines_ok hl), tval, mul_one, mul_assoc (lab5 _ _), Units.mul_inv, mul_one]
theorem fin_vec {j q : ℕ} (h : P.ls.Nodup) (hl : P.ls.all (· < 14) = true)
    (hq : (P.W q).all (fun x => x.1 ∈ P.ls) = true)
    (h2 : (two : K) = 2) : Right δ two u P .fin (.five (.vec q)) .dead
      ((P.W q).map fun x => ⟨4 * x.2, 0, 0, 0, upL (less P.ls x.1), j⟩) := by
  rintro k ⟨e, he, rfl⟩
  refine ⟨trivial, ?_, fun _ _ _ => trivial⟩
  rw [val, val, zero_add, tval, cf, List.map_map, mul_assoc, ← List.sum_map_mul_right,
      ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun x hx => ?_)
  have hx : x.1 ∈ P.ls := of_decide_eq_true (List.all_eq_true.mp hq x hx)
  have hn : (less P.ls x.1).Nodup := h.filter _
  have h3 : (P.ls.map fun l => dbl two u (l + 1)).prod = dbl two u (x.1 + 1) *
      ((less P.ls x.1).map fun l => dbl two u (l + 1)).prod := by
    rw [← List.prod_toFinset _ h, ← List.prod_toFinset _ hn, ← mul_prod_erase _ _
        (List.mem_toFinset.mpr hx)]
    congr 1
    refine prod_congr ?_ fun _ _ => rfl
    ext i
    rw [mem_erase, List.mem_toFinset, List.mem_toFinset, mem_less, and_comm]
  rw [Function.comp_apply, ite_eq_left takes_all, move_up', val, lab5_add _ he hn fun i hi =>
    lines_ok hl i (mem_less.mp hi).1, h3, mul_inv, dbl]
  set p := ((less P.ls x.1).map fun l => dbl two u (l + 1)).prod
  have h4 : (p : K) * ((p⁻¹ : Kˣ) : K) = 1 := Units.mul_inv p
  have h5 : (2 : K) * ((two⁻¹ : Kˣ) : K) = 1 := by rw [← h2]; exact Units.mul_inv two
  rw [mul_inv]
  push_cast
  linear_combination (-4 * ((two⁻¹ : Kˣ) : K) * (lab5 (dbl two u) (enc5 e) * x.2 *
      ((u (x.1 + 1))⁻¹ : Kˣ) * ((two⁻¹ : Kˣ) : K) ^ 6)) * h4 -
    2 * (lab5 (dbl two u) (enc5 e) * x.2 * ((u (x.1 + 1))⁻¹ : Kˣ) * ((two⁻¹ : Kˣ) : K) ^ 6) * h5

/-! ### Changes of the layout -/

/-- What a change of the layout does with the keys of its register. -/
def RightL (δ : K) (two : Kˣ) (u : ℕ → Kˣ) (P : Par) (new c c' : Cl) (m : Mv) : Prop := ∀ k,
    ok c k → ok c' k ∧
  val δ two u P c k = val δ two u P c' k + val δ two u P new (newKey m k) ∧ ok new (newKey m k)

/-- The exponent with the number `i` in the full key. -/
theorem digit_low (k : ℕ) {i : ℕ} (hi : i < 14) : k / 2 ^ (3 * i) % 8 = k % 2 ^ PackedTest.E / 8 ^ i
    % 8 := by
  have h1 : 2 ^ PackedTest.E = 8 ^ i * (8 * 2 ^ (40 - 3 * i)) := by
    rw [show 8 = 2 ^ 3 from rfl, ← pow_mul, ← pow_add, ← pow_add, E_eq]; congr 1; omega
  rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, pow_mul]; rfl
theorem mvL_key (f : ℕ → ℕ) (l : Mv) (k : ℕ) :
    newKey (mvL f l) k = ∑ i ∈ range 14, k % 2 ^ PackedTest.E / 8 ^ i % 8 * 2 ^ (3 * i + f i) +
        newKey l k := by
  have h (L : List ℕ) (hL : ∀ i ∈ L, i < 14) : newKey
      (L.foldr (fun i l => .up (7 * 2 ^ (3 * i)) (f i) l) l) k =
      (L.map fun i => k % 2 ^ PackedTest.E / 8 ^ i % 8 * 2 ^ (3 * i + f i)).sum + newKey l k := by
    induction L with
    | nil => exact (zero_add _).symm
    | cons a L ih =>
      rw [List.foldr_cons, newKey, ih fun i hi => hL i (List.mem_cons_of_mem _ hi), List.map_cons,
          List.sum_cons, and_shift,
        show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 3 = 8 from rfl,
            digit_low k (hL a List.mem_cons_self),
        pow_add]
      ring
  rw [mvL, h _ fun i hi => List.mem_range.mp hi, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
theorem digits_sum (e n : ℕ) : ∑ i ∈ range n, e / 8 ^ i % 8 * 8 ^ i = e % 8 ^ n := by
  induction n with
  | zero => rw [sum_range_zero, pow_zero, Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, pow_succ, Nat.mod_mul]; ring

theorem tval_closed {t : Tail} (h : closedTail t = true) (a : ℕ) : tval u P t a = tval u P t 0 := by
  cases t <;> first | rfl | cases h
theorem lim6_closed {t : Tail} (h : closedTail t = true) : lim6 t = 6 := by
  cases t <;> first | rfl | cases h

theorem layC_spec {p : ℕ} {J : Option (List ℕ)} {t : Tail} (h : closedTail t = true) :
    RightL δ two u P (.cnt t) (.fld p [] J t) .dead mvC := by
  intro k hk
  obtain ⟨h1, _, h3, _⟩ := hk
  rw [lim6_closed h, fs, add_zero] at h3
  have h4 : newKey mvC k = ds (k % 2 ^ PackedTest.E) * 2 ^ PackedTest.E + k % 2 ^ PackedTest.E := by
    rw [mvC, mvL_key, mvL_key, newKey, add_zero, add_comm]
    congr 1
    · rw [ds, sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [show 3 * i + (43 - 3 * i) = PackedTest.E by rw [E_eq]; have := mem_range.mp hi; omega]
    · have h5 := digits_sum (k % 2 ^ PackedTest.E) 14
      rw [Nat.mod_eq_of_lt (h1.trans_eq (by norm_num))] at h5
      conv_rhs => rw [← h5]
      exact sum_congr rfl fun i _ => by rw [add_zero, pow_mul]; rfl
  refine ⟨trivial, ?_, ?_⟩
  · rw [val, val, val, h4, code_mod (lt_E h1), fv, tval_closed h,
        ite_eq_left (show hd [] J _ from trivial), zero_add]
  · rw [h4, ok, code_mod (lt_E h1), key_code (lt_E h1)]
    exact ⟨⟨h1, h3⟩, rfl⟩

theorem lay5_spec {t : Tail} : RightL δ two u P (.five t) (.lab t) .dead mv5 := by
  intro k hk
  obtain ⟨h1, _⟩ := hk
  have h4 : newKey mv5 k = enc5 (k % 2 ^ PackedTest.E) := by
    rw [mv5, mvL_key, newKey, add_zero, enc5]
    refine sum_congr rfl fun i hi => ?_
    rw [show 3 * i + (pos i - 3 * i) = pos i by rw [pos]; split_ifs <;> omega]
  refine ⟨trivial, ?_, _, h1, h4⟩
  rw [val, val, val, h4, zero_add]
  congr 2
  exact (lab5_encF _ fun i hi => by have := (digit_le hi).trans h1.2; omega).symm

/-- The code after the first change of the layout. -/
def encL : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, a => a
  | (v, w) :: F, e, a => e / 8 ^ v % 8 + 2 ^ w * encL F e a
/-- The part of the key after the exponents. -/
def tailA : Tail → ℕ → ℕ
  | .opn _, k => k / 2 ^ PackedTest.E / 2 ^ 15 % 8
  | _, _ => 0
theorem mvF_key {F : List (ℕ × ℕ)} {t : Tail} {k : ℕ} (hF : ∀ x ∈ F, x.1 < 14 ∧ x.2 ≤ 3 ∧
    k % 2 ^ PackedTest.E / 8 ^ x.1 % 8 < 2 ^ x.2) (p : ℕ) :
    newKey (mvF F p t) k = 2 ^ p * encL F (k % 2 ^ PackedTest.E) (tailA t k) * 2 ^ PackedTest.E :=
        by
  induction F generalizing p with
  | nil =>
    have h58 : 2 ^ 58 = 2 ^ PackedTest.E * 2 ^ 15 := by rw [E_eq]; norm_num
    have ha : k &&& 7 * 2 ^ 58 = k / 2 ^ PackedTest.E / 2 ^ 15 % 8 * 2 ^ 58 := by
      rw [and_shift, show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h58,
          Nat.div_div_eq_div_mul]
    cases t with
    | opn Q =>
      rw [mvF, encL, tailA]
      split_ifs with h
      · rw [newKey, newKey, add_zero, ha, h58, show 2 ^ 15 = 2 ^ p *
            2 ^ (15 - p) by rw [← pow_add]; congr 1; omega,
          ← mul_assoc, ← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
        ring
      · rw [newKey, newKey, add_zero, ha, h58]
        have : 2 ^ p = 2 ^ 15 * 2 ^ (p - 15) := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
    | one => change 0 = 2 ^ p * 0 * 2 ^ PackedTest.E; rw [mul_zero, zero_mul]
    | vec q => change 0 = 2 ^ p * 0 * 2 ^ PackedTest.E; rw [mul_zero, zero_mul]
  | cons x F ih =>
    obtain ⟨v, w⟩ := x
    obtain ⟨h1, h2, h3⟩ := hF _ List.mem_cons_self
    have h4 : k / 2 ^ (3 * v) % 2 ^ w = k % 2 ^ PackedTest.E / 8 ^ v % 8 := by
      rw [← digit_low k h1] at h3 ⊢
      rw [← Nat.mod_mod_of_dvd _ (show 2 ^ w ∣ 8 from Nat.pow_dvd_pow 2 h2), Nat.mod_eq_of_lt h3]
    rw [mvF, newKey, ih (fun x hx => hF x (List.mem_cons_of_mem _ hx)), and_shift,
        Nat.and_two_pow_sub_one_eq_mod, h4, encL,
      mul_assoc _ (2 ^ (3 * v)), ← pow_add, show 3 * v + (43 + p - 3 * v) = p +
          PackedTest.E by rw [E_eq]; omega, pow_add, pow_add]
    ring

theorem encL_fs {F : List (ℕ × ℕ)} {e a : ℕ} (h : ∀ x ∈ F, e / 8 ^ x.1 % 8 < 2 ^ x.2) :
    fs F (encL F e a) = (F.map fun x => e / 8 ^ x.1 % 8).sum ∧ rest F (encL F e a) = a ∧ ∀ t : Tail,
      fv u P t F (encL F e a) = (F.map fun x => pv' u P x.1 ^ (e / 8 ^ x.1 % 8)).prod *
          tval u P t a := by
  induction F with
  | nil => exact ⟨rfl, rfl, fun t => (one_mul _).symm⟩
  | cons x F ih =>
    obtain ⟨v, w⟩ := x
    have h1 := h _ List.mem_cons_self
    obtain ⟨h2, h3, h4⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h5 : (e / 8 ^ v % 8 + 2 ^ w * encL F e a) % 2 ^ w = e / 8 ^ v % 8 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have h6 : (e / 8 ^ v % 8 + 2 ^ w * encL F e a) / 2 ^ w = encL F e a := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add]
    refine ⟨?_, ?_, fun t => ?_⟩
    · rw [encL, fs, h5, h6, h2, List.map_cons, List.sum_cons]
    · rw [encL, rest, h6, h3]
    · rw [encL, fv, h5, h6, h4, List.map_cons, List.prod_cons, mul_assoc]

theorem wd_mem {F : List (ℕ × ℕ)} (h : (F.map Prod.fst).Nodup) {x : ℕ × ℕ} (hx : x ∈ F) : wd F x.1 =
    x.2 := by
  induction F with
  | nil => cases hx
  | cons y F ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [wd, List.lookup_cons_self]
    · have h1 : x.1 ≠ y.1 := fun e => h.1 (e ▸ List.mem_map_of_mem hx)
      rw [← ih h.2 hx, wd, wd, List.lookup_cons, beq_eq_false_iff_ne.mpr h1]
theorem wd_not {F : List (ℕ × ℕ)} {v : ℕ} (h : v ∉ F.map Prod.fst) : wd F v = 0 := by
  induction F with
  | nil => rfl
  | cons y F ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [← ih h.2, wd, wd, List.lookup_cons, beq_eq_false_iff_ne.mpr h.1]

theorem tok_tail {t : Tail} {k : ℕ} (h : tok t (k / 2 ^ PackedTest.E / 2 ^ 15)) : tailA t k =
    k / 2 ^ PackedTest.E / 2 ^ 15 := by
  cases t with
  | opn Q => exact Nat.mod_eq_of_lt h
  | one => exact h.symm
  | vec q => exact h.symm
theorem tok_main {t : Tail} {a : ℕ} (h : tok t a) : tok (main t) a := by cases t <;> exact h
theorem lim6_main (t : Tail) : lim6 t ≤ lim6 (main t) := by
  cases t with
  | opn Q => exact lim6_sub fun x hx => (mem_less.mp hx).1
  | _ => exact le_rfl
theorem lim6_side (t : Tail) : lim6 t ≤ lim6 (side t) := by
  cases t with
  | opn Q => exact lim6_sub fun x hx => (List.mem_filter.mp hx).1
  | _ => exact lim6_le _
theorem tval_main {t : Tail} {a : ℕ} : tval u P t a = tval u P (side t) a + tval u P (main t) a :=
    by
  have h0 : tval u P (.opn []) a = 0 := by
    rw [tval]; split_ifs
    · exact sum_eq_zero fun q _ => ite_eq_right List.not_mem_nil
    · rfl
  cases t with
  | one => exact (by rw [h0, zero_add] : _ = tval u P (.opn []) a + tval u P .one a)
  | vec q => exact (by rw [h0, zero_add] : _ = tval u P (.opn []) a + tval u P (.vec q) a)
  | opn Q =>
    rw [side, main, tval, tval, tval]
    split_ifs
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : q ∈ Q
      · by_cases h1 : q = 0
        · rw [ite_eq_left hq, ite_eq_left (List.mem_filter.mpr ⟨hq, decide_eq_true h1⟩),
              ite_eq_right fun h => (mem_less.mp h).2 h1,
            add_zero]
        · rw [ite_eq_left hq, ite_eq_right (fun h : q ∈ Q.filter fun q =>
              q = 0 => h1 (of_decide_eq_true (List.mem_filter.mp h).2)),
            ite_eq_left (mem_less.mpr ⟨hq, h1⟩), zero_add]
      · rw [ite_eq_right hq, ite_eq_right (fun h => hq (List.mem_filter.mp h).1),
            ite_eq_right fun h => hq (mem_less.mp h).1,
          add_zero]
    · rw [add_zero]

theorem ds_zero : ds 0 = 0 := sum_eq_zero fun i _ => by rw [Nat.zero_div, Nat.zero_mod]
theorem lowz_zero : lowz u 0 = 1 := prod_eq_one fun i _ => by
  rw [Nat.zero_div, Nat.zero_mod, pow_zero]
/-- **The first change of the layout.** -/
theorem lay_spec {F : List (ℕ × ℕ)} {t : Tail} (hF : okF F = true) :
    RightL δ two u P (.fld 0 F none (main t)) (.start F t) (.start F (side t)) (mvF F 0 t) := by
  rw [okF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hF
  obtain ⟨hn, hF⟩ := hF
  intro k hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk
  set e := k % 2 ^ PackedTest.E with he
  set a := k / 2 ^ PackedTest.E / 2 ^ 15 with ha
  have hF' (x : ℕ × ℕ) (hx : x ∈ F) : x.1 < 14 ∧ x.2 ≤ 3 ∧ e / 8 ^ x.1 % 8 < 2 ^ x.2 := by
    have h6 := hF x hx
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h6
    exact ⟨h6.1, h6.2, by rw [← wd_mem hn hx]; exact h5 _ h6.1⟩
  have h7 : newKey (mvF F 0 t) k = encL F e a * 2 ^ PackedTest.E + 0 := by
    rw [mvF_key hF' 0, tok_tail h4, pow_zero, one_mul, add_zero]
  obtain ⟨h8, h9, h10⟩ := encL_fs (u := u) (P := P) (a := a) fun x hx => (hF' x hx).2.2
  have hf : (F.map Prod.fst).toFinset ⊆ range 14 := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact mem_range.mpr (hF' x hx).1
  have h0 (v : ℕ) (hv : v ∈ range 14) (h : v ∉ (F.map Prod.fst).toFinset) : e / 8 ^ v % 8 = 0 := by
    have h6 := h5 v (mem_range.mp hv)
    rw [wd_not fun h' => h (List.mem_toFinset.mpr h'), pow_zero] at h6
    omega
  have h11 : (F.map fun x => e / 8 ^ x.1 % 8).sum = ds e := by
    rw [ds, ← sum_subset hf h0, List.sum_toFinset _ hn, List.map_map]; rfl
  have h12 : (F.map fun x => pv' u P x.1 ^ (e / 8 ^ x.1 % 8)).prod = mon (dataAt δ u P.G) e := by
    rw [mon, ← prod_subset hf fun v hv h =>
        by rw [h0 v hv h, pow_zero], List.prod_toFinset _ hn, List.map_map]
    rfl
  have hE : 0 < 2 ^ PackedTest.E := by positivity
  refine ⟨⟨h1, ?_, h3, ?_, h5⟩, ?_, ?_⟩
  · exact h2.trans (lim6_side t)
  · cases t with
    | opn Q => exact h4
    | one => rw [show k / 2 ^ PackedTest.E / 2 ^ 15 = 0 from h4]; exact Nat.zero_lt_succ _
    | vec q => rw [show k / 2 ^ PackedTest.E / 2 ^ 15 = 0 from h4]; exact Nat.zero_lt_succ _
  · rw [val, val, val, h7, code_mod hE, key_code hE, ← he, ← ha, pow_zero, Nat.div_one, h10, h12,
      ite_eq_left (show hd F none _ by cases F <;> trivial), lowz_zero, one_mul, ← mul_add,
          ← tval_main]
  · rw [ok, h7, code_mod hE, key_code hE, pow_zero, Nat.div_one, h8, h9, h11]
    exact ⟨by positivity, one_dvd _,
        by rw [ds_zero, zero_add]; exact h2.trans (lim6_main t), tok_main h4⟩
end QED.FourLoop.LineTrace.PackedSound
