/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.MeanTie

/-!
# The relations of integration by parts in the form of the test
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (Term comp dgt dgt_add_ones dgt_lt dgt_testBit idx testBit_three var
    vec)

/-- The conjunction used by the packed tests is Boolean conjunction. -/
private theorem packed_and (a b : Bool) : lazyAnd a b = (a && b) := by
  cases a <;> rfl

/-- The two bit tests exclude zero and the digits above thirteen. -/
private theorem nibble_bounds {n : ℕ} (hn : n < 16)
    (hupper : (n.testBit 1 && n.testBit 2 && n.testBit 3) = false)
    (hlower : ((n.testBit 0 || n.testBit 1) || (n.testBit 2 || n.testBit 3)) = true) :
    1 ≤ n ∧ n ≤ 13 := by
  have hn₀ : n ≠ 0 := by
    rintro rfl
    exact Bool.noConfusion hlower
  refine ⟨by omega, ?_⟩
  by_contra! h
  interval_cases n <;> exact Bool.noConfusion hupper

/-- The low-bit mask selects the low bit in each of the fourteen digits. -/
private theorem label_mask_bit {a : ℕ} (ha : a < 14) :
    (4803839602528529 : ℕ).testBit (4 * a) = true := by
  interval_cases a <;> rfl

/-- The numerator mask selects the high bit in each of the last three digits. -/
private theorem numerator_mask_bit {a : ℕ} (ha : a < 14) (hnum : 11 ≤ a) :
    (38421334321004544 : ℕ).testBit (4 * a + 3) = true := by
  interval_cases a <;> rfl

/-- A checked label has digits in `[1, 13]` and nonpositive numerator powers. -/
private theorem okX_bounds {x : ℕ} (hx : validSeed x = true) :
    (∀ a < 14, 1 ≤ dgt x a ∧ dgt x a ≤ 13) ∧
      (∀ a < 14, 11 ≤ a → dgt x a ≤ 6) := by
  simp only [validSeed, packed_and, Bool.and_eq_true, Nat.beq_eq] at hx
  have hd (a : ℕ) (ha : a < 14) : 1 ≤ dgt x a ∧ dgt x a ≤ 13 := by
    have hu : (((x >>> 1) &&& (x >>> 2) &&& (x >>> 3)) &&& 4803839602528529).testBit
        (4 * a) = (0 : ℕ).testBit (4 * a) :=
      congrArg (fun n : ℕ => n.testBit (4 * a)) hx.1
    let o := x ||| (x >>> 1)
    have hl : ((o ||| (o >>> 2)) &&& 4803839602528529).testBit (4 * a) =
        (4803839602528529 : ℕ).testBit (4 * a) :=
      congrArg (fun n : ℕ => n.testBit (4 * a)) hx.2.1
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, label_mask_bit ha, Bool.and_true,
      Nat.zero_testBit] at hu
    simp only [o, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, label_mask_bit ha,
      Bool.and_true, ← Nat.add_assoc] at hl
    have hb (b : ℕ) (hb : b < 4) : x.testBit (b + 4 * a) = (dgt x a).testBit b := by
      rw [Nat.add_comm, dgt_testBit _ _ _ hb]
    have hb₀ : x.testBit (4 * a) = (dgt x a).testBit 0 := by
      simpa only [Nat.zero_add] using hb 0 (by omega)
    rw [hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)] at hu
    rw [hb₀, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)] at hl
    exact nibble_bounds (dgt_lt x a) hu hl
  refine ⟨hd, fun a ha hnum => ?_⟩
  have hn : ((x + 4803839602528529) &&& 38421334321004544).testBit (4 * a + 3) =
      (0 : ℕ).testBit (4 * a + 3) := congrArg (fun n : ℕ => n.testBit (4 * a + 3)) hx.2.2
  simp only [Nat.testBit_and, numerator_mask_bit ha hnum, Bool.and_true, Nat.zero_testBit] at hn
  rw [show (4803839602528529 : ℕ) = QED.Algebra.CompactCert.onesN 14 from rfl, testBit_three,
    dgt_add_ones 14 x (fun j hj => (hd j hj).2.trans (by omega)) a ha,
    decide_eq_false_iff_not] at hn
  omega

/-- Every coordinate of a relation shift is at most one in absolute value. -/
private theorem shift_bounds (a b j : ℕ) (hj : j < 14) :
    -1 ≤ (shE 14 a b).getD j 0 ∧ (shE 14 a b).getD j 0 ≤ 1 := by
  rw [shE_getD a b hj]
  split_ifs <;> norm_num

/-- A relation shift preserves the digit bound on a checked label. -/
private theorem shifted_good {x : ℕ} (hd : ∀ a < 14, 1 ≤ dgt x a ∧ dgt x a ≤ 13)
    (a b : ℕ) : DigitsLe (x + shNum 14 (shE 14 a b) - 72057594037927936) := by
  have hh := label_shift (N := 14) (κ := x) (sh := shE 14 a b) (by simp [shE])
    (fun j hj => by
      have := hd j hj
      have := shift_bounds a b j hj
      omega)
  intro j hj
  have he := congrFun hh.2 (⟨j, hj⟩ : Fin 14)
  change (dgt (x + shNum 14 (shE 14 a b) - 72057594037927936) j : ℤ) - 6 =
    ((dgt x j : ℤ) - 6) + (shE 14 a b).getD j 0 at he
  have := (hd j hj).2
  have := (shift_bounds a b j hj).2
  omega

/-- One entry of a coefficient: kind, variable, integer. -/
private abbrev Entry := ℕ × ℕ × ℤ

/-- Raw terms have at most `K + 2` entries, whose variables belong to the relation. -/
private theorem raw_bounds {P : Prob} {k o i j : ℕ} {q : Scal} {u : Term}
    (hu : u ∈ P.relRaw k q o i j) :
    u.lin.length ≤ (P.sec k).K + 2 ∧
      ∀ w ∈ u.lin, w.1 < 3 ∧ w.2.1 ≤ (P.sec k).K := by
  unfold Prob.relRaw at hu
  rcases List.mem_cons.1 hu with rfl | hu
  · constructor
    · simp only [List.length_append, List.length_map, List.length_range]
      split_ifs
      · simp only [List.length_cons, List.length_nil]
        omega
      · simp
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · split_ifs at hw
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> exact ⟨by norm_num, le_rfl⟩
        · exact (List.not_mem_nil hw).elim
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
        exact ⟨by norm_num, (List.mem_range.1 ha).le⟩
  · obtain ⟨a, ha, hu⟩ := List.mem_flatMap.1 hu
    have ha' := (List.mem_range.1 ha).le
    rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨by simp, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact ⟨by norm_num, ha'⟩
    · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hu
      refine ⟨by simp, fun w hw => ?_⟩
      rw [List.mem_singleton] at hw
      subst w
      exact ⟨by norm_num, ha'⟩

/-- Removing zero entries preserves the bounds and leaves at most sixteen entries. -/
private theorem relation_bounds {k : Fin 17} {i j : ℕ} {u : Term}
    (hu : u ∈ prob.relTerms k (scal k) 0 i j) :
    u.lin.length ≤ 16 ∧ ∀ w ∈ u.lin, w.1 < 3 ∧ w.2.1 ≤ 14 := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hu).1
  obtain ⟨hlen, hentries⟩ := raw_bounds hv
  rw [sec_K k] at hlen hentries
  exact ⟨(List.length_filter_le _ _).trans hlen, fun w hw => hentries w (List.mem_filter.1 hw).1⟩

/-- Reading four bits at the start of a digit is the base-sixteen digit operation. -/
private theorem digit_read (x a : ℕ) : Nat.land (Nat.shiftRight x (4 * a)) 15 = dgt x a := by
  change (x >>> (4 * a)) &&& (2 ^ 4 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, dgt, pow_mul]
  rfl

/-- A single entry contributes these two nonnegative magnitudes after substituting the digit. -/
private def entryParts (x : ℕ) (u : Entry) : ℕ × ℕ :=
  let m := u.2.2.natAbs
  if 0 < u.2.2 then
    if u.2.1 = 14 then (m, 0) else (m * dgt x u.2.1, m * 6)
  else
    if u.2.1 = 14 then (0, m) else (m * 6, m * dgt x u.2.1)

/-- The two packed naturals obtained by evaluating the replay's linear forms. -/
private noncomputable def packedParts (x : ℕ) (l : List Entry) : ℕ × ℕ :=
  let r := coefficientForm l
  (r.1 + DigitForm.value x r.2.2.1, r.2.1 + DigitForm.value x r.2.2.2)

/-- In a nonconstant entry the linear form reads the digit at the stored bit offset. -/
private theorem lin_cons_digit (x a m : ℕ) (l : DigitForm) :
    DigitForm.value x (.c (4 * a) m l) = m * dgt x a + DigitForm.value x l := by
  change m * Nat.land (Nat.shiftRight x (4 * a)) 15 + DigitForm.value x l = _
  rw [digit_read]

/-- Prepending an entry adds its two magnitudes in its designated field. -/
private theorem packedParts_cons (x : ℕ) (u : Entry) (l : List Entry) :
    packedParts x (u :: l) =
      ((packedParts x l).1 + (entryParts x u).1 * fieldUnit u.1,
       (packedParts x l).2 + (entryParts x u).2 * fieldUnit u.1) := by
  rcases u with ⟨v, a, c⟩
  apply Prod.ext <;> by_cases ha : a = 14 <;> by_cases hc : 0 < c <;>
    simp [packedParts, entryParts, coefficientForm, ha, hc, lin_cons_digit, Nat.beq_eq] <;> ring

/-- Each entry has each magnitude at most fifteen times 4095. -/
private theorem entryParts_bound (x : ℕ) (u : Entry) (hc : u.2.2.natAbs < 4096) :
    (entryParts x u).1 ≤ 15 * 4095 ∧ (entryParts x u).2 ≤ 15 * 4095 := by
  have hm : u.2.2.natAbs ≤ 4095 := by omega
  have hd : dgt x u.2.1 ≤ 15 := by have := dgt_lt x u.2.1; omega
  have hmd := Nat.mul_le_mul hm hd
  have hm6 := Nat.mul_le_mul hm (show 6 ≤ 15 by omega)
  unfold entryParts
  split_ifs <;> simp <;> omega

/-- The signed difference of the magnitudes is the original integer coefficient. -/
private theorem entryParts_sub (x : ℕ) (u : Entry) (ha : u.2.1 ≤ 14) :
    ((entryParts x u).1 : ℂ) - ((entryParts x u).2 : ℂ) =
      (u.2.2 : ℂ) * (comp (idx 14 x) u.2.1 : ℂ) := by
  have he : ((entryParts x u).1 : ℤ) - ((entryParts x u).2 : ℤ) =
      u.2.2 * comp (idx 14 x) u.2.1 := by
    by_cases hc : 0 < u.2.2
    · have hm := Int.natAbs_of_nonneg hc.le
      by_cases h : u.2.1 = 14
      · simp [entryParts, hc, h, comp, hm]
      · have hlt : u.2.1 < 14 := by omega
        simp only [entryParts, hc, h, ite_true, ite_false, Nat.cast_mul, Nat.cast_ofNat,
          hm, comp, hlt, dite_true, idx]
        ring
    · have hm := Int.ofNat_natAbs_of_nonpos (le_of_not_gt hc)
      by_cases h : u.2.1 = 14
      · simp [entryParts, hc, h, comp, hm]
      · have hlt : u.2.1 < 14 := by omega
        simp only [entryParts, hc, h, ite_false, Nat.cast_mul, Nat.cast_ofNat,
          hm, comp, hlt, dite_true, idx]
        ring
  exact_mod_cast he

/-- The radix of the packed coefficient fields. -/
private def fieldBase : ℕ := 2 ^ 40

/-- Pack the coefficients of `1`, `e`, and `z` in their three fields. -/
private def pack (f : Fin 3 → ℕ) : ℕ := f 0 + f 1 * fieldBase ^ 8 + f 2 * fieldBase

/-- Evaluate the three fields of a coefficient. -/
private noncomputable def evalFields (z e : ℂ) (f : Fin 3 → ℕ) : ℂ :=
  f 0 + f 1 * e + f 2 * z

/-- Extract a field after packing three magnitudes that fit their fields. -/
private theorem fd_pack (f : Fin 3 → ℕ) (hf : ∀ a, f a < fieldBase) (k : ℕ) :
    fieldAt (pack f) k = if k = 0 then f 0 else if k = 1 then f 2 else if k = 8 then f 1 else 0 :=
        by
  have hpos : 0 < fieldBase := by norm_num [fieldBase]
  have hlow : f 0 + f 2 * fieldBase < fieldBase ^ 2 := by
    have h₀ := hf 0
    have h₂ := hf 2
    norm_num [fieldBase] at h₀ h₂ ⊢
    omega
  have hsplit : pack f = f 0 + (f 2 + f 1 * fieldBase ^ 7) * fieldBase := by
    rw [pack, Nat.add_mul, Nat.mul_assoc, ← pow_succ]
    ac_rfl
  rw [fieldAt, pow_mul, show (2 : ℕ) ^ 40 = fieldBase from rfl]
  by_cases h₀ : k = 0
  · subst k
    rw [ite_eq_left rfl, pow_zero, Nat.div_one, hsplit, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (hf 0)]
  by_cases h₁ : k = 1
  · subst k
    rw [ite_eq_right h₀, ite_eq_left rfl, pow_one, hsplit, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt (hf 0), zero_add, pow_succ fieldBase 6, ← Nat.mul_assoc,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 2)]
  rw [ite_eq_right h₀, ite_eq_right h₁]
  by_cases hk : k ≤ 8
  · have hp : fieldBase ^ 8 = fieldBase ^ (8 - k) * fieldBase ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hsplit' : pack f = (f 0 + f 2 * fieldBase) +
        (f 1 * fieldBase ^ (8 - k)) * fieldBase ^ k := by
      rw [pack, hp, Nat.mul_assoc]
      ac_rfl
    rw [hsplit', Nat.add_mul_div_right _ _ (Nat.pow_pos hpos), Nat.div_eq_of_lt
      (hlow.trans_le (Nat.pow_le_pow_right hpos (by omega : 2 ≤ k))), zero_add]
    by_cases h₈ : k = 8
    · subst k
      simpa using Nat.mod_eq_of_lt (hf 1)
    · have hpow : fieldBase ^ (8 - k) = fieldBase ^ (7 - k) * fieldBase := by
        rw [← pow_succ, show 7 - k + 1 = 8 - k by omega]
      rw [ite_eq_right h₈, hpow, ← Nat.mul_assoc, Nat.mul_mod_left]
  · have hlarge : pack f < fieldBase ^ 9 := by
      have h₁' := hf 1
      norm_num [pack, fieldBase] at h₁' hlow ⊢
      omega
    rw [ite_eq_right (by omega : k ≠ 8), Nat.div_eq_of_lt
      (hlarge.trans_le (Nat.pow_le_pow_right hpos (by omega : 9 ≤ k))), Nat.zero_mod]

/-- Decoding a packed number agrees with evaluating its three bounded fields. -/
private theorem dec_pack (z e : ℂ) (f : Fin 3 → ℕ) (hf : ∀ a, f a < fieldBase) :
    fieldValue z e (pack f) = evalFields z e f := by
  have hh (k : ℕ) : (fieldAt (pack f) k : ℂ) * z ^ (k % 8) * e ^ (k / 8) =
      (if k = 0 then (f 0 : ℂ) else 0) + (if k = 1 then (f 2 : ℂ) * z else 0) +
        (if k = 8 then (f 1 : ℂ) * e else 0) := by
    rw [fd_pack f hf]
    rcases eq_or_ne k 0 with rfl | h₀
    · simp
    rcases eq_or_ne k 1 with rfl | h₁
    · simp
    rcases eq_or_ne k 8 with rfl | h₈
    · simp
    · simp [h₀, h₁, h₈]
  simp only [fieldValue, hh, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  norm_num [evalFields]
  ac_rfl

/-- A contribution with just one populated field. -/
private def singleField (v m : ℕ) (i : Fin 3) : ℕ := if (i : ℕ) = v then m else 0

/-- Adding field vectors adds their packed natural numbers. -/
private theorem pack_add (f g : Fin 3 → ℕ) : pack (f + g) = pack f + pack g := by
  simp only [pack, Pi.add_apply, Nat.add_mul]
  ac_rfl

/-- Evaluating field vectors commutes with addition. -/
private theorem evalFields_add (z e : ℂ) (f g : Fin 3 → ℕ) :
    evalFields z e (f + g) = evalFields z e f + evalFields z e g := by
  simp only [evalFields, Pi.add_apply, Nat.cast_add]
  ring

/-- A single in-range field packs and evaluates with the prescribed monomial. -/
private theorem singleField_spec {v : ℕ} (hv : v < 3) (m : ℕ) (z e : ℂ) :
    pack (singleField v m) = m * fieldUnit v ∧
      evalFields z e (singleField v m) = (m : ℂ) * var e z 0 v := by
  have h₁ : fieldUnit 1 = fieldBase ^ 8 := by
    change (2 : ℕ) ^ 320 = (2 ^ 40) ^ 8
    rw [← pow_mul]
  interval_cases v
  · simp [pack, evalFields, singleField, fieldUnit, var]
  · simp [pack, evalFields, singleField, h₁, var]
  · simp [pack, evalFields, singleField, fieldUnit, fieldBase, var]

/-- Add the entry contributions field by field, with a bound linear in the list length. -/
private theorem packedParts_fields (e z : ℂ) (x : ℕ) (l : List Entry)
    (hl : ∀ u ∈ l, u.1 < 3 ∧ u.2.1 ≤ 14 ∧ u.2.2.natAbs < 4096) :
    ∃ p n : Fin 3 → ℕ, (packedParts x l).1 = pack p ∧ (packedParts x l).2 = pack n ∧
      (∀ i, p i ≤ 15 * 4095 * l.length ∧ n i ≤ 15 * 4095 * l.length) ∧
      evalFields z e p - evalFields z e n =
        (l.map fun u => (u.2.2 : ℂ) * (comp (idx 14 x) u.2.1 : ℂ) * var e z 0 u.1).sum := by
  induction l with
  | nil =>
    refine ⟨0, 0, ?_, ?_, ?_, ?_⟩ <;> simp [packedParts, coefficientForm, DigitForm.value, pack,
        evalFields]
  | cons u l ih =>
    obtain ⟨p, n, hp, hn, hb, he⟩ := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
    obtain ⟨hv, ha, hc⟩ := hl u List.mem_cons_self
    let sp := singleField u.1 (entryParts x u).1
    let sn := singleField u.1 (entryParts x u).2
    obtain ⟨hsp, esp⟩ := singleField_spec hv (entryParts x u).1 z e
    obtain ⟨hsn, esn⟩ := singleField_spec hv (entryParts x u).2 z e
    refine ⟨p + sp, n + sn, ?_, ?_, ?_, ?_⟩
    · rw [packedParts_cons, pack_add, hp, show pack sp = _ from hsp]
    · rw [packedParts_cons, pack_add, hn, show pack sn = _ from hsn]
    · intro i
      have ⟨hp', hn'⟩ := hb i
      have ⟨hup, hun⟩ := entryParts_bound x u hc
      change p i + sp i ≤ _ ∧ n i + sn i ≤ _
      simp only [sp, sn, singleField, List.length_cons]
      split_ifs <;> omega
    · rw [evalFields_add, evalFields_add, show evalFields z e sp = _ from esp,
        show evalFields z e sn = _ from esn, List.map_cons, List.sum_cons, ← he,
        ← entryParts_sub x u ha]
      ring

/-- Sixteen bounded entries fit into each field, so their replay coefficient decodes exactly. -/
private theorem coefficient_eq (e z : ℂ) (x : ℕ) (u : Term) (hlen : u.lin.length ≤ 16)
    (hl : ∀ w ∈ u.lin, w.1 < 3 ∧ w.2.1 ≤ 14 ∧ w.2.2.natAbs < 4096) :
    fieldValue z e (packedParts x u.lin).1 - fieldValue z e (packedParts x u.lin).2 =
      u.coeff e z 0 (idx 14 x) := by
  obtain ⟨p, n, hp, hn, hb, he⟩ := packedParts_fields e z x u.lin hl
  have hlim : 15 * 4095 * u.lin.length < fieldBase := by
    norm_num [fieldBase]
    omega
  rw [hp, hn, dec_pack z e p (fun i => (hb i).1.trans_lt hlim),
    dec_pack z e n (fun i => (hb i).2.trans_lt hlim)]
  exact he

/-- The replay term list is the original term list with coefficients and shifts packed. -/
private theorem tpOf_list (l : List Term) : (templateOf l).list = l.map fun u =>
    (shNum 14 u.sh, (coefficientForm u.lin).1, (coefficientForm u.lin).2.1,
        (coefficientForm u.lin).2.2.1, (coefficientForm u.lin).2.2.2) := by
  induction l with
  | nil => rfl
  | cons u l ih => simp only [templateOf, List.foldr_cons, TemplateTerms.list,
      List.map_cons] at ih ⊢; rw [ih]

/-- The encoded list has the same sum as the original terms at the packed label. -/
private theorem tpOf_val (F : ℕ → ℂ) (z e : ℂ) (x : ℕ) (l : List Term)
    (hl : ∀ u ∈ l, u.lin.length ≤ 16 ∧
      ∀ w ∈ u.lin, w.1 < 3 ∧ w.2.1 ≤ 14 ∧ w.2.2.natAbs < 4096) :
    (templateOf l).val F z e x =
      (l.map fun u => u.coeff e z 0 (idx 14 x) * F (x + shNum 14 u.sh - 16 ^ 14)).sum := by
  rw [TemplateTerms.val, tpOf_list, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  obtain ⟨hlen, hentries⟩ := hl u hu
  exact congrArg (fun c : ℂ => c * F (x + shNum 14 u.sh - 72057594037927936))
    (coefficient_eq e z x u hlen hentries)

/-- The packed replay relations are integration-by-parts relations for the integrals. -/
theorem templateSound : TemplateSound := by
  intro k i j q hi hj hhost ht hok hb hc d z hd hz
  have seed {x : ℕ} (hx : validSeed x = true) (hh : x / 2 ^ 56 = q.h) : prob.Seed 14 k x := by
    obtain ⟨hdig, hnum⟩ := okX_bounds hx
    refine ⟨(show x / 2 ^ 56 = k from hh.trans hhost),
      fun a ha => ⟨(hdig a ha).1, (hdig a ha).2.trans (by omega)⟩, ?_⟩
    rw [sec_N k]
    exact hnum
  refine ⟨hok, hb, ?_, ?_⟩
  · intro x hx _ r hr
    rw [ht, tpOf_list] at hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
    obtain ⟨a, b, hab⟩ := mem_relTerms hu
    rw [sec_K k] at hab
    change DigitsLe (x + shNum 14 u.sh - 72057594037927936)
    rw [hab]
    exact shifted_good (okX_bounds hx).1 a b
  · intro x hx hh
    rw [ht, tpOf_val]
    · exact relation_pack hd hz k 0 hi hj (seed hx hh)
    · intro u hu
      obtain ⟨hlen, hb⟩ := relation_bounds hu
      refine ⟨hlen, fun w hw => ⟨(hb w hw).1, (hb w hw).2, ?_⟩⟩
      exact Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc u hu) w hw)

end QED.FourLoop.GroupV.Path

end
