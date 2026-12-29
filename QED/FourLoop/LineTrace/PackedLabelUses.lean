/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelValues

/-! # The change from scalar products to labels: the other uses

* `con_spec`, `zer_spec`: the contraction of the open index with the transfer;
* `wei_spec`: the change from the halves of the labels to the labels;
* `fin_spec`: the inverse labels;
* `use_spec`: **every use is right**. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.LineTrace (Data Gram linOf dataAt)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest.Lab
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high
variable {K : Type*} [CommRing K] {δ : K} {two : Kˣ} {u : ℕ → Kˣ} {P : Par}

/-- The sum over the blocks of a list. -/
theorem sum_blocks {ι : Type*} (L : List ι) (g : ι → List MT) (h : MT → K) :
    ((L.flatMap g).map h).sum = (L.map fun k => ((g k).map h).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.sum_cons]
/-- One of the five values of the open index. -/
theorem sum_five (a : ℕ) (X : ℕ → K) :
    ((List.range 5).map fun k => if a = k + 1 then X k else 0).sum = if 1 ≤ a ∧ a ≤
        5 then X (a - 1) else 0 := by
  by_cases h : 1 ≤ a ∧ a ≤ 5
  · obtain ⟨h1, h2⟩ := h
    interval_cases a <;> simp [List.range_succ]
  · rw [ite_eq_right h]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    have := List.mem_range.mp hk
    exact ite_eq_right (by omega)
/-- One component of the transfer is taken from the tail. -/
theorem tval_less {Q : List ℕ} {q : ℕ} (h : q ∈ Q) (hq : q < 5) (a : ℕ) :
    tval u P (.opn Q) a = tval u P (.opn (less Q q)) a + if 1 ≤ a ∧ a ≤ 5 then cf u P q *
        linOf u (P.G q (a - 1)) else 0 := by
  rw [tval, tval]
  by_cases ha : 1 ≤ a ∧ a ≤ 5
  · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha, ← add_sum_erase _ _ (mem_range.mpr hq),
        ite_eq_left h,
      ← add_sum_erase _ (fun x => if x ∈ less Q q then _ else 0) (mem_range.mpr hq),
          ite_eq_right fun h => (mem_less.mp h).2 rfl,
      zero_add, add_comm]
    congr 1
    refine sum_congr rfl fun x hx => if_congr ⟨fun h => mem_less.mpr ⟨h, (mem_erase.mp hx).1⟩,
        fun h => (mem_less.mp h).1⟩ rfl rfl
  · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha, add_zero]

theorem moveTo_eq {t : MT} {c c' d e : ℕ} (hd' : t.dn = d) (h : c' + d = c) :
    moveTo t (c * 2 ^ PackedTest.E + e) = c' * 2 ^ PackedTest.E + (e + t.up) := by
  rw [move_key (by omega), show c - t.dn = c' by omega]
/-- The terms of a contraction. -/
def conT (p j k : ℕ) (x : ℕ × ℤ) : MT := ⟨x.2, 7 * 2 ^ p, (k + 1) * 2 ^ p, (k + 1) * 2 ^ p, un x.1,
    j⟩
theorem con_takes {p a e j k : ℕ} (ha : a < 8) (he : e < 2 ^ 42) (x : ℕ × ℤ) :
    Takes (conT p j k x) (2 ^ p * a * 2 ^ PackedTest.E + e) ↔ a = k + 1 := by
  rw [Takes, key_code (lt_E he)]
  change 2 ^ p * a &&& (2 ^ 3 - 1) * 2 ^ p = (k + 1) * 2 ^ p ↔ _
  rw [and_shift, Nat.mul_div_cancel_left _ (by positivity), Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt ha]
  exact Nat.mul_left_inj (by positivity)
theorem con_move {p e j k q : ℕ} (h1 : e < 2 ^ 42) (h2 : ds e ≤ 5) {x : ℕ × ℤ} (hz : x.1 ≤ 14) :
    ok (.fld 0 [] none (.vec q)) (moveTo (conT p j k x) (2 ^ p * (k + 1) * 2 ^ PackedTest.E + e)) ∧
      val δ two u P (.fld 0 [] none (.vec q))
          (moveTo (conT p j k x) (2 ^ p * (k + 1) * 2 ^ PackedTest.E + e)) =
        lowz u e * unit u x.1 * cf u P q := by
  obtain ⟨a1, a2, a3⟩ := un_add (u := u) hz ⟨h1, by omega⟩
  have e2 : moveTo (conT p j k x) (2 ^ p * (k + 1) * 2 ^ PackedTest.E + e) = 0 * 2 ^ PackedTest.E +
      (e + un x.1) :=
    moveTo_eq (t := conT p j k x) (mul_comm _ _) (Nat.zero_add _)
  rw [e2, ← a3]
  constructor
  · rw [ok, code_mod (lt_E a1), key_code (lt_E a1), Nat.zero_div, fs, rest]
    exact ⟨a1, dvd_zero _, (add_zero _).le.trans (a2.trans (Nat.succ_le_succ h2)), rfl⟩
  · rw [val, code_mod (lt_E a1), key_code (lt_E a1), Nat.zero_div, fv, tval]
    exact ite_eq_left trivial

theorem con_spec {p j q : ℕ} {J : Option (List ℕ)} {Q : List ℕ} (hq : q < 5) (h : q ∈ Q)
    (hs : (List.range 5).all (fun k => small (P.G q k)) = true) :
    Right δ two u P (.fld 0 [] none (.vec q)) (.fld p [] J (.opn Q)) (.fld p [] J (.opn (less Q q)))
      ((List.range 5).flatMap fun k => (P.G q k).map (conT p j k)) := by
  intro k hk
  refine ⟨⟨hk.1, hk.2.1, hk.2.2.1.trans (lim6_sub fun x hx => (mem_less.mp hx).1), hk.2.2.2⟩, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hk
  rw [lim6_mem h] at h3
  obtain ⟨a, ha⟩ := h2
  set e := k % 2 ^ PackedTest.E with he
  have hk' : k = 2 ^ p * a * 2 ^ PackedTest.E + e := by rw [← ha, he, key_parts]
  have h5 : k / 2 ^ PackedTest.E / 2 ^ p = a := by
    rw [ha]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [h5] at h3 h4
  have h4 : a < 8 := h4
  have h6 : ds e ≤ 5 := (Nat.le_add_right _ _).trans h3
  clear_value e
  have hz {k : ℕ} (hk : k ∈ List.range 5) {x : ℕ × ℤ} (hx : x ∈ P.G q k) : x.1 ≤ 14 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hs k hk) x hx)
  constructor
  · rw [val, val, h5, ← he, fv, fv, tval_less h hq, mul_add, sum_blocks]
    rw [ite_eq_left (show hd [] J a from trivial), ite_eq_left (show hd [] J a from trivial)]
    congr 1
    have h7 := sum_five a fun k => cf u P q * linOf u (P.G q k)
    beta_reduce at h7
    rw [← h7, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    rw [sum_takes (P.G q i) (conT p j i) k _ (fun x => lowz u e * cf u P q *
        ((x.2 : K) * unit u x.1)) (a = i + 1)
      (fun x _ => by rw [hk']; exact con_takes h4 h1 x) fun x hx hai => ?_]
    · rw [mul_ite, mul_zero, List.sum_map_mul_left, ← linOf_eq, mul_assoc]
    · subst hai
      rw [hk', (con_move h1 h6 (hz hi hx)).2, show (conT p j i x).c = x.2 from rfl]
      ring
  · intro t' ht' hs'
    obtain ⟨i, hi, ht'⟩ := List.mem_flatMap.mp ht'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht'
    rw [hk'] at hs' ⊢
    obtain rfl := (con_takes h4 h1 x).mp hs'
    exact (con_move (δ := δ) (two := two) (u := u) (P := P) h1 h6 (hz hi hx)).1

/-! ### The test with the component `0` -/

theorem gk_un : ∀ i < 5, PackedTest.gk 0 i = un i := by decide +kernel
theorem zer_spec {j : ℕ} {F : List (ℕ × ℕ)} {Q : List ℕ} (hs : (dataAt δ u P.G).Symm)
    (h1 : (dataAt δ u P.G).gram 0 0 = 1)
    (h : 0 ∈ Q) : Right δ two u P .waste (.start F (.opn Q)) (.start F (.opn (less Q 0)))
      ((List.range 5).map fun k => ⟨1, 15 * 2 ^ 15, (k + 1) * 2 ^ 15, (k + 1) * 2 ^ 15, un k, j⟩) :=
          by
  intro k hk
  refine ⟨⟨hk.1, hk.2.1.trans (lim6_sub fun x hx => (mem_less.mp hx).1), hk.2.2.1, hk.2.2.2.1,
      hk.2.2.2.2⟩, ?_, fun _ _ _ => trivial⟩
  obtain ⟨h2, h3, ⟨a, ha⟩, h4, _⟩ := hk
  set e := k % 2 ^ PackedTest.E with he
  have hk' : k = 2 ^ 15 * a * 2 ^ PackedTest.E + e := by rw [← ha, he, key_parts]
  have h5 : k / 2 ^ PackedTest.E / 2 ^ 15 = a := by
    rw [ha]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [h5] at h4
  have h4 : a < 8 := h4
  have h6 : Expo e := ⟨h2, h3.trans (lim6_le _)⟩
  clear_value e
  rw [val, val, h5, ← he, tval_less h (by norm_num), mul_add]
  congr 1
  have h7 := sum_five a fun i => mon (dataAt δ u P.G) e * (cf u P 0 * linOf u (P.G 0 i))
  beta_reduce at h7
  rw [mul_ite, mul_zero, ← h7, List.map_map]
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.mp hi
  have h8 : Takes ⟨1, 15 * 2 ^ 15, (i + 1) * 2 ^ 15, (i + 1) * 2 ^ 15, un i, j⟩ k ↔ a = i + 1 := by
    rw [hk', Takes, key_code (lt_E h2)]
    change 2 ^ 15 * a &&& (2 ^ 4 - 1) * 2 ^ 15 = _ ↔ _
    rw [and_shift, Nat.mul_div_cancel_left _ (by positivity), Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (by omega)]
    exact Nat.mul_left_inj (by positivity)
  rw [Function.comp_apply]
  by_cases hai : a = i + 1
  · rw [ite_eq_left hai, ite_eq_left (h8.mpr hai)]
    have h9 := (h6.add (i := 0) (j := i) (by norm_num) hi).1
    have h10 := mon_add hs h1 h6 (i := 0) (j := i) (by norm_num) hi
    rw [gk_un i hi] at h9 h10
    have e2 : moveTo ⟨1, 15 * 2 ^ 15, (i + 1) * 2 ^ 15, (i + 1) * 2 ^ 15, un i, j⟩ k = 0 *
        2 ^ PackedTest.E + (e + un i) := by
      rw [hk', hai]; exact moveTo_eq (d := 2 ^ 15 * (i + 1)) (mul_comm _ _) (Nat.zero_add _)
    rw [e2, val, code_mod (lt_E h9), h10, Int.cast_one, one_mul, show (dataAt δ u P.G).gram 0 i =
        linOf u (P.G 0 i) from rfl]
    ring
  · rw [ite_eq_right hai, ite_eq_right fun h => hai (h8.mp h)]

/-! ### The labels in place of their halves -/

theorem lowz_dbl (e : ℕ) : lowz (dbl two u) e = (two : K) ^ ds e * lowz u e := by
  rw [lowz, lowz, ds, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [dbl, Units.val_mul, mul_pow]
theorem wei_spec {j : ℕ} {t : Tail} (h2 : (two : K) = 2) : Right δ two u P (.lab t) (.cnt t) .dead
    ((List.range 7).map fun d => ⟨(2 ^ (6 - d) : ℕ), 127, d, d, 0, j⟩) := by
  intro k hk
  refine ⟨trivial, ?_⟩
  obtain ⟨h1, h3⟩ := hk
  set e := k % 2 ^ PackedTest.E with he
  have hk' : k = ds e * 2 ^ PackedTest.E + e := by rw [← h3, he, key_parts]
  clear_value e
  have hT (d : ℕ) : Takes ⟨(2 ^ (6 - d) : ℕ), 127, d, d, 0, j⟩ k ↔ d = ds e := by
    rw [Takes, h3]
    change ds e &&& (2 ^ 7 - 1) = d ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have := h1.2; omega)]
    exact eq_comm
  have hm : moveTo ⟨(2 ^ (6 - ds e) : ℕ), 127, ds e, ds e, 0, j⟩ k = 0 * 2 ^ PackedTest.E + e := by
    conv_lhs => rw [hk']
    exact moveTo_eq rfl (Nat.zero_add _)
  constructor
  · rw [val, val, zero_add, ← he, List.map_map]
    have h5 : ds e ∈ range 7 := mem_range.mpr (by have := h1.2; omega)
    have h6 := sum_eq_single (s := range 7) (f := fun d : ℕ => if d = ds e then lowz u e *
        tval u P t 0 else 0) (ds e)
      (fun b _ hb => ite_eq_right hb) (fun h => absurd h5 h)
    rw [ite_eq_left rfl] at h6
    rw [← h6, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine sum_congr rfl fun d _ => ?_
    rw [Function.comp_apply]
    by_cases hd' : d = ds e
    · rw [ite_eq_left hd', ite_eq_left ((hT d).mpr hd'), hd', hm, val, code_mod h1.lt, lowz_dbl, h2]
      have h7 : (2 : K) ^ (6 - ds e) * 2 ^ ds e * ((two⁻¹ : Kˣ) : K) ^ 6 = 1 := by
        rw [← pow_add, Nat.sub_add_cancel h1.2, ← h2, ← mul_pow, Units.mul_inv, one_pow]
      push_cast
      linear_combination (-(lowz u e * tval u P t 0)) * h7
    · rw [ite_eq_right hd', ite_eq_right fun h => hd' ((hT d).mp h)]
  · intro t' ht' hs'
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht'
    obtain rfl := (hT d).mp hs'
    rw [hm, ok, code_mod h1.lt, key_code h1.lt]
    exact ⟨h1, rfl⟩
end QED.FourLoop.LineTrace.PackedSound
