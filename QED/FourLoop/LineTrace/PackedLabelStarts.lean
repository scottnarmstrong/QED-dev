/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLabelRuns
public import QED.FourLoop.LineTrace.PackedRuns

/-! # The change from scalar products to labels: the first and the last registers

* `clean_spec`: the test on the bits of a stored register;
* `start_closed`, `start_open`: **the stored registers of a word get their claims**, and the values
  of these claims are the numbers in `packed_reading`;
* `lineTest`: the test of the scalar products and of the transfer against the line. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof
open QED.FourLoop.LineTrace (Data Gram linOf dataAt enc transferDot sideSign lineAt dig_enc enc_lt
    Point)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Mv LP Blk)
open PackedTest.Lab
theorem K_room : 79 ≤ PackedTest.K := by decide +kernel
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.grade
    PackedTest.bd PackedTest.offs PackedTest.high

/-! ### The bits of a stored register -/

theorem keyed_mono {P Q : ℕ → Prop} (h : ∀ k, P k → Q k) {S : St} (hS : Keyed P S) : Keyed Q S :=
  keyed_iff.mpr fun k hk => h k (hS.at k hk)

theorem clean_spec {N bad : ℕ} (hb : bad < 2 ^ 79) {t : Blk} (ht : StFits t)
    (h : PackedTest.clean N bad t = true) :
    Keyed (fun k => k &&& bad = 0) (st t) := by
  induction t with
  | nil => exact Submodule.zero_mem _
  | cons c n x tl ih =>
    obtain ⟨h1, h⟩ := cif_true h
    obtain ⟨h2, h⟩ := cif_true h
    obtain ⟨h3, h⟩ := cif_true h
    have h1 : n ≤ N := Nat.le_of_ble_eq_true h1
    have h2 : bad >>> PackedTest.E &&& c = 0 := Nat.eq_of_beq_eq_true h2
    rw [Nat.shiftRight_eq_div_pow] at h2
    have h3 : x &&& (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (bad <<< PackedTest.V) = 0 := Nat.eq_of_beq_eq_true h3
    refine Submodule.add_mem _ ?_ (ih ht.2 h)
    rw [arr, laneSum]
    refine sum_mem fun i hi => ?_
    by_cases hin : i < n
    · refine Finsupp.single_mem_supported _ _ ?_
      have hC : bad <<< PackedTest.V < 2 ^ PackedTest.w := by
        rw [Nat.shiftLeft_eq, w_eq, pow_add, Nat.mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (hb.trans_le (Nat.pow_le_pow_right two_pos K_room))
            (by positivity)
      have h4 : lane x i &&& bad <<< PackedTest.V = 0 := by
        have h5 : lane (x &&& (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
            (bad <<< PackedTest.V)) i = 0 := by rw [h3, lane, digit, Nat.zero_div, Nat.zero_mod]
        rw [lane, digit_land] at h5
        have h6 := lane_const hC N n i
        rw [ite_eq_left ⟨hin, by omega⟩] at h6
        rw [← h6]; exact h5
      rw [Nat.shiftLeft_eq, and_shift] at h4
      have h7 := Nat.mul_eq_zero.mp h4
      change key (lane x i) + c * 2 ^ PackedTest.E &&& bad = 0
      have h8 : key (lane x i) &&& bad = 0 := h7.resolve_right (by positivity)
      have h9 : c * 2 ^ PackedTest.E &&& key (lane x i) = 0 := by
        rw [Nat.and_comm]
        exact ht.1.head i
      rw [Nat.add_comm, land_add h9 h8, Nat.and_comm, and_shift, h2, Nat.zero_mul]
    · have h8 : lane x i = 0 := by
        rw [lane, digit, Nat.div_eq_of_lt, Nat.zero_mod]
        exact ht.1.lt.trans_le (Nat.pow_le_pow_right two_pos
            (Nat.mul_le_mul_left _ (Nat.le_of_not_lt hin)))
      rw [h8, rec1_zero]; exact Submodule.zero_mem _

/-- The bits of the test, digit by digit. -/
theorem bad_spec {F : List (ℕ × ℕ)} {t : Tail} (h : okBad F t = true) {k : ℕ} (hk : k &&& bad F t =
    0) (hk' : k / 2 ^ PackedTest.E < 2 ^ 36) :
    (∀ v < 14, k % 2 ^ PackedTest.E / 8 ^ v % 8 < 2 ^ wd F v) ∧ 2 ^ 15 ∣ k / 2 ^ PackedTest.E ∧
        tok t (k / 2 ^ PackedTest.E / 2 ^ 15) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ h
  have h1 := List.all_eq_true.mp h1
  have h2 := of_decide_eq_true h2
  have hd (n i : ℕ) : (k / 2 ^ n % 2 ^ i) &&& (bad F t / 2 ^ n % 2 ^ i) = 0 := by
    rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow, hk, Nat.zero_div, Nat.zero_mod]
  have key {a b : ℕ} (hk' : a < 2 ^ 36) (h2 : b / 2 ^ 43 = 2 ^ 36 - 1 - 0) (h5 : a &&&
      (b / 2 ^ 43 % 2 ^ 36) = 0) :
      2 ^ 15 ∣ a ∧ a / 2 ^ 15 = 0 := by
    have h7 : a &&& (2 ^ 36 - 1) = 0 := by rw [h2] at h5; exact h5
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hk'] at h7
    rw [h7]
    exact ⟨dvd_zero _, Nat.zero_div _⟩
  constructor
  · intro v hv
    obtain ⟨h3, h4⟩ := of_decide_eq_true (h1 v (List.mem_range.mpr hv))
    have h5 := hd (3 * v) 3
    rw [← digit_low k hv]
    rw [pow_mul, show 2 ^ 3 = 8 from rfl, h3, ← show 2 ^ 3 = 8 from rfl, ← pow_mul] at h5
    have h6 : k / 2 ^ (3 * v) % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have : ∀ w ≤ 3, ∀ x < 8, x &&& (8 - 2 ^ w) = 0 → x < 2 ^ w := by decide
    exact this _ h4 _ h6 h5
  · have h5 := hd PackedTest.E 36
    rw [Nat.mod_eq_of_lt hk', show 2 ^ PackedTest.E = 2 ^ 43 by rw [E_eq]] at h5
    rw [show 2 ^ PackedTest.E = 2 ^ 43 by rw [E_eq]] at hk' ⊢
    generalize k / 2 ^ 43 = a at h5 hk' ⊢
    cases t with
    | opn Q =>
      replace h2 : bad F (.opn Q) / 2 ^ 43 = 2 ^ 36 - 1 - 7 * 2 ^ 15 := h2
      rw [h2] at h5
      have h7 : a &&& ((2 ^ 36 - 1 - 7 * 2 ^ 15) % 2 ^ 36) = 0 := h5
      have h8 : a % 2 ^ 15 = 0 := by
        rw [← Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 15 - 1 = ((2 ^ 36 - 1 - 7 * 2 ^ 15) % 2 ^ 36)
            &&& (2 ^ 15 - 1) by decide,
          ← Nat.and_assoc, h7, Nat.zero_and]
      have h9 : a / 2 ^ 18 = 0 := by
        have h10 : a / 2 ^ 18 < 2 ^ 18 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hk')
        rw [← Nat.mod_eq_of_lt h10, ← Nat.and_two_pow_sub_one_eq_mod,
          show 2 ^ 18 - 1 = ((2 ^ 36 - 1 - 7 * 2 ^ 15) % 2 ^ 36) / 2 ^ 18
              by decide, ← Nat.and_div_two_pow, h7, Nat.zero_div]
      refine ⟨Nat.dvd_of_mod_eq_zero h8, ?_⟩
      change a / 2 ^ 15 < 8
      omega
    | one => exact key hk' h2 h5
    | vec q => exact key hk' h2 h5
theorem bad_lt (F : List (ℕ × ℕ)) (t : Tail) : bad F t < 2 ^ 79 := by
  have key (a b : ℕ) : 2 ^ 79 - 1 - a - b < 2 ^ 79 := by omega
  exact key _ _

/-! ### The claims of the first registers -/

/-- The keys of a register without open indices. -/
theorem start_closed {a : WS} {b D : ℕ} {t : Blk} (h : Stored a b D t) (hs : a.2 ≤ 13)
    {F : List (ℕ × ℕ)}
    (hF : okBad F .one = true) {N : ℕ} (hc : PackedTest.clean N (bad F .one) t = true) : Keyed
        (ok (.start F .one)) (st t) := by
  obtain ⟨⟨_, _, M, h1⟩, h2, _⟩ := h
  have h3 := clean_spec (bad_lt F .one) h1.fits hc
  refine keyed_iff.mpr fun k hk => ?_
  obtain ⟨b', t', e, h4, h5, h6, rfl⟩ := (Finsupp.mem_supported _ _).mp h2 hk
  have h7 := h3.at _ hk
  have he := lt_E h5
  obtain ⟨h8, h9, h10⟩ := bad_spec hF h7 (key_code he ▸ (enc_lt h4.lt h4.dig_lt).trans
      (by norm_num))
  rw [ok]
  refine ⟨?_, ?_, h9, h10, h8⟩
  · rw [code_mod he]; exact h5
  · rw [code_mod he, show lim6 .one = 6 from rfl]; omega
/-- The keys of a register with the open index `1`. -/
theorem start_open {a : WS} {b D : ℕ} {t : Blk} (h : Stored a b D t) (ho : a.1.o = [1])
    (hs : a.2 ≤ 12) {F : List (ℕ × ℕ)}
    {Q : List ℕ} (hF : okBad F (.opn Q) = true) {N : ℕ} (hc : PackedTest.clean N (bad F (.opn Q)) t
        = true) :
    Keyed (ok (.start F (.opn Q))) (st t) := by
  obtain ⟨⟨_, _, M, h1⟩, h2, _⟩ := h
  have h3 := clean_spec (bad_lt F _) h1.fits hc
  refine keyed_iff.mpr fun k hk => ?_
  obtain ⟨b', t', e, h4, h5, h6, rfl⟩ := (Finsupp.mem_supported _ _).mp h2 hk
  have h7 := h3.at _ hk
  have he := lt_E h5
  obtain ⟨h8, h9, h10⟩ := bad_spec hF h7 (key_code he ▸ (enc_lt h4.lt h4.dig_lt).trans
      (by norm_num))
  rw [ok]
  refine ⟨?_, ?_, h9, h10, h8⟩
  · rw [code_mod he]; exact h5
  · rw [code_mod he]
    rw [key_code he] at h9 h10
    have h11 : 1 ≤ gens b' t' := by
      have h12 : t' 1 = enc b' t' / 2 ^ 15 % 16 :=
          (dig_enc h4.lt h4.dig_lt (q := 1) (by norm_num)).symm
      have h13 : enc b' t' / 2 ^ 15 < 8 := h10
      have h14 : b' = enc b' t' % 2 ^ 11 := by
        rw [QED.FourLoop.LineTrace.enc_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
            (show b' < 2 ^ 11 from h4.lt)]
      have h15 : b' = 0 := by
        rw [h14]
        exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (by norm_num)).trans h9)
      have h16 : 1 ∈ a.1.o.toFinset := by
        rw [ho]
        exact List.mem_toFinset.mpr (List.mem_singleton.mpr rfl)
      have h17 : gd (t' 1) = 1 := by
        rcases h4.slot 1 (by norm_num) with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, h'⟩ | ⟨_, _, h, _⟩
        · exact absurd h16 h
        · rw [h15] at h; exact absurd h (by simp)
        · exact ite_eq_left ⟨h, h'⟩
        · omega
      have h18 := single_le_sum (f := fun q => gd (t' q)) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (show 1 < 6 by norm_num))
      have h19 : gd (t' 1) ≤ ∑ q ∈ range 6, gd (t' q) := h18
      rw [gens]; omega
    have h20 : 5 ≤ lim6 (.opn Q) := by cases Q <;> exact Nat.le_of_ble_eq_true rfl
    omega
end QED.FourLoop.LineTrace.PackedSound
