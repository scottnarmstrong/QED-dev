/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedSteps
public import QED.FourLoop.LineTrace.PackedTables
public import QED.FourLoop.LineTrace.PackedProgramTest

/-! # The test of a program gives its conditions -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (NL)

theorem okV_spec {v : NL} (h : PackedTest.okV v = true) : (∀ e ∈ nlist v, e < 5) ∧
    (nlist v).Nodup := by
  induction v with
  | nil => exact ⟨fun e he => absurd he List.not_mem_nil, List.nodup_nil⟩
  | cons e tl ih =>
    obtain ⟨h1, h2⟩ := cif_true h
    have h3 : PackedTest.cif (PackedTest.mem tl e) false (PackedTest.okV tl) = true := h2
    cases hm : PackedTest.mem tl e with
    | true => rw [hm] at h3; exact absurd h3 Bool.false_ne_true
    | false =>
      rw [hm] at h3
      obtain ⟨h4, h5⟩ := ih h3
      refine ⟨fun a ha => ?_, List.nodup_cons.mpr ⟨fun he => ?_, h5⟩⟩
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact Nat.le_of_ble_eq_true h1
        · exact h4 a ha
      · rw [mem_iff.mpr he] at hm; exact Bool.false_ne_true hm.symm

theorem okT_spec {ts : NL} (h : PackedTest.okT ts = true) : ∀ t ∈ nlist ts,
    (1 ≤ t ∧ t ≤ 5) ∨ (8 ≤ t ∧ t < 14) := by
  induction ts with
  | nil => exact fun t ht => absurd ht List.not_mem_nil
  | cons a tl ih =>
    obtain ⟨h1, h2⟩ := cif_true h
    obtain ⟨h3, h4⟩ := cif_true h2
    have h1 := Nat.le_of_ble_eq_true h1
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have h3 : PackedTest.cif (Nat.ble t 5) true (PackedTest.cif (Nat.ble 8 t) (Nat.ble t 13)
          false) = true := h3
      cases h5 : Nat.ble t 5 with
      | true => exact .inl ⟨h1, Nat.le_of_ble_eq_true h5⟩
      | false =>
        rw [h5] at h3
        obtain ⟨h6, h7⟩ := cif_true h3
        exact .inr ⟨Nat.le_of_ble_eq_true h6, Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h7)⟩
    · exact ih h4 t ht

theorem okI_spec {i : PackedTest.Ins} (h : PackedTest.okI i = true) : InsOk i := by
  cases i with
  | one => trivial
  | vec v ls => exact okV_spec h
  | opn q ls => exact Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h)
  | cls q ts ls =>
    obtain ⟨h1, h2⟩ := cif_true h
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h1), okT_spec h2⟩
  | mon mask val dn up =>
    have h : mask >>> 35 = 0 := Nat.beq_eq.mp h
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h
    exact h.resolve_left (by norm_num)

theorem okS_spec {s : PackedTest.Sum} (h : PackedTest.okS s = true) : SumAll InsOk s := by
  induction s with
  | nil => trivial
  | cons p r i j tl ih =>
    obtain ⟨h1, h2⟩ := cif_true h
    exact ⟨okI_spec h1, ih h2⟩

/-- **The test of the program gives the conditions of `packed_test`.** -/
theorem okP_spec {l : PackedTest.Prog} (h : PackedTest.okP l = true) : ProgAll InsOk l := by
  induction l with
  | nil => trivial
  | cons g b D R s h' tl ih =>
    obtain ⟨h1, h2⟩ := cif_true h
    exact ⟨okS_spec h1, ih h2⟩

end QED.FourLoop.LineTrace.PackedSound
