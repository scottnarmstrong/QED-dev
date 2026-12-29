/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.TargetValues

/-! # What the register of the stored rows stands for

* `target_spec`: **the register of the stored rows is the stored list of labels with their
  coefficients**, up to the monomial with the exponents 9; its digits have at most 23 bits, and the
  exponents of its keys are below 16. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof
open QED.FourLoop.LineTrace (listAt lab digitAt polyAt)
open QED.FourLoop.GroupV.TargetRows (rowNumbers labelledCoefficients label coefficients chunkRows
    rowAt)
namespace QED.FourLoop.LineTrace.PackedSound
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd

/-! ### The rows of the list -/
theorem digit_first {W : ℕ} (hW : W = 8192) {s a i : ℕ} (hi : i < 32) : digit 256 (s + a * 2 ^ W) i
    = digit 256 s i := by
  have h : a * 2 ^ W = a * 2 ^ (W - 256 * i - 256) * 2 ^ 256 * 2 ^ (256 * i) := by
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
  rw [digit, digit, h, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
theorem digit_rest {W : ℕ} (hW : W = 8192) {s a i : ℕ} (hs : s < 2 ^ W) : digit 256 (s + a * 2 ^ W)
    (32 + i) = digit 256 a i := by
  rw [digit, digit, show 256 * (32 + i) = W + 256 *
      i by rw [hW]; ring, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hs, zero_add]
theorem sum_listRange {K : Type*} [AddCommMonoid K] (f : ℕ → K) (n : ℕ) : ((List.range n).map f).sum
    = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem chunks_lt {W : ℕ} (hW : W = 8192) {l : List ℕ}
    (h : (List.rec (motive := fun _ => Bool) true (fun s _ ih =>
        PackedTest.cif (Nat.beq (Nat.shiftRight s 8192) 0) ih false) l : Bool) = true) :
    ∀ s ∈ l, s < 2 ^ W := by
  induction l with
  | nil => exact fun s hs => absurd hs List.not_mem_nil
  | cons s l ih =>
    obtain ⟨h8, h9⟩ := cif_true h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [hW]; exact shift_zero h8
    · exact ih h9 t ht
theorem sum_rows {W : ℕ} (hW : W = 8192) {K : Type*} [AddCommMonoid K] {G : ℕ → K} (h0 : G 0 = 0)
    (l : List ℕ) (hl : ∀ s ∈ l, s < 2 ^ W) :
    ∑ i ∈ range (32 * l.length), G (digit 256 (packL W l) i) = ((rowNumbers l).map G).sum := by
  have h1 (c acc : List ℕ) : ((List.rec acc (fun r _ ih' => bif Nat.beq r 0 then ih' else r :: ih')
      c : List ℕ).map G).sum =
      (c.map G).sum + (acc.map G).sum := by
    induction c with
    | nil => rw [List.map_nil, List.sum_nil, zero_add]
    | cons r c ih =>
      rw [List.map_cons, List.sum_cons, add_assoc, ← ih]
      change ((bif Nat.beq r 0 then _ else r :: _ : List ℕ).map G).sum = _
      cases h : Nat.beq r 0 with
      | true => rw [Nat.beq_eq.mp h, h0, zero_add]; rfl
      | false => rfl
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h2 : ((rowNumbers (s :: l)).map G).sum = ((chunkRows s).map G).sum +
        ((rowNumbers l).map G).sum := h1 (chunkRows s) (rowNumbers l)
    have h3 : ((chunkRows s).map G).sum = ∑ i ∈ range 32, G (digit 256 s i) := by
      rw [chunkRows, show [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
          21, 22, 23, 24, 25,
        26, 27, 28, 29, 30, 31] = List.range 32 from rfl, List.map_map, sum_listRange]; rfl
    rw [h2, h3, ← ih fun t ht => hl t (List.mem_cons_of_mem _ ht), List.length_cons, Nat.mul_succ,
        add_comm (32 * _), sum_range_add]
    change ∑ i ∈ range 32, G (digit 256 (s + packL W l * 2 ^ W) i) +
      ∑ i ∈ range (32 * l.length), G (digit 256 (s + packL W l * 2 ^ W) (32 + i)) = _
    congr 1
    · exact sum_congr rfl fun i hi => by rw [digit_first hW (mem_range.mp hi)]
    · exact sum_congr rfl fun i _ => by rw [digit_rest hW (hl s List.mem_cons_self)]
theorem packL_lt (W : ℕ) (l : List ℕ) (hl : ∀ s ∈ l, s < 2 ^ W) : packL W l < 2 ^ (W * l.length) :=
    by
  induction l with
  | nil => exact Nat.one_pos
  | cons s l ih =>
    have h1 := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have h2 := hl s List.mem_cons_self
    change s + packL W l * 2 ^ W < 2 ^ (W * (l.length + 1))
    rw [Nat.mul_succ, pow_add]
    calc _ < 2 ^ W + packL W l * 2 ^ W := Nat.add_lt_add_right h2 _
      _ = (packL W l + 1) * 2 ^ W := by rw [add_mul, one_mul, add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ h1

theorem okRows_spec {W : ℕ} (hW : W = 8192) {p n : ℕ} {es : PackedTest.NL} {l : List ℕ}
    (h : PackedTest.okRows p n es l = true) :
    PackedTest.isDown es p = true ∧ 32 * l.length ≤ 2 ^ p ∧ n ≤ 2 ^ p ∧ PackedTest.joined l W =
        packL W l ∧
      packL W l < 2 ^ (256 * n) ∧ ∀ s ∈ l, s < 2 ^ W := by
  obtain ⟨h0, h⟩ := cif_true h
  obtain ⟨h1, h⟩ := cif_true h
  obtain ⟨h2, h⟩ := cif_true h
  obtain ⟨h3, h⟩ := cif_true h
  obtain ⟨h4, h5⟩ := cif_true h
  have h0 : p ≤ 28 := Nat.le_of_ble_eq_true h0
  have h2 : 32 * l.length ≤ 1 <<< p := Nat.le_of_ble_eq_true h2
  have h3 : n ≤ 1 <<< p := Nat.le_of_ble_eq_true h3
  rw [Nat.shiftLeft_eq, one_mul] at h2 h3
  have h6 : (2 : ℕ) ^ p ≤ 2 ^ 28 := Nat.pow_le_pow_right two_pos h0
  have h7 : PackedTest.joined l W = packL W l := joined_eq (by omega) W
  refine ⟨h1, h2, h3, h7, ?_, ?_⟩
  · rw [← h7, hW]; exact shift_zero h4
  · exact chunks_lt hW h5

/-- **The register of the stored rows.** -/
theorem target_spec {p n : ℕ} {es : PackedTest.NL} {l : List ℕ} (h : PackedTest.okRows p n es l =
    true) :
    (∀ b, 23 ≤ b → ∃ M, StOk M (2 ^ b) 6 (PackedTest.rowBlk p n es l)) ∧
        Keyed Low (st (PackedTest.rowBlk p n es l)) ∧
    ∀ {K : Type*} [CommRing K] (x : K) (z : ℕ → Kˣ), rd x z (st (PackedTest.rowBlk p n es l)) =
      (((∏ i ∈ range 14, z i ^ 9)⁻¹ : Kˣ) : K) *
          listAt z x ((rowNumbers l).map labelledCoefficients) := by
  obtain ⟨W, hW⟩ : ∃ W, W = 8192 := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := okRows_spec hW h
  set X := packL W l with hX
  have hr (i : ℕ) : digit 256 X i < 2 ^ 256 := Nat.mod_lt _ (by positivity)
  have hx : PackedTest.rowLanes p es l = pack PackedTest.w (2 ^ p) fun i =>
      rowLane (digit 256 X i) := by
    have h7 : X < 2 ^ (256 * 2 ^ p) :=
        h5.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ h3))
    change PackedTest.wide 256 p es (PackedTest.joined l 8192)
        (fun y => PackedTest.laneOf (PackedTest.U (1 <<< p)) y
        (PackedTest.there (PackedTest.U (1 <<< p)) y)) = _
    rw [← hW, h4, wide_eq (by rw [w296]; norm_num) h7 _ h1, Nat.shiftLeft_eq, one_mul]
    exact laneOf_pack fun i _ => hr i
  have hlt : PackedTest.rowLanes p es l < 2 ^ (PackedTest.w * 2 ^ p) := by
    rw [hx]
    exact pack_lt _ _ _ fun i _ => rowLane_lt _
  have hl (i : ℕ) : lane (PackedTest.rowLanes p es l) i = if i < 2 ^ p then rowLane (digit 256 X i)
      else 0 := by
    rw [lane, hx, digit_pack _ _ _ fun i _ => rowLane_lt _]
  have hst : st (PackedTest.rowBlk p n es l) = ∑ i ∈ range (2 ^ p),
      rec1 0 (rowLane (digit 256 X i)) := by
    change arr (0 * 2 ^ PackedTest.E) (PackedTest.rowLanes p es l) + 0 = _
    rw [add_zero, zero_mul, arr, laneSum_eq (rec1_zero 0) hlt]
    exact sum_congr rfl fun i hi => by rw [hl, ite_eq_left (mem_range.mp hi)]
  refine ⟨fun b hb => ⟨2 ^ p, ⟨⟨⟨?_, fun i => ?_⟩, hlt, fun i => ?_⟩, trivial⟩⟩, ?_, fun x z => ?_⟩
  · refine (lt_iff_lanes w_pos).mpr fun i hi => ?_
    have h7 := hl i
    rw [(lt_iff_lanes (by norm_num : 0 < 256)).mp h5 i hi, rowLane_zero, ite_self] at h7
    exact h7
  · change key _ &&& (0 : ℕ) * 2 ^ PackedTest.E = 0
    rw [zero_mul, Nat.and_zero]
  · rw [hl]
    split_ifs
    · exact (bdd_row _).mono (Nat.pow_le_pow_right two_pos hb) le_rfl
    · rw [pv_zero]; exact bdd_zero _ _
  · rw [hst]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h : digit 256 X i = 0
    · rw [h, rowLane_zero, rec1_zero]; exact Submodule.zero_mem _
    · rw [rec1_row h]
      exact Finsupp.single_mem_supported _ _ (low_keyOf fun j =>
          by have := dg_le (digit 256 X i) j; omega)
  · have h7 : ∑ i ∈ range (2 ^ p), rowVal x z (digit 256 X i) = ∑ i ∈ range (32 * l.length),
        rowVal x z (digit 256 X i) := by
      refine (sum_subset (range_mono h2) fun i _ hi => ?_).symm
      have h8 : X < 2 ^ (256 * (32 * l.length)) := by
        rw [← mul_assoc, show 256 * 32 = W from hW.symm]
        exact packL_lt W l h6
      rw [(lt_iff_lanes (by norm_num : 0 < 256)).mp h8 i (by simpa using hi), rowVal,
          ite_eq_left rfl]
    rw [hst, rd, map_sum]
    change ∑ i ∈ range (2 ^ p), rd x z (rec1 0 (rowLane (digit 256 X i))) = _
    simp only [rd_row]
    rw [← mul_sum, h7, sum_rows hW (by rw [rowVal, ite_eq_left rfl]) l h6, listAt, List.map_map]
    congr 2
    refine List.map_congr_left fun r hr => ?_
    have h8 : r ≠ 0 := by
      have h9 (c acc : List ℕ) (ha : 0 ∉ acc) : 0 ∉
          (List.rec acc (fun r _ ih' => bif Nat.beq r 0 then ih' else r :: ih') c : List ℕ) := by
        induction c with
        | nil => exact ha
        | cons r c ih =>
          change 0 ∉ (bif Nat.beq r 0 then _ else r :: _ : List ℕ)
          cases h : Nat.beq r 0 with
          | true => exact ih
          | false =>
            intro h10
            rcases List.mem_cons.mp h10 with h11 | h11
            · rw [← h11] at h; exact Bool.false_ne_true h.symm
            · exact ih h11
      have h10 : 0 ∉ rowNumbers l := by
        clear * - h9
        induction l with
        | nil => exact List.not_mem_nil
        | cons s l ih => have h12 := h9 (chunkRows s) (rowNumbers l) ih; exact h12
      exact fun h => h10 (h ▸ hr)
    rw [rowVal, ite_eq_right h8]; rfl
end QED.FourLoop.LineTrace.PackedSound
