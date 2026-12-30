/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedRecords

/-! # The array of a step: network, rows, regions

If the test of the regions is true, the new blocks have the sum of the array, for every meaning, and
only keys of the array. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL Reg)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd
    PackedTest.offs PackedTest.high

/-! ### Bits -/

theorem lanes_ext {x y : ℕ} (h : ∀ i, lane x i = lane y i) : x = y := by
  obtain ⟨n, hx, hy⟩ := exists_bound w_pos x y
  rw [← pack_unique PackedTest.w n x hx, ← pack_unique PackedTest.w n y hy]
  exact pack_congr _ _ fun i _ => h i

/-- If all bits of `b` are in `a`, then `a - b` has none of them. -/
theorem sub_of_land {a b : ℕ} (h : a &&& b = b) : b ≤ a ∧ (a - b) &&& b = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Nat.zero_and] at h
      exact ⟨h ▸ le_rfl, by rw [← h]; rfl⟩
    · have h1 : a / 2 &&& b / 2 = b / 2 := by rw [← Nat.and_div_two, h]
      have h2 : a % 2 &&& b % 2 = b % 2 := by
        have := Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
        rw [pow_one, h] at this
        exact this.symm
      obtain ⟨h3, h4⟩ := ih (a / 2) (by omega) h1
      have h5 : b % 2 ≤ a % 2 := by rw [← h2]; exact Nat.and_le_left
      have h6 : (a - b) / 2 = a / 2 - b / 2 := by omega
      have h7 : (a - b) % 2 = a % 2 - b % 2 := by omega
      refine ⟨by omega, ?_⟩
      have h8 : ((a - b) &&& b) / 2 = 0 := by rw [Nat.and_div_two, h6, h4]
      have h9 : ((a - b) &&& b) % 2 = 0 := by
        have := Nat.and_mod_two_pow (a := a - b) (b := b) (n := 1)
        rw [pow_one] at this
        rw [this, h7]
        rcases Nat.mod_two_eq_zero_or_one a with e | e <;> rcases Nat.mod_two_eq_zero_or_one b with
            e' | e' <;>
          rw [e, e'] at * <;> rfl
      omega

theorem and_shift (x c n : ℕ) : (x &&& c * 2 ^ n) = (x / 2 ^ n &&& c) * 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : n ≤ i
  · simp [Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, h]
  · simp [Nat.testBit_mul_two_pow, h]

/-! ### Masks -/

/-- A constant in the first `n` lanes, as far as there are lanes. -/
theorem lane_const {C : ℕ} (hC : C < 2 ^ PackedTest.w) (N n i : ℕ) :
    lane ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * C) i = if i < n ∧ i <
        N then C else 0 := by
  have h (j : ℕ) : lane (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) j = if j < n ∧ j <
      N then 1 else 0 := by
    rw [lane_first, U_eq, lane, lane_ones w_pos]
    split_ifs <;> first | rfl | omega
  rw [lane, digit_mul w_pos fun j => ?_]
  · change lane _ i * C = _
    rw [h]; split_ifs
    · exact one_mul C
    · exact zero_mul C
  · change lane _ j * C < _
    rw [h]; split_ifs
    · rwa [one_mul]
    · rw [zero_mul]; positivity

theorem lane_VU (N i : ℕ) : lane (PackedTest.VU N) i = if i < N then 2 ^ PackedTest.V - 1 else 0 :=
    by
  rw [VU_eq, lane, lane_ones_mul w_pos]
  have := Nat.pow_le_pow_right (n := 2) two_pos (show PackedTest.V ≤
      PackedTest.w by rw [w_eq]; omega)
  have : 0 < 2 ^ PackedTest.V := by positivity
  omega

theorem keymask_lt : (2 ^ PackedTest.K - 1) * 2 ^ PackedTest.V < 2 ^ PackedTest.w := by
  have := mk_lt (k := 2 ^ PackedTest.K - 1) (v := 0) (Nat.sub_lt (by positivity) one_pos)
      (by positivity)
  rwa [add_zero] at this

theorem lane_KU (N i : ℕ) : lane (PackedTest.KU N) i = if i < N then (2 ^ PackedTest.K - 1) *
    2 ^ PackedTest.V else 0 := by
  rw [KU_eq, lane, lane_ones_mul w_pos keymask_lt]

theorem land_keymask {a : ℕ} (ha : a < 2 ^ PackedTest.w) : a &&& (2 ^ PackedTest.K - 1) *
    2 ^ PackedTest.V = key a * 2 ^ PackedTest.V := by
  rw [and_shift, Nat.and_two_pow_sub_one_eq_mod, ← key, Nat.mod_eq_of_lt (key_lt ha)]

/-- The values of an array. -/
theorem lane_vals (x N i : ℕ) : lane (x &&& PackedTest.VU N) i = if i <
    N then value (lane x i) else 0 := by
  rw [lane, digit_land]
  change lane x i &&& lane (PackedTest.VU N) i = _
  rw [lane_VU]; split_ifs
  · rw [Nat.and_two_pow_sub_one_eq_mod, value]
  · exact Nat.and_zero _
theorem lane_vals' (x N n i : ℕ) : lane (x &&& (PackedTest.low (PackedTest.len n) &&&
    PackedTest.VU N)) i =
    if i < n ∧ i < N then value (lane x i) else 0 := by
  rw [Nat.and_left_comm, lane_first, lane_vals]
  split_ifs <;> first | rfl | omega
/-- The keys of an array. -/
theorem lane_keys (x N i : ℕ) : lane (x &&& PackedTest.KU N) i = if i < N then key (lane x i) *
    2 ^ PackedTest.V else 0 := by
  rw [lane, digit_land]
  change lane x i &&& lane (PackedTest.KU N) i = _
  rw [lane_KU]; split_ifs
  · exact land_keymask (digit_lt _ _)
  · exact Nat.and_zero _

theorem key_mul (k : ℕ) : key (k * 2 ^ PackedTest.V) = k := Nat.mul_div_cancel _ (by positivity)

/-! ### The network -/

theorem net_same (N ct : ℕ) (gs : PackedTest.SL) (x : ℕ) : SameLanes PackedTest.w N x
    (PackedTest.net N ct gs x) := by
  induction gs generalizing x with
  | nil => exact .refl ..
  | cons e s tl ih =>
    have h : PackedTest.net N ct (.cons e s tl) x =
        PackedTest.net N ct tl (stage PackedTest.w (2 ^ e) ((ct >>> s) &&& PackedTest.pat N e) x) :=
            by
      have h0 : PackedTest.net N ct (.cons e s tl) x = PackedTest.net N ct tl
          ((x ^^^ ((x ^^^ x >>> (PackedTest.w <<< e)) &&& (((ct >>> s) &&& PackedTest.pat N e) *
              PackedTest.low PackedTest.w))) ^^^
          (((x ^^^ x >>> (PackedTest.w <<< e)) &&& (((ct >>> s) &&& PackedTest.pat N e) *
              PackedTest.low PackedTest.w)) <<< (PackedTest.w <<< e))) := rfl
      rw [h0, low_eq, Nat.shiftLeft_eq PackedTest.w e, mul_comm PackedTest.w, stage]
    rw [h]
    exact (stage_same w_pos (lane_pat' N e) _ _).trans (ih _)

/-! ### Rows -/

theorem value_le_sum (x i : ℕ) : value (lane x i) ≤ laneSum value x := by
  by_cases h : i < x
  · exact single_le_sum (f := fun i => value (lane x i)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr h)
  · rw [lane, (lt_iff_lanes w_pos).mp (lt_self x) i (by omega), value_zero]
    exact Nat.zero_le _

/-- What holds while rows are added: `z` is the rest of the array, `s` the sum of `m` rows, `T i`
the polynomial of the lane `i` of this sum. -/
structure RowInv (N C m z s : ℕ) (T : ℕ → ℤ[X]) : Prop where
  lt : z < 2 ^ (PackedTest.w * N)
  room : ∀ i, lane s i + laneSum value z < 2 ^ PackedTest.w
  out : ∀ i, N ≤ i → lane s i = 0
  eq : ∀ i, Is PackedTest.bd 7 (lane s i) (T i)
  bdd : ∀ i, Bdd (m * C) 6 (T i)
  dig : Dig C 6 z

/-- The sum so far, with the keys `k0` of the first row. -/
noncomputable def rowSum (n0 k0 : ℕ) (T : ℕ → ℤ[X]) : ℕ →₀ ℤ[X] := ∑ i ∈ range n0,
    .single (key (lane k0 i)) (T i)
def RowKeys (P : ℕ → Prop) (k0 s : ℕ) : Prop := ∀ i, lane s i ≠ 0 → P (key (lane k0 i))

/-- **One row**: the lanes of `r` with a value have the keys of the first row. -/
theorem row_add {N C m n0 n k0 z s : ℕ} {T : ℕ → ℤ[X]} (I : RowInv N C m z s T) (hn : n ≤ n0)
    (hk : ∀ i, value (lane (PackedTest.low (PackedTest.len n) &&& z) i) ≠ 0 →
      key (lane (PackedTest.low (PackedTest.len n) &&& z) i) = key (lane k0 i)) :
    let r := PackedTest.low (PackedTest.len n) &&& z
    let s' := s + (r &&& PackedTest.VU N)
    let T' := fun i => T i + pv (lane r i)
    RowInv N C (m + 1) (z >>> PackedTest.len n) s' T' ∧
    (∀ P, RowKeys P k0 s → Keys P 0 z → RowKeys P k0 s' ∧ Keys P 0 (z >>> PackedTest.len n)) ∧
    rowSum n0 k0 T' + arr 0 (z >>> PackedTest.len n) = rowSum n0 k0 T + arr 0 z := by
  intro r s' T'
  have hr : r < 2 ^ (PackedTest.w * N) := (first_le z n).trans_lt I.lt
  have hv (i : ℕ) : lane (r &&& PackedTest.VU N) i = value (lane r i) := by
    rw [lane_vals]; split_ifs with h
    · rfl
    · rw [lane, (lt_iff_lanes w_pos).mp hr i (by omega), value_zero]
  have hcut : laneSum value z = laneSum value r + laneSum value (z >>> PackedTest.len n) :=
      laneSum_cut value_zero z n
  have hs (i : ℕ) : lane s' i = lane s i + value (lane r i) := by
    rw [← hv, lane, digit_add w_pos fun i => ?_]
    change lane s i + lane _ i < _
    rw [hv]
    have h1 := I.room i
    have h2 := value_le_sum r i
    omega
  refine ⟨⟨(rest_le z n).trans_lt I.lt, fun i => ?_, fun i hi => ?_, fun i => ?_, fun i => ?_,
      I.dig.rest n⟩,
    fun P h1 h2 => ⟨fun i hi => ?_, h2.rest n⟩, ?_⟩
  · rw [hs]
    have h1 := I.room i
    have h2 := value_le_sum r i
    omega
  · rw [hs, I.out i hi, lane, (lt_iff_lanes w_pos).mp hr i hi, value_zero]
  · rw [hs]; exact (I.eq i).add (is_dec _)
  · rw [Nat.succ_mul]; exact (I.bdd i).add (I.dig.first n i)
  · rw [hs] at hi
    by_cases h : lane s i = 0
    · have h3 : value (lane r i) ≠ 0 := by omega
      rw [← hk i h3]
      exact h2.first n i h3
    · exact h1 i h
  · have h1 : rowSum n0 k0 T' = rowSum n0 k0 T + arr 0 r := by
      rw [arr, laneSum_eq (rec1_zero 0) ((first_lt z n).trans_le
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hn))), rowSum, rowSum,
            ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Finsupp.single_add, rec1, add_zero]
      by_cases h : value (lane r i) = 0
      · rw [pv_congr (h.trans value_zero.symm), pv_zero, Finsupp.single_zero, Finsupp.single_zero]
      · rw [hk i h]
    rw [h1, arr, arr, arr, laneSum_cut (rec1_zero 0) z n, add_assoc]

theorem size_cons (n : ℕ) (l : NL) : PackedTest.size (.cons n l) = PackedTest.size l + 1 := rfl

theorem rows_spec {N C n0 k0 : ℕ} {l : NL} {m z s : ℕ} {T : ℕ → ℤ[X]} {k : ℕ → ℕ → Bool}
    (h : PackedTest.rows N n0 k0 l z s k = true) (I : RowInv N C m z s T) :
    ∃ z' s' T', k z' s' = true ∧ RowInv N C (m + PackedTest.size l) z' s' T' ∧
    (∀ P, RowKeys P k0 s → Keys P 0 z → RowKeys P k0 s' ∧ Keys P 0 z') ∧
    rowSum n0 k0 T' + arr 0 z' = rowSum n0 k0 T + arr 0 z := by
  induction l generalizing m z s T with
  | nil => exact ⟨z, s, T, h, I, fun _ h1 h2 => ⟨h1, h2⟩, rfl⟩
  | cons n tl ih =>
    change PackedTest.cif (Nat.ble n n0)
        (PackedTest.cif (Nat.beq (((PackedTest.low (PackedTest.len n) &&& z) ^^^ k0) &&&
      (PackedTest.low (PackedTest.len n) &&& PackedTest.KU N)) 0)
          (PackedTest.rows N n0 k0 tl (z >>> PackedTest.len n)
        (s + ((PackedTest.low (PackedTest.len n) &&& z) &&& PackedTest.VU N)) k) false) false =
            true at h
    cases h1 : Nat.ble n n0 with
    | false => rw [h1] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [h1] at h
      cases h2 : Nat.beq (((PackedTest.low (PackedTest.len n) &&& z) ^^^ k0) &&&
          (PackedTest.low (PackedTest.len n) &&& PackedTest.KU N)) 0 with
      | false => rw [h2] at h; exact absurd h Bool.false_ne_true
      | true =>
        rw [h2] at h
        rw [Nat.ble_eq] at h1
        rw [Nat.beq_eq, Nat.and_left_comm] at h2
        have hk (i : ℕ) (hi : value (lane (PackedTest.low (PackedTest.len n) &&& z) i) ≠ 0) :
            key (lane (PackedTest.low (PackedTest.len n) &&& z) i) = key (lane k0 i) := by
          have hn : i < n := by
            by_contra hc
            rw [lane_first, ite_eq_right hc] at hi
            exact hi value_zero
          have hN : i < N := by
            by_contra hc
            rw [lane, (lt_iff_lanes w_pos).mp ((first_le z n).trans_lt I.lt) i (by omega)] at hi
            exact hi value_zero
          have h3 := congrArg (fun y => lane y i) h2
          simp only [lane_first, lane_keys, ite_eq_left hn, ite_eq_left hN] at h3
          rw [lane, lane, digit_xor, digit_zero, Nat.mul_eq_zero] at h3
          have h4 := h3.resolve_right (by positivity)
          rw [key, Nat.xor_div_two_pow, Nat.xor_eq_zero_iff] at h4
          exact h4
        obtain ⟨J, h5, h6⟩ := row_add I h1 hk
        obtain ⟨z', s', T', h7, h8, h9, h10⟩ := ih h J
        refine ⟨z', s', T', h7, ?_, fun P a b => h9 P (h5 P a b).1 (h5 P a b).2, h10.trans h6⟩
        rw [size_cons, Nat.add_comm (PackedTest.size tl), ← Nat.add_assoc]
        exact h8

/-- The first row. -/
theorem first_row {N C n z : ℕ} (hz : z < 2 ^ (PackedTest.w * N)) (hN : N * 2 ^ PackedTest.V ≤
    2 ^ PackedTest.w) (hC : Dig C 6 z) :
    let r := PackedTest.low (PackedTest.len n) &&& z
    ∃ T, RowInv N C 1 (z >>> PackedTest.len n) (r &&& PackedTest.VU N) T ∧
    (∀ P, Keys P 0 z → RowKeys P (r &&& PackedTest.KU N) (r &&& PackedTest.VU N) ∧
        Keys P 0 (z >>> PackedTest.len n)) ∧
    rowSum n (r &&& PackedTest.KU N) T + arr 0 (z >>> PackedTest.len n) = arr 0 z := by
  intro r
  have hr : r < 2 ^ (PackedTest.w * N) := (first_le z n).trans_lt hz
  have h0 (i : ℕ) : lane 0 i = 0 := digit_zero i
  have I : RowInv N C 0 z 0 (fun _ => 0) := by
    have h1 (i : ℕ) : Is PackedTest.bd 7 (lane 0 i) 0 := by rw [h0]; exact is_zero
    refine ⟨hz, fun i => ?_, fun i _ => h0 i, h1, fun i => bdd_zero _ _, hC⟩
    rw [h0, zero_add, laneSum_eq value_zero hz]
    rcases Nat.eq_zero_or_pos N with rfl | hp
    · rw [range_zero, sum_empty]; positivity
    · refine lt_of_lt_of_le ?_ hN
      have h2 (i : ℕ) (_ : i ∈ range N) : value (lane z i) < 2 ^ PackedTest.V := value_lt _
      calc _ < ∑ i ∈ range N, 2 ^ PackedTest.V := sum_lt_sum_of_nonempty (by simpa using hp.ne') h2
        _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  have hk (i : ℕ) (hi : value (lane r i) ≠ 0) : key (lane r i) =
      key (lane (r &&& PackedTest.KU N) i) := by
    have hN : i < N := by
      by_contra hc
      rw [lane, (lt_iff_lanes w_pos).mp hr i (by omega)] at hi
      exact hi value_zero
    rw [lane_keys, ite_eq_left hN, key_mul]
  obtain ⟨h1, h2, h3⟩ := row_add I le_rfl hk
  refine ⟨fun i => 0 + pv (lane r i), ?_, fun P hP => ?_, h3.trans ?_⟩
  · rw [show 0 + (r &&& PackedTest.VU N) = r &&& PackedTest.VU N from Nat.zero_add _] at h1;
        exact h1
  · have h4 := h2 P (fun i hi => absurd (h0 i) hi) hP
    rw [show 0 + (r &&& PackedTest.VU N) = r &&& PackedTest.VU N from Nat.zero_add _] at h4;
        exact h4
  · rw [add_eq_right]
    exact sum_eq_zero fun i _ => Finsupp.single_zero _

/-! ### The test of the digits -/

/-- **The test for one value**: the digits are small, and there is no digit above `D`. -/
theorem small_value {b D x : ℕ} (hb : b < 30) (hD : D < 7) (h : (x + PackedTest.offs b D) &&&
    PackedTest.high b D = 0) :
    ∃ f : ℤ[X], Is PackedTest.bd 7 x f ∧ Bdd (2 ^ b) D f := by
  let y := (x + PackedTest.offs b D) % 2 ^ (PackedTest.bd * 7)
  have hy (j : ℕ) (hj : j < 7) : y / 2 ^ (PackedTest.bd * j) % 2 ^ PackedTest.bd =
      digit PackedTest.bd (x + PackedTest.offs b D) j := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [digit, y, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < PackedTest.bd
    · have : i + PackedTest.bd * j < PackedTest.bd * 7 := by
        calc _ < PackedTest.bd * (j + 1) := by rw [Nat.mul_succ]; omega
          _ ≤ _ := Nat.mul_le_mul_left _ hj
      simp [hi, this]
    · simp [hi]
  have h1 (j : ℕ) (hj : j < 7) : y / 2 ^ (PackedTest.bd * j) % 2 ^ PackedTest.bd < if j < D +
      1 then 2 ^ (b + 1) else 1 := by
    have h2 := congrArg (fun z => digit PackedTest.bd z j) h
    simp only [digit_land, digit_zero] at h2
    have h3 : digit PackedTest.bd (PackedTest.high b D) j = _ := high_digit b hb D hD j hj
    rw [h3] at h2
    rw [hy j hj]
    have h4 : digit PackedTest.bd (x + PackedTest.offs b D) j < 2 ^ PackedTest.bd := digit_lt _ _
    split_ifs at h2 ⊢ with h5
    · rw [and_shift, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_eq_zero] at h2
      have h6 := h2.resolve_right (by positivity)
      have h7 : digit PackedTest.bd (x + PackedTest.offs b D) j / 2 ^ (b + 1) < 2 ^ (30 - b) := by
        have h8 : 30 - b + (b + 1) = PackedTest.bd := by rw [bd_eq]; omega
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, h8]
        exact h4
      rw [Nat.mod_eq_of_lt h7, Nat.div_eq_zero_iff] at h6
      exact h6.resolve_left (by positivity)
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h4] at h2
      omega
  refine ⟨ofDigits PackedTest.bd 7 y - ∑ j ∈ range (D + 1), C (2 ^ b) * X ^ j, ?_, fun j hj => ?_,
      fun j => ?_⟩
  · have h2 : Is PackedTest.bd 7 (x + PackedTest.offs b D) (ofDigits PackedTest.bd 7 y) := by
      have h3 := is_ofDigits (W := PackedTest.bd) (D := 7) (n := y) (Nat.mod_lt _ (by positivity))
      rw [Is, ZMod.natCast_mod] at h3
      exact h3
    have h3 := is_bias PackedTest.bd b (D + 1) 7
    rw [← (offs_eq b hb D hD).1] at h3
    rw [Is, eval_sub, Int.cast_sub, ← h2, ← h3, Nat.cast_add, add_sub_cancel_right]
  · rw [coeff_sub, coeff_ofDigits, coeff_bias, ite_eq_right (show ¬ j < D + 1 by omega), sub_zero]
    split_ifs with h2
    · have := h1 j h2
      rw [ite_eq_right (show ¬ j < D + 1 by omega)] at this
      exact_mod_cast Nat.lt_one_iff.mp this
    · rfl
  · rw [coeff_sub, coeff_ofDigits, coeff_bias]
    by_cases h2 : j < 7
    · have h3 := h1 j h2
      have h4 : (0 : ℤ) ≤ ((y / 2 ^ (PackedTest.bd * j) % 2 ^ PackedTest.bd : ℕ) : ℤ) :=
          Int.natCast_nonneg _
      rw [ite_eq_left h2]
      split_ifs at h3 ⊢
      · have h5 : ((y / 2 ^ (PackedTest.bd * j) % 2 ^ PackedTest.bd : ℕ) : ℤ) < 2 ^ (b + 1) := by
          exact_mod_cast h3
        rw [pow_succ] at h5
        push_cast at h4 h5 ⊢
        rw [abs_le]
        constructor <;> linarith
      · rw [Nat.lt_one_iff.mp h3, Nat.cast_zero, sub_zero, abs_zero]; positivity
    · rw [ite_eq_right h2, ite_eq_right (show ¬ j < D + 1 by omega), sub_zero, abs_zero]; positivity

/-- **The test for all values of a block.** -/
theorem small_block {b D N n s : ℕ} (hb : b < 30) (hD : D < 7)
    (h : ((s &&& (PackedTest.low (PackedTest.len n) &&& PackedTest.VU N)) +
    (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * PackedTest.offs b D) &&&
        ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * PackedTest.high b D) = 0) (i : ℕ)
    (hi : i < n ∧ i < N) : ∃ f : ℤ[X], Is PackedTest.bd 7 (value (lane s i)) f ∧ Bdd (2 ^ b) D f :=
        by
  have hV : 2 ^ PackedTest.V + 2 ^ PackedTest.V ≤ 2 ^ PackedTest.w := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by have := factor_room; omega)
  have ho := (offs_eq b hb D hD).2
  have hh := high_lt b D
  refine small_value hb hD ?_
  have h1 := congrArg (fun z => lane z i) h
  change lane (_ &&& _) i = lane 0 i at h1
  rw [lane, lane, digit_land, digit_zero, digit_add w_pos fun j => ?_] at h1
  · change (lane _ i + lane _ i) &&& lane _ i = 0 at h1
    rw [lane_vals', lane_const (by omega), lane_const (by omega), ite_eq_left hi, ite_eq_left hi,
        ite_eq_left hi] at h1
    exact h1
  · change lane _ j + lane _ j < _
    rw [lane_vals', lane_const (by omega)]
    have := value_lt (lane s j)
    split_ifs <;> omega

end QED.FourLoop.LineTrace.PackedSound
