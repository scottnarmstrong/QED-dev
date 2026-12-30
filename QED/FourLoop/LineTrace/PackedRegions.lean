/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedRows

/-! # The regions, the joining, and the whole array of a step -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL Reg KB)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd
    PackedTest.offs PackedTest.high

/-! ### Regions -/

/-- A test in continuation style. -/
theorem cif_true {b c : Bool} (h : PackedTest.cif b c false = true) : b = true ∧ c = true := by
  cases b with
  | false => exact absurd h Bool.false_ne_true
  | true => exact ⟨rfl, h⟩

/-- **A kept region.** The head `c` is taken out of the keys. `T` are the polynomials of the sums
`s` of the rows; because the test of the digits is true, they are the polynomials of the new lanes.
-/
theorem keep_block {N C m c mu n z s b D : ℕ} {T : ℕ → ℤ[X]} {P : ℕ → Prop} (J : RowInv N C m 0 s T)
    (hb : b < 30) (hD : D < 7) (hm : m * C + 2 ^ b < 2 ^ PackedTest.bd)
    (h : ((PackedTest.low (PackedTest.len n) &&& z) &&& PackedTest.KU N) &&&
        ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * mu) =
      (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
          (c <<< (PackedTest.V + PackedTest.E)))
    (ht : ((s &&& (PackedTest.low (PackedTest.len n) &&& PackedTest.VU N)) +
        (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * PackedTest.offs b D) &&&
      ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) * PackedTest.high b D) = 0) :
    let k0 := (PackedTest.low (PackedTest.len n) &&& z) &&& PackedTest.KU N
    let y := (s &&& (PackedTest.low (PackedTest.len n) &&& PackedTest.VU N)) +
        (k0 - (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (c <<< (PackedTest.V + PackedTest.E)))
    Ok N (2 ^ b) D c n y ∧ (RowKeys P k0 s → Keys P (c * 2 ^ PackedTest.E) y) ∧
        arr (c * 2 ^ PackedTest.E) y = rowSum n k0 T := by
  intro k0 y
  let u := PackedTest.low (PackedTest.len n) &&& PackedTest.U N
  let κ (i : ℕ) := key (lane (PackedTest.low (PackedTest.len n) &&& z) i)
  have hκ (i : ℕ) : κ i < 2 ^ PackedTest.K := key_lt (digit_lt _ _)
  have hk0 (i : ℕ) : lane k0 i = if i < n ∧ i < N then κ i * 2 ^ PackedTest.V else 0 := by
    rw [lane_keys]
    by_cases h1 : i < N
    · rw [ite_eq_left h1]
      by_cases h2 : i < n
      · rw [ite_eq_left ⟨h2, h1⟩]
      · rw [ite_eq_right (fun h => h2 h.1), lane_first, ite_eq_right h2, key_zero, zero_mul]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
  have hC : c <<< (PackedTest.V + PackedTest.E) = c * 2 ^ PackedTest.E * 2 ^ PackedTest.V := by
    rw [Nat.shiftLeft_eq, pow_add]; ring
  -- all bits of the head are in the keys
  have hc (i : ℕ) (hi : i < n ∧ i < N) : c * 2 ^ PackedTest.E * 2 ^ PackedTest.V <
      2 ^ PackedTest.w ∧ κ i &&& c * 2 ^ PackedTest.E = c * 2 ^ PackedTest.E := by
    have hu : 0 < u := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have h1 := lane_const (C := 1) (Nat.one_lt_two_pow w_pos.ne') N n i
      rw [ite_eq_left hi, show PackedTest.low (PackedTest.len n) &&& PackedTest.U N = 0 from h0,
          zero_mul, lane, digit_zero] at h1
      exact absurd h1 (by norm_num)
    have h1 : k0 ≤ u * ((2 ^ PackedTest.K - 1) * 2 ^ PackedTest.V) := by
      have h2 : u * ((2 ^ PackedTest.K - 1) * 2 ^ PackedTest.V) = PackedTest.low (PackedTest.len n)
          &&& PackedTest.KU N := by
        refine lanes_ext fun i => ?_
        rw [lane_const keymask_lt, lane_first, lane_KU]
        split_ifs <;> first | rfl | omega
      rw [h2]
      change (PackedTest.low (PackedTest.len n) &&& z) &&& PackedTest.KU N ≤ _
      rw [Nat.and_right_comm]
      exact Nat.and_le_left
    have h2 : u * (c * 2 ^ PackedTest.E * 2 ^ PackedTest.V) ≤ u *
        ((2 ^ PackedTest.K - 1) * 2 ^ PackedTest.V) := by
      rw [← hC, ← h]; exact Nat.and_le_left.trans h1
    have h3 := (Nat.le_of_mul_le_mul_left h2 hu).trans_lt keymask_lt
    refine ⟨h3, ?_⟩
    have h4 : k0 &&& u * (c * 2 ^ PackedTest.E * 2 ^ PackedTest.V) = u *
        (c * 2 ^ PackedTest.E * 2 ^ PackedTest.V) := by
      rw [← hC, ← h]
      change k0 &&& (k0 &&& _) = k0 &&& _
      rw [← Nat.and_assoc, Nat.and_self]
    have h5 := congrArg (fun y => lane y i) h4
    change lane (k0 &&& _) i = _ at h5
    rw [lane, digit_land] at h5
    change lane k0 i &&& lane (u * _) i = lane (u * _) i at h5
    rw [hk0, lane_const h3, ite_eq_left hi, ite_eq_left hi, and_shift, Nat.mul_div_cancel _
        (by positivity)] at h5
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h5
  have hh (i : ℕ) : lane (u * (c <<< (PackedTest.V + PackedTest.E))) i = if i < n ∧ i < N then c *
      2 ^ PackedTest.E * 2 ^ PackedTest.V else 0 := by
    by_cases h0 : ∃ i, i < n ∧ i < N
    · obtain ⟨j, hj⟩ := h0
      rw [hC, lane_const (hc j hj).1]
    · have h1 : u = 0 := by
        refine lanes_ext fun j => ?_
        have h2 := lane_const (C := 1) (Nat.one_lt_two_pow w_pos.ne') N n j
        rw [mul_one, ite_eq_right (fun h => h0 ⟨j, h⟩)] at h2
        rw [h2, lane, digit_zero]
      rw [h1, zero_mul, lane, digit_zero, ite_eq_right (fun h => h0 ⟨i, h⟩)]
  have hd (i : ℕ) : lane (k0 - u * (c <<< (PackedTest.V + PackedTest.E))) i =
      if i < n ∧ i < N then (κ i - c * 2 ^ PackedTest.E) * 2 ^ PackedTest.V else 0 := by
    rw [lane, digit_sub w_pos fun i => ?_]
    · change lane _ i - lane _ i = _
      rw [hk0, hh]; split_ifs
      · rw [Nat.sub_mul]
      · rfl
    · change lane _ i ≤ lane _ i
      rw [hk0, hh]; split_ifs with hi
      · exact Nat.mul_le_mul_right _ (sub_of_land (hc i hi).2).1
      · exact le_rfl
  have hy (i : ℕ) : lane y i = if i < n ∧ i < N then (κ i - c * 2 ^ PackedTest.E) *
      2 ^ PackedTest.V + value (lane s i) else 0 := by
    have e (i : ℕ) : lane (s &&& (PackedTest.low (PackedTest.len n) &&& PackedTest.VU N)) i +
        lane (k0 - u * (c <<< (PackedTest.V + PackedTest.E))) i =
        if i < n ∧ i < N then (κ i - c * 2 ^ PackedTest.E) * 2 ^ PackedTest.V +
            value (lane s i) else 0 := by
      rw [lane_vals', hd]; split_ifs
      · exact Nat.add_comm _ _
      · rfl
    rw [lane, digit_add w_pos fun i => ?_]
    · exact e i
    · change lane _ i + lane _ i < _
      rw [e]; split_ifs
      · exact mk_lt ((Nat.sub_le _ _).trans_lt (hκ i)) (value_lt _)
      · positivity
  have hylt : y < 2 ^ (PackedTest.w * n) := by
    refine (lt_iff_lanes w_pos).mpr fun i hi => ?_
    change lane y i = 0
    rw [hy, ite_eq_right (by omega)]
  -- the meaning of a lane
  have hkey (i : ℕ) (hi : i < n ∧ i < N) : key (lane y i) + c * 2 ^ PackedTest.E = key (lane k0 i) ∧
      value (lane y i) = value (lane s i) := by
    rw [hy, hk0, ite_eq_left hi, ite_eq_left hi, key_mk (value_lt _), value_mk (value_lt _),
        key_mul]
    exact ⟨Nat.sub_add_cancel (sub_of_land (hc i hi).2).1, rfl⟩
  have hylt' : y < 2 ^ (PackedTest.w * N) := by
    refine (lt_iff_lanes w_pos).mpr fun i hi => ?_
    change lane y i = 0
    rw [hy, ite_eq_right (by omega)]
  -- the polynomials
  have hs0 (i : ℕ) (hi : N ≤ i) : T i = 0 := by
    have h1 := J.eq i
    rw [J.out i hi] at h1
    exact h1.unique' is_zero (J.bdd i) (bdd_zero 0 6) (lt_of_le_of_lt (Nat.le_add_right _ _) hm)
  have hT (i : ℕ) (hi : i < n ∧ i < N) : pv (lane y i) = T i ∧ Bdd (2 ^ b) D (T i) := by
    obtain ⟨f, h1, h2⟩ := small_block hb hD ht i hi
    have h3 : Is PackedTest.bd 7 (value (lane s i)) (T i) := by
      have := (J.eq i).mod
      rwa [← V_eq] at this
    have h4 : T i = f := h3.unique' h1 (J.bdd i) (h2.mono le_rfl (by omega)) hm
    rw [h4]
    refine ⟨?_, h2⟩
    rw [pv, (hkey i hi).2]
    refine h1.dec_eq bd_pos (h2.mono le_rfl (show D ≤ 6 by omega)) ?_
    rw [bd_eq]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine ⟨⟨⟨hylt, fun i => ?_⟩, hylt', fun i => ?_⟩, fun hP i hi => ?_, ?_⟩
  · rw [hy]; split_ifs with hi
    · rw [key_mk (value_lt _)]
      exact (sub_of_land (hc i hi).2).2
    · rw [key_zero, Nat.zero_and]
  · by_cases hi : i < n ∧ i < N
    · rw [(hT i hi).1]; exact (hT i hi).2
    · rw [hy, ite_eq_right hi, pv_zero]; exact bdd_zero _ _
  · by_cases h1 : i < n ∧ i < N
    · obtain ⟨h2, h3⟩ := hkey i h1
      rw [h2]
      rw [h3] at hi
      exact hP i fun h => hi (by rw [h, value_zero])
    · rw [hy, ite_eq_right h1] at hi
      exact absurd value_zero hi
  · rw [arr, laneSum_eq (rec1_zero _) hylt, rowSum]
    refine sum_congr rfl fun i hi => ?_
    by_cases h1 : i < N
    · have h2 : i < n ∧ i < N := ⟨mem_range.mp hi, h1⟩
      rw [rec1, (hkey i h2).1, (hT i h2).1]
    · rw [hy, ite_eq_right (fun h => h1 h.2), rec1_zero, hs0 i (by omega), Finsupp.single_zero]

/-- **All regions.** -/
theorem regs_spec {N C R b D : ℕ} (hN : N * 2 ^ PackedTest.V ≤ 2 ^ PackedTest.w) (hb : b < 30)
    (hD : D < 7)
    (hR : (R + 1) * C + 2 ^ b < 2 ^ PackedTest.bd) {l : Reg} {z : ℕ} {acc : Blk} {k : KB}
    (hz : z < 2 ^ (PackedTest.w * N)) (hC : Dig C 6 z) (h : PackedTest.regs N (PackedTest.offs b D)
        (PackedTest.high b D) R l z acc k = true) :
    ∃ a, k a = true ∧ (StOk N (2 ^ b) D acc → StOk N (2 ^ b) D a) ∧
    (∀ P, StKeys P acc → Keys P 0 z → StKeys P a) ∧ st a = arr 0 z + st acc := by
  have hsize {rs : NL} (h : Nat.ble (PackedTest.size rs) R = true) : (1 + PackedTest.size rs) * C +
      2 ^ b < 2 ^ PackedTest.bd := by
    have h1 : 1 + PackedTest.size rs ≤ R + 1 := by have := Nat.le_of_ble_eq_true h; omega
    have := Nat.mul_le_mul_right C h1
    omega
  induction l generalizing z acc k with
  | keep c mu n rs =>
    let k0 := (PackedTest.low (PackedTest.len n) &&& z) &&& PackedTest.KU N
    let u := PackedTest.low (PackedTest.len n) &&& PackedTest.U N
    let g := ((mu <<< PackedTest.E) + (1 <<< (PackedTest.E - 1))) + (1 <<< (PackedTest.K - 1))
    change PackedTest.cif (Nat.beq (mu >>> 35) 0)
        (PackedTest.cif (Nat.beq (k0 &&& (u * (g <<< PackedTest.V))) (u *
        (c <<< (PackedTest.V + PackedTest.E))))
      (PackedTest.cif (Nat.ble (PackedTest.size rs) R)
        (PackedTest.rows N n k0 rs (z >>> PackedTest.len n)
            ((PackedTest.low (PackedTest.len n) &&& z) &&& PackedTest.VU N) fun z s =>
            PackedTest.cif (Nat.beq z 0)
          (PackedTest.cif (Nat.beq (((s &&& (PackedTest.low (PackedTest.len n) &&& PackedTest.VU N))
              + u * PackedTest.offs b D) &&& (u * PackedTest.high b D)) 0)
            (k (.cons c n ((s &&& (PackedTest.low (PackedTest.len n) &&& PackedTest.VU N)) +
                (k0 - u * (c <<< (PackedTest.V + PackedTest.E)))) acc)) false)
          false) false) false) false = true at h
    obtain ⟨-, h⟩ := cif_true h
    obtain ⟨h1, h⟩ := cif_true h
    obtain ⟨hs, h⟩ := cif_true h
    obtain ⟨T, I, h2, h3⟩ := first_row (n := n) hz hN hC
    obtain ⟨z', s', T', h4, J, h5, h6⟩ := rows_spec h I
    obtain ⟨h7, h8⟩ := cif_true h4
    obtain ⟨h9, h8⟩ := cif_true h8
    rw [Nat.beq_eq] at h7 h1 h9
    subst h7
    have hk (P : ℕ → Prop) := keep_block (P := P) J hb hD (hsize hs) h1 h9
    refine ⟨_, h8, fun ha => ⟨(hk fun _ => True).1, ha⟩, fun P ha hP =>
      ⟨(hk P).2.1 (h5 P (h2 P hP).1 (h2 P hP).2).1, ha⟩, ?_⟩
    rw [h3, arr, laneSum_zero, add_zero] at h6
    rw [st, (hk fun _ => True).2.2, h6]
  | zero n rs =>
    change PackedTest.cif (Nat.ble (PackedTest.size rs) R)
        (PackedTest.rows N n ((PackedTest.low (PackedTest.len n) &&& z) &&& PackedTest.KU N) rs
        (z >>> PackedTest.len n)
      ((PackedTest.low (PackedTest.len n) &&& z) &&& PackedTest.VU N)
          (fun z s => PackedTest.cif (Nat.beq z 0)
        (PackedTest.cif (Nat.beq (s &&& (PackedTest.low (PackedTest.len n) &&& PackedTest.VU N)) 0)
            (k acc) false) false)) false = true at h
    obtain ⟨hs, h⟩ := cif_true h
    obtain ⟨T, I, h2, h3⟩ := first_row (n := n) hz hN hC
    obtain ⟨z', s', T', h4, J, h5, h6⟩ := rows_spec h I
    obtain ⟨h7, h8⟩ := cif_true h4
    obtain ⟨h9, h10⟩ := cif_true h8
    rw [Nat.beq_eq] at h7 h9
    subst h7
    refine ⟨acc, h10, id, fun P ha _ => ha, ?_⟩
    rw [h3, arr, laneSum_zero, add_zero] at h6
    rw [← h6, right_eq_add]
    refine sum_eq_zero fun i hi => ?_
    have h12 := congrArg (fun y => lane y i) h9
    simp only [lane_vals'] at h12
    have h14 : T' i = 0 := by
      have h13 : Is PackedTest.bd 7 0 (T' i) := by
        by_cases h13 : i < N
        · rw [ite_eq_left ⟨mem_range.mp hi, h13⟩, lane, lane, digit_zero] at h12
          have := (J.eq i).mod
          rw [← V_eq] at this
          rwa [show lane s' i % 2 ^ PackedTest.V = 0 from h12] at this
        · have := J.eq i
          rwa [J.out i (by omega)] at this
      exact h13.unique' is_zero (J.bdd i) (bdd_zero 0 6) (lt_of_le_of_lt (Nat.le_add_right _ _)
          (hsize hs))
    rw [h14, Finsupp.single_zero]
  | node m a b iha ihb =>
    change PackedTest.regs N _ _ R b (z >>> PackedTest.len m) acc
        (fun acc => PackedTest.regs N _ _ R a (PackedTest.low (PackedTest.len m) &&& z) acc k) =
        true at h
    obtain ⟨b1, h1, h2, h3, h4⟩ := ihb ((rest_le z m).trans_lt hz) (hC.rest m) h
    obtain ⟨b2, h5, h6, h7, h8⟩ := iha ((first_le z m).trans_lt hz) (hC.first m) h1
    refine ⟨b2, h5, fun h => h6 (h2 h), fun P ha hP => h7 P (h3 P ha (hP.rest m)) (hP.first m), ?_⟩
    rw [h8, h4, ← add_assoc]
    congr 1
    exact (laneSum_cut (rec1_zero 0) z m).symm

/-! ### Joining -/

/-- The block that waits, if there is one. -/
def wait : Bool → ℕ → ℕ → Blk → Blk
  | true, m, y, acc => .cons 0 m y acc
  | false, _, _, acc => acc

theorem all_append {Q : ℕ → Prop} {x y m : ℕ} (hx : x < 2 ^ (PackedTest.w * m))
    (h1 : ∀ i, Q (lane x i))
    (h2 : ∀ i, Q (lane y i)) (i : ℕ) : Q (lane (x + y <<< PackedTest.len m) i) := by
  rw [lane_append hx]
  split_ifs
  · exact h1 i
  · exact h2 _

/-- `b` has the records of `a`. -/
structure Same (a b : Blk) : Prop where
  total : ArTotal b = ArTotal a
  fits : ArFits a → ArFits b
  all : ∀ Q : ℕ → Prop, Q 0 → ArFits a → ArAll Q a → ArAll Q b
  sum : ArFits a → ar b = ar a

theorem Same.refl (a : Blk) : Same a a := ⟨rfl, id, fun _ _ _ => id, fun _ => rfl⟩
theorem Same.trans {a b c : Blk} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨h'.total.trans h.total, fun a => h'.fits (h.fits a), fun Q q a b => h'.all Q q (h.fits a)
      (h.all Q q a b),
    fun a => (h'.sum (h.fits a)).trans (h.sum a)⟩

/-- Two lists one after the other. -/
def app : Blk → Blk → Blk
  | .nil, b => b
  | .cons c n x tl, b => .cons c n x (app tl b)

theorem app_total (a b : Blk) : ArTotal (app a b) = ArTotal a + ArTotal b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons c n x tl ih => rw [app, ArTotal, ih, ArTotal, Nat.add_assoc]
theorem app_fits (a b : Blk) : ArFits (app a b) ↔ ArFits a ∧ ArFits b := by
  induction a with
  | nil => exact (iff_of_eq (true_and _)).symm
  | cons c n x tl ih => rw [app, ArFits, ih, ArFits, and_assoc]
theorem app_all (Q : ℕ → Prop) (a b : Blk) : ArAll Q (app a b) ↔ ArAll Q a ∧ ArAll Q b := by
  induction a with
  | nil => exact (iff_of_eq (true_and _)).symm
  | cons c n x tl ih => rw [app, ArAll, ih, ArAll, and_assoc]
theorem app_sum (a b : Blk) : ar (app a b) = ar a + ar b := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons c n x tl ih => rw [app, ar, ih, ar, add_assoc]

theorem pair_spec {up : Bool} {l : Blk} {h : Bool} {m y : ℕ} {acc : Blk} {k : KB}
    (H : PackedTest.pair up l h m y acc k = true) : ∃ acc', k acc' = true ∧
        Same (app l (wait h m y acc)) acc' := by
  induction l generalizing h m y acc with
  | nil => cases h <;> exact ⟨_, H, .refl _⟩
  | cons c n x tl ih =>
    cases h with
    | false =>
      obtain ⟨a, h1, h2⟩ := ih (h := true) H
      refine ⟨a, h1, Same.trans ?_ h2⟩
      refine ⟨?_, fun h => ?_, fun Q _ _ h => ?_, fun _ => ?_⟩
      · simp only [app, app_total, ArTotal, wait]; omega
      · simp only [app, app_fits, ArFits, wait] at h ⊢; tauto
      · simp only [app, app_all, ArAll, wait] at h ⊢; tauto
      · simp only [app, app_sum, ar, wait]; abel
    | true =>
      obtain ⟨a, h1, h2⟩ := ih (h := false) H
      have h2 : Same (app tl (wait false 0 0 (.cons 0 (m + n)
        (PackedTest.cif up (y + x <<< PackedTest.len m) (x + y <<< PackedTest.len n)) acc))) a := h2
      refine ⟨a, h1, Same.trans ?_ h2⟩
      refine ⟨?_, fun h => ?_, fun Q _ hf h => ?_, fun h => ?_⟩
      · simp only [app, app_total, ArTotal, wait]; omega
      · simp only [app, app_fits, ArFits, wait] at h ⊢
        refine ⟨h.2.1, ?_, h.2.2.2⟩
        cases up with
        | true => exact append_lt h.2.2.1 h.1
        | false => rw [Nat.add_comm m n]; exact append_lt h.1 h.2.2.1
      · simp only [app, app_fits, ArFits, app_all, ArAll, wait] at h hf ⊢
        refine ⟨h.2.1, ?_, h.2.2.2⟩
        cases up with
        | true => exact all_append hf.2.2.1 h.2.2.1 h.1
        | false => exact all_append hf.1 h.1 h.2.2.1
      · simp only [app, app_fits, ArFits, app_sum, ar, wait] at h ⊢
        cases up with
        | true =>
          have := laneSum_append (rec1_zero 0) h.2.2.1 x
          change arr 0 (y + x <<< PackedTest.len m) = arr 0 y + arr 0 x at this
          change _ + (arr 0 (y + x <<< PackedTest.len m) + _) = _
          rw [this]; abel
        | false =>
          have := laneSum_append (rec1_zero 0) h.1 y
          change arr 0 (x + y <<< PackedTest.len n) = arr 0 x + arr 0 y at this
          change _ + (arr 0 (x + y <<< PackedTest.len n) + _) = _
          rw [this]; abel

/-- **One long number** with all records of the list. -/
theorem join_spec {l : Blk} {k : ℕ → ℕ → Bool} (H : PackedTest.join l k = true) :
    ∃ n x, k n x = true ∧ Same l (.cons 0 n x .nil) := by
  let f (i : ℕ) : Bool → Blk → Bool :=
    Nat.rec (motive := fun _ => Bool → Blk → Bool) (fun _ _ => false) (fun _ ih up l =>
      Blk.rec (motive := fun _ => Bool) (k 0 0) (fun _ n x tl _ =>
        Blk.rec (motive := fun _ => Bool) (k n x) (fun _ _ _ _ _ => PackedTest.pair up l false 0 0
            .nil fun l => ih (Bool.not up) l) tl) l) i
  have h (i : ℕ) : ∀ up l, f i up l = true → ∃ n x, k n x = true ∧ Same l (.cons 0 n x .nil) := by
    induction i with
    | zero => exact fun _ _ h => absurd h Bool.false_ne_true
    | succ i ih =>
      intro up l h
      match l, h with
      | .nil, h =>
        refine ⟨0, 0, h, ⟨rfl, fun _ => ⟨by positivity, trivial⟩, fun Q q _ _ =>
            ⟨fun i => ?_, trivial⟩, fun _ => ?_⟩⟩
        · rw [lane, digit_zero]; exact q
        · change arr 0 0 + 0 = 0
          rw [arr, laneSum_zero, add_zero]
      | .cons c n x .nil, h => exact ⟨n, x, h, ⟨rfl, id, fun _ _ _ => id, fun _ => rfl⟩⟩
      | .cons c n x (.cons c' n' x' tl), h =>
        obtain ⟨a, h1, h2⟩ := pair_spec h
        obtain ⟨n1, x1, h3, h4⟩ := ih _ _ h1
        refine ⟨n1, x1, h3, Same.trans ?_ (h2.trans h4)⟩
        refine ⟨?_, fun h => ?_, fun Q _ _ h => ?_, fun _ => ?_⟩
        · rw [app_total]; rfl
        · exact (app_fits _ _).mpr ⟨h, trivial⟩
        · exact (app_all _ _ _).mpr ⟨h, trivial⟩
        · rw [app_sum]; exact add_zero _
  exact h 24 false l H

/-- The largest size of a contribution for which `R + 1` of them and a number with `b` bits have
less than 31 bits. -/
def cap (b R : ℕ) : ℕ := (2 ^ 31 - 1 - 2 ^ b) / (R + 2)

theorem cap_room {b R : ℕ} (hb : b < 30) : (R + 1) * cap b R + 2 ^ b < 2 ^ PackedTest.bd ∧ cap b R <
    2 ^ (PackedTest.bd - 1) := by
  have h0 : 0 < 2 ^ b := by positivity
  have h1 : 2 ^ b ≤ 2 ^ 29 := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : (R + 2) * cap b R ≤ 2 ^ 31 - 1 - 2 ^ b := Nat.mul_div_le _ _
  have h3 : (R + 2) * cap b R = (R + 1) * cap b R + cap b R := by ring
  have h4 : 2 * cap b R ≤ (R + 2) * cap b R := Nat.mul_le_mul_right _ (by omega)
  rw [bd_eq]
  constructor
  · omega
  · norm_num
    omega

/-- What a step does with the list of its contributions. -/
noncomputable def collect (N b D R : ℕ) (h : PackedTest.Hint) (l : Blk) (k : KB) : Bool :=
  PackedTest.join l fun n x => PackedTest.cif (Nat.ble n N)
      (PackedTest.Hint.rec (motive := fun _ => Bool) (PackedTest.cif (Nat.beq x 0) (k .nil) false)
    (fun ct gs r => PackedTest.regs N (PackedTest.offs b D) (PackedTest.high b D) R r
        (PackedTest.net N ct gs x) .nil k) h) false

/-- The contributions have at most `N` records. -/
theorem collect_total {N b D R : ℕ} {h : PackedTest.Hint} {l : Blk} {k : KB}
    (H : collect N b D R h l k = true) :
    ArTotal l ≤ N := by
  obtain ⟨n, x, h1, h2⟩ := join_spec H
  rw [← h2.total]
  exact Nat.le_of_ble_eq_true (cif_true h1).1

/-- **The step.** Each block of the list of contributions has the number of lanes that it names, and
all contributions have coefficients at most `cap b R` and degree at most 6. If the test is true,
then the new blocks have

* their lanes and heads in order, and digits as claimed,
* only full keys of the contributions,
* **exactly the sum of the contributions**, as polynomials with integer coefficients. -/
theorem collect_spec {N b D R : ℕ} (hN : N ≤ 2 ^ PackedTest.K) (hb : b < 30) (hD : D < 7)
    {h : PackedTest.Hint} {l : Blk} {k : KB}
    (H : collect N b D R h l k = true) (hF : ArFits l) (hA : ArAll (DigOk (cap b R) 6) l) :
    ∃ a, k a = true ∧ StOk N (2 ^ b) D a ∧ (∀ P, ArAll (KeyOk P) l → StKeys P a) ∧ st a = ar l := by
  obtain ⟨n, x, h1, h2⟩ := join_spec H
  obtain ⟨h3, h4⟩ := cif_true h1
  have h3 := Nat.le_of_ble_eq_true h3
  have hN' : N * 2 ^ PackedTest.V ≤ 2 ^ PackedTest.w := by
    calc _ ≤ 2 ^ PackedTest.K * 2 ^ PackedTest.V := Nat.mul_le_mul_right _ hN
      _ = _ := by rw [← pow_add, w_eq, Nat.add_comm]
  cases h with
  | nil =>
    obtain ⟨h6, h7⟩ := cif_true h4
    rw [Nat.beq_eq] at h6
    subst h6
    refine ⟨.nil, h7, trivial, fun _ _ => trivial, ?_⟩
    rw [← h2.sum hF, ar, ar, arr, laneSum_zero, add_zero, st]
  | mk ct gs r =>
    have hx : x < 2 ^ (PackedTest.w * N) :=
      (h2.fits hF).1.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ h3))
    have hS := net_same N ct gs x
    have hdig : Dig (cap b R) 6 (PackedTest.net N ct gs x) :=
      hS.all (Q := DigOk (cap b R) 6) (h2.all _ (digOk_zero _ _) hF hA).1
    obtain ⟨a, h6, h7, h8, h9⟩ := regs_spec hN' hb hD (cap_room hb).1 (hS.lt w_pos hx) hdig h4
    refine ⟨a, h6, h7 trivial, fun P hP => h8 P trivial ?_, ?_⟩
    · exact hS.all (Q := fun l => value l ≠ 0 → P (key l + 0)) (h2.all _ (keyOk_zero P) hF hP).1
    · rw [h9, ← h2.sum hF, ar, ar, arr, laneSum_same (rec1_zero 0) hS hx]; rfl

end QED.FourLoop.LineTrace.PackedSound
