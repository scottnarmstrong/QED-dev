/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutCheckLanes
public import QED.Build478.CutRowsSound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The tests of all derivative steps prove the two congruences of each step
-/

@[expose] public section

namespace QED.FourLoop.GroupV.CutCheck

open Polynomial
open QED.FourLoop.Passage (Col)
open QED.FourLoop.Passage.Leg (polL polL_nil polL_cons coeff_polL entL incr incr_le)
open QED.FourLoop.GroupV.CutRows (FracPoly intPoly eulerShift intPoly_eulerShift zeroTest)

/-! ### Tests and sums over lists -/

theorem allL_iff {α : Type} {f : α → Bool} {S : List α} :
    allL f S = true ↔ ∀ s ∈ S, f s = true := by
  induction S with
  | nil => simp [allL]
  | cons s S ih =>
    change (f s && allL f S) = true ↔ _
    simp [ih]

theorem sumL_cons {α : Type} (f : α → ℕ) (s : α) (S : List α) :
    sumL f (s :: S) = f s + sumL f S := rfl

theorem le_sumL {α : Type} (f : α → ℕ) {S : List α} {s : α} (h : s ∈ S) : f s ≤ sumL f S := by
  induction S with
  | nil => simp at h
  | cons t S ih =>
    rw [sumL_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem le_sumL₂ {f : Slot → ℕ} {B : List Batch} {b : Batch} {s : Slot} (hb : b ∈ B)
    (hs : s ∈ b.S) : f s ≤ sumL (fun b => sumL f b.S) B :=
  (le_sumL f hs).trans (le_sumL (fun b : Batch => sumL f b.S) hb)

/-! ### Denominators -/

theorem denTest_iff {c : ℕ} {r : FracPoly} : denTest c r = true ↔ r.den ∣ c := by
  change Nat.beq (c % r.den) 0 = true ↔ _
  rw [Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]

/-- The quotient of the common denominator and the denominator is not zero. -/
theorem one_le_div {c : ℕ} {r : FracPoly} (hc : 1 ≤ c) (h : r.den ∣ c) : 1 ≤ c / r.den := by
  obtain ⟨k, rfl⟩ := h
  have h1 : 0 < r.den := Nat.pos_of_mul_pos_right hc
  have h2 : 0 < k := Nat.pos_of_mul_pos_left hc
  rw [Nat.mul_div_cancel_left _ h1]; exact h2

theorem norm_le_size {c : ℕ} {r : FracPoly} (hc : 1 ≤ c) (h : r.den ∣ c) :
    norm r.num ≤ size c r :=
  Nat.le_mul_of_pos_left _ (one_le_div hc h)

/-- A polynomial with a denominator, times the common denominator. -/
theorem C_mul_poly {c : ℕ} {r : FracPoly} (hc : 1 ≤ c) (h : r.den ∣ c) (p : List ℤ) :
    C (c : ℝ) * (FracPoly.mk r.den p).poly =
      (C ((c / r.den : ℕ) : ℤ) * polL p).map (Int.castRingHom ℝ) := by
  have h0 : (r.den : ℝ) ≠ 0 := by
    have : r.den ≠ 0 := by rintro h1; rw [h1, zero_dvd_iff] at h; omega
    exact_mod_cast this
  rw [Polynomial.map_mul, map_C, FracPoly.poly, ← mul_assoc, ← C_mul, intPoly]
  congr 2
  change (c : ℝ) * (r.den : ℝ)⁻¹ = (((c / r.den : ℕ) : ℤ) : ℝ)
  rw [Int.cast_natCast, Nat.cast_div h h0, div_eq_mul_inv]

/-! ### Lists of coefficients -/

theorem eulerL_eq (z : ℕ) (p : List ℤ) : eulerL z p 0 = eulerShift z p := by
  have h : ∀ (p : List ℤ) (i : ℕ), eulerL z p i =
      (p.zipIdx i).map fun (a, i) => ((i : ℤ) - z) * a := by
    intro p
    induction p with
    | nil => intro i; rfl
    | cons c p ih =>
      intro i
      have h1 : eulerL z (c :: p) i = Int.subNatNat i z * c :: eulerL z p (i + 1) := rfl
      rw [h1, ih, Int.subNatNat_eq_coe]
      rfl
  exact h p 0

theorem norm_drop_le (p : List ℤ) : ∀ k, norm (p.drop k) ≤ norm p := by
  induction p with
  | nil => intro k; simp
  | cons c p ih =>
    intro k
    cases k with
    | zero => simp
    | succ k => rw [List.drop_succ_cons, norm_cons]; have := ih k; omega

/-- A list that begins with `k` zeros. -/
theorem polL_drop {k : ℕ} {p : List ℤ} (h : zeroTest k p = true) :
    polL p = X ^ k * polL (p.drop k) := by
  ext n
  rw [coeff_X_pow_mul', coeff_polL, coeff_polL]
  split_ifs with hn
  · simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_of_le hn]
  · have := of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
    exact this

/-! ### The sum over a column -/

/-- The sum over a column with the quotients `q`. -/
noncomputable def colSum (w cap : ℕ) (q : ℕ → ℕ) (l : List (ℕ × List (List ℤ))) : ℕ :=
  (l.map fun e => q e.1 * low w cap (horn w (e.2.getD 0 []))).sum

theorem dot_eq {w cap : ℕ} {A : ℕ → ℕ} {q : ℕ → Slot → ℕ} {S : List Slot}
    {l : List (ℕ × List (List ℤ))} (h : ∀ e ∈ l, A e.1 = lanes w cap (q e.1) S) :
    dot w cap A l = lanes w cap (fun s => colSum w cap (fun j => q j s) l) S := by
  induction l with
  | nil => exact (lanes_zero _ _ _).symm
  | cons e l ih =>
    have h1 : dot w cap A (e :: l) = Bool.rec
        (A e.1 * low w cap (horn w (e.2.getD 0 [])) + dot w cap A l) (dot w cap A l)
        (Nat.beq (A e.1) 0) := rfl
    have h2 : dot w cap A (e :: l) =
        A e.1 * low w cap (horn w (e.2.getD 0 [])) + dot w cap A l := by
      rw [h1]
      cases h3 : Nat.beq (A e.1) 0
      · rfl
      · rw [Nat.eq_of_beq_eq_true h3, Nat.zero_mul, Nat.zero_add]
    rw [h2, ih fun e he => h e (by simp [he]), h e (by simp), lanes_mul, lanes_add]
    rfl

theorem colSum_le {w cap K : ℕ} {q : ℕ → ℕ} (hq : ∀ j, q j < 2 ^ (w * K))
    (l : List (ℕ × List (List ℤ))) :
    colSum w cap q l ≤ l.length * 2 ^ (w * (K + cap)) := by
  induction l with
  | nil => simp [colSum]
  | cons e l ih =>
    have h1 : q e.1 * low w cap (horn w (e.2.getD 0 [])) ≤ 2 ^ (w * (K + cap)) := by
      rw [Nat.mul_add, pow_add]
      exact Nat.mul_le_mul (hq _).le (low_lt _ _ _).le
    simp only [colSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [Nat.succ_mul]
    omega

/-- The polynomial of a column, with the quotients multiplied by the common denominator. -/
noncomputable def colPoly (c : ℕ) (q : ℕ → FracPoly) (l : List (ℕ × List (List ℤ))) : ℤ[X] :=
  (l.map fun e => polL (q e.1).num * (C ((c / (q e.1).den : ℕ) : ℤ) *
    polL (e.2.getD 0 []))).sum

theorem colSum_modEq {w cap K c : ℕ} {q : ℕ → FracPoly} (hK : K ≤ cap) (hcap : cap ≤ 32)
    {l : List (ℕ × List (List ℤ))} (h1 : ∀ e ∈ l, norm (q e.1).num < 2 ^ w)
    (h2 : ∀ e ∈ l, norm (e.2.getD 0 []) < 2 ^ w) :
    (colSum w cap (fun j => part w K c (q j).den (q j).num) l : ℤ) ≡
      (colPoly c q l).eval ((2 : ℤ) ^ w) [ZMOD 2 ^ (w * K)] := by
  induction l with
  | nil => simp [colSum, colPoly]
  | cons e l ih =>
    have ih := ih (fun e he => h1 e (by simp [he])) (fun e he => h2 e (by simp [he]))
    simp only [colSum, colPoly, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul,
      eval_add, eval_mul, eval_C] at ih ⊢
    refine Int.ModEq.add ?_ ih
    have h3 := part_modEq (c := c) (den := (q e.1).den) (h1 e (by simp)) (hK.trans hcap)
    have h4 : (low w cap (horn w (e.2.getD 0 [])) : ℤ) ≡
        (polL (e.2.getD 0 [])).eval ((2 : ℤ) ^ w) [ZMOD 2 ^ (w * K)] :=
      ((low_modEq w cap _).trans (horn_modEq (h2 e (by simp)) hcap)).of_dvd
        (pow_dvd_pow _ (Nat.mul_le_mul_left _ hK))
    refine (h3.mul h4).trans ?_
    rw [mul_comm ((c / (q e.1).den : ℕ) : ℤ), mul_assoc]

theorem abs_coeff_colPoly_le {c : ℕ} {q : ℕ → FracPoly} {U : ℕ → ℕ}
    {l : List (ℕ × List (List ℤ))} (h : ∀ e ∈ l, size c (q e.1) ≤ U e.1) (n : ℕ) :
    |(colPoly c q l).coeff n| ≤ (dotNorm U l : ℤ) := by
  induction l with
  | nil => simp [colPoly, dotNorm]
  | cons e l ih =>
    have ih := ih (fun e he => h e (by simp [he]))
    have h1 : dotNorm U (e :: l) = U e.1 * norm (e.2.getD 0 []) + dotNorm U l := rfl
    simp only [colPoly, List.map_cons, List.sum_cons, coeff_add] at ih ⊢
    refine (abs_add_le _ _).trans ?_
    rw [h1, Nat.cast_add]
    refine add_le_add ?_ ih
    refine (abs_coeff_mul_le _ (b := c / (q e.1).den * norm (e.2.getD 0 [])) (fun n => ?_) n).trans
      ?_
    · rw [coeff_C_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (abs_coeff_le _ _) (Int.natCast_nonneg _)
    · have h2 : c / (q e.1).den * norm (q e.1).num ≤ U e.1 := h e (by simp)
      have h3 := Nat.mul_le_mul_right (norm (e.2.getD 0 [])) h2
      refine Int.ofNat_le.mpr (le_trans (le_of_eq ?_) h3)
      ring

/-! ### One step and one column -/

theorem batchTest_iff {w : ℕ} {B : List Batch} (h : batchTest w B = true) :
    10 ≤ w ∧ ∀ b ∈ B, b.cap ≤ 32 ∧ ∀ s ∈ b.S, 1 ≤ s.c ∧ s.K ≤ b.cap := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨Nat.le_of_ble_eq_true h1, fun b hb => ?_⟩
  obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp (allL_iff.mp h2 b hb)
  refine ⟨Nat.le_of_ble_eq_true h3, fun s hs => ?_⟩
  obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).mp (allL_iff.mp h4 s hs)
  exact ⟨Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6⟩

/-- What the test of the packed quotients says for one step. -/
theorem quotTest_sound {w j : ℕ} {Q : ℕ → ℕ → FracPoly} {U : ℕ → ℕ} {B : List Batch}
    (hB : batchTest w B = true) (h : quotTest w Q U B j = true) :
    1 ≤ U j ∧ ∀ b ∈ B, b.A j = lanes w b.cap (quotPart w Q j) b.S ∧ ∀ s ∈ b.S,
      (Q s.n j).den ∣ s.c ∧ size s.c (Q s.n j) ≤ U j ∧ norm (Q s.n j).num < 2 ^ w := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h1
  have h2 : U j ≤ 2 ^ w := Nat.le_of_ble_eq_true h2
  have h3 : sumL (fun b => sumL (fun s => size s.c (Q s.n j)) b.S) B + 1 ≤ U j :=
    Nat.le_of_ble_eq_true h3
  refine ⟨by omega, fun b hb => ?_⟩
  obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp (allL_iff.mp h1 b hb)
  refine ⟨by rw [Nat.eq_of_beq_eq_true h4, pack_eq], fun s hs => ?_⟩
  have h6 := denTest_iff.mp (allL_iff.mp h5 s hs)
  have h7 := le_sumL₂ (f := fun s => size s.c (Q s.n j)) hb hs
  have h8 := norm_le_size (((batchTest_iff hB).2 b hb).2 s hs).1 h6
  exact ⟨h6, by omega, by omega⟩

/-- The part of the residual that comes from the two rows, times the common denominator. -/
noncomputable def rowPoly (P : ℕ → ℕ → FracPoly) (l : ℕ) (s : Slot) : ℤ[X] :=
  X ^ s.d * (C ((s.c / (P s.row l).den : ℕ) : ℤ) * polL (eulerL s.z (P s.row l).num 0)) -
    X ^ s.sh * (C ((s.c / (P s.next l).den : ℕ) : ℤ) * polL (P s.next l).num)

theorem rowPart_le (w : ℕ) (P : ℕ → ℕ → FracPoly) (l : ℕ) (s : Slot) :
    rowPart w P l s ≤ 2 * 2 ^ (w * s.K) := by
  have h1 : rowPart w P l s = low w s.K
      (part w s.K s.c (P s.row l).den (eulerL s.z (P s.row l).num 0) <<< (w * s.d)) +
      opposite w s.K s.sh (part w s.K s.c (P s.next l).den (P s.next l).num) := rfl
  have h2 := (low_lt w s.K
      (part w s.K s.c (P s.row l).den (eulerL s.z (P s.row l).num 0) <<< (w * s.d))).le
  have h3 := opposite_le w s.K s.sh (part w s.K s.c (P s.next l).den (P s.next l).num)
  omega

theorem rowPart_modEq {w l : ℕ} {P : ℕ → ℕ → FracPoly} {s : Slot} (hK : s.K ≤ 32)
    (h1 : norm (eulerL s.z (P s.row l).num 0) < 2 ^ w) (h2 : norm (P s.next l).num < 2 ^ w) :
    (rowPart w P l s : ℤ) ≡ (rowPoly P l s).eval ((2 : ℤ) ^ w) [ZMOD 2 ^ (w * s.K)] := by
  have h0 : rowPart w P l s = low w s.K
      (part w s.K s.c (P s.row l).den (eulerL s.z (P s.row l).num 0) <<< (w * s.d)) +
      opposite w s.K s.sh (part w s.K s.c (P s.next l).den (P s.next l).num) := rfl
  rw [h0, Nat.cast_add, rowPoly, sub_eq_add_neg, eval_add, eval_neg]
  simp only [eval_mul, eval_pow, eval_X, eval_C]
  refine Int.ModEq.add ((low_modEq _ _ _).trans ?_) ((opposite_modEq _ _ _ _).trans ?_)
  · have e : ((part w s.K s.c (P s.row l).den (eulerL s.z (P s.row l).num 0) <<< (w * s.d) :
        ℕ) : ℤ) = ((2 : ℤ) ^ w) ^ s.d *
          part w s.K s.c (P s.row l).den (eulerL s.z (P s.row l).num 0) := by
      rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
    rw [e]
    exact (part_modEq h1 hK).mul_left _
  · rw [neg_mul]
    exact ((part_modEq h2 hK).mul_left _).neg

theorem abs_coeff_shift_le (k g : ℕ) (p : List ℤ) (n : ℕ) :
    |(X ^ k * (C (g : ℤ) * polL p)).coeff n| ≤ ((g * norm p : ℕ) : ℤ) := by
  rw [coeff_X_pow_mul']
  split_ifs
  · rw [coeff_C_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (abs_coeff_le _ _) (Int.natCast_nonneg _)
  · rw [abs_zero]; exact Int.natCast_nonneg _

theorem abs_coeff_rowPoly_le (P : ℕ → ℕ → FracPoly) (l : ℕ) (s : Slot) (n : ℕ) :
    |(rowPoly P l s).coeff n| ≤ (rowSize P l s : ℤ) := by
  rw [rowPoly, coeff_sub]
  refine (abs_sub _ _).trans ?_
  have h : rowSize P l s = s.c / (P s.row l).den * norm (eulerL s.z (P s.row l).num 0) +
    s.c / (P s.next l).den * norm (P s.next l).num := rfl
  rw [h, Nat.cast_add]
  exact add_le_add (abs_coeff_shift_le _ _ _ _) (abs_coeff_shift_le _ _ _ _)

theorem sumL_length {α : Type} (S : List α) : sumL (fun _ => 1) S = S.length := by
  induction S with
  | nil => rfl
  | cons s S ih => rw [sumL_cons, ih, List.length_cons, Nat.add_comm]

theorem norm_le_dotNorm {U : ℕ → ℕ} {l : List (ℕ × List (List ℤ))} (h : ∀ e ∈ l, 1 ≤ U e.1) :
    ∀ e ∈ l, norm (e.2.getD 0 []) ≤ dotNorm U l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : dotNorm U (a :: l) = U a.1 * norm (a.2.getD 0 []) + dotNorm U l := rfl
    have h2 := Nat.le_mul_of_pos_left (norm (a.2.getD 0 [])) (h a (by simp))
    intro e he
    rw [h1]
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have := ih (fun e he => h e (by simp [he])) e he
      omega

/-- The residual of one step in one column, times the common denominator, vanishes to the
required order. -/
theorem colTest_dvd {w N l : ℕ} {P Q : ℕ → ℕ → FracPoly} {U : ℕ → ℕ} {B : List Batch} {C : Col}
    (hB : batchTest w B = true) (hQ : ∀ j < N, quotTest w Q U B j = true)
    (h : colTest w N P U B l C = true) {b : Batch} (hb : b ∈ B) {s : Slot} (hs : s ∈ b.S) :
    X ^ s.K ∣ colPoly s.c (Q s.n) C.ent + rowPoly P l s ∧
      (P s.row l).den ∣ s.c ∧ (P s.next l).den ∣ s.c ∧ ∀ e ∈ C.ent, e.1 < N := by
  obtain ⟨h0, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h, hbound⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hmask, hden⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hN, hlen⟩ := (Bool.and_eq_true _ _).mp h0
  have hN : ∀ e ∈ C.ent, e.1 < N := fun e he => by
    simpa [Nat.blt_eq] using allL_iff.mp hN e he
  have hlen : C.ent.length ≤ 1000 := by
    rw [← sumL_length]; exact Nat.le_of_ble_eq_true hlen
  have hbound : dotNorm U C.ent + sumL (fun b => sumL (rowSize P l) b.S) B < 2 ^ w :=
    Nat.le_of_ble_eq_true hbound
  obtain ⟨hw, hB'⟩ := batchTest_iff hB
  obtain ⟨hcap, hS⟩ := hB' b hb
  obtain ⟨hc, hK⟩ := hS s hs
  obtain ⟨hd1, hd2⟩ := (Bool.and_eq_true _ _).mp (allL_iff.mp (allL_iff.mp hden b hb) s hs)
  have hd1 := denTest_iff.mp hd1
  have hd2 := denTest_iff.mp hd2
  have hquot := fun e (he : e ∈ C.ent) => quotTest_sound hB (hQ e.1 (hN e he))
  have hrow := le_sumL₂ (f := rowSize P l) hb hs
  have hsize : rowSize P l s = s.c / (P s.row l).den * norm (eulerL s.z (P s.row l).num 0) +
    size s.c (P s.next l) := rfl
  have hn1 : norm (eulerL s.z (P s.row l).num 0) < 2 ^ w := by
    have := Nat.le_mul_of_pos_left (norm (eulerL s.z (P s.row l).num 0)) (one_le_div hc hd1)
    omega
  have hn2 : norm (P s.next l).num < 2 ^ w := by
    have := norm_le_size hc hd2
    omega
  refine ⟨X_pow_dvd_of_eval (B := 2 ^ w) (fun n => ?_) ?_, hd1, hd2, hN⟩
  · rw [coeff_add]
    refine (abs_add_le _ _).trans_lt ?_
    have h1 := abs_coeff_colPoly_le (c := s.c) (q := Q s.n) (U := U) (l := C.ent)
      (fun e he => (((hquot e he).2 b hb).2 s hs).2.1) n
    have h2 := abs_coeff_rowPoly_le P l s n
    have h3 : ((dotNorm U C.ent + rowSize P l s : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      exact_mod_cast (by omega : dotNorm U C.ent + rowSize P l s < 2 ^ w)
    push_cast at h3
    linarith
  · have hm := Nat.eq_of_beq_eq_true (allL_iff.mp hmask b hb)
    change (dot w b.cap b.A C.ent + pack w b.cap (rowPart w P l) b.S) &&& _ = 0 at hm
    rw [dot_eq fun e he => ((hquot e he).2 b hb).1, pack_eq, lanes_add] at hm
    have h1 := dvd_of_mask (fun t ht => ?_) hm s hs
    · have h2 : ((colSum w b.cap (fun j => quotPart w Q j s) C.ent + rowPart w P l s : ℕ) : ℤ) ≡
          (colPoly s.c (Q s.n) C.ent + rowPoly P l s).eval ((2 : ℤ) ^ w)
            [ZMOD 2 ^ (w * s.K)] := by
        rw [Nat.cast_add, eval_add]
        exact (colSum_modEq hK hcap (fun e he => (((hquot e he).2 b hb).2 s hs).2.2)
          (fun e he => lt_of_le_of_lt (norm_le_dotNorm (fun e he => (hquot e he).1) e he)
            (by omega))).add (rowPart_modEq (hK.trans hcap) hn1 hn2)
      have h3 : ((2 ^ (w * s.K) : ℕ) : ℤ) ∣
          ((colSum w b.cap (fun j => quotPart w Q j s) C.ent + rowPart w P l s : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr h1
      rw [Nat.cast_pow, Nat.cast_ofNat] at h3
      rw [← pow_mul]
      exact (Int.ModEq.dvd_iff h2).mp h3
    · have h2 := colSum_le (cap := b.cap) (K := t.K) (q := fun j => quotPart w Q j t)
        (fun j => part_lt _ _ _ _ _) C.ent
      have h3 := rowPart_le w P l t
      have h4 : 2 ^ (w * t.K) ≤ 2 ^ (w * (t.K + b.cap)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
      have h5 : 2 ^ (w * (t.K + b.cap + 1)) = 2 ^ (w * (t.K + b.cap)) * 2 ^ w := by
        rw [← pow_add]; rfl
      have h6 : 2 ^ 10 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      have h7 := Nat.two_pow_pos (w * (t.K + b.cap))
      have h8 := Nat.mul_le_mul_right (2 ^ (w * (t.K + b.cap))) hlen
      have h9 := Nat.mul_le_mul_left (2 ^ (w * (t.K + b.cap))) h6
      rw [h5]
      omega

/-! ### One step and one quotient -/

/-- The residual of the equation for a quotient, times the common denominator, without the power of
the variable that divides the leading polynomial. -/
noncomputable def leadPoly (P Q : ℕ → ℕ → FracPoly) (v j : ℕ) (e : List ℤ) (s : Slot) : ℤ[X] :=
  polL (Q s.n j).num * (C ((s.c / (Q s.n j).den : ℕ) : ℤ) * polL (e.drop v)) -
    X ^ (s.d + 1 - v) * (C ((s.c / (P s.row j).den : ℕ) : ℤ) *
      polL ((P s.row j).num.drop (v - (s.d + 1))))

theorem leadTest_dvd {w v j : ℕ} {P Q : ℕ → ℕ → FracPoly} {U : ℕ → ℕ} {B : List Batch}
    {e : List ℤ} (hB : batchTest w B = true) (hQ : quotTest w Q U B j = true)
    (hP : ∀ b ∈ B, ∀ s ∈ b.S, (P s.row j).den ∣ s.c)
    (h : leadTest w P U B v j e = true) {b : Batch} (hb : b ∈ B) {s : Slot} (hs : s ∈ b.S) :
    X ^ s.K ∣ leadPoly P Q v j e s ∧ zeroTest v e = true ∧
      zeroTest (v - (s.d + 1)) (P s.row j).num = true := by
  obtain ⟨h, hbound⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hmask, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hz, hz'⟩ := (Bool.and_eq_true _ _).mp h
  have hz' := allL_iff.mp (allL_iff.mp hz' b hb) s hs
  have hbound : U j * norm e + sumL (fun b => sumL (fun s => size s.c (P s.row j)) b.S) B <
    2 ^ w := Nat.le_of_ble_eq_true hbound
  obtain ⟨hw, hB'⟩ := batchTest_iff hB
  obtain ⟨hcap, hS⟩ := hB' b hb
  obtain ⟨hc, hK⟩ := hS s hs
  obtain ⟨hU, hquot⟩ := quotTest_sound hB hQ
  obtain ⟨hA, hquot⟩ := hquot b hb
  obtain ⟨hd, hq, hqn⟩ := hquot s hs
  have hd1 := hP b hb s hs
  have hrow := le_sumL₂ (f := fun s => size s.c (P s.row j)) hb hs
  have he := norm_drop_le e v
  have he' := Nat.le_mul_of_pos_left (norm e) hU
  have hn := norm_le_size hc hd1
  have hn' := norm_drop_le (P s.row j).num (v - (s.d + 1))
  refine ⟨X_pow_dvd_of_eval (B := 2 ^ w) (fun n => ?_) ?_, hz, hz'⟩
  · rw [leadPoly, coeff_sub]
    refine (abs_sub _ _).trans_lt ?_
    have h1 : |(polL (Q s.n j).num * (C ((s.c / (Q s.n j).den : ℕ) : ℤ) *
        polL (e.drop v))).coeff n| ≤ ((U j * norm e : ℕ) : ℤ) := by
      refine (abs_coeff_mul_le _ (b := s.c / (Q s.n j).den * norm (e.drop v)) (fun n => ?_)
        n).trans ?_
      · rw [coeff_C_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (abs_coeff_le _ _) (Int.natCast_nonneg _)
      · refine Int.ofNat_le.mpr (le_trans (le_of_eq ?_) (Nat.mul_le_mul hq he))
        change _ = s.c / (Q s.n j).den * norm (Q s.n j).num * norm (e.drop v)
        ring
    have h2 := abs_coeff_shift_le (s.d + 1 - v) (s.c / (P s.row j).den)
      ((P s.row j).num.drop (v - (s.d + 1))) n
    have h3 : s.c / (P s.row j).den * norm ((P s.row j).num.drop (v - (s.d + 1))) ≤
      size s.c (P s.row j) := Nat.mul_le_mul_left _ hn'
    have h4 : ((U j * norm e + s.c / (P s.row j).den *
        norm ((P s.row j).num.drop (v - (s.d + 1))) : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
      exact_mod_cast (by omega)
    rw [Nat.cast_add] at h4
    push_cast at h1 h2 h4 ⊢
    linarith
  · have hm := Nat.eq_of_beq_eq_true (allL_iff.mp hmask b hb)
    change (b.A j * low w b.cap (horn w (e.drop v)) + pack w b.cap (leadPart w v P j) b.S) &&& _ =
      0 at hm
    rw [hA, pack_eq, lanes_mul, lanes_add] at hm
    have h1 := dvd_of_mask (fun t ht => ?_) hm s hs
    · have h2 : ((quotPart w Q j s * low w b.cap (horn w (e.drop v)) + leadPart w v P j s : ℕ) :
          ℤ) ≡ (leadPoly P Q v j e s).eval ((2 : ℤ) ^ w) [ZMOD 2 ^ (w * s.K)] := by
        rw [Nat.cast_add, Nat.cast_mul, leadPoly, sub_eq_add_neg, eval_add, eval_neg]
        simp only [eval_mul, eval_pow, eval_X, eval_C]
        have h3 := part_modEq (c := s.c) (den := (Q s.n j).den) hqn (hK.trans hcap)
        have h4 : (low w b.cap (horn w (e.drop v)) : ℤ) ≡
            (polL (e.drop v)).eval ((2 : ℤ) ^ w) [ZMOD 2 ^ (w * s.K)] :=
          ((low_modEq w b.cap _).trans (horn_modEq (by omega) hcap)).of_dvd
            (pow_dvd_pow _ (Nat.mul_le_mul_left _ hK))
        refine Int.ModEq.add ((h3.mul h4).trans ?_) ((opposite_modEq _ _ _ _).trans ?_)
        · rw [mul_comm ((s.c / (Q s.n j).den : ℕ) : ℤ), mul_assoc]
        · rw [neg_mul]
          have h5 : norm ((P s.row j).num.drop (v - (s.d + 1))) < 2 ^ w := by omega
          exact ((part_modEq h5 (hK.trans hcap)).mul_left _).neg
      have h3 : ((2 ^ (w * s.K) : ℕ) : ℤ) ∣ ((quotPart w Q j s *
          low w b.cap (horn w (e.drop v)) + leadPart w v P j s : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr h1
      rw [Nat.cast_pow, Nat.cast_ofNat] at h3
      rw [← pow_mul]
      exact (Int.ModEq.dvd_iff h2).mp h3
    · have h2 : quotPart w Q j t * low w b.cap (horn w (e.drop v)) ≤
          2 ^ (w * t.K) * 2 ^ (w * b.cap) :=
        Nat.mul_le_mul (part_lt _ _ _ _ _).le (low_lt _ _ _).le
      have h3 : leadPart w v P j t ≤ 2 ^ (w * t.K) := opposite_le _ _ _ _
      have h4 : 2 ^ (w * t.K) ≤ 2 ^ (w * t.K) * 2 ^ (w * b.cap) :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have h5 : 2 ^ (w * (t.K + b.cap + 1)) = 2 ^ (w * t.K) * 2 ^ (w * b.cap) * 2 ^ w := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have h6 : 2 ^ 10 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      have h7 : 0 < 2 ^ (w * t.K) * 2 ^ (w * b.cap) := by positivity
      have h9 := Nat.mul_le_mul_left (2 ^ (w * t.K) * 2 ^ (w * b.cap)) h6
      rw [h5]
      omega

/-! ### The two congruences over the real numbers -/

theorem dvd_of_C_mul {c K : ℕ} {p : ℝ[X]} (hc : 1 ≤ c) (h : X ^ K ∣ C (c : ℝ) * p) :
    X ^ K ∣ p := by
  have hu : IsUnit (C (c : ℝ)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
  exact hu.dvd_mul_left.mp h

theorem map_colPoly {c : ℕ} {q : ℕ → FracPoly} (hc : 1 ≤ c) {l : List (ℕ × List (List ℤ))}
    (h : ∀ e ∈ l, (q e.1).den ∣ c) : (colPoly c q l).map (Int.castRingHom ℝ) =
      C (c : ℝ) * (l.map fun e => (q e.1).poly * intPoly (e.2.getD 0 [])).sum := by
  induction l with
  | nil => simp [colPoly]
  | cons e l ih =>
    have ih := ih fun e he => h e (by simp [he])
    simp only [colPoly, List.map_cons, List.sum_cons, Polynomial.map_add] at ih ⊢
    rw [ih, mul_add, ← mul_assoc (C (c : ℝ)), show C (c : ℝ) * (q e.1).poly = _ from
      C_mul_poly hc (h e (by simp)) (q e.1).num]
    simp only [Polynomial.map_mul, intPoly]
    ring

/-- An index that does not occur has the empty list. -/
theorem entL_eq_nil {l : List (ℕ × List (List ℤ))} {i : ℕ} (h : ∀ e ∈ l, e.1 ≠ i) :
    entL i l = [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hn : (Nat.beq e.1 i) = false := by
      cases h1 : Nat.beq e.1 i
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h1) (h e (by simp))
    change (bif Nat.beq e.1 i then e.2.getD 0 [] else entL i l) = []
    rw [hn]
    exact ih fun e he => h e (by simp [he])

/-- The sum over the entries of a column in order is the sum over all indices. -/
theorem column_sum {N : ℕ} (q : ℕ → FracPoly) : ∀ {l : List (ℕ × List (List ℤ))} {a : ℕ},
    incr l a = true → (∀ e ∈ l, e.1 < N) →
      (l.map fun e => (q e.1).poly * intPoly (e.2.getD 0 [])).sum =
        ∑ j : Fin N, (q j).poly * intPoly (entL j l) := by
  intro l
  induction l with
  | nil => intro a _ _; simp [entL]
  | cons e l ih =>
    intro a ha hl
    obtain ⟨_, htail⟩ := (Bool.and_eq_true _ _).mp ha
    rw [List.map_cons, List.sum_cons, ih htail (fun f hf => hl f (by simp [hf]))]
    have hzero : entL e.1 l = [] := entL_eq_nil fun f hf hf' => by
      have h := incr_le htail f hf
      omega
    have hsplit (j : Fin N) : intPoly (entL j (e::l)) =
        (if j.val = e.1 then intPoly (e.2.getD 0 []) else 0) + intPoly (entL j l) := by
      change intPoly (bif e.1 == j.val then e.2.getD 0 [] else entL j l) = _
      by_cases hj : j.val = e.1
      · simp [hj, hzero]
      · have hne : e.1 ≠ j.val := Ne.symm hj
        simp [hj, hne]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    congr 1
    have hi := hl e (by simp)
    let k : Fin N := ⟨e.1, hi⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro j _ hj
      exact ite_eq_right fun hh => hj (Fin.ext hh)
    · simp

/-- **The row after the derivative.** The tests of the packed quotients and of a column prove the
second congruence of every step of every batch. -/
theorem row_congruence {w N l : ℕ} {P Q : ℕ → ℕ → FracPoly} {U : ℕ → ℕ} {B : List Batch}
    {C' : Col} (hB : batchTest w B = true) (hQ : ∀ j < N, quotTest w Q U B j = true)
    (h : colTest w N P U B l C' = true) (hinc : incr C'.ent 0 = true) {b : Batch} (hb : b ∈ B)
    {s : Slot} (hs : s ∈ b.S) :
    X ^ s.K ∣ X ^ s.d * (X * derivative (P s.row l).poly - C (s.z : ℝ) * (P s.row l).poly) +
      ∑ j : Fin N, (Q s.n j).poly * intPoly (entL j C'.ent) -
      X ^ s.sh * (P s.next l).poly := by
  obtain ⟨h1, hd1, hd2, hN⟩ := colTest_dvd hB hQ h hb hs
  have hc := (((batchTest_iff hB).2 b hb).2 s hs).1
  refine dvd_of_C_mul hc ?_
  have h2 := Polynomial.map_dvd (Int.castRingHom ℝ) h1
  rw [Polynomial.map_pow, map_X] at h2
  refine h2.trans (dvd_of_eq ?_)
  rw [Polynomial.map_add, map_colPoly hc fun e he =>
      (((quotTest_sound hB (hQ e.1 (hN e he))).2 b hb).2 s hs).1, column_sum _ hinc hN, rowPoly,
    Polynomial.map_sub, Polynomial.map_mul (p := X ^ s.d) _,
    Polynomial.map_mul (p := X ^ s.sh) _,
    ← C_mul_poly hc hd1, ← C_mul_poly hc hd2, eulerL_eq, CutRows.frac_euler]
  simp only [Polynomial.map_pow, map_X]
  ring

/-- **The quotient.** The tests of the packed quotients and of the equation prove the first
congruence of every step of every batch. -/
theorem quotient_congruence {w v j : ℕ} {P Q : ℕ → ℕ → FracPoly} {U : ℕ → ℕ} {B : List Batch}
    {e : List ℤ} (hB : batchTest w B = true) (hQ : quotTest w Q U B j = true)
    (hP : ∀ b ∈ B, ∀ s ∈ b.S, (P s.row j).den ∣ s.c)
    (h : leadTest w P U B v j e = true) {b : Batch} (hb : b ∈ B) {s : Slot} (hs : s ∈ b.S) :
    X ^ (s.K + v) ∣ intPoly e * (Q s.n j).poly - X ^ (s.d + 1) * (P s.row j).poly := by
  obtain ⟨h1, hz, hz'⟩ := leadTest_dvd hB hQ hP h hb hs
  have hc := (((batchTest_iff hB).2 b hb).2 s hs).1
  have hd := (((quotTest_sound hB hQ).2 b hb).2 s hs).1
  have hd1 := hP b hb s hs
  refine dvd_of_C_mul hc ?_
  have h2 := Polynomial.map_dvd (Int.castRingHom ℝ) (mul_dvd_mul_left (X ^ v) h1)
  rw [← pow_add, Polynomial.map_pow, map_X, Nat.add_comm] at h2
  refine h2.trans (dvd_of_eq ?_)
  have h3 : X ^ v * leadPoly P Q v j e s =
      polL e * (C ((s.c / (Q s.n j).den : ℕ) : ℤ) * polL (Q s.n j).num) -
        X ^ (s.d + 1) * (C ((s.c / (P s.row j).den : ℕ) : ℤ) * polL (P s.row j).num) := by
    rw [leadPoly, polL_drop hz, polL_drop hz']
    have h4 : (X : ℤ[X]) ^ v * X ^ (s.d + 1 - v) = X ^ (s.d + 1) * X ^ (v - (s.d + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination (-(C ((s.c / (P s.row j).den : ℕ) : ℤ) *
      polL ((P s.row j).num.drop (v - (s.d + 1))))) * h4
  rw [h3, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul (p := X ^ (s.d + 1)) _,
    ← C_mul_poly hc hd, ← C_mul_poly hc hd1]
  simp only [Polynomial.map_pow, map_X, intPoly]
  ring

end QED.FourLoop.GroupV.CutCheck
