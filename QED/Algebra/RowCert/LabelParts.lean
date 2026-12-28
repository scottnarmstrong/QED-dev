/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelPart
import Mathlib.Tactic.LinearCombination

/-!
# Templates of integration by parts: soundness of the comparison

`ByLabel.partOk` compares the terms of a template with a list `t` of `Tm`, which describes a
relation of integration by parts for all seeds. If it accepts, then the template is this relation,
at every seed.

* `tmRun_sound`: the comparison of one term. The term of the table has a description with the label
  and the coefficient of the entry of `t`;
* `Digs.take_sound`: the weights are counted off from a linear form;
* `partOk_sound`: **the template is the relation**, and the sum of its weights is `ByLabel.wDigs`;
* `relF_body`: the polynomials of the relation in the form in which `partOk_sound` gives them.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force force_eq rec_eq dgt dgt_lt)
open ByLabel

/-! ### Linear forms in the digits -/

theorem ByLabel.Digs.eq_of_same : ∀ {A B : Digs}, A.same B = true → A = B
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _ _, h => absurd h Bool.false_ne_true
  | .cons _ _ _, .nil, h => absurd h Bool.false_ne_true
  | .cons b x r, .cons b' x' r', h => by
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h⟩ := of_cif h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Digs.eq_of_same (A := r) h]

theorem ByLabel.Digs.cap_eq (A : Digs) : A.cap = RowCert.cap A := by
  induction A with
  | nil => rfl
  | cons b x r ih => exact congrArg (x + ·) ih

/-- The value of the form with the parts `f`. -/
theorem ev_digsL (f : ℤ × ℤ × ℤ → ℕ) (κ : ℕ) (l : List (ℕ × ℤ × ℤ × ℤ)) :
    (digsL f l).ev κ = (l.map fun u => digK κ u.1 * f u.2).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have e : digsL f (u :: l) = cif Nat.beq (f u.2) 0 then digsL f l else
      .cons (4 * u.1) (f u.2) (digsL f l) := rfl
    rw [e, rec_eq, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [ih, Nat.eq_of_beq_eq_true h, mul_zero, zero_add]
    · have e2 : (Digs.cons (4 * u.1) (f u.2) (digsL f l)).ev κ =
        f u.2 * digK κ u.1 + (digsL f l).ev κ := rfl
      rw [e2, ih, mul_comm]

/-- The word of the coefficient with the two linear forms of the table. -/
theorem word_digsL (m : Tm) (κ : ℕ) : m.word (digK κ) =
    (Int.ofNat zeroW + num3 m.c).toNat + (digsL (fun c => (num3 c).toNat) m.l).ev κ -
      (digsL (fun c => (-num3 c).toNat) m.l).ev κ := by
  rw [ev_digsL, ev_digsL]
  have h1 : ∀ (w : ℕ) (l : List (ℕ × ℤ × ℤ × ℤ)), (List.rec (motive := fun _ => ℕ) w
      (fun u _ ih => force (Int.toNat (num3 u.2)) fun p => cif Nat.beq p 0 then ih
        else Nat.add ih (Nat.mul (digK κ u.1) p)) l : ℕ) =
      w + (l.map fun u => digK κ u.1 * (num3 u.2).toNat).sum := by
    intro w l
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [force_eq, rec_eq] at ih ⊢
      rw [List.map_cons, List.sum_cons]
      split_ifs with h2
      · rw [ih, Nat.eq_of_beq_eq_true h2, mul_zero, zero_add]
      · change _ + digK κ u.1 * (num3 u.2).toNat = _
        rw [ih]; omega
  have h2 : ∀ (w : ℕ) (l : List (ℕ × ℤ × ℤ × ℤ)), (List.rec (motive := fun _ => ℕ) w
      (fun u _ ih => force (Int.toNat (Int.neg (num3 u.2))) fun p => cif Nat.beq p 0 then ih
        else Nat.sub ih (Nat.mul (digK κ u.1) p)) l : ℕ) =
      w - (l.map fun u => digK κ u.1 * (-num3 u.2).toNat).sum := by
    intro w l
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [force_eq, rec_eq] at ih ⊢
      rw [List.map_cons, List.sum_cons]
      split_ifs with h2
      · have h3 : (-num3 u.2).toNat = 0 := Nat.eq_of_beq_eq_true h2
        rw [ih, h3, mul_zero, zero_add]
      · change _ - digK κ u.1 * (-num3 u.2).toNat = _
        rw [ih]; omega
  have h3 := h2 (m.wordP (digK κ)) m.l
  have h4 := h1 (Int.toNat (Int.add (Int.ofNat zeroW) (num3 m.c))) m.l
  exact h3.trans (congrArg (· - _) h4)

/-! ### Weights -/

/-- The weight with the index `i`: one for `0`, and `|n - 6|` with the digit `n` at the bit `b` for
`b + 1`. -/
def wtI (κ : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => (dg κ b - 6) + (6 - dg κ b)

theorem wDigs_cons (c b x : ℕ) (r : Digs) (κ : ℕ) :
    wDigs c (.cons b x r) κ = wDigs c r κ + x * wtI κ (b + 1) := by
  change force (dg κ b) (fun n =>
    Nat.add (wDigs c r κ) (Nat.mul x (Nat.add (Nat.sub n 6) (Nat.sub 6 n)))) = _
  rw [force_eq]
  rfl

theorem wDigs_succ (c : ℕ) (w : Digs) (κ : ℕ) : wDigs (c + 1) w κ = wDigs c w κ + 1 := by
  induction w with
  | nil => rfl
  | cons b x r ih => rw [wDigs_cons, wDigs_cons, ih]; omega

theorem wDigs_isZero {c : ℕ} {w : Digs} (h : w.isZero = true) (κ : ℕ) : wDigs c w κ = c := by
  induction w with
  | nil => rfl
  | cons b x r ih =>
    obtain ⟨h1, h⟩ := of_cif h
    have h1 : x = 0 := Nat.eq_of_beq_eq_true h1
    rw [wDigs_cons, ih h, h1, zero_mul, add_zero]

/-- One digit is counted off. -/
theorem ByLabel.Digs.take_sound {b : ℕ} : ∀ {A : Digs} {k : Digs → Bool}, A.take b k = true →
    ∃ r, k r = true ∧ ∀ c κ, wDigs c A κ = wDigs c r κ + wtI κ (b + 1)
  | .nil, _, h => absurd h Bool.false_ne_true
  | .cons b' x r, k, h => by
    have h' : (cif Nat.beq b' b then
      Nat.rec (motive := fun _ => Bool) false (fun x' _ => k (.cons b' x' r)) x
      else r.take b fun r' => k (.cons b' x r')) = true := h
    rw [rec_eq] at h'
    split_ifs at h' with h1
    · cases x with
      | zero => exact absurd h' Bool.false_ne_true
      | succ x =>
        refine ⟨_, h', fun c κ => ?_⟩
        rw [wDigs_cons, wDigs_cons, Nat.eq_of_beq_eq_true h1, add_mul, one_mul, add_assoc]
    · obtain ⟨r', h2, h3⟩ := Digs.take_sound h'
      refine ⟨_, h2, fun c κ => ?_⟩
      rw [wDigs_cons, wDigs_cons, h3]
      omega

/-! ### Terms with coefficients without variables -/

theorem constC_iff {c : ℤ × ℤ × ℤ} (h : constC c = true) : c.2.1 = 0 ∧ c.2.2 = 0 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  exact ⟨by simpa [Int.beq'_eq_beq] using h1, by simpa [Int.beq'_eq_beq] using h2⟩

/-- The coefficient of such a term is its first part. -/
theorem part_constTm {m : Tm} (h : constTm m = true) (d : ℕ → ℕ) :
    m.part d 1 = 0 ∧ m.part d 2 = 0 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨a1, a2⟩ := constC_iff h1
  have h3 : ∀ l : List (ℕ × ℤ × ℤ × ℤ),
      (List.rec true (fun u _ ih => Bool.and (constC u.2) ih) l : Bool) = true →
      (l.map fun u => part3 u.2 1 * (d u.1 : ℤ)).sum = 0 ∧
        (l.map fun u => part3 u.2 2 * (d u.1 : ℤ)).sum = 0 := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons u l ih =>
      intro h
      obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨b1, b2⟩ := constC_iff h4
      obtain ⟨c1, c2⟩ := ih h5
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, c1, c2]
      simp only [part3, b1, b2, zero_mul, add_zero, and_self]
  obtain ⟨h4, h5⟩ := h3 _ h2
  rw [Tm.part, Tm.part, h4, h5]
  exact ⟨by simpa only [part3, add_zero] using a1, by simpa only [part3, add_zero] using a2⟩

theorem digK_le (κ j : ℕ) : digK κ j ≤ 15 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

/-- What the test of the sizes gives. -/
theorem sizeTm_sound {m : Tm} (h : sizeTm m = true) : m.s < 2 ^ 61 ∧ m.size 0 < 2 ^ 30 ∧
    m.size 1 < 2 ^ 15 ∧ m.size 2 < 2 ^ 15 := by
  obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h2, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 h
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3,
    Nat.le_of_ble_eq_true h4⟩

theorem wordPol_part {m : Tm} (h : sizeTm m = true) (κ : ℕ) : wordPol (m.word (digK κ)) =
    ((m.part (digK κ) 0 : ℤ) : Pol2) + (((m.part (digK κ) 2 : ℤ) : Pol2) * px +
      ((m.part (digK κ) 1 : ℤ) : Pol2) * py) := by
  obtain ⟨-, h0, h1, h2⟩ := sizeTm_sound h
  obtain ⟨e0, e1, e2⟩ := m.word_spec (digK_le κ) h0 h1 h2
  rw [wordPol, e0, e1, e2]
  simp only [add_sub_cancel_left]

theorem wordPol_constTm {m : Tm} (h : sizeTm m = true) (hc : constTm m = true) (κ : ℕ) :
    wordPol (m.word (digK κ)) = ((m.part (digK κ) 0 : ℤ) : Pol2) := by
  obtain ⟨h1, h2⟩ := part_constTm hc (digK κ)
  rw [wordPol_part h, h1, h2]
  simp

/-- The first part of the coefficient with the two linear forms of the table. -/
theorem part_digsL (m : Tm) (κ : ℕ) : m.part (digK κ) 0 =
    ((m.c.1.toNat + (digsL (fun c => c.1.toNat) m.l).ev κ : ℕ) : ℤ) -
      ((-m.c.1).toNat + (digsL (fun c => (-c.1).toNat) m.l).ev κ : ℕ) := by
  rw [ev_digsL, ev_digsL, Tm.part]
  have h : ∀ l : List (ℕ × ℤ × ℤ × ℤ), (l.map fun u => part3 u.2 0 * (digK κ u.1 : ℤ)).sum =
      (((l.map fun u => digK κ u.1 * u.2.1.toNat).sum : ℕ) : ℤ) -
        ((l.map fun u => digK κ u.1 * (-u.2.1).toNat).sum : ℕ) := by
    intro l
    induction l with
    | nil => rfl
    | cons u l ih =>
      have h5 : (u.2.1.toNat : ℤ) - (-u.2.1).toNat = u.2.1 := by omega
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, part3] at ih ⊢
      linear_combination ih - (digK κ u.1 : ℤ) * h5
  have h5 : (m.c.1.toNat : ℤ) - (-m.c.1).toNat = m.c.1 := by omega
  rw [h, part3, Nat.cast_add, Nat.cast_add]
  linear_combination -h5

theorem oneDig_sound {m : Tm} {b : ℕ} {x : ℤ} (h : oneDig m b x = true) (κ : ℕ) :
    m.part (digK κ) 0 = x * ((dg κ b : ℤ) - 6) := by
  obtain ⟨s, c, l⟩ := m
  match l, h with
  | [], h => exact absurd h Bool.false_ne_true
  | _ :: _ :: _, h => exact absurd h Bool.false_ne_true
  | [u], h =>
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h3⟩ := of_cif h
    have h1 : b = 4 * u.1 := Nat.eq_of_beq_eq_true h1
    have h2 : u.2.1 = x := by simpa [Int.beq'_eq_beq] using h2
    have h3 : c.1 = -6 * x := by simpa [Int.beq'_eq_beq] using h3
    have h4 : dg κ b = digK κ u.1 := by rw [h1]; rfl
    simp only [Tm.part, part3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h2, h3,
      h4]
    ring

/-! ### One term -/

variable {P : Box} {o b U : ℕ}

/-- The description `D` of the entry `x` of the table is the entry `m` of the relation, and its
weight has the index `i`. -/
def IsTm (P : Box) (o U : ℕ) (m : Tm) (x : Term) (D : TermD) (i : ℕ) : Prop :=
  (D.o = o ∧ D.d = x.d ∧ D.Runs P.cfg x ∧ D.Good P) ∧ ∀ κ, D.wt κ = wtI κ i ∧
    Finsupp.single (D.lab κ κ) (D.pol κ) =
      Finsupp.single (κ + m.s - U) (wordPol (m.word (digK κ)))

/-- The number in the table and the label for the shift `s - U`. -/
theorem shift_sub (ho : o < 2 ^ 20) (hU : U ≤ 2 ^ 61) (hb : b = (2 ^ 20 - o) * R0) {s d : ℕ}
    (hs : s < 2 ^ 61) (h : Nat.beq (d + U) (b + s) = true) :
    (((s : ℤ) - U) + (2 ^ 20 - o) * R0).toNat = d ∧ |(s : ℤ) - U| < 2 ^ 62 ∧
      ∀ κ : ℕ, ((κ : ℤ) + ((s : ℤ) - U)).toNat = κ + s - U := by
  have h1 : d + U = b + s := Nat.eq_of_beq_eq_true h
  have h2 : ((2 ^ 20 - o : ℕ) : ℤ) = 2 ^ 20 - o := by rw [Nat.cast_sub ho.le]; push_cast; rfl
  refine ⟨?_, by rw [abs_lt]; omega, fun κ => by omega⟩
  rw [← h2, ← Nat.cast_mul, ← hb]
  omega

theorem tmRun_sound (hP : P.ok = true) {fr : Bool} (hfr : fr = true → P.D + 1 ≤ P.S)
    (ho : o < 2 ^ 20) (hU : U ≤ 2 ^ 61) (hb : b = (2 ^ 20 - o) * R0) {m : Tm} {x : Term}
    {k : ℕ → Bool} (hm : sizeTm m = true) (h : tmRun fr b U m x k = true) :
    ∃ D i, IsTm P o U m x D i ∧ k i = true := by
  have hs := (sizeTm_sound hm).1
  cases x with
  | sp d a =>
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h⟩ := of_cif h
    obtain ⟨h3, h⟩ := of_cif h
    obtain ⟨h4, h⟩ := of_cif h
    obtain ⟨hd, hs', hl⟩ := shift_sub ho hU hb hs h1
    have h4 : m.c.1 = a := by simpa [Int.beq'_eq_beq] using h4
    have h5 : m.l = [] ∧ k 0 = true := by
      revert h
      cases m.l with
      | nil => exact fun h => ⟨rfl, h⟩
      | cons => exact fun h => absurd h Bool.false_ne_true
    refine ⟨TermD.con o false ((m.s : ℤ) - U) false a, 0, ⟨⟨rfl, hd, runs_sp hd,
      good_con hP ho hs' (Nat.le_of_ble_eq_true h3)⟩, fun κ => ⟨rfl, ?_⟩⟩, h5.2⟩
    rw [wordPol_constTm hm h2, Tm.part, h5.1]
    simp only [TermD.lab, TermD.con, hl, part3, h4, List.map_nil, List.sum_nil, add_zero,
      Bool.false_eq_true, ite_false]
  | dp d b' a =>
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h⟩ := of_cif h
    obtain ⟨h3, h⟩ := of_cif h
    obtain ⟨h4, h⟩ := of_cif h
    obtain ⟨hd, hs', hl⟩ := shift_sub ho hU hb hs h1
    refine ⟨TermD.dig o ((m.s : ℤ) - U) false b' a, b' + 1, ⟨⟨rfl, hd, runs_dp hd,
      good_dig hP ho hs' (Nat.le_of_ble_eq_true h3)⟩, fun κ => ⟨rfl, ?_⟩⟩, h⟩
    rw [wordPol_constTm hm h2, oneDig_sound h4]
    simp only [TermD.lab, TermD.dig, hl, Bool.false_eq_true, ite_false, Int.ofNat_eq_natCast]
  | dn d b' a =>
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h⟩ := of_cif h
    obtain ⟨h3, h⟩ := of_cif h
    obtain ⟨h4, h⟩ := of_cif h
    obtain ⟨hd, hs', hl⟩ := shift_sub ho hU hb hs h1
    refine ⟨TermD.dig o ((m.s : ℤ) - U) true b' a, b' + 1, ⟨⟨rfl, hd, runs_dn hd,
      good_dig hP ho hs' (Nat.le_of_ble_eq_true h3)⟩, fun κ => ⟨rfl, ?_⟩⟩, h⟩
    have e : Int.neg (Int.ofNat a) = -(a : ℤ) := rfl
    rw [wordPol_constTm hm h2, oneDig_sound h4, e]
    simp only [TermD.lab, TermD.dig, hl, Bool.false_eq_true, ite_false, ite_true, neg_mul]
  | ga d A B p n =>
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h⟩ := of_cif h
    obtain ⟨h3, h⟩ := of_cif h
    obtain ⟨h4, h⟩ := of_cif h
    obtain ⟨h5, h⟩ := of_cif h
    obtain ⟨hd, hs', hl⟩ := shift_sub ho hU hb hs h1
    obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.1 h3
    obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.1 h4
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 h5
    have c1 : p + 15 * cap A ≤ 2 ^ 12 := A.cap_eq ▸ Nat.le_of_ble_eq_true c1
    have c2 : n + 15 * cap B ≤ 2 ^ 12 := B.cap_eq ▸ Nat.le_of_ble_eq_true c2
    refine ⟨TermD.dif o ((m.s : ℤ) - U) A B p n, 0, ⟨⟨rfl, hd, runs_ga hd,
      good_dif hP ho hs' c1 c2⟩, fun κ => ⟨rfl, ?_⟩⟩, h⟩
    rw [wordPol_constTm hm h2, part_digsL]
    simp only [TermD.lab, TermD.dif, hl, Bool.false_eq_true, ite_false]
    rw [Nat.eq_of_beq_eq_true a1, Nat.eq_of_beq_eq_true a2, Digs.eq_of_same b1,
      Digs.eq_of_same b2]
    rfl
  | gw d w A B =>
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h⟩ := of_cif h
    obtain ⟨h3, h⟩ := of_cif h
    obtain ⟨h4, h⟩ := of_cif h
    obtain ⟨hd, hs', hl⟩ := shift_sub ho hU hb hs h1
    obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.1 h3
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 h4
    have c1 : m.size 0 + (m.size 1 + m.size 2) ≤ 4096 := Nat.le_of_ble_eq_true c1
    have hw (κ : ℕ) : w + A.ev κ - B.ev κ = m.word (digK κ) := by
      rw [word_digsL, Nat.eq_of_beq_eq_true h2, Digs.eq_of_same b1, Digs.eq_of_same b2]
      rfl
    refine ⟨TermD.wrd P.cfg o ((m.s : ℤ) - U) w A B, 0, ⟨⟨rfl, hd, runs_gw hd,
      good_wrd hP ho hs' fun κ => ?_⟩, fun κ => ⟨rfl, ?_⟩⟩, h⟩
    · rw [hw]
      obtain ⟨-, k0, k1, k2⟩ := sizeTm_sound hm
      obtain ⟨e0, e1, e2⟩ := m.word_spec (digK_le κ) k0 k1 k2
      have f0 := abs_le.1 (m.abs_part_le (digK_le κ) 0)
      have f1 := abs_le.1 (m.abs_part_le (digK_le κ) 1)
      have f2 := abs_le.1 (m.abs_part_le (digK_le κ) 2)
      refine ⟨Nat.ble_eq_true_of_le ?_, ?_⟩
      · change dig1 _ - 1073741824 + (digX _ - 32768 + (digY _ - 32768)) +
          (1073741824 - dig1 _ + (32768 - digX _ + (32768 - digY _))) ≤ 4096
        omega
      · rcases Bool.or_eq_true_iff.1 c2 with c2 | c2
        · exact .inr (hfr c2)
        · have c2 : m.size 2 = 0 := Nat.eq_of_beq_eq_true c2
          left
          omega
    · simp only [TermD.lab, TermD.wrd, hl, ite_true, hw]
  | _ => exact absurd h Bool.false_ne_true

/-! ### All terms -/

theorem partRun_sound (hP : P.ok = true) {fr : Bool} (hfr : fr = true → P.D + 1 ≤ P.S)
    (ho : o < 2 ^ 20) (hU : U ≤ 2 ^ 61) (hb : b = (2 ^ 20 - o) * R0) {look : ℕ → Term} {q₁ : ℕ} :
    ∀ {t : List Tm} {q c : ℕ} {w : Digs}, partRun fr b U look q₁ t q c w = true →
      q₁ = q + t.length ∧ ∃ D : ℕ → TermD, (∀ i < t.length, (D i).o = o ∧
        (D i).d = (look (q + i)).d ∧ (D i).Runs P.cfg (look (q + i)) ∧ (D i).Good P) ∧ ∀ κ,
          ∑ i ∈ range t.length, Finsupp.single ((D i).lab κ κ) ((D i).pol κ) =
            (t.map fun m => Finsupp.single (κ + m.s - U) (wordPol (m.word (digK κ)))).sum ∧
          ∑ i ∈ range t.length, (D i).wt κ = wDigs c w κ
  | [], q, c, w, h => by
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨h2, h⟩ := of_cif h
    refine ⟨(Nat.eq_of_beq_eq_true h1).symm, fun _ => TermD.con 0 false 0 false 0,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun κ => ⟨rfl, ?_⟩⟩
    rw [wDigs_isZero h, Nat.eq_of_beq_eq_true h2]
    rfl
  | m :: t, q, c, w, h => by
    obtain ⟨h1, h⟩ := of_cif h
    obtain ⟨D, i, ⟨h2, h3⟩, h⟩ := tmRun_sound hP hfr ho hU hb h1 h
    -- the weight is counted off
    have h4 : ∃ c' w', partRun fr b U look q₁ t (q + 1) c' w' = true ∧
        ∀ κ, wDigs c w κ = wDigs c' w' κ + wtI κ i := by
      cases i with
      | zero =>
        cases c with
        | zero => exact absurd h Bool.false_ne_true
        | succ c =>
          simp only [force_eq] at h
          exact ⟨c, w, h, fun κ => wDigs_succ c w κ⟩
      | succ i =>
        obtain ⟨r, h5, h6⟩ := Digs.take_sound h
        rw [force_eq] at h5
        exact ⟨c, r, h5, h6 c⟩
    obtain ⟨c', w', h5, h6⟩ := h4
    obtain ⟨h7, D', h8, h9⟩ := partRun_sound hP hfr ho hU hb h5
    refine ⟨by rw [h7, List.length_cons]; omega, fun i => Nat.casesOn i D D', ?_, fun κ => ?_⟩
    · rintro (_ | i) hi
      · exact h2
      · have h10 := h8 i (Nat.lt_of_succ_lt_succ hi)
        rw [show q + 1 + i = q + (i + 1) by omega] at h10
        exact h10
    · obtain ⟨a1, a2⟩ := h9 κ
      obtain ⟨b1, b2⟩ := h3 κ
      rw [List.length_cons, sum_range_succ', sum_range_succ', List.map_cons, List.sum_cons, ← a1,
        h6, ← a2, ← b1, ← b2]
      exact ⟨add_comm _ _, rfl⟩

/-- **An accepted comparison with a relation of integration by parts.** The template has the terms
of the relation at every seed, and the sum of its weights is `wDigs c w`. The first variable may
occur (`fr = true`) only if the box has room for one more power of it. -/
theorem partOk_sound (hP : P.ok = true) {fr : Bool} (hfr : fr = true → P.D + 1 ≤ P.S)
    {look : ℕ → Term} {q n c : ℕ} {w : Digs} {t : List Tm}
    (h : partOk fr U look o q n c w t = true) : n = t.length ∧ o < 2 ^ 20 ∧
      IsTpl P look o q n (fun κ => κ) (wDigs c w) (fun _ => True) fun κ =>
        (t.map fun m => Finsupp.single (κ + m.s - U) (wordPol (m.word (digK κ)))).sum := by
  obtain ⟨h1, h⟩ := of_cif h
  obtain ⟨h2, h⟩ := of_cif h
  rw [force_eq, force_eq] at h
  have ho : o < 2 ^ 20 := Nat.le_of_ble_eq_true h1
  obtain ⟨h3, D, h4, h5⟩ := partRun_sound hP hfr ho (Nat.le_of_ble_eq_true h2) rfl h
  have hn : n = t.length := Nat.add_left_cancel h3
  subst hn
  exact ⟨rfl, ho, D, h4, fun κ _ => h5 κ⟩

/-- The polynomials of a relation whose terms are those of the list `t`. -/
theorem relF_body {S : Sys} {r κ : ℕ} {t : List Tm} (hU : S.U = U)
    (h : S.T r κ = Tpl.body (digK κ) t) : relF S r κ =
      (t.map fun m => Finsupp.single (κ + m.s - U) (wordPol (m.word (digK κ)))).sum := by
  have h1 : ∀ t : List Tm, (Tpl.body (digK κ) t).list =
      t.map fun m => (m.s, wordPol (m.word (digK κ))) := by
    intro t
    induction t with
    | nil => rfl
    | cons m t ih => exact congrArg (_ :: ·) ih
  rw [relF, h, hU, h1, List.map_map]
  rfl

end QED.Algebra.RowCert

end
