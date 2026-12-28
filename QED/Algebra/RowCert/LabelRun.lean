/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelCore
public import QED.Algebra.RowCert.LabelSum

/-!
# The run over the labels

`ByLabel.check` goes through a list of labels, and for each label through the places of its terms.
Here the action `act` of a term on the three sums is any function that is described by the label
`a x`, the weight `w x` and the number `u x` of the term at the place `x` (`Acts`). The tables of
rows and terms do not occur.

* `places_sound`: the places of one label give a finite set of places without repetition;
* `check_sound`: an accepted list gives a finite set of labels and for each of them a finite set of
  places;
* `reduces_of_pieces`: **accepted lists of labels prove a reduction**, if the terms are described
  correctly and the weights of the lists add up to the weight of all terms.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (rec_eq)
open ByLabel (Kn Labs places check R20)

/-! ### The places of a label -/

/-- The action of the term `q` of the row `j` on the three sums, with `x = j 2^20 + q`: `a x` is
compared with the label, `w x` is the weight, and `u x` is the number of the term. -/
def Acts (act : ℕ → ℕ → ℕ → Kn → Kn) (a w u : ℕ → ℕ) : Prop :=
  ∀ j q L ih e m v, q < 2 ^ 20 → act j q L ih e m v = true →
    ih (e ||| (a (j * 2 ^ 20 + q) ^^^ L)) (m + w (j * 2 ^ 20 + q)) (v + u (j * 2 ^ 20 + q)) = true

variable {act : ℕ → ℕ → ℕ → Kn → Kn} {a w u : ℕ → ℕ}

theorem place_add {X j : ℕ} (h : X / 2 ^ 20 = j + 1) :
    j * 2 ^ 20 + X % 1048576 + 2 ^ 20 = X := by omega

theorem lt_of_step {X X' p : ℕ} (h : X' = X - (p + 1)) (h0 : 0 < X') : X' < X := by
  omega

/-- **The places of one label.** An accepted list gives a set of places below the last row, with
their sums, and the first sum is zero only if all labels agree. -/
theorem places_sound (h : Acts act a w u) {L : ℕ} {K0 : Kn} : ∀ {n P X e m v : ℕ},
    places act L K0 n P X e m v = true → ∃ s : Finset ℕ, (∀ x ∈ s, x + 2 ^ 20 < X) ∧
      ∃ e', K0 e' (m + ∑ x ∈ s, w x) (v + ∑ x ∈ s, u x) = true ∧
        (e' = 0 → e = 0 ∧ ∀ x ∈ s, a x = L) := by
  intro n
  induction n with
  | zero =>
    intro P X e m v hr
    have hr' : K0 e m v = true := hr
    exact ⟨∅, by simp, e, by simpa using hr', fun he => ⟨he, by simp⟩⟩
  | succ n ih =>
    intro P X e m v hr
    set X' := X - (P % 17592186044416 + 1) with hX
    have hr' : Nat.rec (motive := fun _ => Bool) false (fun j _ =>
        act j (X' % 1048576) L (places act L K0 n (P >>> 44) X') e m v) (X' >>> 20) = true := hr
    rcases hj : X' >>> 20 with _ | j
    · rw [hj] at hr'
      exact absurd hr' Bool.false_ne_true
    rw [hj] at hr'
    have hr2 : act j (X' % 1048576) L (places act L K0 n (P >>> 44) X') e m v = true := hr'
    rw [Nat.shiftRight_eq_div_pow] at hj
    have hq : X' % 1048576 < 2 ^ 20 := by omega
    obtain ⟨s, h1, e', h2, h3⟩ := ih (h j (X' % 1048576) L _ e m v hq hr2)
    set x := j * 2 ^ 20 + X' % 1048576 with hx
    have hxX : x + 2 ^ 20 = X' := place_add hj
    have hXX : X' < X := lt_of_step hX (by rw [← hxX]; positivity)
    have hn : x ∉ s := fun hs => by have := h1 x hs; omega
    refine ⟨insert x s, fun z hz => ?_, e', ?_, fun he => ?_⟩
    · rcases mem_insert.1 hz with rfl | hz
      · omega
      · have := h1 z hz; omega
    · rw [sum_insert hn, sum_insert hn, ← add_assoc, ← add_assoc]
      exact h2
    · obtain ⟨h4, h5⟩ := h3 he
      obtain ⟨h6, h7⟩ := Nat.or_eq_zero_iff.1 h4
      refine ⟨h6, fun z hz => ?_⟩
      rcases mem_insert.1 hz with rfl | hz
      · have h8 := congrArg (· ^^^ L) h7
        simpa [Nat.xor_assoc] using h8
      · exact h5 z hz

/-! ### The labels of a piece -/

/-- The labels of a list whose sum has to vanish. The labels with the value zero are left out. -/
def _root_.QED.Algebra.RowCert.ByLabel.Labs.sums : Labs → List ℕ
  | .nil => []
  | .cons L _ _ r => L :: r.sums
  | .zer _ _ _ r => r.sums

/-- The test `t` for the labels of the lists whose sum has to vanish. -/
noncomputable def _root_.QED.Algebra.RowCert.ByLabel.sumsRun (t : Nat → Bool) (ls : List Labs) :
    Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun l _ ihl => Labs.rec (motive := fun _ => Bool) ihl
      (fun L _ _ _ ih => cif t L then ih else false) (fun _ _ _ _ ih => ih) l) ls

/-- **The test of the labels**: `conv` is true for every label of the lists whose sum has to vanish.
The stored labels are larger by `2^20 R`, as in `zeroR`. The lists have to be those of `check`. -/
noncomputable def _root_.QED.Algebra.RowCert.ByLabel.convRun (conv : Nat → Bool)
    (ls : List Labs) : Bool :=
  ByLabel.sumsRun (ByLabel.zeroR conv) ls

theorem sumsRun_sound {t : ℕ → Bool} {ls : List Labs} (h : ByLabel.sumsRun t ls = true) :
    ∀ L ∈ ls.flatMap Labs.sums, t L = true := by
  induction ls with
  | nil => simp
  | cons l ls ihl =>
    induction l with
    | nil => exact ihl h
    | cons L n P r ih =>
      have h' : (cif t L then ByLabel.sumsRun t (r :: ls) else false) = true := h
      rw [rec_eq] at h'
      split_ifs at h' with h1
      intro L' hL
      rcases List.mem_cons.1 hL with rfl | hL
      · exact h1
      · exact ih h' L' hL
    | zer L n P r ih => exact ih h

/-- Every label of the lists whose sum has to vanish passes the test. -/
theorem convRun_sound {conv : ℕ → Bool} {ls : List Labs} (h : ByLabel.convRun conv ls = true)
    {L : ℕ} (hL : R20 + L ∈ ls.flatMap Labs.sums) : conv L = true := by
  have h1 := sumsRun_sound h _ hL
  rwa [ByLabel.zeroR, CompactCert.force_eq, Nat.sub_eq, Nat.add_sub_cancel_left] at h1

/-- **A piece of a certificate whose test knows the label.** This is `check`, with the test
`isZ L v` of the sum `v` for the label `L` in place of `isZ v`. The lists of labels are the same. -/
noncomputable def _root_.QED.Algebra.RowCert.ByLabel.checkBy (act : Nat → Nat → Nat → Kn → Kn)
    (isZ : Nat → Nat → Bool) (zero : Nat → Bool) (X A B W : Nat) (ls : List Labs) : Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun L' m => cif Nat.ble L' B then cif Nat.ble W (nat_lit 67108864) then Nat.beq m W else false
      else false)
    (fun l _ ihl => Labs.rec (motive := fun _ => Nat → Nat → Bool) (fun L' m => ihl L' m)
      (fun L n P _ ih L' m => cif Nat.blt L' L then
        places act L (fun e m v => cif Nat.beq e (nat_lit 0) then
          cif isZ L v then ByLabel.step (ih L m) else false else false)
            n P X (nat_lit 0) m (nat_lit 0)
        else false)
      (fun L n P _ ih L' m => cif Nat.blt L' L then cif zero L then
        places act L (fun e m _ => cif Nat.beq e (nat_lit 0) then ByLabel.step (ih L m) else false)
          n P X (nat_lit 0) m (nat_lit 0) else false else false) l) ls A (nat_lit 0)

/-- The label `L`, increased by `c`, is in one of the first `k` lists, and its sum has to vanish. -/
def Listed (c k : ℕ) (ls : ℕ → List Labs) (L : ℕ) : Prop :=
  ∃ i < k, c + L ∈ (ls i).flatMap Labs.sums

/-- What an accepted piece gives: the labels `Ls`, all above `A` and at most `B`, and the places
`pl` of each label. -/
structure IsPiece (a w u : ℕ → ℕ) (isZ : ℕ → ℕ → Bool) (zero : ℕ → Bool) (C : ℕ → Prop)
    (X Wm A B W : ℕ) (Ls : Finset ℕ) (pl : ℕ → Finset ℕ) : Prop where
  /-- The range of the labels. -/
  range : ∀ L ∈ Ls, A < L ∧ L ≤ B
  /-- The places are below the last row, and their terms have the label. -/
  place : ∀ L ∈ Ls, ∀ x ∈ pl L, x + 2 ^ 20 < X ∧ a x = L
  /-- The sum for a label is zero and the label satisfies `C`, or it has the value zero. -/
  test : ∀ L ∈ Ls, zero L = true ∨ isZ L (∑ x ∈ pl L, u x) = true ∧ C L
  /-- The sum of the weights of a label. -/
  small : ∀ L ∈ Ls, ∑ x ∈ pl L, w x ≤ Wm
  /-- The sum of the weights. -/
  weight : ∑ L ∈ Ls, ∑ x ∈ pl L, w x = W

/-- A label in front of a piece. -/
theorem IsPiece.insert {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool} {C : ℕ → Prop}
    {X Wm A L B W W' : ℕ} {Ls : Finset ℕ}
    {pl : ℕ → Finset ℕ} (h : IsPiece a w u isZ zero C X Wm L B W' Ls pl) (hA : A < L) (hB : L ≤ B)
    {s : Finset ℕ} (hs : ∀ x ∈ s, x + 2 ^ 20 < X ∧ a x = L)
    (ht : zero L = true ∨ isZ L (∑ x ∈ s, u x) = true ∧ C L) (hW : ∑ x ∈ s, w x + W' = W)
    (hm : ∑ x ∈ s, w x ≤ Wm) :
    IsPiece a w u isZ zero C X Wm A B W (insert L Ls) (Function.update pl L s) := by
  have hn : L ∉ Ls := fun hL => absurd (h.range L hL).1 (lt_irrefl _)
  have hne {L' : ℕ} (hL : L' ∈ Ls) : L' ≠ L := fun e => hn (e ▸ hL)
  refine ⟨fun L' hL => ?_, fun L' hL => ?_, fun L' hL => ?_, fun L' hL => ?_, ?_⟩
  · rcases mem_insert.1 hL with rfl | hL
    · exact ⟨hA, hB⟩
    · exact ⟨hA.trans (h.range L' hL).1, (h.range L' hL).2⟩
  · rcases mem_insert.1 hL with rfl | hL
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (hne hL)]
      exact h.place L' hL
  · rcases mem_insert.1 hL with rfl | hL
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (hne hL)]
      exact h.test L' hL
  · rcases mem_insert.1 hL with rfl | hL
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (hne hL)]
      exact h.small L' hL
  · rw [sum_insert hn, Function.update_self, ← hW, ← h.weight]
    congr 1
    exact sum_congr rfl fun L' hL => by rw [Function.update_of_ne (hne hL)]

theorem IsPiece.mono {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool} {C C' : ℕ → Prop}
    {X Wm A B W : ℕ} {Ls : Finset ℕ}
    {pl : ℕ → Finset ℕ} (h : IsPiece a w u isZ zero C X Wm A B W Ls pl) (hC : ∀ L, C L → C' L) :
    IsPiece a w u isZ zero C' X Wm A B W Ls pl :=
  ⟨h.range, h.place, fun L hL => (h.test L hL).imp_right fun h1 => ⟨h1.1, hC L h1.2⟩, h.small,
    h.weight⟩

/-- The run over a list of labels, from the label `L'` and the sum `m` of the weights on. -/
noncomputable def checkGo (act : ℕ → ℕ → ℕ → Kn → Kn) (isZ : ℕ → ℕ → Bool)
    (zero : ℕ → Bool) (X B W : ℕ) (ls : List Labs) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun L' m => cif Nat.ble L' B then cif Nat.ble W 67108864 then Nat.beq m W else false
      else false)
    (fun l _ ihl => Labs.rec (motive := fun _ => Nat → Nat → Bool) (fun L' m => ihl L' m)
      (fun L n P _ ih L' m => cif Nat.blt L' L then
        places act L (fun e m v => cif Nat.beq e 0 then
          cif isZ L v then ByLabel.step (ih L m) else false else false) n P X 0 m 0
        else false)
      (fun L n P _ ih L' m => cif Nat.blt L' L then cif zero L then
        places act L (fun e m _ => cif Nat.beq e 0 then ByLabel.step (ih L m) else false)
          n P X 0 m 0 else false else false) l) ls

theorem checkBy_eq (isZ : ℕ → ℕ → Bool) (zero : ℕ → Bool) (X A B W : ℕ) (ls : List Labs) :
    ByLabel.checkBy act isZ zero X A B W ls = checkGo act isZ zero X B W ls A 0 := rfl

/-- `check` is the case of a test that does not look at the label. -/
theorem check_eq (isZ zero : ℕ → Bool) (X A B W : ℕ) (ls : List Labs) :
    check act isZ zero X A B W ls = ByLabel.checkBy act (fun _ => isZ) zero X A B W ls := rfl

theorem checkGo_sound (h : Acts act a w u) {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool} {X B W : ℕ}
    {ls : List Labs} :
    ∀ {A m : ℕ}, checkGo act isZ zero X B W ls A m = true → A ≤ B ∧ W ≤ 2 ^ 26 ∧
      ∃ W' Ls pl, m + W' = W ∧
        IsPiece a w u isZ zero (· ∈ ls.flatMap Labs.sums) X (2 ^ 26) A B W' Ls pl := by
  induction ls with
  | nil =>
    intro A m hr
    have hr' : (cif Nat.ble A B then cif Nat.ble W 67108864 then Nat.beq m W else false
      else false) = true := hr
    rw [rec_eq, rec_eq] at hr'
    split_ifs at hr' with h1 h2
    exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, 0, ∅, fun _ => ∅,
      Nat.eq_of_beq_eq_true hr', by simp, by simp, by simp, by simp, by simp⟩
  | cons l ls ihl =>
    induction l with
    | nil => exact fun hr => ihl hr
    | cons L n P r ih =>
      intro A m hr
      have hr' : (cif Nat.blt A L then places act L (fun e m v =>
          cif Nat.beq e 0 then cif isZ L v then checkGo act isZ zero X B W (r :: ls) L m
            else false else false) n P X 0 m 0 else false) = true := hr
      rw [rec_eq] at hr'
      split_ifs at hr' with h1
      obtain ⟨s, h2, e', h3, h4⟩ := places_sound h hr'
      rw [rec_eq, rec_eq] at h3
      split_ifs at h3 with h5 h6
      obtain ⟨hB, hW, W', Ls, pl, h7, h8⟩ := ih h3
      have hA : A < L := Nat.le_of_ble_eq_true h1
      rw [zero_add] at h6
      exact ⟨hA.le.trans hB, hW, _, _, _, by omega,
        (h8.mono fun _ h => List.mem_cons_of_mem L h).insert hA hB
          (fun x hx => ⟨h2 x hx, (h4 (Nat.eq_of_beq_eq_true h5)).2 x hx⟩)
          (.inr ⟨h6, List.mem_cons_self⟩) rfl (by omega)⟩
    | zer L n P r ih =>
      intro A m hr
      have hr' : (cif Nat.blt A L then cif zero L then places act L (fun e m _ =>
          cif Nat.beq e 0 then checkGo act isZ zero X B W (r :: ls) L m else false)
            n P X 0 m 0 else false else false) = true := hr
      rw [rec_eq, rec_eq] at hr'
      split_ifs at hr' with h1 h6
      obtain ⟨s, h2, e', h3, h4⟩ := places_sound h hr'
      rw [rec_eq] at h3
      split_ifs at h3 with h5
      obtain ⟨hB, hW, W', Ls, pl, h7, h8⟩ := ih h3
      have hA : A < L := Nat.le_of_ble_eq_true h1
      exact ⟨hA.le.trans hB, hW, _, _, _, by omega, h8.insert hA hB
        (fun x hx => ⟨h2 x hx, (h4 (Nat.eq_of_beq_eq_true h5)).2 x hx⟩) (.inl h6) rfl (by omega)⟩

/-- **An accepted piece.** -/
theorem checkBy_sound (h : Acts act a w u) {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool}
    {X A B W : ℕ} {ls : List Labs} (hr : ByLabel.checkBy act isZ zero X A B W ls = true) :
    A ≤ B ∧ ∃ Ls pl, IsPiece a w u isZ zero (· ∈ ls.flatMap Labs.sums) X (2 ^ 26) A B W Ls pl := by
  rw [checkBy_eq] at hr
  obtain ⟨h1, -, W', Ls, pl, h2, h3⟩ := checkGo_sound h hr
  rw [zero_add] at h2
  subst h2
  exact ⟨h1, Ls, pl, h3⟩

/-- Two pieces, one after the other. -/
theorem IsPiece.append {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool} {D : ℕ → Prop}
    {X Wm A B C W W' : ℕ} {Ls Ls' : Finset ℕ}
    {pl pl' : ℕ → Finset ℕ} (h : IsPiece a w u isZ zero D X Wm A B W Ls pl)
    (h' : IsPiece a w u isZ zero D X Wm B C W' Ls' pl') (hAB : A ≤ B) (hBC : B ≤ C) :
    IsPiece a w u isZ zero D X Wm A C (W + W') (Ls ∪ Ls') fun L =>
      if L ≤ B then pl L else pl' L := by
  have h1 {L : ℕ} (hL : L ∈ Ls) : L ≤ B := (h.range L hL).2
  have h2 {L : ℕ} (hL : L ∈ Ls') : ¬ L ≤ B := not_le.2 (h'.range L hL).1
  refine ⟨fun L hL => ?_, fun L hL => ?_, fun L hL => ?_, fun L hL => ?_, ?_⟩
  · rcases mem_union.1 hL with hL | hL
    · exact ⟨(h.range L hL).1, (h1 hL).trans hBC⟩
    · exact ⟨hAB.trans_lt (h'.range L hL).1, (h'.range L hL).2⟩
  · rcases mem_union.1 hL with hL | hL
    · rw [ite_eq_left (h1 hL)]; exact h.place L hL
    · rw [ite_eq_right (h2 hL)]; exact h'.place L hL
  · rcases mem_union.1 hL with hL | hL
    · rw [ite_eq_left (h1 hL)]; exact h.test L hL
    · rw [ite_eq_right (h2 hL)]; exact h'.test L hL
  · rcases mem_union.1 hL with hL | hL
    · rw [ite_eq_left (h1 hL)]; exact h.small L hL
    · rw [ite_eq_right (h2 hL)]; exact h'.small L hL
  · rw [sum_union (disjoint_left.2 fun L hL hL' => h2 hL' (h1 hL)), ← h.weight, ← h'.weight]
    exact congrArg₂ _ (sum_congr rfl fun L hL => by rw [ite_eq_left (h1 hL)])
      (sum_congr rfl fun L hL => by rw [ite_eq_right (h2 hL)])

/-- **All pieces together.** The piece `i` has the labels above `b i` up to `b (i + 1)`. -/
theorem exists_isPiece (h : Acts act a w u) {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool} {X : ℕ}
    {b W : ℕ → ℕ} {ls : ℕ → List Labs} : ∀ {k : ℕ}, (∀ i < k,
      ByLabel.checkBy act isZ zero X (b i) (b (i + 1)) (W i) (ls i) = true) → b 0 ≤ b k ∧
        ∃ Ls pl, IsPiece a w u isZ zero (fun L => ∃ i < k, L ∈ (ls i).flatMap Labs.sums) X
          (2 ^ 26) (b 0) (b k) (∑ i ∈ range k, W i) Ls pl
  | 0, _ => ⟨le_rfl, ∅, fun _ => ∅, by simp, by simp, by simp, by simp, by simp⟩
  | k + 1, hr => by
    obtain ⟨h1, Ls, pl, h2⟩ := exists_isPiece h fun i hi => hr i (hi.trans k.lt_succ_self)
    obtain ⟨h3, Ls', pl', h5⟩ := checkBy_sound h (hr k k.lt_succ_self)
    rw [sum_range_succ]
    exact ⟨h1.trans h3, _, _,
      (h2.mono fun _ ⟨i, hi, h⟩ => ⟨i, hi.trans k.lt_succ_self, h⟩).append
        (h5.mono fun _ h => ⟨k, k.lt_succ_self, h⟩) h1 h3⟩

/-! ### The reduction from terms -/

variable {P : Box} {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}

/-- Sums of numbers whose tags are bounded by multiples of weights. -/
theorem IsNum.sum_weight {ι : Type*} {s : Finset ι} {v w : ι → ℕ} {f : ι → Pol2} {c : ℕ}
    (h : ∀ i ∈ s, IsNum P (v i) (f i) ∧ v i % T64 ≤ c * w i) (hc : c * ∑ i ∈ s, w i < T64) :
    IsNum P (∑ i ∈ s, v i) (∑ i ∈ s, f i) ∧ (∑ i ∈ s, v i) % T64 ≤ c * ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using IsNum.zero P, by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha, mul_add] at hc
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (mem_insert_of_mem hi)) (by omega)
    obtain ⟨h3, h4⟩ := h a (mem_insert_self a s)
    have ht : v a % T64 + (∑ i ∈ s, v i) % T64 < T64 := by omega
    rw [sum_insert ha, sum_insert ha, sum_insert ha, mul_add]
    exact ⟨h3.add h1 ht, by rw [tag_add ht]; omega⟩

/-- **The reduction from the terms.** All terms are given as a finite set `A`, with their labels
`lab` and polynomials `val`: the polynomials for a label add up to the polynomial of this label in
the blocks and the relations. The places of the labels in `Ls` contain all terms of a nonzero
weight, because the weights add up. -/
theorem reduces_of_terms {ι τ : Type*} {J : Finset ι} {o κ : ι → ℕ} {g : ι → Pol2} {A : Finset τ}
    {lab w : τ → ℕ} {val : τ → Pol2} {Ls : Finset ℕ} {pl : ℕ → Finset τ} {C : ℕ → Prop}
    (hok : ∀ j ∈ J, S.ok (o j) (κ j) = true) (hg : ∀ j ∈ J, LowY P.E (g j))
    (hA : totalF P S l m J o κ g = ∑ x ∈ A, Finsupp.single (lab x) (val x))
    (hpl : ∀ L ∈ Ls, ∀ x ∈ pl L, x ∈ A ∧ lab x = L)
    (hw : ∀ x ∈ A, w x = 0 → val x = 0)
    (hsum : ∑ x ∈ A, w x ≤ ∑ L ∈ Ls, ∑ x ∈ pl L, w x)
    (h : ∀ L ∈ Ls, S.zero L = true ∨ (∑ x ∈ pl L, val x = totalF P S l m J o κ g L →
      py ^ P.E ∣ totalF P S l m J o κ g L ∧ (totalF P S l m J o κ g L ≠ 0 → C L))) :
    ReducesIn P S (fun L => RemS S l m L ∧ C L) l m := by
  classical
  have hdisj : (Ls : Set ℕ).PairwiseDisjoint pl := fun L hL L' hL' hne =>
    disjoint_left.2 fun p hp hp' => hne ((hpl L hL p hp).2.symm.trans (hpl L' hL' p hp').2)
  have hsub : Ls.biUnion pl ⊆ A := fun p hp => by
    obtain ⟨L, hL, hp⟩ := mem_biUnion.1 hp
    exact (hpl L hL p hp).1
  -- a term without a place is zero
  have hout : ∀ p ∈ A, p ∉ Ls.biUnion pl → val p = 0 := by
    intro p hp hn
    refine hw p hp ?_
    have h1 := sum_sdiff (f := w) hsub
    rw [sum_biUnion hdisj] at h1
    have h2 : ∑ q ∈ A \ Ls.biUnion pl, w q = 0 := by omega
    exact sum_eq_zero_iff.1 h2 p (mem_sdiff.2 ⟨hp, hn⟩)
  refine reduces_of_labels (J := J) (o := o) (κ := κ) (g := g) hok hg fun L => ?_
  have e : totalF P S l m J o κ g L = ∑ x ∈ A with lab x = L, val x := by
    rw [hA, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [← sum_filter]
  by_cases hL : L ∈ Ls
  · refine (h L hL).imp id fun hd => hd ?_
    rw [e]
    refine sum_subset (fun p hp => mem_filter.2 (hpl L hL p hp)) fun p hp hn => ?_
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    refine hout p hp1 fun hb => ?_
    obtain ⟨L', hL', hp'⟩ := mem_biUnion.1 hb
    have e : L' = L := (hpl L' hL' p hp').2.symm.trans hp2
    exact hn (e ▸ hp')
  · right
    rw [e, sum_eq_zero fun p hp => ?_]
    · exact ⟨dvd_zero _, fun h0 => absurd rfl h0⟩
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    refine hout p hp1 fun hb => ?_
    obtain ⟨L', hL', hp'⟩ := mem_biUnion.1 hb
    exact hL ((hpl L' hL' p hp').2.symm.trans hp2 ▸ hL')

/-- **Accepted pieces prove a reduction.** The labels of the lists are increased by `C`. The set `A`
has all terms of the rows below `X`, and `ha` says that a place whose term has a label of the list
is such a term; this is the part of the tables. The box `P` does the arithmetic, and the polynomials
are those of the box `Q`. An accepted sum `v` stands for the polynomial of the label, and `test`
says what follows from this. -/
theorem reduces_of_pieces {Q : Box} (h : Acts act a w u) {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool}
    {X k C c : ℕ} {b W : ℕ → ℕ} {ls : ℕ → List Labs}
    (hr : ∀ i < k, ByLabel.checkBy act isZ zero X (b i) (b (i + 1)) (W i) (ls i) = true)
    (hb : C ≤ b 0 + 1) (hb' : b k < C + 2 ^ 64) (hc : c * 2 ^ 26 < T64)
    (hzero : ∀ L < 2 ^ 64, zero (C + L) = true → S.zero L = true)
    {ι : Type*} {J : Finset ι} {o κ : ι → ℕ} {g : ι → Pol2}
    (hok : ∀ j ∈ J, S.ok (o j) (κ j) = true) (hg : ∀ j ∈ J, LowY Q.E (g j))
    {A : Finset ℕ} {lab : ℕ → ℕ} {val : ℕ → Pol2} {D : ℕ → Prop}
    (test : ∀ L < 2 ^ 64, ∀ v, isZ (C + L) v = true → IsNum P v (totalF Q S l m J o κ g L) →
      py ^ Q.E ∣ totalF Q S l m J o κ g L ∧ (totalF Q S l m J o κ g L ≠ 0 → D L))
    (hA : totalF Q S l m J o κ g = ∑ x ∈ A, Finsupp.single (lab x) (val x))
    (ha : ∀ x L, x + 2 ^ 20 < X → L < 2 ^ 64 → a x = C + L → x ∈ A ∧ lab x = L)
    (hv : ∀ x ∈ A, (w x = 0 → val x = 0) ∧ IsNum P (u x) (val x) ∧ u x % T64 ≤ c * w x)
    (hsum : ∑ x ∈ A, w x ≤ ∑ i ∈ range k, W i) :
    ReducesIn Q S (fun L => RemS S l m L ∧ D L ∧ Listed C k ls L) l m := by
  obtain ⟨hB, Ls, pl, h1⟩ := exists_isPiece h hr
  have hC {L : ℕ} (hL : L ∈ Ls) : C ≤ L ∧ C + (L - C) = L ∧ L - C < 2 ^ 64 := by
    have := h1.range L hL
    omega
  have hinj : Set.InjOn (fun L => L - C) (Ls : Set ℕ) := fun L hL L' hL' e => by
    have h2 := hC (mem_coe.1 hL)
    have h3 := hC (mem_coe.1 hL')
    have e' : L - C = L' - C := e
    omega
  have hp {L : ℕ} (hL : L ∈ Ls) {x : ℕ} (hx : x ∈ pl L) : x ∈ A ∧ lab x = L - C := by
    obtain ⟨h2, h3⟩ := h1.place L hL x hx
    obtain ⟨-, h4, h5⟩ := hC hL
    exact ha x (L - C) h2 h5 (h3.trans h4.symm)
  refine reduces_of_terms (J := J) (g := g) (A := A) (w := w) (Ls := Ls.image fun L => L - C)
    (pl := fun L => pl (C + L)) hok hg hA (fun L' hL' x hx => ?_) (fun x hx => (hv x hx).1)
    ?_ fun L' hL' => ?_
  · obtain ⟨L, hL, rfl⟩ := mem_image.1 hL'
    rw [(hC hL).2.1] at hx
    exact hp hL hx
  · rw [sum_image hinj]
    refine hsum.trans (h1.weight.symm.le.trans (sum_le_sum fun L hL => ?_))
    rw [(hC hL).2.1]
  · obtain ⟨L, hL, rfl⟩ := mem_image.1 hL'
    obtain ⟨-, h4, h5⟩ := hC hL
    rw [h4]
    refine (h1.test L hL).imp (fun hz => hzero _ h5 (by rwa [h4])) fun ⟨hz, i, hi, hs⟩ e =>
      ?_
    have h6 := Nat.mul_le_mul_left c (h1.small L hL)
    have h7 := (IsNum.sum_weight (fun x hx => (hv x (hp hL hx).1).2) (by omega)).1
    rw [e] at h7
    obtain ⟨h8, h9⟩ := test _ h5 _ (by rwa [h4]) h7
    exact ⟨h8, fun h0 => ⟨h9 h0, i, hi, by rwa [h4]⟩⟩

/-- **What the test of a sum has to give.** If `isZ` accepts the number of the polynomial of a
label, then this polynomial is a multiple of `y^E`, for the box `Q`, and the label satisfies `D` if
the polynomial is not zero. The stored labels are larger by `c`. -/
def LabelTest (P Q : Box) (S : Sys) (l : ℕ → List (ℕ × Side)) (m c : ℕ) (isZ : ℕ → ℕ → Bool)
    (D : ℕ → Prop) : Prop :=
  ∀ (n : ℕ) (r κ g : ℕ → ℕ), (∀ j < n, S.ok (r j) (κ j) = true) → ∀ L < 2 ^ 64, ∀ v,
    isZ (c + L) v = true →
      IsNum P v (totalF Q S l m (range n) r κ (fun j => Q.pol (g j)) L) →
        py ^ Q.E ∣ totalF Q S l m (range n) r κ (fun j => Q.pol (g j)) L ∧
          (totalF Q S l m (range n) r κ (fun j => Q.pol (g j)) L ≠ 0 → D L)

/-- The test modulo `y^E`, for every label. -/
theorem labelTest_isZ (hP : P.ok = true) (c : ℕ) :
    LabelTest P P S l m c (fun _ => P.cfg.isZ) fun _ => True :=
  fun _ _ _ _ _ _ _ _ hz h => ⟨h.of_isZ hP hz, fun _ => trivial⟩

end QED.Algebra.RowCert

end
