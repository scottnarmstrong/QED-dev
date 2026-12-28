/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelRun
public import QED.Algebra.RowCert.LabelRows

/-!
# The tests of a long certificate from tests of its parts

The kernel keeps all numbers which it has computed until the end of a theorem. So the tests of a
long certificate need much memory. Here the test of the whole certificate follows from tests of
its parts, which can be separate theorems, also in separate files.

* `checkBy_append`: **two lists of labels, one after the other**;
* `rowsPart_nd`: **two parts of the table of rows, one after the other**;
* `BT.sub`, `BT.deep`: the subtree with the number `i` in the depth `e`;
* `rowsPart_of_subs`: **the table of rows from its subtrees**.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (rec_eq force force_eq)
open ByLabel (Kn Labs places Inf rowRun rowsPart)

/-! ### The labels -/

/-- The action of a term adds a number to the sum `m` which does not depend on `m`. -/
def Shifts (act : ℕ → ℕ → ℕ → Kn → Kn) : Prop :=
  ∀ j q L (ih ih' : Kn) δ, (∀ e m v, ih e m v = true → ih' e (m + δ) v = true) →
    ∀ e m v, act j q L ih e m v = true → act j q L ih' e (m + δ) v = true

theorem shifts_act (c : Cfg) (R : BT ByLabel.Row) (dR : B32 (B8 ByLabel.Row)) (tr : ℕ)
    (T : BT ByLabel.Term) (dT : B32 (B8 ByLabel.Term)) : Shifts (ByLabel.act c R dR tr T dT) := by
  intro j q L ih ih' δ h e m v hr
  have key (f : ByLabel.Term) (κ K K' y y' : ℕ) (hr : f.run c κ K K' y y' L ih e m v = true) :
      f.run c κ K K' y y' L ih' e (m + δ) v = true := by
    have e0 (x : ℕ) : Nat.add m x + δ = Nat.add (m + δ) x := Nat.add_right_comm m x δ
    cases f with
    | dp d b x =>
      have hr' : ByLabel.addDp d b x κ K K' y y' L ih e m v = true := hr
      change ByLabel.addDp d b x κ K K' y y' L ih' e (m + δ) v = true
      rw [ByLabel.addDp, rec_eq] at hr' ⊢
      split_ifs at hr' ⊢
      all_goals
        have h1 := h _ _ _ hr'
        rw [e0] at h1
        exact h1
    | dn d b x =>
      have hr' : ByLabel.addDn d b x κ K K' y y' L ih e m v = true := hr
      change ByLabel.addDn d b x κ K K' y y' L ih' e (m + δ) v = true
      rw [ByLabel.addDn, rec_eq] at hr' ⊢
      split_ifs at hr' ⊢
      all_goals
        have h1 := h _ _ _ hr'
        rw [e0] at h1
        exact h1
    | bk d p q p' q' =>
      have h1 := h _ _ _ hr
      have e1 : ∀ x : ℕ, Nat.succ (Nat.add m x) + δ = Nat.succ (Nat.add (m + δ) x) := fun x => by
        simp only [Nat.add_eq, Nat.succ_eq_add_one]; omega
      rw [e1] at h1
      exact h1
    | none => exact absurd hr Bool.false_ne_true
    | _ =>
      have h1 := h _ _ _ hr
      rw [Nat.succ_add] at h1
      exact h1
  exact key _ _ _ _ _ _ hr

variable {act : ℕ → ℕ → ℕ → Kn → Kn}

theorem places_shift (hs : Shifts act) {L δ : ℕ} {K₀ K₁ : Kn}
    (h : ∀ e m v, K₀ e m v = true → K₁ e (m + δ) v = true) : ∀ {n P X e m v : ℕ},
    places act L K₀ n P X e m v = true → places act L K₁ n P X e (m + δ) v = true := by
  intro n
  induction n with
  | zero => exact fun hr => h _ _ _ hr
  | succ n ih =>
    intro P X e m v hr
    set X' := X - (P % 17592186044416 + 1) with hX
    have e1 (K : Kn) (m : ℕ) : places act L K (n + 1) P X e m v =
        Nat.rec (motive := fun _ => Bool) false (fun j _ =>
          act j (X' % 1048576) L (places act L K n (P >>> 44) X') e m v) (X' >>> 20) := rfl
    rw [e1] at hr ⊢
    generalize X' >>> 20 = k at hr ⊢
    cases k with
    | zero => exact hr
    | succ j => exact hs _ _ _ _ _ _ (fun _ _ _ hr => ih hr) _ _ _ hr

variable {isZ : ℕ → ℕ → Bool} {zero : ℕ → Bool} {X : ℕ}

theorem checkGo_nil {B W A m : ℕ} : checkGo act isZ zero X B W [] A m = true ↔
    A ≤ B ∧ W ≤ 67108864 ∧ m = W := by
  have e : checkGo act isZ zero X B W [] A m = (cif Nat.ble A B then
    cif Nat.ble W 67108864 then Nat.beq m W else false else false) := rfl
  rw [e, rec_eq, rec_eq]
  constructor
  · intro h
    split_ifs at h with h1 h2
    exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.eq_of_beq_eq_true h⟩
  · rintro ⟨h1, h2, rfl⟩
    rw [ite_eq_left (Nat.ble_eq_true_of_le h1), ite_eq_left (Nat.ble_eq_true_of_le h2)]
    exact Nat.beq_refl m

/-- A label in front: what is tested for it does not depend on the rest of the list. -/
theorem checkGo_cons (hs : Shifts act) {B B' W W' A A' m δ : ℕ} {l : Labs} {ls ls' : List Labs}
    (hA : A' ≤ A)
    (h : ∀ A m, checkGo act isZ zero X B W ls A m = true → ∀ A' ≤ A,
      checkGo act isZ zero X B' W' ls' A' (m + δ) = true)
    (hr : checkGo act isZ zero X B W (l :: ls) A m = true) :
    checkGo act isZ zero X B' W' (l :: ls') A' (m + δ) = true := by
  induction l generalizing A A' m with
  | nil => exact h A m hr A' hA
  | cons L n P r ih =>
    have e (B W ls A m) : checkGo act isZ zero X B W (Labs.cons L n P r :: ls) A m =
        (cif Nat.blt A L then places act L (fun e m v => cif Nat.beq e 0 then cif isZ L v then
          checkGo act isZ zero X B W (r :: ls) L m else false else false) n P X 0 m 0
            else false) := rfl
    rw [e, rec_eq] at hr ⊢
    split_ifs at hr with h1
    have h3 : Nat.blt A' L = true := Nat.blt_eq.mpr (hA.trans_lt (Nat.blt_eq.mp h1))
    rw [ite_eq_left h3]
    refine places_shift hs (fun e m v hk => ?_) hr
    rw [rec_eq, rec_eq] at hk ⊢
    split_ifs at hk ⊢
    exact ih le_rfl hk
  | zer L n P r ih =>
    have e (B W ls A m) : checkGo act isZ zero X B W (Labs.zer L n P r :: ls) A m =
        (cif Nat.blt A L then cif zero L then places act L (fun e m _ => cif Nat.beq e 0 then
          checkGo act isZ zero X B W (r :: ls) L m else false) n P X 0 m 0
            else false else false) := rfl
    rw [e, rec_eq, rec_eq] at hr ⊢
    split_ifs at hr with h1 h2
    have h3 : Nat.blt A' L = true := Nat.blt_eq.mpr (hA.trans_lt (Nat.blt_eq.mp h1))
    rw [ite_eq_left h3, ite_eq_left h2]
    refine places_shift hs (fun e m v hk => ?_) hr
    rw [rec_eq] at hk ⊢
    split_ifs at hk ⊢
    exact ih le_rfl hk

/-- A run can start at a smaller label and with a larger sum of weights. -/
theorem checkGo_shift (hs : Shifts act) {C W δ : ℕ} (hW : W + δ ≤ 67108864) (ls : List Labs) :
    ∀ A m, checkGo act isZ zero X C W ls A m = true → ∀ A' ≤ A,
      checkGo act isZ zero X C (W + δ) ls A' (m + δ) = true := by
  induction ls with
  | nil =>
    intro A m hr A' hA
    obtain ⟨h1, -, rfl⟩ := checkGo_nil.1 hr
    exact checkGo_nil.2 ⟨hA.trans h1, hW, rfl⟩
  | cons l ls ih => exact fun A m hr A' hA => checkGo_cons hs hA ih hr

/-- **Two lists of labels, one after the other.** The first list has the labels above `A` and up to
`B`, and the second one those above `B` and up to `C`. -/
theorem checkBy_append (hs : Shifts act) {A B C W W' : ℕ} {ls ls' : List Labs}
    (h : ByLabel.checkBy act isZ zero X A B W ls = true)
    (h' : ByLabel.checkBy act isZ zero X B C W' ls' = true) (hW : W + W' ≤ 67108864) :
    ByLabel.checkBy act isZ zero X A C (W + W') (ls ++ ls') = true := by
  rw [checkBy_eq] at h h' ⊢
  have key : ∀ A m, checkGo act isZ zero X B W ls A m = true → ∀ A' ≤ A,
      checkGo act isZ zero X C (W + W') (ls ++ ls') A' (m + 0) = true := by
    clear h
    induction ls with
    | nil =>
      intro A m hr A' hA
      obtain ⟨h1, -, rfl⟩ := checkGo_nil.1 hr
      have h2 := checkGo_shift hs (δ := m) (by omega) ls' _ _ h' A' (hA.trans h1)
      rwa [Nat.zero_add, Nat.add_comm W'] at h2
    | cons l ls ih => exact fun A m hr A' hA => checkGo_cons hs hA ih hr
  exact key A 0 h A le_rfl

/-! ### The rows -/

/-- What is done after a part of the entries is done with the number of the next entry and one sum,
and the test of the part does not depend on it. -/
def Thru (m : ℕ) (F : Kt → Kt) : Prop :=
  ∀ K j s, F K j s = true → ∃ s', K (j + m) s' = true ∧
    ∀ K' : Kt, K' (j + m) s' = true → F K' j s = true

theorem Thru.seq {m m' : ℕ} {F F' : Kt → Kt} (h : Thru m F) (h' : Thru m' F') :
    Thru (m + m') fun K => F (F' K) := by
  intro K j s hr
  obtain ⟨s1, h1, h2⟩ := h _ _ _ hr
  obtain ⟨s2, h3, h4⟩ := h' _ _ _ h1
  rw [Nat.add_assoc] at h3
  exact ⟨s2, h3, fun K' hK => h2 _ (h4 _ (by rwa [Nat.add_assoc]))⟩

theorem thru_run {α : Type} {f : α → Kt → Kt} (hf : ∀ x, Thru 1 (f x)) (nr : ℕ) (t : BT α) :
    ∀ n, Thru (256 * 2 ^ n) (t.run f nr n) := by
  have hp {β : Type} {g : β → Kt → Kt} {m : ℕ} (hg : ∀ x, Thru m (g x)) (x : Pr β) :
      Thru (m + m) (Pr.run g x) := (hg x.l).seq (hg x.r)
  have hb (b : B32 (B8 α)) : Thru 256 (blockRun f b) := hp (hp (hp (hp (hp (hp (hp (hp hf))))))) b
  induction t with
  | nil =>
    intro n K j s hr
    have e (K : Kt) : BT.run f nr .nil n K j s = (cif Nat.ble nr j then
      force (j + 256 * 2 ^ n) fun j => K j s else false) := rfl
    rw [e, rec_eq, force_eq] at hr
    split_ifs at hr with h
    refine ⟨s, hr, fun K' hK => ?_⟩
    rw [e, rec_eq, force_eq, ite_eq_left h]
    exact hK
  | lf b =>
    intro n K j s hr
    have e (K : Kt) : BT.run f nr (.lf b) n K j s =
      (cif Nat.beq n 0 then blockRun f b K else fun _ _ => false) j s := rfl
    rw [e, rec_eq] at hr
    split_ifs at hr with h
    obtain rfl := Nat.eq_of_beq_eq_true h
    exact hb b K j s hr
  | nd l r ihl ihr =>
    intro n
    cases n with
    | zero => exact fun K j s hr => absurd hr Bool.false_ne_true
    | succ m =>
      have h := (ihl m).seq (ihr m)
      rwa [← mul_two, mul_assoc, ← pow_succ] at h

theorem thru_entry {α : Type} {e : α → Kt → Kt} {z : α → Bool} {nr : ℕ} (he : ∀ x, Thru 1 (e x))
    (x : α) : Thru 1 (entryRun e z nr x) := by
  intro K j s hr
  rw [entryRun, rec_eq, rec_eq] at hr
  split_ifs at hr with h1 h2
  · obtain ⟨s', h3, h4⟩ := he x K j s hr
    refine ⟨s', h3, fun K' hK => ?_⟩
    rw [entryRun, rec_eq, ite_eq_left h1]
    exact h4 K' hK
  · refine ⟨s, hr, fun K' hK => ?_⟩
    rw [entryRun, rec_eq, rec_eq, ite_eq_right h1, ite_eq_left h2]
    exact hK

variable {c : Cfg} {inf : ℕ → Inf} {N : ℕ}

theorem thru_row (x : ByLabel.Row) : Thru 1 (rowRun c inf x) := by
  intro K j s hr
  obtain ⟨κ, Ko, Ki, y⟩ := x
  simp only [rowRun, force_eq] at hr ⊢
  cases hi : inf (Nat.div (Nat.sub Ko κ) ByLabel.R0) with
  | nil => rw [hi] at hr; exact absurd hr Bool.false_ne_true
  | mk ok img ws =>
    rw [hi] at hr
    simp only [rec_eq] at hr ⊢
    split_ifs at hr with h1 h2 h3 h4
    refine ⟨s + ws κ, hr, fun K' hK => ?_⟩
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4]
    exact hK

/-- **Two parts of the table of rows, one after the other.** -/
theorem rowsPart_nd {t t' : BT ByLabel.Row} {d j s s' s'' : ℕ}
    (h : rowsPart c inf N t d j s s' = true)
    (h' : rowsPart c inf N t' d (j + 256 * 2 ^ d) s' s'' = true) :
    rowsPart c inf N (.nd t t') (d + 1) j s s'' = true := by
  obtain ⟨s1, h1, h2⟩ := thru_run (thru_entry thru_row) N t d _ _ _ h
  obtain rfl : s1 = s' := Nat.eq_of_beq_eq_true h1
  exact h2 _ h'

theorem rowsPart_nil {d j s s' : ℕ} :
    rowsPart c inf N .nil d j s s' = true ↔ N ≤ j ∧ s = s' := by
  have e : rowsPart c inf N .nil d j s s' = (cif Nat.ble N j then
    force (j + 256 * 2 ^ d) fun _ => Nat.beq s s' else false) := rfl
  rw [e, rec_eq, force_eq]
  constructor
  · intro h
    split_ifs at h with h1
    exact ⟨Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h⟩
  · rintro ⟨h1, rfl⟩
    rw [ite_eq_left (Nat.ble_eq_true_of_le h1)]
    exact Nat.beq_refl s

/-- The two halves of a tree. -/
def BT.half {α : Type} (b : Bool) : BT α → BT α
  | .nd l r => bif b then r else l
  | _ => .nil

/-- **The subtree with the number `i` in the depth `e`.** -/
def BT.sub {α : Type} : ℕ → ℕ → BT α → BT α
  | 0, _, t => t
  | e + 1, i, t => bif Nat.blt i (2 ^ e) then BT.sub e i (t.half false) else
      BT.sub e (i - 2 ^ e) (t.half true)

/-- The tree has no block above the depth `e`. -/
def BT.deep {α : Type} : ℕ → BT α → Bool
  | 0, _ => true
  | _ + 1, .nil => true
  | _ + 1, .lf _ => false
  | e + 1, .nd l r => l.deep e && r.deep e

/-- **The table of rows from its subtrees** in the depth `e`. The sum of the weights before the
subtree `i` is `w i`. -/
theorem rowsPart_of_subs {d : ℕ} : ∀ {e : ℕ} {t : BT ByLabel.Row} {j : ℕ} {w : ℕ → ℕ},
    t.deep e = true → (∀ i < 2 ^ e, rowsPart c inf N (t.sub e i) d (j + i * (256 * 2 ^ d)) (w i)
      (w (i + 1)) = true) → rowsPart c inf N t (d + e) j (w 0) (w (2 ^ e)) = true
  | 0, t, j, w, _, h => by simpa [BT.sub] using h 0 Nat.one_pos
  | e + 1, t, j, w, hd, h => by
    have hp : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ]; omega
    have hh : (t.half false).deep e = true ∧ (t.half true).deep e = true := by
      cases t with
      | nil => cases e <;> exact ⟨rfl, rfl⟩
      | lf b => exact absurd hd Bool.false_ne_true
      | nd l r => exact Bool.and_eq_true_iff.1 hd
    have h1 := rowsPart_of_subs (d := d) (j := j) (w := w) hh.1 fun i hi => by
      have h2 := h i (by omega)
      rwa [BT.sub, show Nat.blt i (2 ^ e) = true from Nat.blt_eq.mpr hi, Bool.cond_true] at h2
    have h2 := rowsPart_of_subs (d := d) (j := j + 256 * 2 ^ (d + e))
      (w := fun i => w (2 ^ e + i)) hh.2
      fun i hi => by
        have h2 := h (2 ^ e + i) (by omega)
        have h3 : Nat.blt (2 ^ e + i) (2 ^ e) = false :=
          Bool.eq_false_iff.2 fun h => absurd (Nat.blt_eq.mp h) (by omega)
        rw [BT.sub, h3, Bool.cond_false, Nat.add_sub_cancel_left] at h2
        rwa [show j + 256 * 2 ^ (d + e) + i * (256 * 2 ^ d) = j + (2 ^ e + i) * (256 * 2 ^ d) by
          rw [pow_add]; ring]
    rw [hp]
    cases t with
    | nil =>
      obtain ⟨h3, h4⟩ := rowsPart_nil.1 h1
      exact rowsPart_nil.2 ⟨h3, h4.trans (rowsPart_nil.1 h2).2⟩
    | lf b => exact absurd hd Bool.false_ne_true
    | nd l r => exact rowsPart_nd h1 h2

end QED.Algebra.RowCert

end
