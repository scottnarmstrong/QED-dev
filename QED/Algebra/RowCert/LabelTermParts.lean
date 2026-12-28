/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelJoin

/-!
# The end of the table of terms, tested in parts

`ByLabel.termsOk` goes through all entries of the table of terms in one evaluation. In that
evaluation the number of the entry is a term `Nat.succ (Nat.succ ...)`, and the time for a table
with more than about twenty thousand entries grows much faster than the number of the entries. Here
the same test is put together from tests of parts of the table, each of which starts with a
numeral.

* `ByLabel.TermsPart`: a part passes the test, whatever is done afterwards;
* `ByLabel.TermsPart.of_run`: this follows from one evaluation for the part;
* `ByLabel.TermsPart.nil`, `ByLabel.TermsPart.nd`: missing parts, and two parts;
* `ByLabel.TermsPart.termsOk`: **the test of the whole table from its parts**.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force_eq rec_eq)

/-! ### Runs that do the same for every continuation -/

/-- The run `G` goes over `m` entries and leaves the sum as it is. Whether it accepts them does not
depend on what is done afterwards. -/
def Uniform (m : ℕ) (G : Kt → Kt) : Prop :=
  ∀ j, ∃ b : Bool, ∀ K s, G K j s = (b && K (j + m) s)

theorem Uniform.seq {m m' : ℕ} {G G' : Kt → Kt} (h : Uniform m G) (h' : Uniform m' G') :
    Uniform (m + m') fun K => G (G' K) := by
  intro j
  obtain ⟨b, hb⟩ := h j
  obtain ⟨b', hb'⟩ := h' (j + m)
  exact ⟨b && b', fun K s => by
    change G (G' K) j s = _
    rw [hb, hb', Bool.and_assoc, Nat.add_assoc]⟩

theorem uniform_false (m : ℕ) : Uniform m fun _ _ _ => false :=
  fun _ => ⟨false, fun _ _ => rfl⟩

variable {α β : Type}

theorem uniform_pair {m : ℕ} {f : β → Kt → Kt} (h : ∀ x, Uniform m (f x)) (x : Pr β) :
    Uniform (m + m) (Pr.run f x) := (h x.l).seq (h x.r)

theorem uniform_block {f : α → Kt → Kt} (h : ∀ x, Uniform 1 (f x)) (b : B32 (B8 α)) :
    Uniform 256 (blockRun f b) :=
  uniform_pair (uniform_pair (uniform_pair (uniform_pair (uniform_pair (uniform_pair
    (uniform_pair (uniform_pair h))))))) b

theorem uniform_run {f : α → Kt → Kt} (h : ∀ x, Uniform 1 (f x)) (nr : ℕ) (t : BT α) :
    ∀ d, Uniform (256 * 2 ^ d) (t.run f nr d) := by
  induction t with
  | nil =>
    intro d j
    refine ⟨Nat.ble nr j, fun K s => ?_⟩
    have e : (BT.nil : BT α).run f nr d K j s = (cif Nat.ble nr j then
        QED.Algebra.CompactCert.force (j + 256 * 2 ^ d) fun j => K j s else false) := rfl
    rw [e, force_eq]
    cases Nat.ble nr j <;> rfl
  | lf b =>
    intro d
    cases d with
    | zero => exact uniform_block h b
    | succ d => exact uniform_false _
  | nd l r ihl ihr =>
    intro d
    cases d with
    | zero => exact uniform_false _
    | succ d =>
      have h1 := (ihl d).seq (ihr d)
      rwa [← Nat.mul_two, Nat.mul_assoc, ← pow_succ] at h1

namespace ByLabel

/-! ### The parts of the table of terms -/

/-- What `termsOk` does with an entry of a table whose last entry has the number `n - 1`. -/
noncomputable def tailRun (n : ℕ) : Term → Kt → Kt :=
  entryRun (fun _ K j s => K (Nat.succ j) s) Term.isNone n

theorem uniform_term (n : ℕ) (x : Term) : Uniform 1 (tailRun n x) := by
  intro j
  refine ⟨Nat.blt j n || x.isNone, fun K s => ?_⟩
  have e : tailRun n x K j s = (cif Nat.blt j n then K (Nat.succ j) s else
    cif x.isNone then K (Nat.succ j) s else false) := rfl
  rw [e]
  cases Nat.blt j n <;> cases x.isNone <;> rfl

/-- **An accepted part of the table of terms**, a tree of depth `d` which starts with the entry
`j`. -/
def TermsPart (n : ℕ) (t : BT Term) (d j : ℕ) : Prop :=
  ∀ K s, t.run (tailRun n) n d K j s = K (j + 256 * 2 ^ d) s

/-- One evaluation proves that a part is accepted. -/
theorem TermsPart.of_run {n : ℕ} {t : BT Term} {d j : ℕ}
    (h : t.run (tailRun n) n d (fun _ s => Nat.beq s (nat_lit 0)) j (nat_lit 0) = true) :
    TermsPart n t d j := by
  obtain ⟨b, hb⟩ := uniform_run (uniform_term n) n t d j
  rw [hb, Bool.and_eq_true] at h
  exact fun K s => by rw [hb, h.1, Bool.true_and]

/-- A missing part after the last entry. -/
theorem TermsPart.nil {n d j : ℕ} (h : Nat.ble n j = true) : TermsPart n .nil d j := by
  intro K s
  have e : (BT.nil : BT Term).run (tailRun n) n d K j s = (cif Nat.ble n j then
      QED.Algebra.CompactCert.force (j + 256 * 2 ^ d) fun j => K j s else false) := rfl
  rw [e, h, force_eq]

/-- Two parts, one after the other. -/
theorem TermsPart.nd {n : ℕ} {l r : BT Term} {d j j' : ℕ} (h : TermsPart n l d j)
    (h' : TermsPart n r d j')
    (hj : Nat.beq j' (Nat.add j (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) d))) = true) :
    TermsPart n (.nd l r) (Nat.succ d) j := by
  obtain rfl : j' = j + 256 * 2 ^ d := Nat.eq_of_beq_eq_true hj
  intro K s
  have e : (BT.nd l r).run (tailRun n) n (Nat.succ d) K j s =
    l.run (tailRun n) n d (r.run (tailRun n) n d K) j s := rfl
  rw [e, h, h', Nat.add_assoc, ← Nat.mul_two, Nat.mul_assoc, ← pow_succ]

/-- **The test of the table of terms from its parts.** -/
theorem TermsPart.termsOk {n : ℕ} {t : BT Term} (h : TermsPart n t (nat_lit 12) (nat_lit 0))
    (hn : Nat.ble n (nat_lit 1048576) = true) : ByLabel.termsOk t n = true := by
  have e : ByLabel.termsOk t n = (cif Nat.ble n (nat_lit 1048576) then
    t.run (tailRun n) n (nat_lit 12) (fun _ s => Nat.beq s (nat_lit 0)) (nat_lit 0) (nat_lit 0)
      else false) := rfl
  rw [e, hn, h]

end ByLabel

end QED.Algebra.RowCert

end
