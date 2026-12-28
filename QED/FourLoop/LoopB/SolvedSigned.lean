/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedLocal

/-!
# Expressions with one number for each entry

The polynomial of an entry is given by its value at `2 ^ B`, one natural number, and the entries
with a negative value are in a tree of their own. So the value of an expression visits each entry
once. The nodes have up to four parts, and they contain the first columns of the parts. A part is
moved by the difference of two places, so that the numbers stay short.

* `posPart`: the positive digits of a number, when its digits can be negative;
* `STree`: a tree of entries; `STree.entries`: its columns and numbers;
* `STree.ev`, `STree.ev_sound`: the value of a tree in the places of a group;
* `SExp`: an expression; `SExp.form`: the form which it describes;
* `places`, `places_spec`: the test of the places of a group, once for all expressions;
* `SExp.val_eq`: **the value of an expression in the places of a group**.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Finset
open QED.Algebra.RowCert.ByLabel (slot)
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

/-! ### The digits of an entry -/

/-- The number with the positive digits of `z`, when `z` has digits between `-2 ^ h` and
`2 ^ h`. Here `u` is the number with the digits `1`, and `o` is `2 ^ h` times `u`. -/
def posPart (h u o z : ℕ) : ℕ :=
  Nat.land (Nat.add z o)
    (Nat.mul (Nat.land (Nat.shiftRight (Nat.add z o) h) u) (Nat.pred (Nat.pow 2 h)))

/-- The test of an entry with the positive part `p`: both parts have digits of the number `M`. -/
def partOk (M z p : ℕ) : Bool :=
  and (Nat.ble z p) (and (Nat.beq (Nat.land p M) p)
    (Nat.beq (Nat.land (Nat.sub p z) M) (Nat.sub p z)))

/-- The sum of the digits of both parts, by remainders modulo `m`. -/
def partSum (m z p : ℕ) : ℕ := Nat.add (Nat.mod p m) (Nat.mod (Nat.sub p z) m)

/-- The polynomial of an entry; `s` is true for a negative one. -/
def partPol (B d : ℕ) (s : Bool) (z p : ℕ) : List ℤ :=
  bif s then digZ B d (p - z) p else digZ B d p (p - z)

/-- The sign. -/
def sgn (s : Bool) : ℤ := bif s then -1 else 1

variable {N B d h E M O U : ℕ} {κ ι : ℕ → ℕ} {s : Bool}

theorem partOk_spec {z p : ℕ} (hs : sumFits B h d = true)
    (ht : partOk (digMask B h d) z p = true) :
    evZ ((2 ^ B : ℕ) : ℤ) (partPol B d s z p) = sgn s * z ∧
      absSum (partPol B d s z p) ≤ partSum (Nat.pred (Nat.pow 2 B)) z p := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
  have h1 : z ≤ p := Nat.le_of_ble_eq_true h1
  have h2 : inMask (digMask B h d) p = true := h2
  have h3 : inMask (digMask B h d) (p - z) = true := h3
  have h4 : partSum (Nat.pred (Nat.pow 2 B)) z p = digSum B p + digSum B (p - z) := rfl
  rw [h4]
  cases s with
  | false =>
    refine ⟨?_, absSum_digZ hs h2 h3⟩
    rw [partPol, Bool.cond_false, evZ_digZ hs h2 h3, sgn, Bool.cond_false, Nat.cast_sub h1]
    ring
  | true =>
    refine ⟨?_, ?_⟩
    · rw [partPol, Bool.cond_true, evZ_digZ hs h3 h2, sgn, Bool.cond_true, Nat.cast_sub h1]
      ring
    · rw [add_comm]
      exact absSum_digZ hs h3 h2

theorem length_partPol (z p : ℕ) : (partPol B d s z p).length = d := by
  cases s <;> exact length_digZ _ _

/-! ### Trees -/

/-- **A tree of entries.** A leaf has up to four entries, each with its column and its number. A
node has two or four parts, after the first columns of these parts. -/
inductive STree where
  | nil
  | c1 (c z : ℕ)
  | c2 (c z c' z' : ℕ)
  | c4 (a w b x c y e z : ℕ)
  | two (s t : ℕ) (a b : STree)
  | four (s t r q : ℕ) (a b c e : STree)

/-- The number `v`, moved from the place of the column `t` to that of the column `s`. -/
def move (E : ℕ) (κ : ℕ → ℕ) (s t v : ℕ) : ℕ :=
  Nat.shiftLeft v (Nat.mul E (Nat.sub (κ t) (κ s)))

/-- The test that the number `M` has the digit 1 in the place `c`. -/
def bitOk (M c : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight M c) 1) 1

/-- The test that two columns increase and belong to the number `M`. -/
def ordOk (M s t : ℕ) : Bool := and (Nat.ble s t) (and (bitOk M s) (bitOk M t))

theorem move_spec {t u v : ℕ} (hk : κ t ≤ κ u) :
    move E κ t u v * 2 ^ (E * κ t) = v * 2 ^ (E * κ u) := by
  change v <<< (E * (κ u - κ t)) * _ = _
  rw [Nat.shiftLeft_eq, mul_assoc, ← pow_add, ← mul_add, Nat.sub_add_cancel hk]

theorem bitOk_iff {M c : ℕ} : bitOk M c = true ↔ M.testBit c = true := by
  rw [bitOk, Nat.testBit]
  constructor
  · intro h1
    have h1 : M >>> c &&& 1 = 1 := Nat.eq_of_beq_eq_true h1
    rw [Nat.and_comm, h1]
    rfl
  · intro h1
    have h2 : M >>> c &&& 1 = 1 := by
      rw [Nat.and_one_is_mod]
      rw [Nat.one_and_eq_mod_two, bne_iff_ne] at h1
      omega
    exact Nat.beq_eq.mpr h2

namespace STree

/-- The entries of a tree. -/
def entries : STree → List (ℕ × ℕ)
  | nil => []
  | c1 c z => [(c, z)]
  | c2 c z c' z' => [(c, z), (c', z')]
  | c4 a w b x c y e z => [(a, w), (b, x), (c, y), (e, z)]
  | two _ _ a b => a.entries ++ b.entries
  | four _ _ _ _ a b c e => a.entries ++ b.entries ++ (c.entries ++ e.entries)

/-- The first column of a tree. -/
def first : STree → ℕ :=
  STree.rec 0 (fun c _ => c) (fun c _ _ _ => c) (fun a _ _ _ _ _ _ _ => a)
    (fun s _ _ _ _ _ => s) fun s _ _ _ _ _ _ _ _ _ _ _ => s

/-- The value of a tree, from the place of its first column on. -/
def ev (E : ℕ) (κ : ℕ → ℕ) : STree → ℕ :=
  STree.rec 0 (fun _ z => z) (fun c z c' z' => Nat.add z (move E κ c c' z'))
    (fun a w b x c y e z => Nat.add (Nat.add w (move E κ a b x))
      (move E κ a c (Nat.add y (move E κ c e z))))
    (fun s t _ _ u v => Nat.add u (move E κ s t v))
    fun s t r q _ _ _ _ u v w x => Nat.add (Nat.add u (move E κ s t v))
      (move E κ s r (Nat.add w (move E κ r q x)))

/-- The value of a tree in the places of a group. -/
def val (E : ℕ) (κ : ℕ → ℕ) (t : STree) : ℕ :=
  Nat.shiftLeft (t.ev E κ) (Nat.mul E (κ t.first))

/-- The test of the columns: they belong to the number `M`, and the first columns of the parts are
right and increase. -/
def wf (M : ℕ) : STree → Bool :=
  STree.rec true (fun c _ => bitOk M c) (fun c _ c' _ => ordOk M c c')
    (fun a _ b _ c _ e _ => and (ordOk M a b) (and (ordOk M a c) (ordOk M c e)))
    (fun s t a b u v => and (and (Nat.beq a.first s) (Nat.beq b.first t))
      (and (ordOk M s t) (and u v)))
    fun s t r q a b c e u v w x =>
      and (and (and (Nat.beq a.first s) (Nat.beq b.first t))
        (and (Nat.beq c.first r) (Nat.beq e.first q)))
      (and (and (ordOk M s t) (and (ordOk M s r) (ordOk M r q))) (and (and u v) (and w x)))

/-- The test of all entries. -/
def all (f : ℕ → ℕ → Bool) : STree → Bool :=
  STree.rec true (fun c z => f c z) (fun c z c' z' => and (f c z) (f c' z'))
    (fun a w b x c y e z => and (and (f a w) (f b x)) (and (f c y) (f e z)))
    (fun _ _ _ _ u v => and u v) fun _ _ _ _ _ _ _ _ u v w x => and (and u v) (and w x)

/-- The sum over all entries. -/
def sum (f : ℕ → ℕ → ℕ) : STree → ℕ :=
  STree.rec 0 (fun c z => f c z) (fun c z c' z' => Nat.add (f c z) (f c' z'))
    (fun a w b x c y e z => Nat.add (Nat.add (f a w) (f b x)) (Nat.add (f c y) (f e z)))
    (fun _ _ _ _ u v => Nat.add u v)
    fun _ _ _ _ _ _ _ _ u v w x => Nat.add (Nat.add u v) (Nat.add w x)

theorem all_spec {f : ℕ → ℕ → Bool} : ∀ {t : STree}, t.all f = true →
    ∀ e ∈ t.entries, f e.1 e.2 = true
  | nil, _ => by simp [entries]
  | c1 c z, ht => by
    have ht : f c z = true := ht
    simpa [entries] using ht
  | c2 _ _ _ _, ht => by simpa [entries] using (Bool.and_eq_true _ _).mp ht
  | c4 a w b x c y e z, ht => by
    have ht : ((f a w && f b x) && (f c y && f e z)) = true := ht
    simpa [entries, and_assoc] using ht
  | two _ _ a b, ht => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact all_spec (t := a) h1 e he
    · exact all_spec (t := b) h2 e he
  | four _ _ _ _ a b c g, ht => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨h2, h4⟩ := (Bool.and_eq_true _ _).mp h2
    intro e he
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he with he | he
    · exact all_spec (t := a) h1 e he
    · exact all_spec (t := b) h3 e he
    · exact all_spec (t := c) h2 e he
    · exact all_spec (t := g) h4 e he

theorem sum_eq (f : ℕ → ℕ → ℕ) : ∀ t : STree, t.sum f = (t.entries.map fun e => f e.1 e.2).sum
  | nil => rfl
  | c1 _ _ => by simp [entries, sum]
  | c2 _ _ _ _ => by simp [entries, sum]
  | c4 _ _ _ _ _ _ _ _ => by simp [entries, sum, add_assoc]
  | two _ _ a b => by
    change a.sum f + b.sum f = _
    rw [sum_eq f a, sum_eq f b, entries, List.map_append, List.sum_append]
  | four _ _ _ _ a b c e => by
    change a.sum f + b.sum f + (c.sum f + e.sum f) = _
    rw [sum_eq f a, sum_eq f b, sum_eq f c, sum_eq f e]
    simp only [entries, List.map_append, List.sum_append]

theorem ordOk_spec {t u : ℕ} (ht : ordOk M t u = true) :
    t ≤ u ∧ M.testBit t = true ∧ M.testBit u = true := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
  exact ⟨Nat.le_of_ble_eq_true h1, bitOk_iff.1 h2, bitOk_iff.1 h3⟩

/-- All columns of a tree belong to the number `M`. -/
theorem bit_of_wf : ∀ {t : STree}, t.wf M = true → ∀ e ∈ t.entries, M.testBit e.1 = true
  | nil, _ => by simp [entries]
  | c1 _ _, ht => by simpa [entries] using bitOk_iff.1 ht
  | c2 _ _ _ _, ht => by simpa [entries] using (ordOk_spec ht).2
  | c4 a w b x c y e z, ht => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
    simpa [entries] using ⟨(ordOk_spec h1).2.1, (ordOk_spec h1).2.2, (ordOk_spec h3).2⟩
  | two _ _ a b, ht => by
    obtain ⟨-, h2⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨-, h2⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h2
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact bit_of_wf (t := a) h1 e he
    · exact bit_of_wf (t := b) h2 e he
  | four _ _ _ _ a b c g, ht => by
    obtain ⟨-, h2⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨-, h2⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨h2, h4⟩ := (Bool.and_eq_true _ _).mp h2
    intro e he
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he with he | he
    · exact bit_of_wf (t := a) h1 e he
    · exact bit_of_wf (t := b) h3 e he
    · exact bit_of_wf (t := c) h2 e he
    · exact bit_of_wf (t := g) h4 e he

/-- **The value of a tree**, when the places of the columns of `M` increase. -/
theorem ev_sound (hk : ∀ a b, M.testBit a = true → M.testBit b = true → a ≤ b → κ a ≤ κ b) :
    ∀ {t : STree}, t.wf M = true →
      t.ev E κ * 2 ^ (E * κ t.first) = (t.entries.map fun e => e.2 * 2 ^ (E * κ e.1)).sum
  | nil, _ => by simp [entries, ev]
  | c1 _ _, _ => by simp [entries, ev, first]
  | c2 c z c' z', ht => by
    obtain ⟨h1, h2, h3⟩ := ordOk_spec ht
    change (z + move E κ c c' z') * 2 ^ (E * κ c) = _
    rw [add_mul, move_spec (hk _ _ h2 h3 h1)]
    simp [entries]
  | c4 a w b x c y e z, ht => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨a1, a2, a3⟩ := ordOk_spec h1
    obtain ⟨b1, b2, b3⟩ := ordOk_spec h2
    obtain ⟨c1, c2, c3⟩ := ordOk_spec h3
    change (w + move E κ a b x + move E κ a c (y + move E κ c e z)) * 2 ^ (E * κ a) = _
    rw [add_mul, add_mul, move_spec (hk _ _ a2 a3 a1), move_spec (hk _ _ b2 b3 b1), add_mul,
      move_spec (hk _ _ c2 c3 c1)]
    simp [entries, add_assoc]
  | two s t a b, ht => by
    obtain ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨h3, h2⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨e1, e2⟩ := (Bool.and_eq_true _ _).mp h0
    obtain ⟨a1, a2, a3⟩ := ordOk_spec h3
    have h5 := ev_sound hk (t := a) h1
    have h6 := ev_sound hk (t := b) h2
    rw [Nat.eq_of_beq_eq_true e1] at h5
    rw [Nat.eq_of_beq_eq_true e2] at h6
    change (a.ev E κ + move E κ s t (b.ev E κ)) * 2 ^ (E * κ s) = _
    rw [add_mul, move_spec (hk _ _ a2 a3 a1), h5, h6, entries, List.map_append, List.sum_append]
  | four s t r q a b c e, ht => by
    obtain ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp ht
    obtain ⟨h3, h2⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨k1, k2⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨k3, k4⟩ := (Bool.and_eq_true _ _).mp h2
    obtain ⟨e1, e3⟩ := (Bool.and_eq_true _ _).mp h0
    obtain ⟨e1, e2⟩ := (Bool.and_eq_true _ _).mp e1
    obtain ⟨e3, e4⟩ := (Bool.and_eq_true _ _).mp e3
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h3
    obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h4
    obtain ⟨a1, a2, a3⟩ := ordOk_spec h3
    obtain ⟨b1, b2, b3⟩ := ordOk_spec h4
    obtain ⟨c1, c2, c3⟩ := ordOk_spec h5
    have f1 := ev_sound hk (t := a) k1
    have f2 := ev_sound hk (t := b) k2
    have f3 := ev_sound hk (t := c) k3
    have f4 := ev_sound hk (t := e) k4
    rw [Nat.eq_of_beq_eq_true e1] at f1
    rw [Nat.eq_of_beq_eq_true e2] at f2
    rw [Nat.eq_of_beq_eq_true e3] at f3
    rw [Nat.eq_of_beq_eq_true e4] at f4
    change (a.ev E κ + move E κ s t (b.ev E κ) + move E κ s r (c.ev E κ +
      move E κ r q (e.ev E κ))) * 2 ^ (E * κ s) = _
    rw [add_mul, add_mul, move_spec (hk _ _ a2 a3 a1), move_spec (hk _ _ b2 b3 b1), add_mul,
      move_spec (hk _ _ c2 c3 c1), f1, f2, f3, f4]
    simp only [entries, List.map_append, List.sum_append]

theorem val_eq (hk : ∀ a b, M.testBit a = true → M.testBit b = true → a ≤ b → κ a ≤ κ b)
    {t : STree} (ht : t.wf M = true) :
    t.val E κ = (t.entries.map fun e => e.2 * 2 ^ (E * κ e.1)).sum := by
  rw [← ev_sound hk ht]
  exact Nat.shiftLeft_eq _ _

/-- The positive part of an entry; the terms contain the numbers `j` and `c` as keys. -/
def part (h u o j c z : ℕ) : ℕ := posPart h u (keyed c (keyed j o)) z

/-- The test of the entries of the expression `j`. -/
def ok (N h u o M j : ℕ) : STree → Bool :=
  STree.all fun c z => and (Nat.ble (Nat.succ c) N) (partOk M z (part h u o j c z))

/-- The sum of the digits of all entries. -/
def size (h u o m j : ℕ) : STree → ℕ := STree.sum fun c z => partSum m z (part h u o j c z)

/-- The form of a tree. -/
def form (B d h u o : ℕ) (s : Bool) (t : STree) : Form :=
  t.entries.map fun e => (e.1, partPol B d s e.2 (posPart h u o e.2))

theorem part_eq (h u o j c z : ℕ) : part h u o j c z = posPart h u o z := by
  rw [part, keyed_eq, keyed_eq]

theorem entry_ok {j : ℕ} {t : STree} (ht : t.ok N h U O M j = true) : ∀ e ∈ t.entries,
    e.1 < N ∧ partOk M e.2 (posPart h U O e.2) = true := by
  intro e he
  have h1 := all_spec ht e he
  rw [Bool.and_eq_true, part_eq] at h1
  exact ⟨Nat.le_of_ble_eq_true h1.1, h1.2⟩

theorem abs_form (hs : sumFits B h d = true) {j : ℕ} {t : STree}
    (ht : t.ok N h U O (digMask B h d) j = true) :
    (t.form B d h U O s).abs ≤ t.size h U O (Nat.pred (Nat.pow 2 B)) j := by
  rw [Form.abs_eq, size, sum_eq, form, List.map_map]
  refine List.sum_le_sum fun e he => ?_
  dsimp only [Function.comp_apply]
  rw [part_eq]
  exact (partOk_spec hs (entry_ok ht e he).2).2

/-- The value of the form of a tree. -/
theorem form_sum (hs : sumFits B h d = true)
    (hk : ∀ a b, M.testBit a = true → M.testBit b = true → a ≤ b → κ a ≤ κ b) {j : ℕ} {t : STree}
    (ht : t.ok N h U O (digMask B h d) j = true) (hw : t.wf M = true) :
    (t.form B d h U O s).sum (evZ ((2 ^ B : ℕ) : ℤ)) (fun c => ((2 : ℤ) ^ E) ^ κ c) =
      sgn s * (t.val E κ : ℤ) := by
  rw [val_eq hk hw, Form.sum, form, List.map_map]
  have h1 := entry_ok ht
  generalize t.entries = l at h1
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ih fun a ha => h1 a (List.mem_cons_of_mem _ ha),
      List.map_cons, List.sum_cons]
    simp only [Function.comp_apply]
    rw [(partOk_spec hs (h1 e List.mem_cons_self).2).1]
    push_cast
    rw [pow_mul]
    ring

end STree

/-! ### Expressions -/

/-- An expression: its positive and its negative entries, and the number with the digits 1 in the
places of its columns. -/
structure SExp where
  p : STree
  n : STree
  M : ℕ

namespace SExp

/-- **The form which the expression describes**, for polynomials with `d` digits below `2 ^ h`. -/
def form (B h d : ℕ) (e : SExp) : Form :=
  e.p.form B d h (onesN B d) (Nat.mul (Nat.pow 2 h) (onesN B d)) false ++
    e.n.form B d h (onesN B d) (Nat.mul (Nat.pow 2 h) (onesN B d)) true

/-- The test of the expression `j`. -/
def ok (N B h d j : ℕ) (e : SExp) : Bool :=
  and (and (e.p.wf (keyed j e.M)) (e.n.wf (keyed j e.M)))
    (and (e.p.ok N h (onesN B d) (Nat.mul (Nat.pow 2 h) (onesN B d)) (digMask B h d) j)
      (e.n.ok N h (onesN B d) (Nat.mul (Nat.pow 2 h) (onesN B d)) (digMask B h d) j))

/-- The sum of the digits of the expression `j`. -/
def sum (B h d j : ℕ) (e : SExp) : ℕ :=
  Nat.add
    (e.p.size h (onesN B d) (Nat.mul (Nat.pow 2 h) (onesN B d)) (Nat.pred (Nat.pow 2 B)) j)
    (e.n.size h (onesN B d) (Nat.mul (Nat.pow 2 h) (onesN B d)) (Nat.pred (Nat.pow 2 B)) j)

/-- The value of an expression in the places of a group. -/
def val (E : ℕ) (κ : ℕ → ℕ) (e : SExp) : ℤ :=
  Int.sub (Int.ofNat (e.p.val E κ)) (Int.ofNat (e.n.val E κ))

/-- The test that all columns of an expression are among those of the number `M`. -/
def chk (M : ℕ) (e : SExp) : Bool := Nat.beq (Nat.land e.M M) e.M

theorem lt_of_ok {j : ℕ} {e : SExp} (ht : e.ok N B h d j = true) :
    ∀ u ∈ e.form B h d, u.1 < N := by
  obtain ⟨-, h2⟩ := (Bool.and_eq_true _ _).mp ht
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
  intro u hu
  rcases List.mem_append.1 hu with hu | hu <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  · exact (STree.entry_ok h2 v hv).1
  · exact (STree.entry_ok h3 v hv).1

theorem length_form (e : SExp) : ∀ u ∈ e.form B h d, u.2.length = d := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  · exact length_partPol (s := false) _ _
  · exact length_partPol (s := true) _ _

theorem abs_form (hs : sumFits B h d = true) {j : ℕ} {e : SExp} (ht : e.ok N B h d j = true) :
    (e.form B h d).abs ≤ e.sum B h d j := by
  obtain ⟨-, h2⟩ := (Bool.and_eq_true _ _).mp ht
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
  have h4 := STree.abs_form (s := false) hs h2
  have h5 := STree.abs_form (s := true) hs h3
  rw [Form.abs_eq] at h4 h5 ⊢
  rw [form, List.map_append, List.sum_append]
  exact Nat.add_le_add h4 h5

/-- A column of a tested expression is among those of the number `M`. -/
theorem bit_of_chk {j : ℕ} {e : SExp} (ht : e.ok N B h d j = true) (hM : e.chk M = true) :
    ∀ u ∈ e.form B h d, M.testBit u.1 = true := by
  obtain ⟨h1, -⟩ := (Bool.and_eq_true _ _).mp ht
  rw [keyed_eq] at h1
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
  have hM : e.M &&& M = e.M := Nat.eq_of_beq_eq_true hM
  have h4 (c : ℕ) (hc : e.M.testBit c = true) : M.testBit c = true := by
    rw [← hM, Nat.testBit_and, Bool.and_eq_true] at hc
    exact hc.2
  intro u hu
  rcases List.mem_append.1 hu with hu | hu <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  · exact h4 _ (STree.bit_of_wf h2 v hv)
  · exact h4 _ (STree.bit_of_wf h3 v hv)

/-- **The value of an expression in the places of a group.** -/
theorem val_eq (hs : sumFits B h d = true)
    (hk : ∀ a b, M.testBit a = true → M.testBit b = true → a ≤ b → κ a ≤ κ b) {j : ℕ} {e : SExp}
    (ht : e.ok N B h d j = true) (hM : e.chk M = true) :
    e.val E κ = (e.form B h d).sum (evZ ((2 ^ B : ℕ) : ℤ)) fun c => ((2 : ℤ) ^ E) ^ κ c := by
  obtain ⟨h1, h4⟩ := (Bool.and_eq_true _ _).mp ht
  obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h4
  rw [keyed_eq] at h1
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
  have hM : e.M &&& M = e.M := Nat.eq_of_beq_eq_true hM
  have h6 (c : ℕ) (hc : e.M.testBit c = true) : M.testBit c = true := by
    rw [← hM, Nat.testBit_and, Bool.and_eq_true] at hc
    exact hc.2
  have hk' : ∀ a b, e.M.testBit a = true → e.M.testBit b = true → a ≤ b → κ a ≤ κ b :=
    fun a b ha hb => hk a b (h6 a ha) (h6 b hb)
  have h7 := STree.form_sum (E := E) (s := false) hs hk' h4 h2
  have h8 := STree.form_sum (E := E) (s := true) hs hk' h5 h3
  rw [Form.sum] at h7 h8
  rw [form, Form.sum, List.map_append, List.sum_append, h7, h8]
  change (e.p.val E κ : ℤ) - e.n.val E κ = 1 * _ + -1 * _
  ring

end SExp

/-! ### The places of a group -/

/-- The test that the columns `ι i` increase for `i < n`, and that `κ` gives back their places. -/
def placesOk (κ ι : ℕ → ℕ) (n : ℕ) : Bool :=
  Nat.rec true (fun i ih => and (and (Nat.beq (κ (ι i)) i) (Nat.ble (ι (Nat.pred i)) (ι i))) ih) n

/-- The number with the digits 1 in the places `ι i` for `i < n`. -/
def placesNum (ι : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Nat.lor ih (Nat.pow 2 (ι i))) n

/-- **The test of the places of a group**: `M` has the digits 1 in the places of its columns. -/
def places (κ ι : ℕ → ℕ) (n M : ℕ) : Bool :=
  and (placesOk κ ι n) (Nat.beq (placesNum ι n) M)

theorem placesOk_spec : ∀ {n : ℕ}, placesOk κ ι n = true →
    ∀ i < n, κ (ι i) = i ∧ ι (i - 1) ≤ ι i
  | 0, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h => fun i hi => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact placesOk_spec h2 i hi
    · exact ⟨Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h3⟩

theorem placesNum_spec (ι : ℕ → ℕ) : ∀ {n c : ℕ}, (placesNum ι n).testBit c = true →
    ∃ i < n, ι i = c
  | 0, c, h => by simp [placesNum] at h
  | n + 1, c, h => by
    have h : (placesNum ι n ||| 2 ^ ι n).testBit c = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, h1⟩ := placesNum_spec ι h
      exact ⟨i, hi.trans (Nat.lt_succ_self n), h1⟩
    · exact ⟨n, Nat.lt_succ_self n, by simpa [Nat.testBit_two_pow] using h⟩

/-- The places of the columns of `M` give back the columns, and they increase. -/
theorem places_spec {n : ℕ} (h : places κ ι n M = true) :
    (∀ c, M.testBit c = true → ι (κ c) = c) ∧
      ∀ a b, M.testBit a = true → M.testBit b = true → a ≤ b → κ a ≤ κ b := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have h1 := placesOk_spec h1
  have h2 : placesNum ι n = M := Nat.eq_of_beq_eq_true h2
  subst h2
  have h3 : ∀ i j, i ≤ j → j < n → ι i ≤ ι j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (h1 (j + 1) hj).2
  refine ⟨fun c hc => ?_, fun a b ha hb hab => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := placesNum_spec ι hc
    rw [(h1 i hi).1]
  · obtain ⟨i, hi, rfl⟩ := placesNum_spec ι ha
    obtain ⟨j, hj, rfl⟩ := placesNum_spec ι hb
    rw [(h1 i hi).1, (h1 j hj).1]
    by_contra h4
    have h5 := h3 j i (by omega) hi
    have h6 : ι i = ι j := le_antisymm hab h5
    have h7 := congrArg κ h6
    rw [(h1 i hi).1, (h1 j hj).1] at h7
    omega

end

end QED.FourLoop.LoopB.Passage
