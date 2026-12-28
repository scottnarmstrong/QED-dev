/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelCore
public import QED.Algebra.RowCert.Num

/-!
# The test of the table of rows

The number of the template of a row is not stored: it is the quotient of `K - κ` by `R`. What the
test needs of a template is an `Inf`: the condition `ok κ j` on the seed and the number of the row,
the image `img κ` of the seed, and the sum `ws κ` of the weights of all terms.

* `rowRun`, `rowsPart`, `rowsOk`: the test of a row, of a part, and of the whole table;
* `rowsOk_sound`: **what an accepted table of rows satisfies**;
* `blocksOk`: the last rows belong to the blocks of the target. They have the last templates, in
  order, and the multipliers of the blocks.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert.ByLabel

open QED.Algebra.CompactCert (force force_eq rec_eq)

/-- The number of the template of a row. -/
def Row.tpl (x : Row) : ℕ := (x.K - x.κ) / R0

/-- The word of the multiplier of a row. -/
def Row.word (c : Cfg) (x : Row) : ℕ := x.y - c.comp

/-- What the test of the rows needs of a template. -/
inductive Inf where
  /-- No template. -/
  | nil
  /-- The condition on the seed and the number of the row, the image of the seed, and the sum of
  the weights at the seed. -/
  | mk (ok : Nat → Nat → Bool) (img ws : Nat → Nat)

/-- The condition on the seed and the number of the row. -/
noncomputable def Inf.ok (x : Inf) (κ j : ℕ) : Bool := Inf.rec false (fun f _ _ => f κ j) x

/-- The image of the seed. -/
noncomputable def Inf.img (x : Inf) (κ : ℕ) : ℕ := Inf.rec 0 (fun _ f _ => f κ) x

/-- The sum of the weights at the seed. -/
noncomputable def Inf.ws (x : Inf) (κ : ℕ) : ℕ := Inf.rec 0 (fun _ _ f => f κ) x

variable (c : Cfg) (inf : ℕ → Inf)

/-- The test of a row, which adds the weights of its terms. The template `inf o` is a closed term,
which the kernel evaluates once for all rows with this template. -/
noncomputable def rowRun (x : Row) (K : Kt) : Kt := fun j s =>
  Row.rec (motive := fun _ => Bool) (fun κ Ko Ki y =>
    force (Nat.div (Nat.sub Ko κ) R0) fun o => force (Nat.mul o R0) fun b =>
      Inf.rec (motive := fun _ => Bool) false (fun ok img ws =>
        cif Nat.beq Ko (Nat.add κ b) then
          cif Nat.beq Ki (Nat.add (img κ) b) then
            cif Nat.beq (Nat.add (Nat.land c.mask (Nat.sub y c.comp)) c.comp) y then
              cif ok κ j then K (Nat.succ j) (Nat.add s (ws κ)) else false
            else false else false else false) (inf o)) x

/-- **The test of a part of the table of rows**, a tree of depth `d` which starts with the row
`j`. The sum of the weights goes from `s` to `s'`. There are `N` rows. -/
noncomputable def rowsPart (N : ℕ) (t : BT Row) (d j s s' : ℕ) : Bool :=
  t.run (entryRun (rowRun c inf) (fun _ => true) N) N d (fun _ s => Nat.beq s s') j s

/-- **The test of the table of rows**, which has the depth `d` and `N` rows with the weight `W`. -/
noncomputable def rowsOk (t : BT Row) (d N W : ℕ) : Bool :=
  cif Nat.ble N (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) d)) then
    rowsPart c inf N t d (nat_lit 0) (nat_lit 0) W else false

/-- What is known of the row `x` with the number `j`. -/
structure RowGood (j : ℕ) (x : Row) : Prop where
  /-- The seed with the number of the template. -/
  key : x.K = x.κ + x.tpl * R0
  /-- The image with the number of the template. -/
  key' : x.K' = (inf x.tpl).img x.κ + x.tpl * R0
  /-- The multiplier. -/
  norm : c.norm (x.word c) = x.y
  /-- The template accepts the seed and the number of the row. -/
  ok : (inf x.tpl).ok x.κ j = true

variable {c inf}

theorem rowGood_of_rowRun {x : Row} {K : Kt} {j s : ℕ} (h : rowRun c inf x K j s = true) :
    RowGood c inf j x ∧ K (j + 1) (s + (inf x.tpl).ws x.κ) = true := by
  obtain ⟨κ, Ko, Ki, y⟩ := x
  simp only [rowRun, force_eq] at h
  have e : Row.tpl ⟨κ, Ko, Ki, y⟩ = Nat.div (Nat.sub Ko κ) R0 := rfl
  cases hi : inf (Nat.div (Nat.sub Ko κ) R0) with
  | nil => rw [hi] at h; exact absurd h Bool.false_ne_true
  | mk ok img ws =>
    rw [hi] at h
    simp only [rec_eq] at h
    split_ifs at h with h1 h2 h3 h4
    refine ⟨⟨Nat.eq_of_beq_eq_true h1, ?_, Nat.eq_of_beq_eq_true h3, ?_⟩, ?_⟩
    · rw [e, hi]; exact Nat.eq_of_beq_eq_true h2
    · rw [e, hi]; exact h4
    · rw [e, hi]; exact h

/-- What an accepted part of the table of rows gives. Parts are joined by `Part.nd`. -/
theorem part_of_rowsPart {t : BT Row} (dR : B32 (B8 Row)) {N d j s s' : ℕ}
    (h : rowsPart c inf N t d j s s' = true) :
    Part (RowGood c inf) (fun _ x => (inf x.tpl).ws x.κ) (fun _ => True) N dR t d j s s' :=
  BT.run_part (fun _ _ _ _ _ hr => rowGood_of_rowRun hr) (fun _ _ => trivial)
    (fun _ => trivial) h

/-- **An accepted table of rows.** Each row satisfies `RowGood`, and the weights of the templates
at the seeds add up to `W`. -/
theorem rowsOk_sound {t : BT Row} (dR : B32 (B8 Row)) {d N W : ℕ}
    (h : rowsOk c inf t d N W = true) :
    (∀ j < N, RowGood c inf j (t.at dR (2 ^ d / 2) j)) ∧
      ∑ j ∈ range N, (inf (t.at dR (2 ^ d / 2) j).tpl).ws (t.at dR (2 ^ d / 2) j).κ = W := by
  rw [rowsOk, rec_eq] at h
  split_ifs at h with hN
  obtain ⟨h1, -, h3⟩ := (part_of_rowsPart dR h).all (Nat.le_of_ble_eq_true hN)
  exact ⟨h1, h3⟩

/-! ### The rows of the blocks -/

/-- The test of the row `x` of a block with the template `o` and the multiplier `g`. The lowest 64
bits of the multiplier are not compared, because they are chosen differently in each row. -/
noncomputable def blockOk (c : Cfg) (x : Row) (o g : ℕ) : Bool :=
  cif Nat.beq (Nat.div (Nat.sub (prj! 1 x) (prj! 0 x)) R0) o then
    Nat.beq (Nat.div (c.norm g) T64) (Nat.div (prj! 3 x) T64) else false

/-- **The test of the rows of the blocks.** The blocks `l` belong to the rows `j, j + 1, …` and to
the templates `o, o + 1, …`. -/
noncomputable def blocksOk {α : Type} (c : Cfg) (row : ℕ → Row) (l : List (ℕ × α)) :
    ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun (b : ℕ × α) _ ih j o => cif blockOk c (row j) o b.1 then
      force (Nat.succ j) fun j => force (Nat.succ o) fun o => ih j o else false) l

theorem blocksOk_sound {α : Type} {row : ℕ → Row} {l : List (ℕ × α)} : ∀ {j o : ℕ},
    blocksOk c row l j o = true → ∀ (i : ℕ) (hi : i < l.length),
      (row (j + i)).tpl = o + i ∧ c.norm l[i].1 / T64 = (row (j + i)).y / T64 := by
  induction l with
  | nil => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
  | cons b l ih =>
    intro j o h i hi
    have h' : (cif blockOk c (row j) o b.1 then
      force (Nat.succ j) fun j => force (Nat.succ o) fun o => blocksOk c row l j o
      else false) = true := h
    rw [rec_eq, force_eq, force_eq] at h'
    split_ifs at h' with h1
    cases i with
    | zero =>
      rw [blockOk, rec_eq] at h1
      split_ifs at h1 with h2
      exact ⟨Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h1⟩
    | succ i =>
      have h2 := ih h' i (Nat.lt_of_succ_lt_succ hi)
      rw [show j + (i + 1) = j.succ + i by omega, show o + (i + 1) = o.succ + i by omega]
      exact h2

/-- The multiplier of an accepted row stands for the polynomial of its word. -/
theorem RowGood.isMul {P B : Box} (hc : ∀ g, IsMul P (c.norm g) (B.pol g)) {j : ℕ} {x : Row}
    (h : RowGood c inf j x) : IsMul P x.y (B.pol (x.word c)) := by
  have h1 := hc (x.word c)
  rwa [h.norm] at h1

end QED.Algebra.RowCert.ByLabel

end
