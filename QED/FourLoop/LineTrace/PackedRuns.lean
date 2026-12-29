/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedWordParts
public import QED.FourLoop.LineTrace.PackedLabelTests

/-! # A run in several parts

The registers of a run stand in one table `T` (claims and blocks), each of them once. A part starts
with registers of the table and ends with registers of the table. `wparts` follows the words through
the parts; it looks at the programs only.

* `parts_stored`: after accepted parts, each register that they store has the value of its words;
* `runs_reading`: **accepted parts give the reading of the line**, if the words of the two last
  registers are those of the line. The parts may branch: a part can start with registers of any
  earlier part. -/

@[expose] public section

open Finset
open QED.FourLoop.LineTrace renaming Reg → WReg, Holds → LHolds
open QED.FourLoop.LineTrace (Data Point ReadsOpen transferDot reading lineAt lineNos)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk)

/-- The words of the first registers. -/
def wstart (S : List (ℕ × WS)) : List ℕ → Option (List WS)
  | [] => some []
  | r :: l => (S.lookup r).bind fun a => (wstart S l).map (a :: ·)
/-- **The run on words, through the parts.** -/
def wparts : List Part → List (ℕ × WS) → Option (List (ℕ × WS))
  | [], S => some S
  | p :: l, S => (wstart S p.start).bind fun R => match wpre p.prog R with
    | some (R', .nil) => if p.N ≤ 2 ^ PackedTest.K then
        wparts l ((p.first :: p.ends).map (fun x => (x.2, R'.getD x.1 (.zero, 0))) ++ S) else none
    | _ => none

/-- Each register of the list has the value of its words. -/
def Known (T : Table) (S : List (ℕ × WS)) : Prop := ∀ x ∈ S, Stored x.2 (T.reg x.1).1
    (T.reg x.1).2.1 (T.reg x.1).2.2

theorem envOf_known {T : Table} {S : List (ℕ × WS)} (h : Known T S) {l : List ℕ} {R : List WS}
    (hR : wstart S l = some R) :
    EnvWd R (envOf T l) := by
  induction l generalizing R with
  | nil => obtain rfl := Option.some.inj hR; trivial
  | cons r l ih =>
    obtain ⟨a, ha, hR⟩ := Option.bind_eq_some_iff.mp hR
    obtain ⟨R', hR', rfl⟩ := Option.map_eq_some_iff.mp hR
    refine ⟨?_, ih hR'⟩
    obtain ⟨l1, l2, hS, -⟩ := List.lookup_eq_some_iff.mp ha
    exact h (r, a) (by simp [hS])

theorem endOf_at (T : Table) {x y : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : y ∈ x :: l) :
    EndAt (endOf T x l) y.1 (T.reg y.2).1 (T.reg y.2).2.1 (T.reg y.2).2.2 := by
  induction l generalizing x with
  | nil => obtain rfl := List.mem_singleton.mp h; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons z l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl ⟨rfl, rfl, rfl, rfl⟩
    · exact .inr (ih h)

/-- **The registers of accepted parts have the values of their words.** -/
theorem parts_stored {T : Table} {ps : List Part} (ht : Tested T ps) {S S' : List (ℕ × WS)}
    (h : Known T S)
    (hw : wparts ps S = some S') : Known T S' := by
  induction ps generalizing S with
  | nil => obtain rfl := Option.some.inj hw; exact h
  | cons p l ih =>
    obtain ⟨R, hR, hw⟩ := Option.bind_eq_some_iff.mp hw
    split at hw
    · next R' hR' =>
      split_ifs at hw with hN
      refine ih ht.2 (fun x hx => ?_) hw
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hl, H⟩ := cif_true ht.1
        exact part_words hN hl (envOf_known h hR) hR' H (endOf_at T hy)
      · exact h x hx
    · exact absurd hw (by simp)

/-- The words of the registers `i` and `j` after the parts are those of the line `v`. -/
def okRuns (num : List (ℕ × ℤ) → ℕ) (base : List ℕ) (m : ℤ) (v : List Point) (ps : List Part)
    (i j a : ℕ) : Bool :=
  match wparts ps [(0, (.start, 0))] with
  | some S => match S.lookup i, S.lookup j with
    | some x, some y => decide (ReadsOpen num base m v [x.1, y.1] 0 1 a)
    | _, _ => false
  | none => false

theorem known_start {T : Table} (h : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) : Known T
    [(0, (.start, 0))] := fun x hx => by
  obtain rfl := List.mem_singleton.mp hx
  rw [h]
  exact stored_start

/-- **Accepted parts, from the unit matrix to the two last registers, give the Pauli projection of
the line.** -/
theorem runs_reading {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
    {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {m : ℤ} {v : List Point}
    (hi : ∀ g, g + 1 < v.length → (Δ.pair (lineAt v g) (lineAt v g) + 1) * Δ.inv (num (lineAt v g))
        = 2)
    {T : Table} {ps : List Part} (h0 : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps)
        {i j a : ℕ}
    (hw : okRuns num base m v ps i j a = true) {t t' : Blk} (hi' : (T.reg i).2.2 = t)
        (hj' : (T.reg j).2.2 = t') :
    m * reading Δ num v = 4 * (base.map Δ.inv).prod *
      (Phi Δ (st t) 0 - ∑ k ∈ range 5, Phi Δ (st t') ((k + 1) * 2 ^ (11 + 4 * a)) *
          transferDot Δ num v k) := by
  subst hi' hj'
  unfold okRuns at hw
  split at hw
  · next S hS =>
    have hk := parts_stored ht (known_start h0) hS
    split at hw
    · next x y hx hy =>
      obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.mp hx
      obtain ⟨_, _, e', -⟩ := List.lookup_eq_some_iff.mp hy
      exact packed_reading hs h1 (hk (i, x) (by simp [e])) (hk (j, y) (by simp [e']))
          (of_decide_eq_true hw) hi
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

/-- The test `okRuns` with the bounds on the number of vectors that the change to labels needs. The
open index has the number 1. -/
def okRunsL (num : List (ℕ × ℤ) → ℕ) (base : List ℕ) (m : ℤ) (v : List Point) (ps : List Part)
    (i j : ℕ) : Bool :=
  match wparts ps [(0, (.start, 0))] with
  | some S => match S.lookup i, S.lookup j with
    | some x, some y => decide (x.2 ≤ 13 ∧ y.2 ≤ 12) && decide (ReadsOpen num base m v [x.1, y.1] 0
          1 1)
    | _, _ => false
  | none => false

/-- **What accepted parts give**: the two last registers have the values of words, a closed one and
one with the open index 1, and they give the Pauli projection of the line. -/
theorem runs_words {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
    {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {m : ℤ} {v : List Point}
    (hi : ∀ g, g + 1 < v.length → (Δ.pair (lineAt v g) (lineAt v g) + 1) * Δ.inv (num (lineAt v g))
        = 2)
    {T : Table} {ps : List Part} (h0 : T.reg 0 = (1, 0, .cons 0 1 1 .nil)) (ht : Tested T ps)
        {i j : ℕ}
    (hw : okRunsL num base m v ps i j = true) :
    ∃ a a' : WS, Stored a (T.reg i).1 (T.reg i).2.1 (T.reg i).2.2 ∧ Stored a' (T.reg j).1
        (T.reg j).2.1 (T.reg j).2.2 ∧
      a.1.o = [] ∧ a'.1.o = [1] ∧ a.2 ≤ 13 ∧ a'.2 ≤ 12 ∧
      m * reading Δ num v = 4 * (base.map Δ.inv).prod *
        (Phi Δ (st (T.reg i).2.2) 0 -
          ∑ k ∈ range 5, Phi Δ (st (T.reg j).2.2) ((k + 1) * 2 ^ (11 + 4 * 1)) *
              transferDot Δ num v k) := by
  unfold okRunsL at hw
  split at hw
  · next S hS =>
    have hk := parts_stored ht (known_start h0) hS
    split at hw
    · next x y hx hy =>
      obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp hw
      have h2 := of_decide_eq_true h2
      have h3 := of_decide_eq_true h3
      obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.mp hx
      obtain ⟨_, _, e', -⟩ := List.lookup_eq_some_iff.mp hy
      have hY := hk (i, x) (by simp [e])
      have hX := hk (j, y) (by simp [e'])
      exact ⟨x, y, hY, hX, h3.noOpen, h3.oneOpen, h2.1, h2.2, packed_reading hs h1 hY hX h3 hi⟩
    · exact absurd hw (by simp)
  · exact absurd hw (by simp)

end QED.FourLoop.LineTrace.PackedSound
