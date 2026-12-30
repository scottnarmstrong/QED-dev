/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedReading
public import QED.FourLoop.LineTrace.PackedText

/-! # From the tested parts of a word to the reading of its line

* `part_words`: a part without a change of the layout gives its stored registers the values of its
  words;
* `run_reading`: **an accepted run in one part gives the Pauli projection of the line**, if the
  words of its program are the words of the line; `okWord` tests this and does not look at the hints
  or at the registers. -/

@[expose] public section

open Finset
open QED.FourLoop.LineTrace renaming Reg → WReg, Holds → LHolds
open QED.FourLoop.LineTrace (Data Point ReadsOpen transferDot reading lineAt lineNos allClosed
    pauliTerms closedTerms openTerms
  matchAll matchAt closed openAt)

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk)

instance (num : List (ℕ × ℤ) → ℕ) (base : List ℕ) (m : ℤ) (v : List Point) (r : List WReg)
    (i j a : ℕ) :
    Decidable (ReadsOpen num base m v r i j a) :=
  decidable_of_iff (.kick ∉ v ∧ allClosed (pauliTerms num m v) = true ∧
      allClosed (closedTerms num m v) = true ∧
    (r.getD i .zero).o = [] ∧ (∀ t ∈ (r.getD i .zero).ws, closed t.q t.w = true) ∧
    matchAll base (r.getD i .zero).ws (closedTerms num m v) = true ∧ a < 6 ∧ (r.getD j .zero).o =
        [a] ∧
    (∀ t ∈ (r.getD j .zero).ws, openAt a t.q t.w = true) ∧
    matchAt a 1 base (r.getD j .zero).ws (openTerms num m v) = true)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

/-- **A part without a change of the layout.** -/
theorem part_words {N : ℕ} (hN : N ≤ 2 ^ PackedTest.K) {l : PackedTest.LP} (hl : PackedTest.okL l =
    true) {e : PackedTest.Env} {R R' : List WS}
    (he : EnvWd R e) (hw : wpre l R = some (R', .nil)) {z : PackedTest.End}
        (H : PackedTest.testT N l e z = true) {i b D : ℕ} {t : Blk}
    (h : EndAt z i b D t) : Stored (R'.getD i (.zero, 0)) b D t := by
  obtain ⟨L', h1, h2⟩ := part_layouts hN hl he hw H
  have h3 := h2.at h
  refine ⟨h3.1, ?_⟩
  rw [h3.2]
  exact h1 i

/-- The words of the registers `i` and `j` after the program are those of the line `v`. -/
def okWord (num : List (ℕ × ℤ) → ℕ) (base : List ℕ) (m : ℤ) (v : List Point) (l : PackedTest.LP)
    (i j a : ℕ) : Bool :=
  match wpre l [(.start, 0)] with
  | some (r, .nil) => decide (ReadsOpen num base m v [(r.getD i (.zero, 0)).1,
        (r.getD j (.zero, 0)).1] 0 1 a)
  | _ => false

/-- **An accepted run in one part, from the start to its two last registers, gives the Pauli
projection of the line.** -/
theorem run_reading {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
    {num : List (ℕ × ℤ) → ℕ} {base : List ℕ} {m : ℤ} {v : List Point}
    (hi : ∀ g, g + 1 < v.length → (Δ.pair (lineAt v g) (lineAt v g) + 1) * Δ.inv (num (lineAt v g))
        = 2)
    {N : ℕ} {l : PackedTest.LP} {z : PackedTest.End}
        (H : PackedTest.testP N l (.cons 1 0 (.cons 0 1 1 .nil) .nil) z = true)
        (hN : N ≤ 2 ^ PackedTest.K)
    {i j a b D b' D' : ℕ} (hw : okWord num base m v l i j a = true) {t t' : Blk}
        (ht : EndAt z i b D t)
    (ht' : EndAt z j b' D' t') :
    m * reading Δ num v = 4 * (base.map Δ.inv).prod *
      (Phi Δ (st t) 0 - ∑ k ∈ range 5, Phi Δ (st t') ((k + 1) * 2 ^ (11 + 4 * a)) *
          transferDot Δ num v k) := by
  obtain ⟨hl, H⟩ := cif_true H
  have he : EnvWd [(.start, 0)] (.cons 1 0 (.cons 0 1 1 .nil) .nil) := ⟨stored_start, trivial⟩
  unfold okWord at hw
  split at hw
  · next r hr =>
    exact packed_reading hs h1 (part_words hN hl he hr H ht) (part_words hN hl he hr H ht')
        (of_decide_eq_true hw) hi
  · exact absurd hw (by simp)

end QED.FourLoop.LineTrace.PackedSound
