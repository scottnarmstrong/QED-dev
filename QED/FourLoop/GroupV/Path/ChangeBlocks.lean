/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.Common

/-!
# Changes of the loop momenta in blocks

`checkChange` finds the change with a number by a walk through one long list. Here the list is cut
into blocks of 25 changes, and the number gives the block and the place in the block.
`exists_checkChange` leads back to `checkChange`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.DimReg.GaussCert QED.Algebra.RatCert.Replay

/-- The test of a change of a label: `(c, w)` are the number of the change of the loop momenta, with
25 changes in each block, and the powers of the numerators. -/
def checkChangeInBlocks (B : List (List Chg)) (T : MomentumChange) (u : ℕ × ℕ) : Bool :=
  match B[Nat.div u.1 25]? with
  | none => false
  | some b => match b[Nat.mod u.1 25]? with
    | none => false
    | some m => decide (changeOf m u.2 = T) && checkNumerators m u.2 T

/-- If each entry that passes a test with some entry of the second tree also passes another test
with something, then there is a second tree for the other test. -/
theorem exists_all2 {α β γ : Type} {f : α → β → Bool} {g : α → γ → Bool}
    (h : ∀ a b, f a b = true → ∃ c, g a c = true) : ∀ (t : LookupTree α) (s : LookupTree β),
    LookupTree.all2 f t s = true → ∃ r, LookupTree.all2 g t r = true
  | .nil, .nil, _ => ⟨.nil, rfl⟩
  | .nil, .node _ _ _, h1 => absurd h1 (by simp [LookupTree.all2])
  | .node _ _ _, .nil, h1 => absurd h1 (by simp [LookupTree.all2])
  | .node a l r, .node b l' r', h1 => by
    simp only [LookupTree.all2, Bool.and_eq_true] at h1
    obtain ⟨c, hc⟩ := h a b h1.1
    obtain ⟨l₂, hl⟩ := exists_all2 h l l' h1.2.1
    obtain ⟨r₂, hr⟩ := exists_all2 h r r' h1.2.2
    exact ⟨.node c l₂ r₂, by simp only [LookupTree.all2, hc, hl, hr, Bool.and_self]⟩

/-- The test with blocks gives the test with one list. -/
theorem exists_checkChange {B : List (List Chg)} {cs : List Chg} (hB : ∀ b ∈ B, ∀ m ∈ b, m ∈ cs)
    {t : LookupTree MomentumChange} {s : LookupTree (ℕ × ℕ)}
    (h : LookupTree.all2 (checkChangeInBlocks B) t s = true) :
    ∃ r, LookupTree.all2 (checkChange cs) t r = true := by
  refine exists_all2 (fun T u hu => ?_) t s h
  unfold checkChangeInBlocks at hu
  split at hu
  · simp at hu
  · next b hb =>
    split at hu
    · simp at hu
    · next m hm =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1
        (hB b (List.mem_of_getElem? hb) m (List.mem_of_getElem? hm))
      exact ⟨(i, u.2), by simpa only [checkChange, hi] using hu⟩

end QED.FourLoop.GroupV.Path

end
