/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.BatchSound
public import QED.Build478.ZipTest

/-!
# Soundness of matching the two lists of groups

For a fixed group, a pair with a different number has no effect. At a pair with
that number the remaining pairs cannot contribute, since their numbers are greater.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FastB
open QED.Algebra.RatCert.Replay

noncomputable section
variable {F : ℕ → Factor} {P : ℕ → PackParams} {V : StoredValue}

/-- The lane checks of a group with its values selected from the whole label. -/
def atGroup (F : ℕ → Factor) (P : ℕ → PackParams) (V : StoredValue) (g : ℕ) (L : Label)
    (c : DigitClass) (p n : StoredLanes) : Bool :=
  lazyAnd (checkClass (P g) c)
    (lazyAnd (lazyAnd (Nat.ble (Nat.succ (lanesEnd p)) (P g).ts)
        (Nat.ble (Nat.succ (lanesEnd n)) (P g).ts))
      (lazyAnd (lazyAnd (lanesBounded F V c (storedLimits (P g)) true p)
          (lanesBounded F V c (storedLimits (P g)) false n))
        (Nat.beq (Nat.add (lanesValue V c (C (P g)) true p)
            (withGroupValueFast L g false (fun v => v) (nat_lit 0)))
          (Nat.add (lanesValue V c (C (P g)) false n)
            (withGroupValueFast L g true (fun v => v) (nat_lit 0))))))

/-- The checks of all occurrences of one group in the list of stored lanes. -/
def occurrences (F : ℕ → Factor) (P : ℕ → PackParams) (V : StoredValue) (g : ℕ)
    (L : Label) (l : StoredGroups) : Bool :=
  StoredGroups.rec true (fun j c p n _ s =>
    Bool.rec s (lazyAnd (atGroup F P V g L c p n) s) (Nat.beq j g)) l

private theorem same {g : ℕ} {x y : Label} (h : labelFromGroup g x = labelFromGroup g y)
    (l : StoredGroups) : occurrences F P V g x l = occurrences F P V g y l := by
  induction l with
  | z => rfl
  | c j c p n t ih =>
    have h1 : atGroup F P V g x c p n = atGroup F P V g y c p n := by
      unfold atGroup withGroupValueFast
      rw [h]
    change Bool.rec (motive := fun _ => Bool) (occurrences F P V g x t)
        (lazyAnd (atGroup F P V g x c p n) (occurrences F P V g x t)) (Nat.beq j g) =
      Bool.rec (motive := fun _ => Bool) (occurrences F P V g y t)
        (lazyAnd (atGroup F P V g y c p n) (occurrences F P V g y t)) (Nat.beq j g)
    rw [h1, ih]

private theorem miss {lo g : ℕ} {l : StoredGroups} {xs : GroupValues}
    (hm : matchGroups F P V l xs lo = true) (h : g < lo) (L : Label) :
    occurrences F P V g L l = true := by
  induction l generalizing lo xs with
  | z => rfl
  | c j c p n t ih =>
    cases xs with
    | z => contradiction
    | c k a s v ys =>
      change lazyAnd (Nat.ble lo j) (lazyAnd (Nat.beq k j)
        (lazyAnd (singleton F P V j a s v c p n) (matchGroups F P V t ys j.succ))) = true at hm
      simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hm
      have hj : Nat.beq j g = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        rw [Nat.beq_eq] at ht
        omega
      change Bool.rec (occurrences F P V g L t)
        (lazyAnd (atGroup F P V g L c p n) (occurrences F P V g L t)) (Nat.beq j g) = true
      rw [hj]
      exact ih hm.2.2.2 (by omega)

/-- Matching the two lists certifies the original test for every group. -/
theorem all_groups {s : StoredLabel} (h : storedOnce F P s = true) (g : ℕ) :
    checkStoredInGroup F P g s = true := by
  obtain ⟨⟨i,k,xs⟩,V,l⟩ := s
  change matchGroups F P V l xs 0 = true at h
  suffices ∀ lo xs l, matchGroups F P V l xs lo = true →
      checkStoredInGroup F P g ⟨⟨0,0,xs⟩,V,l⟩ = true from this 0 xs l h
  intro lo x t
  induction t generalizing lo x with
  | z => cases x <;> intro h1 <;> first | rfl | contradiction
  | c j c p n t ih =>
    cases x with
    | z => intro h1; contradiction
    | c r a b v y =>
      intro h1
      change lazyAnd (Nat.ble lo j) (lazyAnd (Nat.beq r j)
        (lazyAnd (singleton F P V j a b v c p n) (matchGroups F P V t y j.succ))) = true at h1
      simp only [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at h1
      obtain ⟨_,heq,h2,h3⟩ := h1
      subst j
      let L : Label := ⟨0,0,.c r a b v y⟩
      change lazyAnd (smallLabelFast (P g) g L)
        (Bool.rec (occurrences F P V g L t)
          (lazyAnd (atGroup F P V g L c p n) (occurrences F P V g L t)) (Nat.beq r g)) = true
      by_cases e : r = g
      · subst r
        have he : Nat.beq g g = true := Nat.beq_refl _
        rw [he, miss h3 (Nat.lt_succ_self g)]
        change lazyAnd (smallLabelFast (P g) g ⟨0,0,.c g a b v .z⟩)
          (Bool.rec true (lazyAnd (atGroup F P V g ⟨0,0,.c g a b v .z⟩ c p n) true)
            (Nat.beq g g)) = true at h2
        rw [he] at h2
        unfold smallLabelFast atGroup withGroupValueFast labelFromGroup fromGroup at h2 ⊢
        simp only [L, he] at h2 ⊢
        exact h2
      · have he : Nat.beq r g = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          rw [Nat.beq_eq] at ht
          exact e ht
        have ha : labelFromGroup g L = labelFromGroup g ⟨0,0,y⟩ := by
          change Bool.rec (motive := fun _ => GroupValues) (fromGroup g y)
            (.c r a b v y) (Nat.beq r g) = fromGroup g y
          rw [he]
        rw [he, same ha]
        unfold smallLabelFast
        rw [ha]
        exact ih _ _ h3

end

end QED.FourLoop.GroupV.Path.FastB
end
