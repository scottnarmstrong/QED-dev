/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceMass
public import QED.FourLoop.LoopB.LinkWords

/-!
# The trace of a word with a doubled propagator

`wordTrace_double`: the trace of a word in which one propagator is doubled, as a combination of the
trace of the word itself and of the trace of the word without this propagator.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.LoopB.Link

open QED.DimReg.FormalTrace

theorem double_eq {c : ℕ} {l : List (Factor Mom)} (hc : c < propCount (fun _ => true) l) :
    ∃ a b, l = a ++ .prop (propMom c l) :: b ∧ cutProp c l = a ++ b ∧
      double c l = a ++ .prop (propMom c l) :: .prop (propMom c l) :: b := by
  induction l generalizing c with
  | nil => exact absurd hc (Nat.not_lt_zero c)
  | cons z l ih =>
    rcases z with z | v
    · obtain ⟨a, b, h1, h2, h3⟩ := ih (c := c) hc
      exact ⟨.site z :: a, b, congrArg _ h1, congrArg _ h2, congrArg _ h3⟩
    · rcases c with _ | c
      · exact ⟨[], l, rfl, rfl, rfl⟩
      · obtain ⟨a, b, h1, h2, h3⟩ := ih (c := c) (by
          simp only [propCount, ite_true] at hc
          omega)
        exact ⟨.prop v :: a, b, congrArg _ h1, congrArg _ h2, congrArg _ h3⟩

/-- **The trace of a word with a doubled propagator.** -/
theorem wordTrace_double {R : Type*} [CommRing R] (d M : R) {B : Mom → Mom → R}
    (hB : ∀ v w, B v w = B w v) {l : List (Factor Mom)}
    (hl : ∀ q, countF q l = 0 ∨ countF q l = 2) {c : ℕ}
    (hc : c < propCount (fun _ => true) l) :
    wordTrace d B M (double c l) = 2 * M * wordTrace d B M l -
      (B (propMom c l) (propMom c l) + M ^ 2) * wordTrace d B M (cutProp c l) := by
  obtain ⟨a, b, h1, h2, h3⟩ := double_eq hc
  rw [h3, h2, wordTrace_repeat d M hB, ← h1]
  intro q
  have h := hl q
  rw [h1, countF, List.countP_append, List.countP_cons] at h
  rw [countF, List.countP_append]
  simpa using h

end QED.FourLoop.LoopB.Link

end
