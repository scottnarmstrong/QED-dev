/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.MeanCheck

/-!
# Group IV(c): the certificates of each product

* `exists_of_isTerm`: a product is a closed loop, an open line and its end;
* `facts_of_isTerm`: the conditions on its words and lines;
* `covered_of_isTerm`: **every choice of every product has a certificate**.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

/-- A closed loop, an open line and its end. -/
def join (a b e : Term) : List (Factor Mom) × Term :=
  (a.word, ⟨a.coef * b.coef * e.coef, b.word ++ e.word, [0, 1, 2] ++ a.den ++ b.den⟩)

/-- The ends of the open line change nothing. -/
theorem ends_same : ∀ b ∈ openLines, ∀ a ∈ loops lU, ∀ e ∈ ends,
    (∀ h, rawOf (join a b e) h = rawOf (core a b) h) ∧
      (∀ i, loopPow (join a b e) i = loopPow (core a b) i) ∧ Facts (join a b e) := by
  decide +kernel

theorem exists_of_isTerm {τ : List (Factor Mom) × Term} (h : IsTerm τ) :
    ∃ b ∈ openLines, ∃ a ∈ loops lU, ∃ e ∈ ends, τ = join a b e := by
  have key {L : List Term} (hL : ∀ b ∈ L, b ∈ openLines) (hτ : τ ∈ full lU L) :
      ∃ b ∈ openLines, ∃ a ∈ loops lU, ∃ e ∈ ends, τ = join a b e := by
    simp only [full, List.mem_flatMap, List.mem_map] at hτ
    obtain ⟨a, ha, b, hb, e, he, rfl⟩ := hτ
    exact ⟨b, hL b hb, a, ha, e, he, rfl⟩
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exact key (fun b hb => by simp [openLines, hb]) h
    · exact key (fun b hb => by simp only [openLines, List.mem_append, hb, or_true, true_or]) h
  · exact key (fun b hb => by simp only [openLines, List.mem_append, hb, or_true]) h

theorem facts_of_isTerm {τ : List (Factor Mom) × Term} (h : IsTerm τ) : Facts τ := by
  obtain ⟨b, hb, a, ha, e, he, rfl⟩ := exists_of_isTerm h
  exact (ends_same b hb a ha e he).2.2

theorem okFrom_spec {n : ℕ} : ∀ {l : List Size} {h : ℕ}, okFrom n h l = true →
    ∀ (i : ℕ) (hi : i < l.length), l[i].ok (digit n (h + i)) = true
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | z :: l, h, H, 0, _ => (Bool.and_eq_true_iff.1 H).1
  | z :: l, h, H, i + 1, hi => by
    have := okFrom_spec (Bool.and_eq_true_iff.1 H).2 i (by simpa using hi)
    rw [Nat.add_assoc, Nat.add_comm 1] at this
    exact this

/-- **Every choice of every product has a certificate.** -/
theorem covered_of_isTerm {τ : List (Factor Mom) × Term} (h : IsTerm τ) :
    ∀ f ∈ families (rawOf τ) (loopPow τ), ∀ z ∈ pick f, ∃ l : Certificate, l.valid = true ∧
      ∀ (i : Fin 9) (hi : i.val < z.length), z[i.val].ok (l.expo i) = true := by
  obtain ⟨b, hb, a, ha, e, he, rfl⟩ := exists_of_isTerm h
  obtain ⟨h1, h2, -⟩ := ends_same b hb a ha e he
  rw [funext h1, funext h2]
  intro f hf z hz
  have h3 := List.all_eq_true.1 (checkLine_all b hb) a ha
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 h3 f hf) z hz
  obtain ⟨c, hc, h5⟩ := List.any_eq_true.1 h4
  have h6 := Bool.and_eq_true_iff.1 (List.all_eq_true.1 certCodes_ok c hc)
  refine ⟨decode 12 c.1, h6.1, fun i hi => ?_⟩
  rw [of_decide_eq_true h6.2 i]
  have := okFrom_spec h5 i hi
  rwa [Nat.zero_add] at this

end QED.FourLoop.LoopC

end
