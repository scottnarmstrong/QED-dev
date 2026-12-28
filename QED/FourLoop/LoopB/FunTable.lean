/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.BoundFrac
public import QED.FourLoop.LoopB.LabelTable

/-!
# Tables of functions with their bounds and their decay

An entry `(κ, (B, pw), (p, q))` says that the function of the label `κ` is at most `B x ^ (-pw)` for
`x ≥ 1`, and at most `C x ^ (-(p / q))` with some constant `C`.

* `DecayFor.of_test`: an exponent from the test of one certificate;
* `Funs`: all entries of a table are proved; `Funs.cons`, `Funs.append`;
* `boundsOf`, `Funs.boundFor`: the table of the bounds, and **the bound of the function `i`**;
* `decaysOf`, `Funs.decayFor`: the table of the exponents, and **the decay of the function `i`**.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumberB

open QED.DimReg.GaussCert (PowerCert)
open QED.FourLoop.LoopB.Families (certOk)

/-- **An exponent from one certificate** without an explicit constant. -/
theorem DecayFor.of_test {κ p q : ℕ} (e : PowerCert)
    (h : (certOk e && decaysIn [e] [(κ, p, q)]) = true) : DecayFor κ ((p : ℝ) / q) := by
  rw [Bool.and_eq_true] at h
  exact (Decays.of_list (l := [e]) (by rw [List.all_cons, h.1]; rfl) h.2 _
    List.mem_cons_self).decayFor

/-- All bounds and exponents of a table are proved. -/
def Funs (T : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)) : Prop :=
  ∀ u ∈ T, BoundFor u.1 (u.2.1.1 : ℝ) u.2.1.2 ∧ DecayFor u.1 (u.2.2.1 / u.2.2.2)

/-- The table of the bounds. -/
def boundsOf (T : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := T.map fun u => (u.1, u.2.1)

/-- The table of the exponents. -/
def decaysOf (T : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) := T.map fun u => (u.1, u.2.2)

variable {T T' : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)}

theorem Funs.nil : Funs [] := fun _ h => absurd h List.not_mem_nil

theorem Funs.cons {κ B pw p q : ℕ} (h : BoundFor κ B pw ∧ DecayFor κ ((p : ℝ) / q)) (hT : Funs T) :
    Funs ((κ, (B, pw), (p, q)) :: T) := List.forall_mem_cons.2 ⟨h, hT⟩

theorem Funs.append (h : Funs T) (h' : Funs T') : Funs (T ++ T') :=
  List.forall_mem_append.2 ⟨h, h'⟩

/-- **The bound of the function `i`**, in the form that the row needs. -/
theorem Funs.boundFor (h : Funs T) {i : ℕ} (hi : i < (boundsOf T).length) :
    BoundFor (labelAt (boundsOf T) i) (lookB (boundsOf T) (labelAt (boundsOf T) i))
      (lookPw (boundsOf T) (labelAt (boundsOf T) i)) := by
  have h1 : labelAt (boundsOf T) i = (boundsOf T)[i].1 := by
    simp [labelAt, List.getD_eq_getElem?_getD, hi]
  obtain ⟨v, hv, h2⟩ := List.mem_map.1
    (look_mem (κ := labelAt (boundsOf T) i) ⟨(boundsOf T)[i], List.getElem_mem hi, h1.symm⟩)
  have h3 : v.1 = labelAt (boundsOf T) i := congrArg Prod.fst h2
  have h4 : v.2.1 = look (labelAt (boundsOf T) i) (boundsOf T) := congrArg Prod.snd h2
  rw [lookB, Rat.cast_natCast, lookPw, ← h4, ← h3]
  exact (h v hv).1

/-- **The decay of the function `i`**, for a table in the order of the labels. -/
theorem Funs.decayFor (h : Funs T) {l : List ℕ} (hl : (decaysOf T).map Prod.fst = l) {i : ℕ}
    (hi : i < l.length) : DecayFor (nth l i)
      ((Passage.Leg.Stored.decOf ((decaysOf T).map Prod.snd) i 0).1 /
        (Passage.Leg.Stored.decOf ((decaysOf T).map Prod.snd) i 0).2) := by
  subst hl
  have h1 : i < (decaysOf T).length := by simpa using hi
  obtain ⟨v, hv, h2⟩ := List.mem_map.1 (List.getElem_mem h1)
  rw [Passage.Leg.Stored.decOf, at'_map _ h1, nth, List.getD_eq_getElem _ _ hi, List.getElem_map,
    ← h2]
  exact (h v hv).2

end QED.FourLoop.LoopB.NumberB

end
