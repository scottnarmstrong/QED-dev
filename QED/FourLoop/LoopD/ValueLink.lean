/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Group IV(d): the convergent products and the eighteen diagrams

The values of the convergent products are those of the eighteen diagrams, if two identities hold:

* `WardAt`: the closed loop with two factors of photon momenta has the value of the closed loop
  with four plain vertices, in the sum over the three orders;
* `RotationAt`: the sum over the spatial insertions, closed with the same matrix, has `d - 1` times
  the value of the open line closed with the external momentum.

This file states them and proves the consequence `subAt_eq_bareU`. It does not prove the two
identities.
-/

@[expose] public section

open QED.DimReg.FormalTrace
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopC (Mom Term numer)

namespace QED.FourLoop.LoopD

variable {F : Fin 3} {d : ℝ}

/-- An open line with the photons and the closed loop with four plain vertices. -/
def ringTerm (F : Fin 3) (b : Term) : List (Factor Mom) × Term :=
  (loopWord F, ⟨b.coef, b.word, [0, 1, 2, 3, 8, 9, 10, 7] ++ b.den⟩)

/-- The value of the photons, the closed loop with four plain vertices and a list of open lines. -/
noncomputable def plainL (F : Fin 3) (d : ℝ) (L : List Term) : ℂ :=
  ((L.map (ringTerm F)).map (valueU F d)).sum

/-- The value of a list of diagrams. -/
noncomputable def wordsL (F : Fin 3) (d : ℝ) (L : List (List (Factor Mom))) : ℂ :=
  (L.map fun w => valueU F d (plainTerm F w)).sum

/-- **The two factors of photon momenta**, in the sum over the orders. -/
def WardAt (d : ℝ) (L : List Term) : Prop := ∑ F, valL F d L = ∑ F, plainL F d L

/-- **The spatial insertions and the external momentum**, in the sum over the orders. -/
def RotationAt (d : ℝ) : Prop :=
  ∑ F, wordsL F d wordsE = ((d - 1 : ℝ) : ℂ) * ∑ F, plainL F d [lineS]

/-- The value depends on the lines only through their powers. -/
theorem valueU_perm {l w : List (Factor Mom)} {n : ℤ} {s t : List ℕ} (h : s.Perm t) :
    valueU F d (l, ⟨n, w, s⟩) = valueU F d (l, ⟨n, w, t⟩) := by
  have e : powersU (l, ⟨n, w, s⟩) = powersU (l, ⟨n, w, t⟩) := funext fun i => h.count_eq _
  rw [valueU, valueU, e]
  rfl

/-- The electron lines of a word. -/
def electrons (w : List (Factor Mom)) : List ℕ := List.replicate (powers w 4) 4 ++
  List.replicate (powers w 5) 5 ++ List.replicate (powers w 6) 6

/-- The lines of the terms are those of their words. -/
def Match (L : List Term) : Prop := ∀ b ∈ L, b.coef = 1 ∧ b.den.Perm (electrons b.word)

theorem plainL_eq {L : List Term} (h : Match L) :
    plainL F d L = wordsL F d (L.map fun b => b.word) := by
  rw [plainL, wordsL, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  obtain ⟨h1, h2⟩ := h b hb
  change valueU F d (loopWord F, ⟨b.coef, b.word, _⟩) = valueU F d (loopWord F, ⟨1, b.word, _⟩)
  rw [h1]
  refine valueU_perm ?_
  simpa only [List.append_assoc, electrons] using h2.append_left [0, 1, 2, 3, 8, 9, 10, 7]

theorem match_lineP : Match lineP := by unfold Match; decide +kernel

theorem match_lineM : Match lineM := by unfold Match; decide +kernel

theorem words_lineP : lineP.map (fun b => b.word) = wordsP := rfl

theorem words_lineM : lineM.map (fun b => b.word) = wordsM := rfl

/-- **The convergent products have the values of the eighteen diagrams**, if the two identities
hold. -/
theorem subAt_eq_bareU (hd : Irr d) (h1 : 1 < d) (wP : WardAt d lineP) (wS : WardAt d [lineS])
    (wM : WardAt d lineM) (r : RotationAt d) : subAt d = bareU d := by
  have eP : ∑ F, valL F d lineP = ∑ F, wordsL F d wordsP := wP.trans
    (Finset.sum_congr rfl fun F _ => by rw [plainL_eq match_lineP, words_lineP])
  have eM : ∑ F, valL F d lineM = ∑ F, wordsL F d wordsM := wM.trans
    (Finset.sum_congr rfl fun F _ => by rw [plainL_eq match_lineM, words_lineM])
  have e : bareU d = ∑ F, -(1 / 256) * (2 * ((1 / 4) * wordsL F d wordsP -
    ((1 / (4 * (d - 1)) : ℝ) : ℂ) * wordsL F d wordsE -
    ((1 / (2 * (d - 1) * (d - 2)) : ℝ) : ℂ) * wordsL F d wordsM)) := rfl
  have h2 : ((d - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 h1).ne'
  have h3 : ((1 / (4 * (d - 1)) : ℝ) : ℂ) * ((d - 1 : ℝ) : ℂ) = 1 / 4 := by
    push_cast at h2 ⊢
    field_simp
  rw [WardAt] at wS
  rw [RotationAt] at r
  rw [subAt_eq_line hd (by linarith), e]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [eP, eM, wS, r, ← mul_assoc _ ((d - 1 : ℝ) : ℂ), h3, pairWeight, Complex.ofReal_neg]
  ring

end QED.FourLoop.LoopD

end
