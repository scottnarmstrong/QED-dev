/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyForm
public import QED.FourLoop.SetOneD.InnerForm
import QED.FourLoop.SetOneD.CopyNone
import QED.FourLoop.SetOneD.CopyOne
import QED.FourLoop.SetOneD.InnerSymmetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The loops with at most one photon with one word for each class

Words that differ by a rotation or a reflection of the loop have the same integral
(`lowerSymmetry`). The sums over the words are written with one word for each class and the number
of its words:

* `onePart_classes`: the 12 words with one photon and one mass insertion, in 6 classes;
* `nonePart_one`, `nonePart_two`: the words with one and with two mass insertions;
* `plain_turn`: the two words with one photon and no insertion that differ by a rotation;
* `loopRest_mass`, `loopRest_plain`: the integrals as integrals of `loopPart`.
-/

@[expose] public section

open MeasureTheory QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {n m : ℕ}

theorem loopRest_mass (l : List (Letter n)) (t : Fin n → ℝ) (s : ℝ) :
    loopRest (m := m) massCoeff l t s = ∫ α in posT m, loopPart l (massTable l) t s α := by
  simp only [loopRest, mass_loopPart]

theorem loopRest_plain (l : List (Letter n)) (t : Fin n → ℝ) (s : ℝ) :
    loopRest (m := m) plainCoeff l t s = ∫ α in posT m, loopPart l (plainTable l) t s α := by
  simp only [loopRest, plain_loopPart]

/-- The 12 words with one photon and one mass insertion. -/
theorem loopWords_one_one : loopWords 1 1 = ([[.leg, .mass, .light 0, .light 0],
    [.mass, .light 0, .light 0, .leg], [.leg, .light 0, .light 0, .mass],
    [.light 0, .light 0, .mass, .leg], [.leg, .light 0, .mass, .light 0],
    [.light 0, .mass, .light 0, .leg], [.light 0, .leg, .light 0, .mass],
    [.mass, .light 0, .leg, .light 0], [.light 0, .leg, .mass, .light 0],
    [.light 0, .mass, .leg, .light 0], [.mass, .leg, .light 0, .light 0],
    [.light 0, .light 0, .leg, .mass]] : List (List (Letter 1))).toFinset := by
  decide +kernel

/-- **The loops with one photon and one mass insertion**: the sum over the 12 words with one word
for each class of rotated and reflected words. -/
theorem onePart_classes {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    let e := Letter.leg (n := 1)
    let a := Letter.light (n := 1) 0
    let x := Letter.mass (n := 1)
    let L := fun w => loopRest (m := 5) massCoeff w ![b] s
    Copies.onePart b s = 1 / 12 * (2 * L [e, x, a, a] + 2 * L [e, a, a, x] + 2 * L [e, a, x, a] +
      4 * L [a, e, a, x] + L [x, e, a, a] + L [a, a, e, x]) / s := by
  intro e a x L
  have ht : ∀ i, 0 < (![b] : Fin 1 → ℝ) i := fun i => by fin_cases i; exact hb
  obtain ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, -⟩, -⟩ := lowerSymmetry
  have k1 : L [x, a, a, e] = L [e, x, a, a] := h1.rest ht s
  have k2 : L [a, a, x, e] = L [e, a, a, x] := h2.rest ht s
  have k3 : L [a, x, a, e] = L [e, a, x, a] := h3.rest ht s
  have k4 : L [x, a, e, a] = L [a, e, a, x] := h4.rest ht s
  have k5 : L [a, e, x, a] = L [a, e, a, x] := h5.rest ht s
  have k6 : L [a, x, e, a] = L [a, e, a, x] := h6.rest ht s
  have key : ∑ l ∈ loopWords 1 1, L l = 2 * L [e, x, a, a] + 2 * L [e, a, a, x] +
      2 * L [e, a, x, a] + 4 * L [a, e, a, x] + L [x, e, a, a] + L [a, a, e, x] := by
    rw [loopWords_one_one, List.sum_toFinset _ (by decide +kernel)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination k1 + k2 + k3 + k4 + k5 + k6
  rw [Copies.onePart, integral_const_mul,
    integral_finsetSum _ fun l hl => Copies.word_integrable hl hb hs]
  rw [← key]
  rfl

/-- **The loops with one mass insertion and no photon.** -/
theorem nonePart_one {s : ℝ} (hs : 0 < s) :
    let e := Letter.leg (n := 0)
    let x := Letter.mass (n := 0)
    Copies.nonePart 1 s = -1 / 3 * (2 * loopRest (m := 3) massCoeff [e, x] ![] s) / s := by
  intro e x
  obtain ⟨-, -, ⟨_, h⟩⟩ := lowerSymmetry
  have k := h.rest (t := ![]) (fun i => i.elim0) s
  have hw : loopWords 0 1 = ([[e, x], [x, e]] : List (List (Letter 0))).toFinset := by
    decide +kernel
  have hv : ([[e, x], [x, e]] : List (List (Letter 0))).Nodup := by decide +kernel
  have key : ∑ l ∈ loopWords 0 1, loopRest (m := 3) massCoeff l ![] s =
      2 * loopRest (m := 3) massCoeff [e, x] ![] s := by
    rw [hw, List.sum_toFinset _ hv]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [k]
    ring
  rw [Copies.nonePart, integral_const_mul,
    integral_finsetSum _ fun l hl => Copies.noneRest_integrable 1 (.inl rfl) l hl s hs.le]
  rw [← key, pow_one]
  rfl

/-- **The loops with two mass insertions and no photon.** -/
theorem nonePart_two {s : ℝ} (hs : 0 < s) :
    let e := Letter.leg (n := 0)
    let x := Letter.mass (n := 0)
    let M := fun w => loopRest (m := 4) massCoeff w ![] s
    Copies.nonePart 2 s = 1 / 3 * (2 * M [e, x, x] + M [x, e, x]) / s := by
  intro e x M
  obtain ⟨-, ⟨_, h⟩, -⟩ := lowerSymmetry
  have k : M [x, x, e] = M [e, x, x] := h.rest (t := ![]) (fun i => i.elim0) s
  have hw : loopWords 0 2 =
      ([[e, x, x], [x, e, x], [x, x, e]] : List (List (Letter 0))).toFinset := by
    decide +kernel
  have hv : ([[e, x, x], [x, e, x], [x, x, e]] : List (List (Letter 0))).Nodup := by
    decide +kernel
  have key : ∑ l ∈ loopWords 0 2, M l = 2 * M [e, x, x] + M [x, e, x] := by
    rw [hw, List.sum_toFinset _ hv]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [k]
    ring
  rw [Copies.nonePart, integral_const_mul,
    integral_finsetSum _ fun l hl => Copies.noneRest_integrable 2 (.inr rfl) l hl s hs.le]
  rw [← key, neg_one_sq]
  rfl

/-- The two words with one photon and no mass insertion that differ by a rotation. -/
theorem plain_turn {b : ℝ} (hb : 0 < b) (s : ℝ) :
    let e := Letter.leg (n := 1)
    let a := Letter.light (n := 1) 0
    loopRest (m := 4) plainCoeff [a, a, e] ![b] s =
      loopRest (m := 4) plainCoeff [e, a, a] ![b] s := by
  intro e a
  obtain ⟨⟨-, -, -, -, -, -, ⟨_, h⟩⟩, -⟩ := lowerSymmetry
  exact h.rest (fun i => by fin_cases i; exact hb) s

end

end QED.FourLoop.QuenchedLoop.Electron
end
