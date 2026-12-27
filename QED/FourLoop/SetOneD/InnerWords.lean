/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceMassForm
public import QED.FourLoop.SetOneD.ElectronZero

/-!
# The loops that remain after the integration of an inner loop

The subtraction terms of the loops with two photons lead to the loops with one mass insertion for
each inner loop, and to the loops with fewer photons and no insertion. The former have the tables
`massTable`; `plainData` contains the tables of the latter. The latter cancel in the sum, so nothing
is claimed here about their traces.

* `plainCoeff`: the coefficients of the words without insertion, as `massCoeff`;
* `loopRest`: the part of second order in the squared external momentum, integrated over the lines;
* `LowerSymmetry`: words that differ by a rotation or a reflection of the loop have the same
  integral. It is proved in `QED.FourLoop.SetOneD.InnerSymmetry`.
-/

@[expose] public section

open MeasureTheory QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {n m : ℕ}

/-- The coefficients of the words without mass insertion, for the products in `matchingsBelow`. The
code of a word is `massCode` of its letters. -/
def plainData : List (List ℕ × List ℤ) := [
  ([0, 1, 1], [16, 8, -4, 8, 8, -16, 8, 4, -4, 4]),
  ([1, 0, 1], [-8, -4, -4, -4, -4, -4, -4, 0, -8, 0]),
  ([1, 1, 0], [16, 8, -16, 8, 8, -4, 8, 4, -4, 4]),
  ([0], [4, 2])]

/-- The coefficients and the products of a word without mass insertion. -/
def plainTable (l : List (Letter n)) : List (ℤ × List (Fin 9 × Fin 9)) :=
  ((plainData.lookup (l.map massCode)).getD []).zip (matchingsBelow (l.length + 1))

/-- The coefficients in the squared external momentum of a word without mass insertion, without the
exponential of the external momentum. -/
def plainCoeff (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) (k : Fin 4) : ℝ :=
  let β := massParam t α
  (gU (massRow l) β)⁻¹ ^ 2 * Real.exp (-∑ i, α i) * ((plainTable l).map fun r =>
    (r.1 : ℝ) * pairCoeff (cov (massRow l) β) (mean (massRow l) (massExt l) β) r.2 k).sum

/-- The loop of the word `l` with the coefficients `C`, without its terms of order zero and one in
the squared external momentum `s`, integrated over the parameters of its lines. -/
def loopRest (C : List (Letter n) → (Fin n → ℝ) → (Fin m → ℝ) → Fin 4 → ℝ) (l : List (Letter n))
    (t : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∫ α in posT m, expRest (massRate l t α) (C l t α) s

/-- The words `w` and `l` with the coefficients `C` agree after a permutation of the lines. -/
def SameLoop (C : List (Letter n) → (Fin n → ℝ) → (Fin m → ℝ) → Fin 4 → ℝ)
    (w l : List (Letter n)) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ (t : Fin n → ℝ) (α : Fin m → ℝ), (∀ i, 0 < t i) → α ∈ posT m →
    massRate l t (α ∘ σ) = massRate w t α ∧ ∀ k, C l t (α ∘ σ) k = C w t α k

/-- The integrals of equal loops are equal. -/
theorem SameLoop.rest {C : List (Letter n) → (Fin n → ℝ) → (Fin m → ℝ) → Fin 4 → ℝ}
    {w l : List (Letter n)} {σ : Equiv.Perm (Fin m)} (h : SameLoop C w l σ) {t : Fin n → ℝ}
    (ht : ∀ i, 0 < t i) (s : ℝ) : loopRest C l t s = loopRest C w t s := by
  have hp : MeasurePreserving (fun α : Fin m → ℝ => α ∘ σ) volume volume :=
    volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ) (.id volume)
  have he : MeasurableEmbedding (fun α : Fin m → ℝ => α ∘ σ) :=
    (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)).measurableEmbedding
  have hs : (fun α : Fin m → ℝ => α ∘ σ) ⁻¹' posT m = posT m :=
    Set.ext fun α => ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  unfold loopRest
  rw [← hp.setIntegral_preimage_emb he, hs]
  refine setIntegral_congr_fun (ChainProof.SetEThree.measurableSet_posT m) fun α hα => ?_
  have hc : C l t (α ∘ σ) = C w t α := funext (h t α ht hα).2
  simp only [(h t α ht hα).1, hc]

/-- **Rotated and reflected loops are equal**, as a statement, as far as it is needed for the
subtraction terms of the loops with two photons: `e` is the external vertex, `a` the photon and `x`
the mass insertion; the first external vertex is not in the list. The line `i` of the second word is
the line `σ i` of the first. It is proved as `lowerSymmetry` in InnerSymmetry.lean. -/
def LowerSymmetry : Prop :=
  (let e := Letter.leg (n := 1)
   let a := Letter.light (n := 1) 0
   let x := Letter.mass (n := 1)
   (∃ σ, SameLoop (m := 5) massCoeff [e, x, a, a] [x, a, a, e] σ) ∧
   (∃ σ, SameLoop (m := 5) massCoeff [e, a, a, x] [a, a, x, e] σ) ∧
   (∃ σ, SameLoop (m := 5) massCoeff [e, a, x, a] [a, x, a, e] σ) ∧
   (∃ σ, SameLoop (m := 5) massCoeff [a, e, a, x] [x, a, e, a] σ) ∧
   (∃ σ, SameLoop (m := 5) massCoeff [a, e, a, x] [a, e, x, a] σ) ∧
   (∃ σ, SameLoop (m := 5) massCoeff [a, e, a, x] [a, x, e, a] σ) ∧
   (∃ σ, SameLoop (m := 4) plainCoeff [e, a, a] [a, a, e] σ)) ∧
  let e := Letter.leg (n := 0)
  let x := Letter.mass (n := 0)
  (∃ σ, SameLoop (m := 4) massCoeff [e, x, x] [x, x, e] σ) ∧
  ∃ σ, SameLoop (m := 3) massCoeff [e, x] [x, e] σ

end

end QED.FourLoop.QuenchedLoop.Electron
end
