/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronFrame

/-!
# Symmetries of the words with two photons: the statements

A word with two photons is a closed electron loop with six vertices: one external vertex, which is
not in the list, and the five letters. A `Move` is any combination of three operations: exchange of
the two photons, exchange of the two external vertices (a rotation of the loop), and reversal of the
loop. Each word belongs to one of 8 classes.

* `SameWord w l σ τ`: the density of `l` is that of `w` with the parameters of the electron lines
  permuted by `σ` and those of the photons by `τ`. This is stated for `wordRate` and `wordCoeff`,
  so it holds for `wordDensity`, `wordSlope` and `wordRest`.
* `MoveStatement`, `ClassStatement`: moves give the same density; every word is a move of one of
  the 8 words `classWords`.
* `TransferStatement`: integrals and integrable majorants over all parameters are carried from one
  word to the other.

The three statements are proved in ElectronMoves.lean, as `moveStatement`, `classStatement` and
`transferStatement`. They do not contain subtraction terms of inner loops.
-/

@[expose] public section

open MeasureTheory Set
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Moves -/

/-- The word that begins at the other external vertex: the letters after `leg`, then `leg`, then the
letters before it. -/
def turnWord (l : List (Letter 2)) : List (Letter 2) :=
  l.drop (l.idxOf .leg + 1) ++ .leg :: l.take (l.idxOf .leg)

/-- The line of `l` that is the line `i` of `turnWord l`. -/
def turnLine (l : List (Letter 2)) : Equiv.Perm (Fin 6) :=
  Equiv.addRight (Fin.ofNat 6 (l.idxOf .leg + 1))

/-- The word with the two photons exchanged. -/
def swapWord (l : List (Letter 2)) : List (Letter 2) :=
  l.map fun | .leg => .leg | .light i => .light i.rev | .mass => .mass

/-- Exchange of the photons, then exchange of the external vertices, then reversal of the loop, each
if the entry is `true`. -/
structure Move where
  swap : Bool
  turn : Bool
  back : Bool
  deriving DecidableEq, Fintype

namespace Move

variable (g : Move) (w : List (Letter 2))

/-- The word after the move. -/
def word : List (Letter 2) :=
  let a := if g.swap then swapWord w else w
  let b := if g.turn then turnWord a else a
  if g.back then b.reverse else b

/-- The line of `w` that is the line `i` of `g.word w`. -/
def line : Equiv.Perm (Fin 6) :=
  (if g.back then Fin.revPerm else 1).trans (if g.turn then turnLine w else 1)

/-- The photon of `w` that is the photon `j` of `g.word w`. -/
def photon : Equiv.Perm (Fin 2) := if g.swap then Fin.revPerm else 1

end Move

/-! ### Equal densities -/

/-- **The word `l` has the density of the word `w`** with permuted parameters: the line `i` of `l`
is the line `σ i` of `w`, and the photon `j` of `l` is the photon `τ j` of `w`. -/
structure SameWord (w l : List (Letter 2)) (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 2)) :
    Prop where
  rate : ∀ (t : Fin 2 → ℝ) (α : Fin 6 → ℝ), (∀ i, 0 < t i) → α ∈ posT 6 →
    wordRate l (t ∘ τ) (α ∘ σ) = wordRate w t α
  coeff : ∀ (t : Fin 2 → ℝ) (α : Fin 6 → ℝ), (∀ i, 0 < t i) → α ∈ posT 6 → ∀ k,
    wordCoeff l (t ∘ τ) (α ∘ σ) k = wordCoeff w t α k

/-- **Every move gives the same density**, as a statement. It is proved as `moveStatement` in
ElectronMoves.lean. -/
def MoveStatement : Prop :=
  ∀ w ∈ loopWords 2 0, ∀ g : Move, g.word w ∈ loopWords 2 0 ∧
    SameWord w (g.word w) (g.line w) g.photon

/-- One word of each class: `001122`, `001212`, `001221`, `010122`, `010212`, `011022`, `012012`
and `012021`. Here `0` is an external vertex and the first of them is not in the list. -/
def classWords : List (List (Letter 2)) :=
  let a := Letter.light 0
  let b := Letter.light 1
  [[.leg, a, a, b, b], [.leg, a, b, a, b], [.leg, a, b, b, a], [a, .leg, a, b, b],
    [a, .leg, b, a, b], [a, a, .leg, b, b], [a, b, .leg, a, b], [a, b, .leg, b, a]]

/-- **Every word is a move of one of the 8 words**, as a statement. It is proved as `classStatement`
in ElectronMoves.lean. -/
def ClassStatement : Prop :=
  (∀ w ∈ classWords, w ∈ loopWords 2 0) ∧ ∀ l ∈ loopWords 2 0, ∃ w ∈ classWords, ∃ g : Move,
    l = g.word w

/-! ### Transfer -/

/-- The permutation of all parameters. -/
def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 2))
    (p : (ℝ × ℝ) × (Fin n → ℝ)) : (ℝ × ℝ) × (Fin n → ℝ) :=
  ((![p.1.1, p.1.2] (τ 0), ![p.1.1, p.1.2] (τ 1)), p.2 ∘ σ)

/-- **Transfer of integrals and majorants**, as a statement: the permutation of the parameters
preserves the measure on all parameters. If `F' s` is `F s` with permuted parameters, then the
integrals agree, and a majorant `G` of `F` gives the majorant `G'` of `F'`, with the same constants
and the same integral. It is proved as `transferStatement` in ElectronMoves.lean. -/
def TransferStatement : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 2)),
    MeasurePreserving (relabel σ τ) (volume.restrict (allParams n))
      (volume.restrict (allParams n)) ∧
    ∀ F F' : ℝ → (ℝ × ℝ) × (Fin n → ℝ) → ℝ,
      (∀ s, 0 < s → ∀ p ∈ allParams n, F' s (relabel σ τ p) = F s p) →
      (∀ s, 0 < s → (IntegrableOn (F' s) (allParams n) ↔ IntegrableOn (F s) (allParams n)) ∧
        ∫ p in allParams n, F' s p = ∫ p in allParams n, F s p) ∧
      ∀ (G : (ℝ × ℝ) × (Fin n → ℝ) → ℝ) (C r : ℝ), IntegrableOn G (allParams n) →
        (∀ᵐ p ∂volume.restrict (allParams n), ∀ s, 0 < s → |F s p| ≤ C * (1 + s) ^ r * G p) →
        let G' := G ∘ relabel σ.symm τ.symm
        IntegrableOn G' (allParams n) ∧
          ∫ p in allParams n, G' p = ∫ p in allParams n, G p ∧
          ∀ᵐ p ∂volume.restrict (allParams n), ∀ s, 0 < s → |F' s p| ≤ C * (1 + s) ^ r * G' p

end

end QED.FourLoop.QuenchedLoop.Electron
end
