/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronSum
public import QED.FourLoop.SetOneD.InnerForm
public import QED.FourLoop.SetOneD.InnerRatio

/-!
# The subtraction terms of the eight tables

`subTerms i` is the list of the subtraction terms of the table `classTable i`, in the order of the
table. Each is a sum of weights, functions of the photon parameters `a`, `b` and of the lines of the
inner loops, times loops in the remaining lines, times the exponential of minus the parameters of
the photons in the inner loops.

`TermForm S k T` says that term `k` of the table `S` is `T`. `TermForms` says this for all 33
subtraction terms; it is a statement, proved as `termForms` (InnerTermForms.lean).
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### The weights of inner loops with two photons -/

/-- The part of the weight of a self-energy with crossed photons that is a derivative of the
remaining loop. -/
def crossedWave (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -4 * (6 * x 0 * x 1 * x 2 + (a + b) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) +
    a ^ 2 * (x 1 + x 2) + b ^ 2 * (x 0 + x 1) + a * b * (x 0 + x 2 - 4 * x 1) +
    a * b * (a + b)) / crossedDet a b x ^ 4

/-- The part of the weight of a self-energy with nested photons that is a derivative of the
remaining loop. -/
def nestedWave (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  12 * a * b * (b + x 1) / nestedDet a b x ^ 4

/-- The weight of a self-energy with the photon `a` around a self-energy with the photon `b`, from
the subtraction of the latter, in front of the mass insertion: `w` is the sum of the outer lines,
`y` the inner line. -/
def innerMark (a b w y : ℝ) : ℝ :=
  -32 * y / ((b + y) ^ 3 * (a + w) ^ 3) - 12 * a * b / ((b + y) ^ 3 * (a + w) ^ 4)

/-- The part of the same weight that is a derivative of the remaining loop. -/
def innerWave (a b w y : ℝ) : ℝ := -12 * a * b / ((b + y) ^ 3 * (a + w) ^ 4)

/-- The weight of a vertex on an end line of a self-energy with crossed photons. The line with the
vertex is `x 0`, the sum of its two parts. -/
def endVertex (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -4 * (4 * x 1 * x 2 + x 0 * x 2 + x 0 * x 1 + 4 * b * x 1 + b * x 0 + a * x 2 + a * x 1 +
    a * b) / crossedDet a b x ^ 4

/-- The weight of a vertex on the middle line of a self-energy with crossed photons. -/
def midVertex (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  8 * (2 * x 1 * (a + b + x 0 + x 2) - (a + x 0) * (b + x 2)) / crossedDet a b x ^ 4

/-- The weight of a vertex on an outer line of a self-energy with nested photons: `w` is the sum of
the outer lines, `y` the inner line. -/
def outerVertex (a b w y : ℝ) : ℝ :=
  12 * b * (b + y) / ((a + w + y) * (b + y) - y ^ 2) ^ 4

/-- The weight of a vertex on the inner line of a self-energy with nested photons. -/
def innerVertex (a b w y : ℝ) : ℝ :=
  -4 * (w * y + b * w + b * y + 6 * b ^ 2 + a * y + a * b) / ((a + w + y) * (b + y) - y ^ 2) ^ 4

/-- The weight of a vertex on an outer line of a self-energy with nested photons, from the
subtraction of the inner self-energy. -/
def selfVertex (a b w y : ℝ) : ℝ := -12 * b / ((b + y) ^ 3 * (a + w) ^ 4)

/-! ### Loops with weights -/

/-- The loop with the rows of a word and any products of scalar products, at given parameters of the
photons and the lines. -/
structure Loop where
  {n m : ℕ}
  word : List (Letter n)
  table : Pairs
  photon : Fin n → ℝ
  line : Fin m → ℝ

/-- The loop of a word with mass insertions. -/
abbrev massLoop {n m : ℕ} (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) : Loop :=
  ⟨l, massTable l, t, α⟩

/-- The loop of a word without mass insertion. -/
abbrev plainLoop {n m : ℕ} (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) : Loop :=
  ⟨l, plainTable l, t, α⟩

/-- The derivative of a loop in the parameter of the line `j`. -/
abbrev cutLoop (j : Fin 9) (W : Loop) : Loop := { W with table := cutTable j W.table }

/-- The loop without its terms of order zero and one in the squared external momentum `s`. -/
def Loop.part (W : Loop) (s : ℝ) : ℝ := loopPart W.word W.table W.photon s W.line

/-- Eight times the second derivative of the loop in the squared external momentum `z`. -/
def Loop.second (W : Loop) (z : ℝ) : ℝ := Real.exp (-∑ i, W.line i) *
  (8 * iteratedDeriv 2 (expCurve (massRate W.word W.photon W.line)
    (pairsCoeff W.word W.table W.photon W.line)) z)

/-- A subtraction term: the sum of the parameters of the photons in the inner loops, and the weights
with their loops, as functions of the photon parameters and of the six electron lines. -/
structure Term where
  inside : ℝ → ℝ → ℝ
  loops : ℝ → ℝ → (Fin 6 → ℝ) → List (ℝ × Loop)

/-- The sum over the loops of a subtraction term, with the values `F` of the loops. -/
def Term.sum (T : Term) (F : Loop → ℝ) (p : (ℝ × ℝ) × (Fin 6 → ℝ)) : ℝ :=
  Real.exp (-T.inside p.1.1 p.1.2) * ((T.loops p.1.1 p.1.2 p.2).map fun W => W.1 * F W.2).sum

/-- **Term `k` of the table `S` is `T`**: at electron mass one, for all parameters, and with 8 times
the second derivative in the squared external momentum `y ^ 2` on the right. -/
def TermForm (S : Data) (k : ℕ) (T : Term) : Prop :=
  ∀ p ∈ allParams 6, ∀ y : ℝ, 0 < y →
    ((only S k).dens 4 (nine p y)).re = T.sum (fun W => W.second (y ^ 2)) p

/-! ### The 33 terms -/

section Terms

local notation "e" => Letter.leg
local notation "a'" => Letter.light 0
local notation "x" => Letter.mass

/-- The subtraction terms of the class `001122`. -/
def sub001122 : List Term := [
  ⟨fun a _ => a, fun a b α => [
    (markWeight a (α 2),
      massLoop [e, x, a', a'] ![b] ![α 0, α 1, α 3, α 4, α 5]),
    (waveWeight a (α 2),
      cutLoop 1 (plainLoop [e, a', a'] ![b] ![α 0, α 1 + α 3, α 4, α 5]))]⟩,
  ⟨fun _ b => b, fun a b α => [
    (markWeight b (α 4),
      massLoop [e, a', a', x] ![a] ![α 0, α 1, α 2, α 3, α 5]),
    (waveWeight b (α 4),
      cutLoop 3 (plainLoop [e, a', a'] ![a] ![α 0, α 1, α 2, α 3 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (markWeight a (α 2) * markWeight b (α 4),
      massLoop [e, x, x] ![] ![α 0, α 1, α 3, α 5]),
    (markWeight a (α 2) * waveWeight b (α 4),
      cutLoop 2 (massLoop [e, x] ![] ![α 0, α 1, α 3 + α 5])),
    (waveWeight a (α 2) * markWeight b (α 4),
      cutLoop 1 (massLoop [e, x] ![] ![α 0, α 1 + α 3, α 5])),
    (waveWeight a (α 2) * waveWeight b (α 4),
      cutLoop 1 (cutLoop 1 (plainLoop [e] ![] ![α 0, α 1 + α 3 + α 5])))]⟩]

/-- The subtraction terms of the class `001212`. -/
def sub001212 : List Term := [
  ⟨fun a _ => a, fun a b α => [
    (vertexWeight a (α 2 + α 3),
      plainLoop [e, a', a'] ![b] ![α 0, α 1, α 4, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (crossedWeight a b ![α 2, α 3, α 4],
      massLoop [e, x] ![] ![α 0, α 1, α 5]),
    (crossedWave a b ![α 2, α 3, α 4],
      cutLoop 1 (plainLoop [e] ![] ![α 0, α 1 + α 5]))]⟩,
  ⟨fun _ b => b, fun a b α => [
    (vertexWeight b (α 3 + α 4),
      plainLoop [e, a', a'] ![a] ![α 0, α 1, α 2, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight a (α 2 + α 3) * markWeight b (α 4),
      massLoop [e, x] ![] ![α 0, α 1, α 5]),
    (vertexWeight a (α 2 + α 3) * waveWeight b (α 4),
      cutLoop 1 (plainLoop [e] ![] ![α 0, α 1 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight b (α 3 + α 4) * markWeight a (α 2),
      massLoop [e, x] ![] ![α 0, α 1, α 5]),
    (vertexWeight b (α 3 + α 4) * waveWeight a (α 2),
      cutLoop 1 (plainLoop [e] ![] ![α 0, α 1 + α 5]))]⟩]

/-- The subtraction terms of the class `001221`. -/
def sub001221 : List Term := [
  ⟨fun a b => a + b, fun a b α => [
    (nestedWeight a b ![α 2, α 3, α 4],
      massLoop [e, x] ![] ![α 0, α 1, α 5]),
    (nestedWave a b ![α 2, α 3, α 4],
      cutLoop 1 (plainLoop [e] ![] ![α 0, α 1 + α 5]))]⟩,
  ⟨fun _ b => b, fun a b α => [
    (markWeight b (α 3),
      massLoop [e, a', x, a'] ![a] ![α 0, α 1, α 2, α 4, α 5]),
    (waveWeight b (α 3),
      cutLoop 2 (plainLoop [e, a', a'] ![a] ![α 0, α 1, α 2 + α 4, α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (innerMark a b (α 2 + α 4) (α 3),
      massLoop [e, x] ![] ![α 0, α 1, α 5]),
    (innerWave a b (α 2 + α 4) (α 3),
      cutLoop 1 (plainLoop [e] ![] ![α 0, α 1 + α 5]))]⟩]

/-- The subtraction terms of the class `010122`. -/
def sub010122 : List Term := [
  ⟨fun a _ => a, fun a b α => [
    (vertexWeight a (α 1 + α 2),
      plainLoop [e, a', a'] ![b] ![α 0, α 3, α 4, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (outerVertex a b (α 3 + α 5 + α 0) (α 4),
      plainLoop [e] ![] ![α 1, α 2])]⟩,
  ⟨fun _ b => b, fun a b α => [
    (markWeight b (α 4),
      massLoop [a', e, a', x] ![a] ![α 0, α 1, α 2, α 3, α 5]),
    (waveWeight b (α 4),
      cutLoop 3 (plainLoop [a', e, a'] ![a] ![α 0, α 1, α 2, α 3 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight a (α 1 + α 2) * markWeight b (α 4),
      massLoop [e, x] ![] ![α 0, α 3, α 5]),
    (vertexWeight a (α 1 + α 2) * waveWeight b (α 4),
      cutLoop 1 (plainLoop [e] ![] ![α 0, α 3 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (selfVertex a b (α 3 + α 5 + α 0) (α 4),
      plainLoop [e] ![] ![α 1, α 2])]⟩]

/-- The subtraction terms of the class `010212`. -/
def sub010212 : List Term := [
  ⟨fun a b => a + b, fun a b α => [
    (endVertex a b ![α 1 + α 2, α 3, α 4],
      plainLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun _ b => b, fun a b α => [
    (vertexWeight b (α 3 + α 4),
      plainLoop [a', e, a'] ![a] ![α 0, α 1, α 2, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (endVertex a b ![α 5 + α 0, α 4, α 3],
      plainLoop [e] ![] ![α 1, α 2])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight b (α 3 + α 4) * vertexWeight a (α 1 + α 2),
      plainLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight b (α 3 + α 4) * vertexWeight a (α 5 + α 0),
      plainLoop [e] ![] ![α 1, α 2])]⟩]

/-- The subtraction terms of the class `011022`. -/
def sub011022 : List Term := [
  ⟨fun a _ => a, fun a b α => [
    (markWeight a (α 1),
      massLoop [x, e, a', a'] ![b] ![α 0, α 2, α 3, α 4, α 5]),
    (waveWeight a (α 1),
      cutLoop 0 (plainLoop [e, a', a'] ![b] ![α 0 + α 2, α 3, α 4, α 5]))]⟩,
  ⟨fun _ b => b, fun a b α => [
    (markWeight b (α 4),
      massLoop [a', a', e, x] ![a] ![α 0, α 1, α 2, α 3, α 5]),
    (waveWeight b (α 4),
      cutLoop 3 (plainLoop [a', a', e] ![a] ![α 0, α 1, α 2, α 3 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (markWeight a (α 1) * markWeight b (α 4),
      massLoop [x, e, x] ![] ![α 0, α 2, α 3, α 5]),
    (markWeight a (α 1) * waveWeight b (α 4),
      cutLoop 2 (massLoop [x, e] ![] ![α 0, α 2, α 3 + α 5])),
    (waveWeight a (α 1) * markWeight b (α 4),
      cutLoop 0 (massLoop [e, x] ![] ![α 0 + α 2, α 3, α 5])),
    (waveWeight a (α 1) * waveWeight b (α 4),
      cutLoop 0 (cutLoop 1 (plainLoop [e] ![] ![α 0 + α 2, α 3 + α 5])))]⟩]

/-- The subtraction terms of the class `012012`. -/
def sub012012 : List Term := [
  ⟨fun a b => a + b, fun a b α => [
    (midVertex a b ![α 1, α 2 + α 3, α 4],
      plainLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (midVertex a b ![α 4, α 5 + α 0, α 1],
      plainLoop [e] ![] ![α 2, α 3])]⟩]

/-- The subtraction terms of the class `012021`. -/
def sub012021 : List Term := [
  ⟨fun a b => a + b, fun a b α => [
    (innerVertex a b (α 1 + α 4) (α 2 + α 3),
      plainLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun _ b => b, fun a b α => [
    (vertexWeight b (α 2 + α 3),
      plainLoop [a', e, a'] ![a] ![α 0, α 1, α 4, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (innerVertex b a (α 4 + α 1) (α 5 + α 0),
      plainLoop [e] ![] ![α 2, α 3])]⟩,
  ⟨fun a _ => a, fun a b α => [
    (vertexWeight a (α 5 + α 0),
      plainLoop [a', e, a'] ![b] ![α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight b (α 2 + α 3) * vertexWeight a (α 1 + α 4),
      plainLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight b (α 2 + α 3) * vertexWeight a (α 5 + α 0),
      plainLoop [e] ![] ![α 1, α 4])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight a (α 5 + α 0) * vertexWeight b (α 4 + α 1),
      plainLoop [e] ![] ![α 2, α 3])]⟩]

end Terms

/-- The subtraction terms of the eight tables. -/
def subTerms : Fin 8 → List Term :=
  ![sub001122, sub001212, sub001221, sub010122, sub010212, sub011022, sub012012, sub012021]

/-- **The subtraction terms of the eight tables are weights times loops.** A statement, proved as
`termForms` in InnerTermForms.lean. -/
def TermForms : Prop :=
  ∀ i : Fin 8, ∀ (k : ℕ) (h : k < (subTerms i).length),
    TermForm (classTable i) (k + 1) (subTerms i)[k]

end

end QED.FourLoop.QuenchedLoop.Electron
end
