/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerForm

/-!
# The subtraction terms of the eight tables in the dimension `d`

These are the lists of `QED.FourLoop.SetOneD.InnerTerms` with the weights and the loops in the
dimension `d`. `TermForms` states that the terms of the tables are these sums.
-/

@[expose] public section

open QED.WickModel

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (classTable)

noncomputable section

variable (d : ℝ)

section Terms

local notation "e" => Letter.leg
local notation "a'" => Letter.light 0
local notation "x" => Letter.mass

/-- The subtraction terms of the class `001122`. -/
def sub001122 : List Term := [
  ⟨fun a _ => a, fun a b α => [
    (markWeight d a ((α 2)),
      wordLoop [e, x, a', a'] ![b] ![α 0, α 1, α 3, α 4, α 5]),
    (waveWeight d a ((α 2)),
      cutLoop 1 (wordLoop [e, a', a'] ![b] ![α 0, α 1 + α 3, α 4, α 5]))]⟩,
  ⟨fun _ b => b, fun a b α => [
    (markWeight d b ((α 4)),
      wordLoop [e, a', a', x] ![a] ![α 0, α 1, α 2, α 3, α 5]),
    (waveWeight d b ((α 4)),
      cutLoop 3 (wordLoop [e, a', a'] ![a] ![α 0, α 1, α 2, α 3 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (markWeight d a (α 2) * markWeight d b (α 4),
      wordLoop [e, x, x] ![] ![α 0, α 1, α 3, α 5]),
    (markWeight d a (α 2) * waveWeight d b (α 4),
      cutLoop 2 (wordLoop [e, x] ![] ![α 0, α 1, α 3 + α 5])),
    (waveWeight d a (α 2) * markWeight d b (α 4),
      cutLoop 1 (wordLoop [e, x] ![] ![α 0, α 1 + α 3, α 5])),
    (waveWeight d a (α 2) * waveWeight d b (α 4),
      cutLoop 1 (cutLoop 1 (wordLoop [e] ![] ![α 0, α 1 + α 3 + α 5])))]⟩]

/-- The subtraction terms of the class `001212`. -/
def sub001212 : List Term := [
  ⟨fun a _ => a, fun a b α => [
    (vertexWeight d a (α 2 + α 3),
      wordLoop [e, a', a'] ![b] ![α 0, α 1, α 4, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (crossedMark d a b ![α 2, α 3, α 4],
      wordLoop [e, x] ![] ![α 0, α 1, α 5]),
    (crossedWave d a b ![α 2, α 3, α 4],
      cutLoop 1 (wordLoop [e] ![] ![α 0, α 1 + α 5]))]⟩,
  ⟨fun _ b => b, fun a b α => [
    (vertexWeight d b (α 3 + α 4),
      wordLoop [e, a', a'] ![a] ![α 0, α 1, α 2, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight d a (α 2 + α 3) * markWeight d b (α 4),
      wordLoop [e, x] ![] ![α 0, α 1, α 5]),
    (vertexWeight d a (α 2 + α 3) * waveWeight d b (α 4),
      cutLoop 1 (wordLoop [e] ![] ![α 0, α 1 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight d b (α 3 + α 4) * markWeight d a (α 2),
      wordLoop [e, x] ![] ![α 0, α 1, α 5]),
    (vertexWeight d b (α 3 + α 4) * waveWeight d a (α 2),
      cutLoop 1 (wordLoop [e] ![] ![α 0, α 1 + α 5]))]⟩]

/-- The subtraction terms of the class `001221`. -/
def sub001221 : List Term := [
  ⟨fun a b => a + b, fun a b α => [
    (nestedMark d a b ![α 2, α 3, α 4],
      wordLoop [e, x] ![] ![α 0, α 1, α 5]),
    (nestedWave d a b ![α 2, α 3, α 4],
      cutLoop 1 (wordLoop [e] ![] ![α 0, α 1 + α 5]))]⟩,
  ⟨fun _ b => b, fun a b α => [
    (markWeight d b ((α 3)),
      wordLoop [e, a', x, a'] ![a] ![α 0, α 1, α 2, α 4, α 5]),
    (waveWeight d b ((α 3)),
      cutLoop 2 (wordLoop [e, a', a'] ![a] ![α 0, α 1, α 2 + α 4, α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (subMark d a b (α 2 + α 4) (α 3),
      wordLoop [e, x] ![] ![α 0, α 1, α 5]),
    (subWave d a b (α 2 + α 4) (α 3),
      cutLoop 1 (wordLoop [e] ![] ![α 0, α 1 + α 5]))]⟩]

/-- The subtraction terms of the class `010122`. -/
def sub010122 : List Term := [
  ⟨fun a _ => a, fun a b α => [
    (vertexWeight d a (α 1 + α 2),
      wordLoop [e, a', a'] ![b] ![α 0, α 3, α 4, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (outerVertex d a b (α 3 + α 5 + α 0) (α 4),
      wordLoop [e] ![] ![α 1, α 2])]⟩,
  ⟨fun _ b => b, fun a b α => [
    (markWeight d b ((α 4)),
      wordLoop [a', e, a', x] ![a] ![α 0, α 1, α 2, α 3, α 5]),
    (waveWeight d b ((α 4)),
      cutLoop 3 (wordLoop [a', e, a'] ![a] ![α 0, α 1, α 2, α 3 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight d a (α 1 + α 2) * markWeight d b (α 4),
      wordLoop [e, x] ![] ![α 0, α 3, α 5]),
    (vertexWeight d a (α 1 + α 2) * waveWeight d b (α 4),
      cutLoop 1 (wordLoop [e] ![] ![α 0, α 3 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (selfVertex d a b (α 3 + α 5 + α 0) (α 4),
      wordLoop [e] ![] ![α 1, α 2])]⟩]

/-- The subtraction terms of the class `010212`. -/
def sub010212 : List Term := [
  ⟨fun a b => a + b, fun a b α => [
    (endVertex d a b ![α 1 + α 2, α 3, α 4],
      wordLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun _ b => b, fun a b α => [
    (vertexWeight d b (α 3 + α 4),
      wordLoop [a', e, a'] ![a] ![α 0, α 1, α 2, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (endVertex d a b ![α 5 + α 0, α 4, α 3],
      wordLoop [e] ![] ![α 1, α 2])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight d b (α 3 + α 4) * vertexWeight d a (α 1 + α 2),
      wordLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight d b (α 3 + α 4) * vertexWeight d a (α 5 + α 0),
      wordLoop [e] ![] ![α 1, α 2])]⟩]

/-- The subtraction terms of the class `011022`. -/
def sub011022 : List Term := [
  ⟨fun a _ => a, fun a b α => [
    (markWeight d a ((α 1)),
      wordLoop [x, e, a', a'] ![b] ![α 0, α 2, α 3, α 4, α 5]),
    (waveWeight d a ((α 1)),
      cutLoop 0 (wordLoop [e, a', a'] ![b] ![α 0 + α 2, α 3, α 4, α 5]))]⟩,
  ⟨fun _ b => b, fun a b α => [
    (markWeight d b ((α 4)),
      wordLoop [a', a', e, x] ![a] ![α 0, α 1, α 2, α 3, α 5]),
    (waveWeight d b ((α 4)),
      cutLoop 3 (wordLoop [a', a', e] ![a] ![α 0, α 1, α 2, α 3 + α 5]))]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (markWeight d a (α 1) * markWeight d b (α 4),
      wordLoop [x, e, x] ![] ![α 0, α 2, α 3, α 5]),
    (markWeight d a (α 1) * waveWeight d b (α 4),
      cutLoop 2 (wordLoop [x, e] ![] ![α 0, α 2, α 3 + α 5])),
    (waveWeight d a (α 1) * markWeight d b (α 4),
      cutLoop 0 (wordLoop [e, x] ![] ![α 0 + α 2, α 3, α 5])),
    (waveWeight d a (α 1) * waveWeight d b (α 4),
      cutLoop 0 (cutLoop 1 (wordLoop [e] ![] ![α 0 + α 2, α 3 + α 5])))]⟩]

/-- The subtraction terms of the class `012012`. -/
def sub012012 : List Term := [
  ⟨fun a b => a + b, fun a b α => [
    (midVertex d a b ![α 1, α 2 + α 3, α 4],
      wordLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (midVertex d a b ![α 4, α 5 + α 0, α 1],
      wordLoop [e] ![] ![α 2, α 3])]⟩]

/-- The subtraction terms of the class `012021`. -/
def sub012021 : List Term := [
  ⟨fun a b => a + b, fun a b α => [
    (innerVertex d a b (α 1 + α 4) (α 2 + α 3),
      wordLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun _ b => b, fun a b α => [
    (vertexWeight d b (α 2 + α 3),
      wordLoop [a', e, a'] ![a] ![α 0, α 1, α 4, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (innerVertex d b a (α 4 + α 1) (α 5 + α 0),
      wordLoop [e] ![] ![α 2, α 3])]⟩,
  ⟨fun a _ => a, fun a b α => [
    (vertexWeight d a (α 5 + α 0),
      wordLoop [a', e, a'] ![b] ![α 1, α 2, α 3, α 4])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight d b (α 2 + α 3) * vertexWeight d a (α 1 + α 4),
      wordLoop [e] ![] ![α 0, α 5])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight d b (α 2 + α 3) * vertexWeight d a (α 5 + α 0),
      wordLoop [e] ![] ![α 1, α 4])]⟩,
  ⟨fun a b => a + b, fun a b α => [
    (vertexWeight d a (α 5 + α 0) * vertexWeight d b (α 4 + α 1),
      wordLoop [e] ![] ![α 2, α 3])]⟩]

end Terms

/-- The subtraction terms of the eight tables. -/
def subTerms : Fin 8 → List Term := ![sub001122 d, sub001212 d, sub001221 d, sub010122 d,
  sub010212 d, sub011022 d, sub012012 d, sub012021 d]

/-- **The subtraction terms of the eight tables are weights times loops in the dimension `d`**, as
a statement. -/
def TermForms : Prop :=
  ∀ i : Fin 8, ∀ (k : ℕ) (h : k < (subTerms d i).length),
    TermForm d (classTable i) (k + 1) (subTerms d i)[k]

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
