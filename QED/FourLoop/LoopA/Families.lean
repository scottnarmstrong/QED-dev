/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSector

/-!
# The families of lines of the graphs with a heavy photon

The graphs have three loops: three photons join the open electron line to a closed electron loop.
One of the photons has the constant `T`, the square of a mass. The labels have a fourth loop
momentum `k₃`, which stands only in one line of its own, so that they have the same form as the
labels of the graphs with four loops. The loop momenta are `k₀`, `k₁` (photons), `k₂` (the closed
loop) and `k₃`; `p` is the external momentum.

* The lines 0, 1, 2 are the photons `k₀`, `k₁ - k₀`, `k₁`; the lines 3, 4 the electrons `p + k₀`,
  `p + k₁`; the lines 5, 6, 7 the closed loop `k₂`, `k₂ + k₀`, `k₂ + k₁`; the line 8 is `k₃`.
  The lines 9, 10 are `k₃ + k₀`, `k₃ + k₁`.
* The numerators are `k₂·p`, `k₃·k₂`, `k₃·p`.
* In the family 0 the line 0 has the constant `T`, in the family 1 the line 1. All other photons
  have the constant `0`. The electrons and the line `k₃` have the constant `1`.

The results are:

* `valued`: **every label of each family has a value**, for irrational `d` and each `T > 0`;
* `val_zero`: the labels with the value `0`, from the lists `zeros`. Each list contains the largest
  sectors with the value `0`, as bit masks, with the mask of a set of photons that splits off.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.LoopA

/-- The family 0: the line 0 has the constant `T`. -/
def sec0 : Sec := ⟨11, 3, [
  ⟨0, 1, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [-1, 1, 0, 0, 0], [-1, 1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩,
  ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩, ⟨1, 0, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨1, 0, [1, 0, 1, 0, 0], [1, 0, 1, 0, 0]⟩, ⟨1, 0, [0, 1, 1, 0, 0], [0, 1, 1, 0, 0]⟩,
  ⟨1, 0, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 0, [1, 0, 0, 1, 0], [1, 0, 0, 1, 0]⟩,
  ⟨0, 0, [0, 1, 0, 1, 0], [0, 1, 0, 1, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 1, 0, 0]⟩, ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩]⟩


/-- The family 1: the line 1 has the constant `T`. -/
def sec1 : Sec := ⟨11, 3, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 1, [-1, 1, 0, 0, 0], [-1, 1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩,
  ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩, ⟨1, 0, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨1, 0, [1, 0, 1, 0, 0], [1, 0, 1, 0, 0]⟩, ⟨1, 0, [0, 1, 1, 0, 0], [0, 1, 1, 0, 0]⟩,
  ⟨1, 0, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 0, [1, 0, 0, 1, 0], [1, 0, 0, 1, 0]⟩,
  ⟨0, 0, [0, 1, 0, 1, 0], [0, 1, 0, 1, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 1, 0, 0]⟩, ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩]⟩


/-- The problem: four loop momenta, the external square `-1`, and the two families. -/
def prob : Prob := ⟨4, -1, 0, [sec0, sec1]⟩

namespace Families

/-- The largest zero sectors of the family 0. -/
def zeros0 : List (ℕ × ℕ) := [
  (255, 0), (287, 0), (342, 2), (363, 2), (365, 4), (395, 2), (397, 4), (438, 2), (454, 4)]

/-- The largest zero sectors of the family 1. -/
def zeros1 : List (ℕ × ℕ) := [
  (255, 0), (287, 0), (291, 1), (294, 4), (341, 1), (365, 4), (397, 4), (437, 1), (451, 1),
  (454, 4)]

/-! ### The checks -/

theorem shell0 : prob.Shell 0 0 1 :=
  Prob.shell_of_check (b := [0, 1, 5, 8]) (by decide +kernel)

theorem shell1 : prob.Shell 1 0 1 :=
  Prob.shell_of_check (b := [0, 1, 5, 8]) (by decide +kernel)

theorem zerosOk0 : prob.zerosOk 0 zeros0 = true := by decide +kernel

theorem zerosOk1 : prob.zerosOk 1 zeros1 = true := by decide +kernel

/-! ### Values -/

/-- The largest zero sectors of the family `k`. -/
def zeros (k : Fin 2) : List (ℕ × ℕ) :=
  match k with
  | 0 => zeros0
  | 1 => zeros1

theorem shell : ∀ k : Fin 2, prob.Shell k 0 1
  | 0 => shell0
  | 1 => shell1

theorem zerosOk : ∀ k : Fin 2, prob.zerosOk k (zeros k) = true
  | 0 => zerosOk0
  | 1 => zerosOk1

variable {d t : ℝ}

/-- **Every label of the families has a value**: for irrational `d` and each constant `t > 0` of
the heavy photon. -/
theorem valued (hd : Irr d) (ht : 0 < t) (k : Fin 2) : prob.Fine d t k :=
  (shell k).fine hd (by simpa using ht)

/-- **The labels with the value `0`**: the powers of all lines outside the mask `z.1` are at most
`0`. -/
theorem val_zero (hd : Irr d) (hd0 : 0 < d) (ht : 0 < t) (k : Fin 2) {z : ℕ × ℕ} (hz : z ∈ zeros k)
    {n : Fin ((prob.sec k).N + (prob.sec k).M) → ℤ} (hn : Off (prob.sec k).lines n)
    (hp : ∀ i : Fin (prob.sec k).N, z.1.testBit i = false → n ((prob.sec k).lines i) ≤ 0) :
    prob.val d t k n = 0 :=
  Prob.val_zero (shell k).shell (shell k).base (zerosOk k) hd hd0 ht.le hz hn hp

end Families

end QED.FourLoop.LoopA

end
