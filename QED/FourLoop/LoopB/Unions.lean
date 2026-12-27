/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSector

/-!
# Unions of lines of the graphs with a closed electron loop

The integrands of these graphs are sums of products with different lines, so labels are needed for
the union of the lines. The loop momenta are `k₁, k₃, q, r` and the external momentum. The lines
of the closed loop have the constant `t`.

* `secB`: a photon `r` inside the closed loop, with an additional line `r` with the constant `t`;
* `secC`, `secC'`: a photon `r` on the open line, for the two orders of the vertices of the closed
  loop, with an additional line `r` with the constant `1`.

`valued`: **every label of each union has a value**, for irrational `d` and each `t > 0`.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.DimReg.TwoLoopSESector

namespace QED.FourLoop.LoopB.Unions

/-- The lines with a photon inside the closed loop. -/
def secB : Sec := ⟨13, 2, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [-1, 1, 0, 0, 0], [-1, 1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨0, 1, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩, ⟨0, 1, [1, 0, 1, 0, 0], [1, 0, 1, 0, 0]⟩,
  ⟨0, 1, [0, 1, 1, 0, 0], [0, 1, 1, 0, 0]⟩, ⟨0, 1, [0, 0, 1, 1, 0], [0, 0, 1, 1, 0]⟩,
  ⟨0, 1, [1, 0, 1, 1, 0], [1, 0, 1, 1, 0]⟩, ⟨0, 1, [0, 1, 1, 1, 0], [0, 1, 1, 1, 0]⟩,
  ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]⟩,
  ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]⟩]⟩

/-- The lines with a photon on the open line, first order of the closed loop. -/
def secC : Sec := ⟨13, 2, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [-1, 1, 0, 0, 0], [-1, 1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨1, 0, [0, 0, 0, 1, 1], [0, 0, 0, 1, 1]⟩, ⟨1, 0, [1, 0, 0, 1, 1], [1, 0, 0, 1, 1]⟩,
  ⟨1, 0, [0, 1, 0, 1, 1], [0, 1, 0, 1, 1]⟩, ⟨0, 1, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨0, 1, [1, 0, 1, 0, 0], [1, 0, 1, 0, 0]⟩, ⟨0, 1, [0, 1, 1, 0, 0], [0, 1, 1, 0, 0]⟩,
  ⟨1, 0, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]⟩,
  ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]⟩]⟩

/-- The lines with a photon on the open line, second order of the closed loop. -/
def secC' : Sec := ⟨13, 2, [
  ⟨0, 0, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0]⟩, ⟨0, 0, [-1, 1, 0, 0, 0], [-1, 1, 0, 0, 0]⟩,
  ⟨0, 0, [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]⟩, ⟨0, 0, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩,
  ⟨1, 0, [1, 0, 0, 0, 1], [1, 0, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0, 0, 1], [0, 1, 0, 0, 1]⟩,
  ⟨1, 0, [0, 0, 0, 1, 1], [0, 0, 0, 1, 1]⟩, ⟨1, 0, [1, 0, 0, 1, 1], [1, 0, 0, 1, 1]⟩,
  ⟨1, 0, [0, 1, 0, 1, 1], [0, 1, 0, 1, 1]⟩, ⟨0, 1, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩,
  ⟨0, 1, [1, 0, 1, 0, 0], [1, 0, 1, 0, 0]⟩, ⟨0, 1, [1, -1, 1, 0, 0], [1, -1, 1, 0, 0]⟩,
  ⟨1, 0, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]⟩,
  ⟨0, 0, [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]⟩]⟩

/-- The problem with the external square `-1`. -/
def prob : Prob := ⟨4, -1, 0, [secB, secC, secC']⟩

theorem shell0 : prob.Shell 0 0 1 := Prob.shell_of_check (b := [0, 2, 3, 6]) (by decide +kernel)

theorem shell1 : prob.Shell 1 0 1 := Prob.shell_of_check (b := [0, 2, 3, 9]) (by decide +kernel)

theorem shell2 : prob.Shell 2 0 1 := Prob.shell_of_check (b := [0, 2, 3, 9]) (by decide +kernel)

theorem shell : ∀ k : Fin 3, prob.Shell k 0 1
  | 0 => shell0
  | 1 => shell1
  | 2 => shell2

/-- **Every label of the unions has a value**: for irrational `d` and each constant `t > 0` of the
closed loop. -/
theorem valued {d t : ℝ} (hd : Irr d) (ht : 0 < t) (k : Fin 3) : prob.Fine d t k :=
  (shell k).fine hd (by simpa using ht)

end QED.FourLoop.LoopB.Unions

end
