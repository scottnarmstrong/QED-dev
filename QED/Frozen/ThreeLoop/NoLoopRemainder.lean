/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.CountertermsWithLevel

@[expose] public section

namespace QED.ThreeLoop

/-- (Se₂′) **The level-`1` remainder of the counterterm data** (author ruling D-63.2, question Q-e1
of the Stage 3d packet): `D` with its level-`1` fermion counterterms `(d₁, d₂, d_m)(f, 1)` replaced
by `(d₁, d₂, d_m)(f, 1) - s` for every flavour `f`; the photon counterterm `d₃ 1` and all other
levels are those of `D` (`withLevel`, (G₀′)). With `s` the vacuum-polarization share (Sc₂), (HS₆)
evaluates the set (c) vertex at `D.withLevel 1 (fun _ => s) (D.d₃ 1)` and (HE₆) the set (e) vertex
at `noLoopRemainder D s`, so the level-`1` fermion entries of the two data add up to those of `D`,
flavour by flavour. The graphs read by both headlines (one level-`1` counterterm on the open line,
theorem (ME₂)) are linear in these entries. Only the open-line entries are read by the set (e)
graphs, every vertex of (Se₁) being on the open line. Physically the remainder is the part of the
on-shell order-`e⁴` counterterms that renormalizes the two-loop self-energy and vertex subgraphs
without a vacuum-polarization insertion. -/
def noLoopRemainder {F : Type} (D : Graded.Counterterms F) (s : ℝ × ℝ × ℝ) :
    Graded.Counterterms F :=
  D.withLevel 1 (fun f => (D.d₁ f 1 - s.1, D.d₂ f 1 - s.2.1, D.dm f 1 - s.2.2)) (D.d₃ 1)

end QED.ThreeLoop

end
