/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace QED.ThreeLoop

/-- (Se₃) **The sixth-order coefficient of set (e)** (decisions D-49.3, D-54.2, D-63; plan
section 2, its row (e)): the contribution `A₁⁽⁶⁾(e)` to the coefficient of `(α/π)³`,
`α = e²/(4π)` (so `(α/π)³ = e⁶/(64π⁶)`), in `F₂(0)` from the 50 three-loop vertex graphs without
a closed fermion loop, renormalized on shell (AKN Fig. 3 (e), p. 9):
`A₁⁽⁶⁾(e) = (20/3) a₄ + (5/18) ln⁴ 2 - (5/18) π² ln² 2 - (22/3) π² ln 2 - (139/2160) π⁴
  + (103/72) π² ζ(3) + (23/6) π² + (241/24) ζ(3) - (235/24) ζ(5) - 101/64`,
with `ζ(s) = ∑_{n ≥ 1} n⁻ˢ` and `a₄ = Li₄(1/2) = ∑_{n ≥ 1} 2⁻ⁿ n⁻⁴` written out as series, as in
(R₁), so the definition uses no project-defined function; numerically
`0.904 979 269 167 493 194 536 633 314 776 …`. **Source status:** no pinned source prints this
closed form or a value for set (e) (Laporta–Remiddi 1996 prints the total, eq. (5), and the
triple-cross graphs, eqs. (1)–(4); Laporta 2001 the master integrals; Jegerlehner–Nyffeler the
total, eq. (51), and set (d)). It is the difference `(R₁) - (A₂) - (C₅) - (Sc₄) - (Sd₂)` of
frozen closed forms, Laporta–Remiddi (1996) eq. (5) minus sets (a)–(d), coefficient by coefficient
(theorem (CST)); (R₁), (A₂), (Sc₄) and (Sd₂) transcribe pinned sources, (C₅) none yet. It also
agrees with an offline computer-algebra reduction of the set (e) graphs to the master integrals
of Laporta–Remiddi (1996), evaluated with the master expansions of that paper and of Laporta
(2001), eqs. (18)–(23), source `laporta-2001` (the project's PE1 report); that reduction is
neither a formal proof nor a source. -/
noncomputable def a1SixSetE : ℝ :=
  20 / 3 * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4 + 5 / 18 * Real.log 2 ^ 4 -
    5 / 18 * Real.pi ^ 2 * Real.log 2 ^ 2 - 22 / 3 * Real.pi ^ 2 * Real.log 2 -
    139 / 2160 * Real.pi ^ 4 + 103 / 72 * Real.pi ^ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 +
    23 / 6 * Real.pi ^ 2 + 241 / 24 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 -
    235 / 24 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 - 101 / 64

end QED.ThreeLoop

end
