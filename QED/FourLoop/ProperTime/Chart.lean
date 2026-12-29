/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Layout
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Charts for four Schwinger parameters

The four parameters `t` range over the positive orthant. A `Chart` writes them as monomials in four
ratios `r i ∈ (0, 1]`: the ratio `i` scales a group of photons, down if `i` is a hard ratio, else
up. All limits in which some photons become short or long are faces `r i = 0` of the cube.

* `Chart.cleared`: a function of `t` in the variables `r`, times the powers of `r` that remove its
  singularity at the faces;
* `Chart.HasJets`: bounded derivatives up to the closed cube, one in each hard ratio and up to five
  in each other ratio;
* `Chart.VanishesAtFaces`: the values at the faces, divided by the highest power that is allowed,
  vanish. With `HasJets` this gives a power of every ratio.

`Layout.Cell` and `Layout.monomial` describe the terms of the derivatives of a kernel: a power of
the determinant times a product of parameters. `Layout.degree` is the power of a ratio that such a
term contains.
-/

@[expose] public section

open QED.DimReg.DilVal MeasureTheory Set Filter Topology
open scoped Classical

namespace QED.FourLoop.ProperTime

noncomputable section

/-- **A chart**: four ratios, each with a group of photons that it scales. Groups on the same side
are nested, groups on different sides are disjoint. -/
structure Chart where
  /-- The ratios that make photons short. -/
  hard : PhotonSet
  /-- The photons that are scaled by a ratio. -/
  group : Photon → PhotonSet
  nonempty : ∀ i, (group i).Nonempty
  nested : ∀ i j, (i ∈ hard ↔ j ∈ hard) → group i ⊆ group j ∨ group j ⊆ group i
  disjoint : ∀ i ∈ hard, ∀ j ∉ hard, Disjoint (group i) (group j)

/-- The closed cube. -/
def cube : Set Times := Icc 0 1

/-- The points of the cube with positive coordinates. -/
def positiveCube : Set Times := cube ∩ orth Photon

namespace Chart

variable (C : Chart)

/-- The Schwinger parameters at the ratios `r`. -/
def times (r : Times) : Times := fun j =>
  (∏ i : Photon, if j ∈ C.group i then if i ∈ C.hard then r i else (r i)⁻¹ else 1) ^ 2

/-- The number of derivatives in a ratio. -/
def maxOrder (i : Photon) : ℕ := if i ∈ C.hard then 1 else 5

/-- The powers of the ratios that remove the singularities at the faces. -/
def weight (d : ℝ) (r : Times) : ℝ :=
  ∏ i, r i ^ (if i ∈ C.hard then (C.group i).card * (d - 4)
    else 4 - (C.group i).card * (d - 4))

/-- A function of the parameters, in the chart and with the weight. -/
def cleared (d : ℝ) (f : Times → ℂ) (r : Times) := (C.weight d r : ℂ) * f (C.times r)

/-- A list of partial derivatives with at most `maxOrder i` in each ratio `i`. -/
def IsAllowed (l : List Photon) : Prop := ∀ i, l.count i ≤ C.maxOrder i

/-- **The functions `U l` are the partial derivatives `l` of `U []`** on the closed cube, one-sided
at the boundary; all that are allowed are continuous and bounded by `M`. -/
def HasJets (U : List Photon → Times → ℂ) (M : ℝ) : Prop :=
  ∀ l, C.IsAllowed l → ContinuousOn (U l) cube ∧ ∀ r ∈ cube,
    ‖U l r‖ ≤ M ∧ ∀ i, C.IsAllowed (i :: l) →
      HasDerivWithinAt (fun x => U l (Function.update r i x)) (U (i :: l) r) (Icc 0 1) (r i)

/-- `f` divided by the power `maxOrder i - 1` of the ratio `i` tends to `0` at the face
`r i = 0`. -/
def VanishesAtFaces (f : Times → ℂ) : Prop := ∀ r ∈ positiveCube, ∀ i,
  Tendsto (fun x : ℝ => f (Function.update r i x) / (x : ℂ) ^ (C.maxOrder i - 1))
    (𝓝[>] 0) (𝓝 0)

end Chart

/-- The bound in the logarithmic variables of the gaps. -/
def gapTail {m : ℕ} (z : Fin m → ℝ) : ℝ := Real.exp (-(∑ j, |z j|) / 9)

namespace Layout

variable (L : Layout)

/-- Four slots with linearly independent vectors. -/
def IsBasisPart (v : List L.Slot) : Prop :=
  ∃ b : Photon → L.Slot, v = List.ofFn b ∧
    (Matrix.of (L.slotVec ∘ b) : Matrix Photon Photon ℝ).det ≠ 0

/-- Two gaps and three slots that complete each of the two gaps to a basis. -/
def IsSourcePart (v : List L.Slot) : Prop :=
  ∃ (j k : Fin L.gapCount) (J : Fin 3 → L.Slot),
    L.minor J j * L.minor J k ≠ 0 ∧ v = Sum.inr j :: Sum.inr k :: List.ofFn J

/-- **The factors of a term** in a derivative of a kernel: a list of slots for each factor. The
factor is the product of the parameters of its slots divided by the determinant. -/
structure Cell where
  /-- The number of contracted pairs of gaps. -/
  pairCount : ℕ
  /-- The gaps of the pairs. -/
  ends : (Fin pairCount × Bool) ↪ Fin L.gapCount
  /-- Three slots for each pair. -/
  triple : Fin pairCount → Fin 3 → L.Slot
  minor_ne_zero : ∀ k,
    L.minor (triple k) (ends (k, false)) * L.minor (triple k) (ends (k, true)) ≠ 0
  /-- The other factors. -/
  extra : List (List L.Slot)
  extra_spec : ∀ v ∈ extra, L.IsBasisPart v ∨ L.IsSourcePart v

/-- All factors of a cell. -/
def parts (a : L.Cell) := (List.ofFn fun k => List.ofFn (a.triple k)) ++ a.extra

/-- The power of the ratio `i` in the parameter of a slot. -/
def slotOrder (C : Chart) (i : Photon) : L.Slot → ℤ
  | .inl j => if j ∈ C.group i then if i ∈ C.hard then 2 else -2 else 0
  | .inr j =>
    if i ∈ C.hard then if j ∈ L.coveredGaps (C.group i) then 2 else 0
    else if L.active j ⊆ C.group i then -1 else 0

/-- The power of the ratio `i` in the monomial of a cell. -/
def degree (a : L.Cell) (C : Chart) (i : Photon) : ℤ :=
  let e := L.slotOrder C i
  (if i ∈ C.hard then 0 else 4) + (∑ j, e (.inr j)) +
  (((L.parts a).flatten.map e).sum) -
  (((L.parts a).length : ℤ) + 1) * ∑ j, e (.inl j)

/-- **The monomial of a cell** in a chart, with the power of the determinant and the exponential
function. -/
def monomial (a : L.Cell) (C : Chart) (d : ℝ) (z : L.GapVars) (r : Times) : ℝ :=
  let t := C.times r
  let u := L.gapTimes t z
  let U := (L.gram t u).det
  let T := ∏ i, t i
  (∏ i ∈ C.hardᶜ, r i ^ 4) * (∏ j, u j) / T * (U / T) ^ (-d / 2) *
    Real.exp (-L.exponent t u) *
    ((L.parts a).map (fun v => (v.map (L.slotWeight t u)).prod / U)).prod

end Layout

/-- The iterated partial derivatives; the first letter of the list is the last derivative. -/
def iteratedPartial : List Photon → (Times → ℂ) → Times → ℂ
  | [], f => f
  | i :: l, f => fun r => deriv (fun x => iteratedPartial l f (Function.update r i x)) (r i)

/-! ### Elementary properties -/

/-- Changing one coordinate to a point of the unit interval stays in the cube. -/
theorem update_mem_cube {r : Times} (hr : r ∈ cube) (i : Photon) {x : ℝ}
    (hx : x ∈ Icc 0 1) : Function.update r i x ∈ cube := by
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
    by_cases h : j = i
  · subst j
    simpa using hx.1
  · simpa [Function.update_of_ne h] using hr.1 j
  · subst j
    simpa using hx.2
  · simpa [Function.update_of_ne h] using hr.2 j

/-- The same in the positive part of the cube. -/
theorem update_mem_positiveCube {r : Times} (hr : r ∈ positiveCube) (i : Photon) {x : ℝ}
    (hx : x ∈ Ioc 0 1) : Function.update r i x ∈ positiveCube := by
  refine ⟨update_mem_cube hr.1 i ⟨hx.1.le, hx.2⟩, mem_orth.mpr fun j => ?_⟩
  by_cases h : j = i
  · subst j
    simpa using hx.1
  · simpa [Function.update_of_ne h] using mem_orth.mp hr.2 j

end

end QED.FourLoop.ProperTime

end
