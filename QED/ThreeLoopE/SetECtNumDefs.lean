/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceNumerator
public import Mathlib.Algebra.DualNumber

/-!
# Soft Pauli traces of the counterterm graphs of set (e)

The conventions are those of `QED/ThreeLoopE/SetETraceNumerator.lean`: unit mass, mostly-plus
metric, external electron at rest, vertices in incoming-to-outgoing order. The electron line is
written in dual numbers over the spin matrices, for each spatial direction `a` of the transfer: the
first component is the value at zero transfer and the second one the transfer derivative. In slot
`i` the transfer enters with coefficient `c = -1/2` before the external vertex and `c = 1/2` after
it, so that `-c` is the coefficient `seTraceDerivativeCoeff`.

A counterterm on the line is the unit-mass vertex factor of `QED.Wick.vertexFactor` without the
common `-i`: `δ₂ slash q + δm` for `fermionCt`, including its transfer derivative `δ₂ c γ_a`, and
the factor `δ₁` for `gaugeCt`. With the propagators `(1 - slash q) / D`, each `fermionCt` gives a
minus sign. The values are rational functions of the loop momenta, with the denominators included.

## Main definitions

* `seCtSlot`: an electron line with `n` insertions of `fermionCt`.
* `seCtTrace`: the soft Pauli trace of a skeleton with given slots and vertex weights.
* `seCtTwoF`, `seCtTwoG`, `seCtOneFF`, `seCtOneGF`, `seCtOneGG`: the level-`0` classes, with the
  labels of `QED.ChainProof.SetEEnum`.
* `seCtOneF`, `seCtOneG`: the level-`1` classes `SetCLink.repS0`, …, `repS4`. Those representatives
  are numbered from the outgoing end: `repS0` and `repS1` are `seCtOneF 1` and `seCtOneF 0`, and
  `repS2`, `repS3`, `repS4` are `seCtOneG 2`, `seCtOneG 1`, `seCtOneG 0`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetETrace

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace

/-- Spin matrices with a transfer derivative. -/
abbrev SeCtDual := DualNumber SeSpinMatrix

/-- The electron propagator `(1 - slash q) / (q² + 1)`, with transfer derivative `-c P γ_a P`. -/
noncomputable def seCtProp (c : ℂ) (q : Fin 4 → ℂ) (a : Fin 3) : SeCtDual :=
  let P : SeSpinMatrix := (dotV q q + 1)⁻¹ • sdUnitNumerator q
  (P, -(c • (P * gamma a.succ * P)))

/-- The insertion `δ₂ slash q + δm`, with transfer derivative `δ₂ c γ_a`. -/
noncomputable def seCtIns (δ₂ δm c : ℂ) (q : Fin 4 → ℂ) (a : Fin 3) : SeCtDual :=
  (δ₂ • slashV q + δm • 1, (δ₂ * c) • gamma a.succ)

/-- An electron line with `n` insertions of `fermionCt`. -/
noncomputable def seCtSlot (δ₂ δm c : ℂ) (q : Fin 4 → ℂ) (a : Fin 3) : ℕ → SeCtDual
  | 0 => seCtProp c q a
  | n + 1 => -(seCtProp c q a * seCtIns δ₂ δm c q a * seCtSlot δ₂ δm c q a n)

/-- The coefficient of the transfer in slot `i`, for the external photon on segment `j`. -/
noncomputable def seCtCoeff {n : ℕ} (j : Fin n) (i : Fin (n + 1)) : ℂ :=
  if i.val ≤ j.val then -1 / 2 else 1 / 2

/-- The gamma matrices of the line: the external vertex follows photon vertex `j`. -/
noncomputable def seCtVertex {n L : ℕ} (ord : Fin (n + 1) → Fin L) (j : Fin n)
    (r : Fin L → Fin 4) (μ : Fin 4) (i : Fin (n + 2)) : SeSpinMatrix :=
  if i.val = j.val + 1 then gamma μ else gamma (r (ord (j.succ.predAbove i)))

/-- The open line with `n + 1` electron slots and `n + 2` vertices, each with a weight. -/
noncomputable def seCtLine {n L : ℕ} (ord : Fin (n + 1) → Fin L) (j : Fin n)
    (w : Fin (n + 2) → ℂ) (S : Fin (n + 1) → SeCtDual) (r : Fin L → Fin 4) (μ : Fin 4) :
    SeCtDual :=
  let G : Fin (n + 2) → SeCtDual := fun i =>
    TrivSqZeroExt.inl (w i • seCtVertex ord j r μ i)
  G (Fin.last _) * (List.ofFn fun i : Fin (n + 1) => S i * G i.castSucc).reverse.prod

/-- The line with the photon indices contracted. -/
noncomputable def seCtContract {n L : ℕ} (ord : Fin (n + 1) → Fin L) (j : Fin n)
    (w : Fin (n + 2) → ℂ) (S : Fin (n + 1) → SeCtDual) (μ : Fin 4) : SeCtDual :=
  ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) • seCtLine ord j w S r μ

/-- The soft Pauli trace of a line with slots `S i a`, for the transfer directions `a`, without the
photon denominators. -/
noncomputable def seCtTrace {n L : ℕ} (ord : Fin (n + 1) → Fin L) (j : Fin n)
    (w : Fin (n + 2) → ℂ) (S : Fin (n + 1) → Fin 3 → SeCtDual) : ℂ :=
  seCovPauliValue (fun μ => (seCtContract ord j w (fun i => S i 0) μ).fst)
    (fun a μ => (seCtContract ord j w (fun i => S i a) μ).snd)

/-! ### Kinematics -/

/-- The five momenta of the two-loop skeletons: crossed (`0`) and rainbow (`1`). -/
noncomputable def seCtMom2 (s : Fin 2) (k₁ k₂ : Fin 4 → ℂ) : Fin 5 → Fin 4 → ℂ :=
  let p := sdUnitRestMomentum
  ![k₁, k₂, p - k₁, p - k₁ - k₂, ![p - k₂, k₁ + k₂] s]

/-- The five mostly-plus denominators of the families `f2a` (`s = 0`) and `f2b` (`s = 1`). -/
noncomputable def seCtDen2 (s : Fin 2) (k₁ k₂ : Fin 4 → ℂ) (i : Fin 5) : ℂ :=
  dotV (seCtMom2 s k₁ k₂ i) (seCtMom2 s k₁ k₂ i) + ![0, 0, 1, 1, ![1, 0] s] i

/-- The two mostly-plus denominators of the family `f1a`. -/
noncomputable def seCtDen1 (k : Fin 4 → ℂ) : Fin 2 → ℂ :=
  ![dotV k k, dotV (sdUnitRestMomentum - k) (sdUnitRestMomentum - k) + 1]

/-- The photon tags along the two-loop skeletons. -/
def seCtOrd2 (s : Fin 2) : Fin 4 → Fin 2 := ![![0, 1, 0, 1], ![0, 1, 1, 0]] s

/-- The momentum numbers of the three electron segments of the two-loop skeletons. -/
def seCtSeg2 (s : Fin 2) : Fin 3 → Fin 5 := ![![2, 3, 4], ![2, 3, 2]] s

/-- The photon tags along the one-loop vertex. -/
def seCtOrd1 : Fin 2 → Fin 1 := ![0, 0]

/-- The momentum in slot `i` of the two-loop skeleton `(s, j)`. -/
noncomputable def seCtQ2 (s : Fin 2) (j : Fin 3) (k₁ k₂ : Fin 4 → ℂ) (i : Fin 4) : Fin 4 → ℂ :=
  seCtMom2 s k₁ k₂ (seCtSeg2 s (j.predAbove i))

/-! ### The classes -/

/-- The two-loop skeleton `(s, j)` with vertex weights `w` and `ν i` insertions on line `i`. -/
noncomputable def seCtTwo (s : Fin 2) (j : Fin 3) (w : Fin 5 → ℂ) (ν : Fin 4 → ℕ) (δ₂ δm : ℂ)
    (k₁ k₂ : Fin 4 → ℂ) : ℂ :=
  (dotV k₁ k₁ * dotV k₂ k₂)⁻¹ * seCtTrace (seCtOrd2 s) j w
    fun i a => seCtSlot δ₂ δm (seCtCoeff j i) (seCtQ2 s j k₁ k₂ i) a (ν i)

/-- The one-loop vertex with vertex weights `w` and `ν i` insertions on line `i`. -/
noncomputable def seCtOne (w : Fin 3 → ℂ) (ν : Fin 2 → ℕ) (δ₂ δm : ℂ) (k : Fin 4 → ℂ) : ℂ :=
  (dotV k k)⁻¹ * seCtTrace seCtOrd1 0 w
    fun i a => seCtSlot δ₂ δm (seCtCoeff 0 i) (sdUnitRestMomentum - k) a (ν i)

/-- `seTwoF s j l`: a `fermionCt` on line `l`. -/
noncomputable def seCtTwoF (s : Fin 2) (j : Fin 3) (l : Fin 4) (δ₂ δm : ℂ)
    (k₁ k₂ : Fin 4 → ℂ) : ℂ :=
  seCtTwo s j 1 (Pi.single l 1) δ₂ δm k₁ k₂

/-- `seTwoG s j v`: a `gaugeCt` at vertex `v`. -/
noncomputable def seCtTwoG (s : Fin 2) (j : Fin 3) (v : Fin 5) (δ₁ : ℂ)
    (k₁ k₂ : Fin 4 → ℂ) : ℂ :=
  seCtTwo s j (Function.update 1 v δ₁) 0 0 0 k₁ k₂

/-- `seOneFF m`: two `fermionCt`. -/
noncomputable def seCtOneFF (m : Fin 3) (δ₂ δm : ℂ) (k : Fin 4 → ℂ) : ℂ :=
  seCtOne 1 (![![2, 0], ![1, 1], ![0, 2]] m) δ₂ δm k

/-- `seOneGF v l`: a `gaugeCt` at `v` and a `fermionCt` on line `l`. -/
noncomputable def seCtOneGF (v : Fin 3) (l : Fin 2) (δ₁ δ₂ δm : ℂ) (k : Fin 4 → ℂ) : ℂ :=
  seCtOne (Function.update 1 v δ₁) (Pi.single l 1) δ₂ δm k

/-- `seOneGG v`: a `gaugeCt` at each of the two vertices other than `v`. -/
noncomputable def seCtOneGG (v : Fin 3) (δ₁ : ℂ) (k : Fin 4 → ℂ) : ℂ :=
  seCtOne (Function.update (fun _ => δ₁) v 1) 0 0 0 k

/-- One level-`1` `fermionCt` on line `l`: `repS0` is `l = 1` and `repS1` is `l = 0`. -/
noncomputable def seCtOneF (l : Fin 2) (δ₂ δm : ℂ) (k : Fin 4 → ℂ) : ℂ :=
  seCtOne 1 (Pi.single l 1) δ₂ δm k

/-- One level-`1` `gaugeCt` at `v`: `repS2`, `repS3`, `repS4` are `v = 2, 1, 0`. -/
noncomputable def seCtOneG (v : Fin 3) (δ₁ : ℂ) (k : Fin 4 → ℂ) : ℂ :=
  seCtOne (Function.update 1 v δ₁) 0 0 0 k

end QED.ThreeLoopE.SetETrace

end
