/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardLines

/-!
# The rows with a longitudinal photon: the statement

`lineBlocks` is the family of the irreducible graphs with counterterms and at most two photons, as
`Blocks` of `WardGraphs`. The photons have the common function `Φ`.

`slashed x k` is the integrand of the graph `x` in which the tensor of the photon `k` is the product
of its two momenta, without a scalar function. `sliced x k` is its integral over the other photons
at a fixed momentum of the photon `k`.

`LongRows n L` states: summed over all graphs of the list `L` and all their photons, these integrals
are `Blocks.graphs n`, the insertions of the two ends of one longitudinal photon at all places of
the graphs with `n` photons, times the constant `e ^ 2 / (2 π) ^ 4`. The cases of interest are
`L = [vertLoop]` for `n = 0`, `L = List.ofFn graphTwo` for `n = 1` and `L = List.ofFn graphThree`
for `n = 2`. This file contains only the definition; no case is proved here.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open QED.WickModel QED.OrderNine QED.Dirac QED.OneLoop
open QED.ChainPilot
open QED.ChainPilot.Mixed (Id Duo)
open QED.ChainProof.RepsIntBB QED.ChainProof.SetECtProj
open QED.FourLoop.Rows

namespace QED.FourLoop.SetThree.Ward

/-! ### The irreducible graphs -/

/-- The self-energy graph of order `e²`. -/
def selfLoop : LineGraph := ⟨1, 1, ![Step.out 0, Step.back 0]⟩

/-- The counterterm of level `n` as a graph. -/
def selfTree (n : ℕ) : LineGraph := ⟨0, 0, ![Step.line n]⟩

/-- The irreducible self-energy graphs with counterterms and `n` photons. -/
def selfList : ℕ → List LineGraph
  | 1 => [selfTree 0, selfLoop]
  | 2 => selfTree 1 :: List.ofFn graphSelf
  | _ => []

/-- The vertex. -/
def vertTree : LineGraph := ⟨0, 0, ![Step.ext]⟩

/-- The vertex counterterm of level `n` as a graph. -/
def vertCt (n : ℕ) : LineGraph := ⟨0, 0, ![Step.extCt n]⟩

/-- The vertex graph of order `e³`. -/
def vertLoop : LineGraph := ⟨2, 1, ![Step.out 0, Step.ext, Step.back 0]⟩

/-- The irreducible vertex graphs with counterterms and `n` photons. -/
def vertList : ℕ → List LineGraph
  | 0 => [vertTree]
  | 1 => [vertCt 0, vertLoop]
  | 2 => vertCt 1 :: List.ofFn graphTwo
  | _ => []

theorem sound_selfList : ∀ n, ∀ x ∈ selfList n, Sound 2 x = true
  | 0, _, h => by cases h
  | 1, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · decide +kernel
    · obtain rfl := List.mem_singleton.mp h
      decide +kernel
  | 2, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · decide +kernel
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact sound_self i
  | n + 3, _, h => by cases h

theorem sound_vertList : ∀ n, ∀ x ∈ vertList n, Sound 2 x = true
  | 0, _, h => by
    obtain rfl := List.mem_singleton.mp h
    decide +kernel
  | 1, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · decide +kernel
    · obtain rfl := List.mem_singleton.mp h
      decide +kernel
  | 2, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · decide +kernel
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact sound_two i
  | n + 3, _, h => by cases h

/-- **The irreducible graphs with at most two photons.** Every self-energy has the factor `1 / i`,
which belongs to the propagator beside it. -/
noncomputable def lineBlocks (P : Params) (D : Ct) (μ : Id) : Blocks 2 where
  self n := (selfList n).map fun x => toGraph x P D (1 / I) 0
  vert n := (vertList n).map fun x => toGraph x P D 1 μ
  self_zero := rfl
  self_good n G hG := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hG
    exact (good_toGraph (sound_selfList n x hx) P D _ _).1
  vert_good n G hG := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hG
    exact (good_toGraph (sound_vertList n x hx) P D _ _).1

/-! ### The rows -/

/-- The photon tensor `k_a k_b`. -/
def slashPhoton : PhotonFun := ⟨fun _ _ => 0, fun _ _ => 1⟩

/-- The momentum `z` for the photon `k` and the momenta `y` for the others. -/
def joinAt {c : ℕ} (k : Fin c) (z : Pt) (y : {j // j ≠ k} → Pt) (j : Fin c) : Pt :=
  if h : j = k then z else y ⟨j, h⟩

/-- The integrand of the graph `x` with the tensor `k_a k_b` on the photon `k` and the function `Φ`
on the others, at `ε = 0` on the rotated contour. The energy offset is `e` for the photon `k` and
`d` for the others. -/
noncomputable def slashed (x : LineGraph) (P : Params) (D : Ct) (Φ : ℝ → ℂ → ℂ) (d e : ℝ)
    (p' p : Fin 4 → ℝ) (μ : Id) (k : Fin x.c) (z : Pt) (y : {j // j ≠ k} → Pt) : Mat :=
  I ^ (x.c - 1) • x.ker P D (Function.update (fun _ => .scalar Φ) k slashPhoton) 0
    (fun j => turn (if j = k then e else d) (joinAt k z y j)) p' p μ

/-- The integral of `slashed` over the momenta of the other photons. -/
noncomputable def sliced (x : LineGraph) (P : Params) (D : Ct) (Φ : ℝ → ℂ → ℂ) (d e : ℝ)
    (p' p : Fin 4 → ℝ) (μ : Id) (k : Fin x.c) (z : Pt) : Mat :=
  matInt volume (slashed x P D Φ d e p' p μ k z)

/-- **The rows with one longitudinal photon** and `n` other photons, over the graphs of the list
`L`. The conditions: the vertex and kinetic counterterms agree, and the energy offsets are in the
domain in which all integrals converge absolutely. -/
def LongRows (n : ℕ) (L : List LineGraph) : Prop :=
  ∀ (P : Params) (D : Ct) (Φ : ℝ → ℂ → ℂ) (X : Field) (e : ℝ) (p' p : Fin 4 → ℝ) (μ : Id),
    (∀ l ≤ 1, D.d₁ electron l = D.d₂ electron l) → X.m = P.m →
    (∀ y, X.D y = Φ 0 (dotC (turn X.d y) (turn X.d y))) →
    X.Offsets 2 (fun o => (if o then p' else p) 0) e → ∀ z : Pt,
      (∀ x ∈ L, ∀ k, MatIntegrable volume (slashed x P D Φ X.d e p' p μ k z)) ∧
      (L.map fun x => ∑ k, sliced x P D Φ X.d e p' p μ k z).sum =
        ((P.e : ℂ) ^ 2 * Mixed.norm 1) •
          (lineBlocks P D μ).graphs X n (turn e z) (ext p' p)

end QED.FourLoop.SetThree.Ward

end
