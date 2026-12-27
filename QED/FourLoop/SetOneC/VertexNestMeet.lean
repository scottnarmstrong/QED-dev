/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestAmplitude
public import QED.FourLoop.PowerCounting.FlowRotation

/-!
# The nested integral at tilted energies

The energy of the outer photon runs along `(1 + s i) t`. The inner graphs enter through a function
`H` of the complex photon energy, holomorphic in a strip about this line, which equals the
polarization at small real energies.
-/

@[expose] public section

open MeasureTheory Filter Topology
open Complex (I)
open QED.PowerCounting QED.ChainProof.RepsIntBB QED.OneLoop QED.WickModel
open QED.TwoLoop.Insertion (vertexChain)

namespace QED.FourLoop.DressedLoop.Nest

/-- The strip of energies `(1 + s i) t + b` with real `t` and `|b| < 1`. -/
def tiltStrip (s : ℝ) : Set ℂ :=
  {x | ∃ t b : ℝ, |b| < 1 ∧ x = (1 + (s : ℂ) * I) * t + b}

/-- The vertex chain with its two photon propagators, at complex photon momentum `w`. The index `a`
is contracted at the outgoing electron, the index `b` at the incoming one. -/
noncomputable def outerC (P : Params) (ε : ℝ) (p' p : Vec) (μ i j : Fin 4) (w : Fin 4 → ℂ)
    (a b : Fin 4) : ℂ :=
  vertexChain P.e μ (epC P.m ε (cv p' + w)) (epC P.m ε (cv p + w))
    (fun ν ρ => phC P.mγ P.Λ ε w ρ a * phC P.mγ P.Λ ε (-w) ν b) i j

/-- `H` continues the polarization `T` from small real photon energies to the strip. -/
structure Continues (s : ℝ) (T : Vec → Fin 4 → Fin 4 → ℂ)
    (H : ℂ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℂ) : Prop where
  holomorphic : ∀ y a b, DifferentiableOn ℂ (fun x => H x y a b) (tiltStrip s)
  real : ∀ (x : ℝ) y a b, |x| < 1 → H x y a b = T (Fin.cons x y) a b

/-- The outer loop at tilted energies. -/
noncomputable def tiltedLoop (P : Params) (ε : ℝ) (p' p : Vec) (μ i j : Fin 4) (s : ℝ)
    (H : ℂ → (Fin 3 → ℝ) → Fin 4 → Fin 4 → ℂ) : ℂ :=
  (1 + (s : ℂ) * I) * ∫ k : Vec, ∑ a, ∑ b,
    outerC P ε p' p μ i j (mk ((1 + (s : ℂ) * I) * k 0) (Fin.tail k)) a b *
      H ((1 + (s : ℂ) * I) * k 0) (Fin.tail k) a b

/-- **The nested form at tilted energies**: for all small tilts `s` the vertex `Y` is the outer loop
at tilted energies around a function that continues the polarization `T` to the strip. -/
def TiltedForm (P : Params) (ε : ℝ) (p' p : Vec) (T : Vec → Fin 4 → Fin 4 → ℂ)
    (Y : Fin 4 → Fin 4 → Fin 4 → ℂ) : Prop :=
  ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ H, Continues s T H ∧
    ∀ μ i j, Y μ i j = (1 / I) * tiltedLoop P ε p' p μ i j s H

end QED.FourLoop.DressedLoop.Nest

end
