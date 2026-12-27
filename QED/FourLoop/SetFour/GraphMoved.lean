/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphKernel
public import QED.FourLoop.SetFour.GraphReroute

/-!
# The integrand of a graph in loop momenta which move with the transfer

`movedKer H X w v` is the integrand of the graph `H` at `ε = 0`, summed over the masses of the loop
with the sign of the loop, at the loop momenta `v s + w s (p' - p)`. With `w = 0` it is the
integrand at the loop momenta `v`. At the transfer `t` along an axis these are the momenta
`slide w a t v` (`movedKer_axis`), so its projection at rest is that of the rerouted integrands.
-/

@[expose] public section

open Complex
open QED.WickModel (Params)
open QED.OrderNine
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetECtNumLink (axis)
open QED.ChainProof.SetEFixed (VertexFun)

namespace QED.FourLoop.Ring

/-- **The integrand of a graph in moving loop momenta**, summed over the masses of the loop. -/
noncomputable def movedKer (H : Host) (X : Params) (w : Fin H.l → ℝ) (v : Fin H.l → Fin 4 → ℂ) :
    VertexFun := fun p' p μ => -∑ f, ((flavors X).coeff f : ℂ) •
  hostKer H X ((flavors X).mass f) 0 (fun s ν => v s ν + w s * ((p' ν - p ν : ℝ) : ℂ)) p' p μ

theorem movedKer_axis (H : Host) (X : Params) (w : Fin H.l → ℝ) (v : Fin H.l → Fin 4 → ℂ)
    (a : Fin 3) (t : ℝ) (μ i j : Fin 4) :
    movedKer H X w v (restMomentum X.m + (t / 2) • axis a) (restMomentum X.m - (t / 2) • axis a)
        μ i j = -∑ f, ((flavors X).coeff f : ℂ) *
      hostKer H X ((flavors X).mass f) 0 (slide w a t v) (restMomentum X.m + (t / 2) • axis a)
        (restMomentum X.m - (t / 2) • axis a) μ i j := by
  have e : (fun s ν => v s ν + (w s : ℂ) * (((restMomentum X.m + (t / 2) • axis a) ν -
      (restMomentum X.m - (t / 2) • axis a) ν : ℝ) : ℂ)) = slide w a t v := by
    funext s ν
    by_cases h : ν = a.succ <;> simp [slide, axis, h]
    ring
  simp only [movedKer, e, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end QED.FourLoop.Ring

end
