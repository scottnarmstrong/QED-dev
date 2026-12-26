/-
Portions adapted from QED/ChainProof/
SetCRegBndCornerRadial.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBase
import all QED.ChainProof.SetCRegBndCornerRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Corner pullback with the integrability of both radial slices
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.ChainProof.SetCUnitM QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitSCGraph QED.TwoLoop.UnitLLink
open QED.TwoLoop.UnitXGraph

theorem corner_move (P : Params) (h : Ready T R) (ha : 0 < a) (hab : a ≤ b) (outer : Bool) :
    let g := fun (y : ℝ × ℝ) x r =>
      cornerDressedRadial R outer (a ^ 2) y.1 y.2 x r -
        cornerDressedRadial R outer (b ^ 2) y.1 y.2 x r
    let l := fun (y : ℝ × ℝ) x => ∫ r in Ioi (cornerLower y.1 y.2 x), g y x r
    (∀ᵐ y ∂volume.restrict innerTriangle,
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        IntegrableOn (g y x) (Ioi (cornerLower y.1 y.2 x))) ∧
      IntegrableOn (l y) (Ioo (0 : ℝ) 1)) ∧
    IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) 1, l y x) innerTriangle ∧
    (∫ u, Frame.onSimplex (Frame.corner outer (a^2) (b^2)) R u ∂Frame.Δ 4) =
      Cubic.corner R a b outer := by
  intro g l
  let G := Frame.corner outer (a^2) (b^2) R
  have hs : ∀ w : Fin 5 → ℝ, (∀ i, 0 < w i) → ∀ t : ℝ, 0 < t →
      G (t • w) = (t^5)⁻¹ • G w := by
    intro w hw t ht
    rw [smul_eq_mul]
    unfold G Frame.corner
    rw [corner_scale hw ht,corner_scale hw ht,mul_sub]
  obtain ⟨_,hK⟩ := h.decay
  have hI := (integrableOn_simplex_chengWuSet_iff (by norm_num) innerSet G hs).mp
    ((Frame.chartC P (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hab 2) outer).integrate hK)
  have hEq := integral_simplex_chengWuSet (by norm_num) innerSet G hs
  simp only [sum_innerSet] at hI hEq
  obtain ⟨hsl,hout,hrad⟩ := cornerDressedRadial_transport hI h.meas outer (a^2) (b^2)
    (fun _ _ _ _ => rfl)
  exact ⟨hsl,hout,hEq.trans hrad⟩
end
end QED.ChainPilot.Centered
end
