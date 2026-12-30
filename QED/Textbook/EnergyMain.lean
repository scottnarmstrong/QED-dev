/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyStatement
public import QED.Textbook.EnergySums
public import QED.Textbook.EnergyHolomorphic

/-!
# Wick rotation of the regulated four-loop expansion
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.TwoLoop QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Relabel
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.LeptonFamilies
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The on-shell electron pair with nonnegative squared transfer belongs to the vertex
region, including the zero-transfer momentum used in the charge condition. -/
theorem shell_momentumRegion {P : Params} (hp : Regulated P) {p' p : Vec}
    (ho : Minkowski.dot p' p' = -P.m^2) (hi : Minkowski.dot p p = -P.m^2)
    (hq : 0 ≤ Minkowski.dot (p'-p) (p'-p)) :
    ((fun _ => p'), (fun _ => p), (fun _ => p'-p)) ∈ momentumRegion P 1 1 := by
  have hr := radius_pos hp
  have hm := hp.hm
  have h₁ : -(P.m + lightRadius P)^2 < -P.m^2 := by nlinarith
  have h₂ : -(2 * lightRadius P)^2 < 0 := by nlinarith
  refine ⟨by simp, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · rw [ho]
    exact h₁
  · rw [hi]
    exact h₁
  · exact h₂.trans_le hq

/-- Wick rotation at fixed positive regulator masses and renormalized counterterms.
Every relevant irreducible contraction has a genuine energy-first integral for positive
prescription and an absolutely convergent imaginary-energy limit with any pole-clearing
displacement. The displacement may be zero on the purely spatial slice and near zero momentum.
The graph limit is analytic on polynomial paths, jointly differentiable, and extends to a
holomorphic function (complex Fréchet differentiable) on a connected complex neighbourhood. -/
theorem wick_rotation_bridge (P : Params) (hp : Regulated P) (D : Ct)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    (C : Contraction nf na κ) (g : Grading κ) (hc : IsOnePI C)
    (horder : (nf = 1 ∧ na = 1 ∧ gradedOrder κ g ≤ 9) ∨
      (nf = 1 ∧ na = 0 ∧ gradedOrder κ g ≤ 6) ∨
      (nf = 0 ∧ na = 2 ∧ gradedOrder κ g ≤ 6))
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    IsPreconnected (momentumRegion P nf na) ∧
    ∃ V : ExternalMomenta ℝ nf na → ℂ,
      (∀ (p : ℝ → ExternalMomenta ℝ nf na),
        ExternalCurve (fun t => (p t).1) (fun t => (p t).2.1) (fun t => (p t).2.2) →
        AnalyticOnNhd ℝ (fun t => V (p t)) (p ⁻¹' momentumRegion P nf na)) ∧
      (∀ p ∈ momentumRegion P nf na, DifferentiableAt ℝ V p) ∧
      (∃ U : Set (ExternalMomenta ℂ nf na),
        ∃ W : ExternalMomenta ℂ nf na → ℂ,
          IsOpen U ∧ IsPreconnected U ∧ (∀ z ∈ U, DifferentiableAt ℂ W z) ∧
          ∀ p ∈ momentumRegion P nf na,
            complexMomenta p ∈ U ∧ W (complexMomenta p) = V p) ∧
      (∀ᶠ p in 𝓝 (0 : ExternalMomenta ℝ nf na), energyOffsetsOK P C p 0) ∧
      ∀ p ∈ momentumRegion P nf na,
        (∀ ε > 0, jointEnergyFirstIntegrable (loopCount C)
          (realDensity {P with ε} D C g p a b μ)) ∧
        (∃ θ, energyOffsetsOK P C p θ) ∧
        (((∀ i, p.1 i 0 = 0) ∧ (∀ i, p.2.1 i 0 = 0) ∧
          (∀ i, p.2.2 i 0 = 0)) → energyOffsetsOK P C p 0) ∧
        ∀ θ, energyOffsetsOK P C p θ →
          Integrable (imaginaryDensity P D C g p a b μ θ) ∧
          Tendsto (fun ε => Graded.contractionValue {P with ε}
            (electronFlavors P) D C g p.1 p.2.1 p.2.2 a b μ) (𝓝[>] 0) (𝓝 (V p)) ∧
          V p = I ^ loopCount C * ∫ ℓ, imaginaryDensity P D C g p a b μ θ ℓ := by
  have hl : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2) := by
    rcases horder with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩
    · exact .inl ⟨h₁,h₂⟩
    · exact .inr (.inl ⟨h₁,h₂⟩)
    · exact .inr (.inr ⟨h₁,h₂⟩)
  have hn : 0 < nf + na := by
    rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have ho : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6 := by
    rcases horder with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;> omega
  refine ⟨region_preconnected hp, (fun p => energyLimit P D C g p a b μ), ?_, ?_,
    energyLimit_holomorphic hp hD hc hl ho, small_offsets hp, ?_⟩
  · intro p hu t ht
    exact energyLimit_curve hp hD hc hl ho hu ht
  · exact fun p h => energyLimit_joint_differentiable hp hD hc hl ho h
  · intro p h
    have he := region_offsets hp hc hl h
    refine ⟨(energyLimit_eq hp hD hc hn ho (a := a) (b := b) (μ := μ) he.choose_spec).1,
      he, fun h => spatial_offsets hp h.1 h.2.1 h.2.2, fun θ ht => ?_⟩
    exact (energyLimit_eq hp hD hc hn ho ht).2

end

end QED.GradedProof.Bridge

end
