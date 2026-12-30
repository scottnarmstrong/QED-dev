/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyBridge

/-!
# The energy-first and imaginary-energy integrals on the four-loop domain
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

/-- The uniform mass-pole clearance written directly in terms of the original real routing
at zero imaginary loop energies. -/
theorem energyOffsets_explicit (P : Params) (C : Contraction nf na κ)
    (p : ExternalMomenta ℝ nf na) (θ : EnergyOffsets (loopCount C)) :
    energyOffsetsOK P C p θ ↔
      Continuous θ ∧ ∀ i : Line C, ∃ δ > 0, δ ≤ 1 ∧
        ∀ v : Fin (loopCount C) → Fin 3 → ℝ,
          let w := lineMomentum₂ C p.1 p.2.1 p.2.2
            (fun j => Fin.cons (θ v j) (v j)) i
          δ * (1 + ‖reading (coefficients C i) v‖ ^ 2) ≤
            (∑ j : Fin 3, w j.succ ^ 2) +
            (lineMass P (electronFlavors P) i) ^ 2 - w 0 ^ 2 := by
  have hw (i : Line C) (v : Spaces (n C)) :
      cv (lineMomentum₂ C p.1 p.2.1 p.2.2 (fun j => Fin.cons (θ v j) (v j)) i) =
        mk (offset (coefficients C i) (extPart C p.1 p.2.1 p.2.2 i) θ v)
          (reading (coefficients C i) v + Fin.tail (extPart C p.1 p.2.1 p.2.2 i)) := by
    rw [momentum_eq, ← PowerCounting.lc_cv]
    have he : (fun j => cv (Fin.cons (θ v j) (v j))) = move θ 0 0 v := by
      funext j
      simp only [cv_cons, move, zero_mul, zero_add]
    rw [he, move_line, zero_mul, zero_add]
  have htime (i : Line C) (v : Spaces (n C)) :
      lineMomentum₂ C p.1 p.2.1 p.2.2 (fun j => Fin.cons (θ v j) (v j)) i 0 =
        offset (coefficients C i) (extPart C p.1 p.2.1 p.2.2 i) θ v := by
    have he := congrArg Complex.re (congrFun (hw i v) 0)
    simpa only [cv, ofReal_re, mk_zero] using he
  have hspace (i : Line C) (v : Spaces (n C)) (j : Fin 3) :
      lineMomentum₂ C p.1 p.2.1 p.2.2 (fun j => Fin.cons (θ v j) (v j)) i j.succ =
        (reading (coefficients C i) v + Fin.tail (extPart C p.1 p.2.1 p.2.2 i)) j := by
    have he := congrArg Complex.re (congrFun (hw i v) j.succ)
    simpa only [cv, ofReal_re, QED.ChainProof.RepsIntBB.mk, Fin.cons_succ] using he
  unfold energyOffsetsOK
  simp only [htime, hspace]
  exact and_congr_right fun _ => forall_congr' fun i => exists_congr fun δ =>
    ⟨fun h => ⟨h.positive, h.small, h.margin⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The imaginary-energy density uses exactly the original routing at the loop energies
equal to the displacement plus the imaginary energy, with real spatial components. -/
theorem imaginaryDensity_explicit (P : Params) (D : Ct)
    (C : Contraction nf na κ) (g : Grading κ) (p : ExternalMomenta ℝ nf na)
    (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
    (θ : EnergyOffsets (loopCount C)) (ℓ : Loops (n C)) :
    imaginaryDensity P D C g p a b μ θ ℓ =
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
      amplitude P (electronFlavors P) D g p.2.1 p.2.2 a b μ
        (fun i : Line C => lc (coefficients C i) (extPart C p.1 p.2.1 p.2.2 i)
          (fun j => Fin.cons
            ((θ (fun t => Fin.tail (ℓ t)) j : ℂ) + I * (ℓ j 0 : ℂ))
            (fun t => (ℓ j t.succ : ℂ)))) 0 := by
  have he : move θ I (times ℓ) (spaces ℓ) = fun j => Fin.cons
      ((θ (fun t => Fin.tail (ℓ t)) j : ℂ) + I * (ℓ j 0 : ℂ))
      (fun t => (ℓ j t.succ : ℂ)) := by
    funext j k
    refine Fin.cases ?_ (fun i => ?_) k
    · change I * (ℓ j 0 : ℂ) + (θ (spaces ℓ) j : ℂ) =
        (θ (spaces ℓ) j : ℂ) + I * (ℓ j 0 : ℂ)
      exact add_comm _ _
    · rfl
  have hline (i : Line C) : imaginaryLines p.1 p.2.1 p.2.2 C θ ℓ i =
      lc (coefficients C i) (extPart C p.1 p.2.1 p.2.2 i)
        (fun j => Fin.cons
          ((θ (fun t => Fin.tail (ℓ t)) j : ℂ) + I * (ℓ j 0 : ℂ))
          (fun t => (ℓ j t.succ : ℂ))) := by
    unfold imaginaryLines
    rw [he]
  unfold imaginaryDensity
  rw [funext hline]

/-- Wick rotation for every graded irreducible contraction in the four-loop vertex, in the
self-energy and vacuum polarization through order six, and in the charge-normalization vertex.
The limit is independent of the choice of pole-clearing displacement, is analytic along
polynomial momentum paths in the region, and agrees with the unshifted Euclidean integral near
zero momentum. -/
theorem wick_rotation_bridge_core (P : Params) (hp : Regulated P) (D : Ct)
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
  refine ⟨region_preconnected hp, (fun p => energyLimit P D C g p a b μ), ?_,
    small_offsets hp, ?_⟩
  · intro p hu t ht
    exact energyLimit_curve hp hD hc hl ho hu ht
  · intro p h
    have he := region_offsets hp hc hl h
    refine ⟨(energyLimit_eq hp hD hc hn ho (a := a) (b := b) (μ := μ) he.choose_spec).1,
      he, fun h => spatial_offsets hp h.1 h.2.1 h.2.2, fun θ ht => ?_⟩
    exact (energyLimit_eq hp hD hc hn ho ht).2

end

end QED.GradedProof.Bridge

end
