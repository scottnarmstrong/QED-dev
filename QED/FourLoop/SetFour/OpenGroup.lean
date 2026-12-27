/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphLaw
public import QED.FourLoop.SetFour.GraphSumC
public import QED.FourLoop.SetFour.InnerValue
public import QED.FourLoop.SetFour.OpenLineFacts
public import QED.FourLoop.SetFour.OpenValue

/-!
# Group IV(c): the coefficient of the group

* `RestC`, `restC`: the limit of the amplitude at fixed regulators near rest exists, is
  differentiable at rest, and has the Pauli projection `setIVcValue`.

The symmetries of the amplitude are `Ring.amplitudeIVc_law`, and `regLimitPV_IVc` is the limit of
the regulators. `vertexValue_IVc` is the vertex value, and `isOrderNineLimit_IVc`,
`coefficient_IVc_iff` are the statements on the group of diagrams.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetEFixed (EntryLim VertexFun)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.FourLoop.Ring
open QED.FourLoop.InnerLight (value_of_law vertexValue_of_regLimit)

namespace QED.FourLoop.OpenPhoton

/-- Near rest the limit `ε → 0⁺` of the amplitude exists, it is differentiable at
rest, and its Pauli projection is the value at fixed regulators. -/
def RestC : Prop := ∀ {X : Params} {D : Ct}, Physical X → OrderNine.lower X D → X.mγ ≤ X.m →
  ∃ V : VertexFun, LinkDiff X.m V ∧
    (∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (fun ε p' p => amplitudeIVc X D p' p ε) x.1 x.2 (V x.1 x.2)) ∧
    256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * (linkProj X.m V / X.e) =
      (setIVcValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ)

/-- For `RestC` it is enough to have the projection of the limit near rest. -/
theorem restC_of_value (H : ∀ {X : Params} {D : Ct}, Physical X → OrderNine.lower X D →
    X.mγ ≤ X.m → ∀ V : VertexFun, (∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (fun ε p' p => amplitudeIVc X D p' p ε) x.1 x.2 (V x.1 x.2)) →
    256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * (linkProj X.m V / X.e) =
      (setIVcValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ)) : RestC := fun h hd hγ => by
  obtain ⟨V, hV, hl⟩ := exists_vertex_IVc h.toRegulated hd
  exact ⟨V, hV, hl, H h hd hγ V hl⟩

/-- **The value at fixed regulators.** -/
theorem restC : RestC := restC_of_value fun h hd _ _ hV => setIVcValue_of_linkProj h hd hV

variable {X : Params} {D : Ct}

/-- **The Pauli projection along the canonical pairs** at fixed regulators. -/
theorem tendsto_projected_IVc (h : Physical X) (hd : OrderNine.lower X D)
    (hγ : X.mγ ≤ X.m) :
    Tendsto (Soft.projected amplitudeIVc X D) (𝓝[>] 0)
      (𝓝 ((256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8)⁻¹ *
        (setIVcValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ))) := by
  obtain ⟨V, hV, hl, e⟩ := restC h hd hγ
  have hN : 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)))
      (pow_ne_zero _ (ofReal_ne_zero.2 h.he))
  rw [← e, inv_mul_cancel_left₀ hN, div_eq_inv_mul]
  exact tendsto_pauliAtCanonical_linkProj (amplitudeIVc_law h.toRegulated hd).cov hV
    (hl.mono fun x hx _ => hx)

/-- **The amplitude at fixed regulators.** At every pair of momenta on the mass shell with a small
momentum transfer the limit of the prescription exists, and its Pauli form factor is close to
`setIVcValue`. -/
theorem amplitudeIVc_value (h : Physical X) (hd : OrderNine.lower X D)
    (hγ : X.mγ ≤ X.m) {η : ℝ} (hη : 0 < η) :
    ∃ Q > 0, ∀ p' p, shell X.m Q p' p → (∃ V, Approaches (amplitudeIVc X D p' p) V) ∧
      ∀ V, Approaches (amplitudeIVc X D p' p) V → test X p' p V fun w =>
        ‖w - (setIVcValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ)‖ < η := by
  have hN : 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)))
      (pow_ne_zero _ (ofReal_ne_zero.2 h.he))
  have h2 := value_of_law h (amplitudeIVc_law h.toRegulated hd)
    (tendsto_projected_IVc h hd hγ) hη
  rwa [mul_inv_cancel_left₀ hN] at h2

/-- The Pauli form factor of the group in the limit of the regulators. -/
theorem vertexValue_IVc (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    ChainPilot.KS.VertexValue amplitudeIVc P a1EightSetIVc :=
  vertexValue_of_regLimit he hm (v := setIVcValue)
    (fun _ _ h hd hγ _ hη => amplitudeIVc_value h hd hγ hη) (regLimitPV_IVc hm)

/-- **Group IV(c).** The light-by-light diagrams with one more photon on the open line have the
coefficient `a1EightSetIVc` of `(α/π)⁴`. -/
theorem isOrderNineLimit_IVc : IsOrderNineLimit (fun C g => IsSetIVc C g) a1EightSetIVc :=
  isOrderNineLimit_IVc_iff.2 vertexValue_IVc

/-- Group IV(c) has no other coefficient. -/
theorem coefficient_IVc_iff {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVc C g) A ↔ A = a1EightSetIVc :=
  ⟨fun h => h.unique isOrderNineLimit_IVc, fun h => h ▸ isOrderNineLimit_IVc⟩

end QED.FourLoop.OpenPhoton

end
