/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphGroupB
public import QED.FourLoop.SetFour.GraphLaw
public import QED.FourLoop.SetFour.GraphVertex
public import QED.FourLoop.SetFour.InnerValue
public import QED.FourLoop.SetFour.LoopFactsB
public import QED.FourLoop.SetFour.LoopValueB
public import QED.FourLoop.SetFour.GraphLimitB
public import QED.ChainProof.RegDecouple

/-!
# Group IV(b): the coefficient of the group

The theorem of the group, without hypotheses.

* `restB`: at fixed regulators the limit of the amplitude near rest exists, is differentiable at
  rest, and has the Pauli projection `setIVbValue`.

`regLimitPV_IVb` is the limit of the regulators, `vertexValue_IVb` the vertex value, and
`isOrderNineLimit_IVb`, `coefficient_IVb_iff` are the statements on the group of diagrams.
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

namespace QED.FourLoop.LoopB

/-- **Statement**, proved in `restB`. Near rest the limit `ε → 0⁺` of the amplitude exists, it is
differentiable at rest, and its Pauli projection is the value at fixed regulators. -/
def RestB : Prop := ∀ {X : Params} {D : Ct}, Physical X → lower X D → X.mγ ≤ X.m →
  ∃ V : VertexFun, LinkDiff X.m V ∧
    (∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (fun ε p' p => amplitudeIVb X D p' p ε) x.1 x.2 (V x.1 x.2)) ∧
    256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * (linkProj X.m V / X.e) =
      (setIVbValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ)

/-- For `RestB` it is enough to have the projection of the limit near rest. -/
theorem restB_of_value (H : ∀ {X : Params} {D : Ct}, Physical X → lower X D → X.mγ ≤ X.m →
    ∀ V : VertexFun, (∀ᶠ x in 𝓝 (restMomentum X.m, restMomentum X.m),
      EntryLim (fun ε p' p => amplitudeIVb X D p' p ε) x.1 x.2 (V x.1 x.2)) →
    256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 * (linkProj X.m V / X.e) =
      (setIVbValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ)) : RestB := fun h hd hγ => by
  obtain ⟨V, hV, hl⟩ := exists_vertex_IVb h.toRegulated hd
  exact ⟨V, hV, hl, H h hd hγ V hl⟩

/-- **The amplitude at fixed regulators near rest.** -/
theorem restB : RestB := restB_of_value fun h hd _ V hl => by
  obtain ⟨hc, hv, hV⟩ := linkProj_IVb h.toRegulated hd V hl
  exact setIVbValue_of_linkProj h hd hc hv hV

/-- **The limit of the regulators.** -/
theorem regLimitPV_IVb {m : ℝ} (hm : 0 < m) :
    ChainProof.RegLink.RegLimitPV a1EightSetIVb (setIVbValue m) := by
  obtain ⟨ω, M₀, hω, hL⟩ := tensorFacts.exists_logLipschitz_setIVbLimit hm
  exact ChainProof.RegDecouple.regLimitPV_pvValue_of_logLipschitz
    (fun _ hM => tensorFacts.tendsto_setIVbFlavour hm (hm.trans_le hM)) (setIVbLimit_self hm)
    (tensorFacts.tendsto_setIVbLimit hm) hω hL

variable {X : Params} {D : Ct}

/-- **The Pauli projection along the canonical pairs** at fixed regulators. -/
theorem tendsto_projected_IVb (h : Physical X) (hd : lower X D)
    (hγ : X.mγ ≤ X.m) :
    Tendsto (Soft.projected amplitudeIVb X D) (𝓝[>] 0)
      (𝓝 ((256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8)⁻¹ *
        (setIVbValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ))) := by
  obtain ⟨V, hV, hl, e⟩ := restB h hd hγ
  have hN : 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)))
      (pow_ne_zero _ (ofReal_ne_zero.2 h.he))
  rw [← e, inv_mul_cancel_left₀ hN, div_eq_inv_mul]
  exact tendsto_pauliAtCanonical_linkProj (amplitudeIVb_law h.toRegulated hd).cov hV
    (hl.mono fun x hx _ => hx)

/-- **The amplitude at fixed regulators.** At every pair of momenta on the mass shell with a small
momentum transfer the limit of the prescription exists, and its Pauli form factor is close to
`setIVbValue`. -/
theorem amplitudeIVb_value (h : Physical X) (hd : lower X D)
    (hγ : X.mγ ≤ X.m) {η : ℝ} (hη : 0 < η) :
    ∃ Q > 0, ∀ p' p, shell X.m Q p' p → (∃ V, Approaches (amplitudeIVb X D p' p) V) ∧
      ∀ V, Approaches (amplitudeIVb X D p' p) V → test X p' p V fun w =>
        ‖w - (setIVbValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ)‖ < η := by
  have hN : 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)))
      (pow_ne_zero _ (ofReal_ne_zero.2 h.he))
  have h2 := value_of_law h (amplitudeIVb_law h.toRegulated hd) (tendsto_projected_IVb h hd hγ) hη
  rwa [mul_inv_cancel_left₀ hN] at h2

theorem vertexValue_IVb (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    ChainPilot.KS.VertexValue amplitudeIVb P a1EightSetIVb :=
  vertexValue_of_regLimit he hm (v := setIVbValue)
    (fun _ _ h hd hγ _ hη => amplitudeIVb_value h hd hγ hη) (regLimitPV_IVb hm)

/-- **Group IV(b).** The light-by-light diagrams with one more photon inside the closed loop have
the coefficient `a1EightSetIVb` of `(α/π)⁴`. -/
theorem isOrderNineLimit_IVb :
    IsOrderNineLimit (fun C g => IsSetIVb C g) a1EightSetIVb :=
  isOrderNineLimit_IVb_iff.2 vertexValue_IVb

/-- Group IV(b) has no other coefficient. -/
theorem coefficient_IVb_iff {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVb C g) A ↔ A = a1EightSetIVb :=
  ⟨fun h => h.unique isOrderNineLimit_IVb, fun h => h ▸ isOrderNineLimit_IVb⟩

end QED.FourLoop.LoopB

end
